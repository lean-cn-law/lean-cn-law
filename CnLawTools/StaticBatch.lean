import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Compiler.Input
import Lean.Elab.Import
import CnLaw.Kernel.Syntax.Artifact.Codec
import Lean.AddDecl
import Lean.Util.CollectAxioms
namespace CnLaw.Syntax.Static.Batch
open Lean CnLaw.Syntax.Static.Artifact CnLaw.Syntax.Static.Direct

/-- Supplied only by a trusted target, never by the author document.
A source carrying independent declarations uses its actual formal projection,
and is bound byte-for-byte to that build. Ordinary input admits no declarations. -/
structure Input where
  plan : FilePlan
  compiled : Option (String × ArticleData) := none

structure Policy where
  ordinals : Name
  editionType : Name
  imports : Array Import
  inputs : Array Input
  domain : Except String PacketDomain
  audit : List ArticleData → Except String Unit

private def build (env : Environment) (policy : Policy) (item : Input) (s : String) : IO ArticleData := do
  let plan := item.plan
  if let some (approved,a) := item.compiled then
    unless s == approved && a.name == plan.expectedName && a.symbols == plan.expectedNS do
      throw <| IO.userError s!"changed formal declaration: {plan.path}; rebuild trusted target"
    return a
  let cmd ← readCommand env plan s
  let opened := plan.opens.reverse.map fun n => OpenDecl.simple n []
  let ((data,ord),_) ← (Lean.Elab.Term.TermElabM.run' (Lower.articleData cmd)).toIO
    {fileName := plan.path, fileMap := default, currNamespace := plan.expectedNS, openDecls := opened} {env}
  unless ord.isConstOf policy.ordinals && data.name == plan.expectedName && data.symbols == plan.expectedNS do
    throw <| IO.userError s!"unexpected declaration or edition registry: {plan.path}"
  return data

private def inputs (policy : Policy) : IO (Array (Input × String)) := do
  let mut files := #[]
  let mut names : NameSet := {}
  let mut paths : Std.HashSet String := {}
  for item in policy.inputs do
    let p := item.plan
    unless p.imports == policy.imports && !names.contains (p.expectedNS ++ p.expectedName) &&
        !p.path.isEmpty && !paths.contains p.path &&
        !p.expectedName.isAnonymous && !p.expectedNS.isAnonymous do
      throw <| IO.userError "invalid trusted manifest"
    names := names.insert (p.expectedNS ++ p.expectedName)
    paths := paths.insert p.path
    let source ← Artifact.readBounded (64*1024*1024) p.path
    files := files.push (item,source)
  if files.isEmpty then throw <| IO.userError "empty law"
  return files

/-- Match the repository proof-audit allowlist for the reified declaration. -/
def allowedAxiom (name : Lean.Name) : Bool :=
  [`propext,`Classical.choice,`Quot.sound].contains name

/-- This checks exactly the projected body used by formalized_article.
Nothing is inserted into the host environment, written as an olean, or
used to replace the source-authority or theorem checks. -/
private def checkOne (policy : Policy) (env : Environment) (a : ArticleData) (negative := false) :
    IO (Nat × Nat × Nat) := do
  let start ← IO.monoNanosNow
  let ord := mkConst policy.ordinals
  let type := mkApp3 (mkConst ``CnLaw.Syntax.Static.Article)
    (mkConst policy.editionType)
    (mkConst ``CnLaw.Syntax.Static.Label) (mkConst ``CnLaw.Syntax.Static.Bindings)
  let (rhs,_,_) ← (projectArticle a ord).toIO
    {fileName := a.name.toString, fileMap := default, options := {}} {env}
  let projected ← IO.monoNanosNow
  let decl : Declaration := .defnDecl {
    name := a.symbols ++ a.name, levelParams := [], type
    value := if negative then mkConst ``Bool.false else rhs
    hints := .regular 1, safety := .safe }
  -- An isolated checked extension per owner. No stale article may satisfy a reference.
  let opts : Options := {}
  match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none true with
  | .error err =>
    if negative then
      if let .declTypeMismatch .. := err then return (0,0,0)
    let action : CoreM Unit := throwKernelException err
    discard <| action.toIO { fileName := a.name.toString, fileMap := default } {env}
    throw <| IO.userError "unexpected kernel failure"
  | .ok extended =>
    if negative then throw <| IO.userError "kernel accepted an ill-typed declaration"
    let checked ← IO.monoNanosNow
    let action : CoreM (Array Name) := Lean.collectAxioms (a.symbols ++ a.name)
    let (used,_) ← action.toIO {fileName := a.name.toString, fileMap := default} {env := extended}
    for ax in used do
      unless allowedAxiom ax do
        throw <| IO.userError s!"unexpected axiom {ax} in {a.name}"
    let audited ← IO.monoNanosNow
    return (projected - start,checked - projected,audited - checked)

private def byteCap : Nat := 64*1024*1024

/-- Only the canonical packet, immutable wire and erased equality are retained.
No external byte string can populate the snapshot without the original decoder. -/
structure CheckedWire where
  private mk ::
  packet : Packet
  wire : String
  roundtrip : Artifact.decode byteCap wire = .ok packet

private def certifyWire (packet : Packet) (wire : String) : Except String CheckedWire := do
  let checked ← Artifact.verify byteCap packet wire
  return ⟨packet, wire, checked.decodedExact.trans (congrArg Except.ok (Artifact.verified_eq checked))⟩

private def encodeChecked (p : Packet) : IO (CheckedWire × Nat × Nat) := do
  let start ← IO.monoNanosNow
  let wire := Artifact.encode p
  let encoded ← IO.monoNanosNow
  match certifyWire p wire with
  | .error e => throw <| IO.userError s!"wire verification: {e}"
  | .ok result =>
    let stop ← IO.monoNanosNow
    return (result, encoded - start, stop - encoded)

private def writeOnce (path : System.FilePath) (v : CheckedWire) : IO Nat := do
  if ← path.pathExists then throw <| IO.userError "existing output"
  let start ← IO.monoNanosNow
  IO.FS.writeFile path v.wire
  let disk ← Artifact.readBounded byteCap path
  unless disk == v.wire do throw <| IO.userError "stored wire mismatch"
  return (← IO.monoNanosNow) - start

/-- Delta storage uses singleton packets of the same schema with the full
catalog, never a private serialization of a sentence, edition or field. -/
private def writeDelta (packet : Packet) (changed : Array (Nat × ArticleData))
    (output : System.FilePath) : IO (Nat × Nat × Nat) := do
  let mut e := 0
  let mut d := 0
  let mut w := 0
  for (i,a) in changed do
    let (c,t,u) ← encodeChecked {packet with articles := [a]}
    e := e + t
    d := d + u
    w := w + (← writeOnce (System.FilePath.mk s!"{output}.{i}.delta") c)
  return (e,d,w)

private structure Snapshot where
  files : Array (Input × String)
  published : CheckedWire

/-- A session is pinned to one trusted manifest, environment, time domain
and source archive. Compare bytes again; do not trust a dirty-file hint. -/
private def step (env : Environment) (policy : Policy) (base : Option Snapshot)
    (output : System.FilePath) : IO Snapshot := do
  let start ← IO.monoMsNow
  let files ← inputs policy
  let loaded ← IO.monoMsNow
  -- The certified packet is the only retained owner table. Advance it
  -- alongside the pinned manifest, including rows whose source changed.
  let mut previous := (base.map (·.published.packet.articles)).getD []
  let mut data : Array ArticleData := #[]
  let mut changed : Array (Nat × ArticleData) := #[]
  for ((plan,source),i) in files.zipIdx do
    if let some snapshot := base then
      let a :: rest := previous | throw <| IO.userError "partial cache"
      previous := rest
      let some (prior,old) := snapshot.files[i]? | throw <| IO.userError "partial manifest"
      unless prior.plan.path == plan.plan.path && a.name == plan.plan.expectedName &&
          a.symbols == plan.plan.expectedNS do throw <| IO.userError "owner cache mismatch"
      if source == old then
        data := data.push a
        continue
    let a ← build env policy plan source
    data := data.push a
    changed := changed.push (i,a)
  let lowered ← IO.monoMsNow
  if let .error problem := verifyNames data then throw <| IO.userError problem
  unless previous.isEmpty do throw <| IO.userError "excess cache rows"
  let .ok domain := policy.domain | throw <| IO.userError "invalid law domain"
  let articles := data.toList
  let .ok packet := domain.pack articles | throw <| IO.userError "invalid law domain"
  unless packet.schema == Artifact.schemaVersion && packet.articles.length == files.size do
    throw <| IO.userError "schema or count mismatch"
  let indexed ← IO.monoMsNow
  let mut reifyNs := 0
  let mut kernelNs := 0
  let mut axNs := 0
  for (_,a) in changed do
    let (reify,check,axiomsTime) ← checkOne policy env a
    reifyNs := reifyNs + reify
    kernelNs := kernelNs + check
    axNs := axNs + axiomsTime
  let checked ← IO.monoMsNow
  IO.println s!"input={files.size} changed={changed.size} read_ms={loaded-start} lower_ms={lowered-loaded} names_packet_ms={indexed-lowered} projection_ns={reifyNs} kernel_ns={kernelNs} axiom_ns={axNs} static_checked_ms={checked-start}"
  if base.isNone then
    let some probe := data[0]? | throw <| IO.userError "missing probe declaration"
    discard <| checkOne policy env probe true
    IO.println "negative_kernel_control=pass"
  let auditStart ← IO.monoMsNow
  let reuseAudit := changed.isEmpty && base.isSome
  if !reuseAudit then
    if let .error e := policy.audit articles then throw <| IO.userError e
  let auditedAt ← IO.monoMsNow
  -- Keep the historical and kernel checks above independent of serialization.
  -- Re-read and recheck all changed owners, even for comment-only edits.
  let (deltaEncode,deltaVerify,deltaWrite) ←
    if base.isSome then writeDelta packet changed output else pure (0,0,0)
  let compared ← IO.monoNanosNow
  let prior := base.map (·.published)
  let same := prior.filter (fun old => Artifact.agrees packet old.packet)
  let comparedAt ← IO.monoNanosNow
  let (published,encodeNs,verifyNs) ← match same with
    | some reusedWire => pure (reusedWire,0,0)
    | none => encodeChecked packet
  let writeNs ← writeOnce output published
  let doneAt ← IO.monoMsNow
  IO.println s!"verified_wire=pass encode_roundtrip_write_ms={doneAt-auditedAt} full_wire_reused={same.isSome} exact_packet_ns={comparedAt-compared} delta_encode_ns={deltaEncode} delta_verify_ns={deltaVerify} delta_write_ns={deltaWrite} encode_ns={encodeNs} verify_ns={verifyNs} write_ns={writeNs}"
  IO.println s!"audit_requested=true audit_reused={reuseAudit} probe_ms={auditStart-checked} audit_ms={auditedAt-auditStart}"
  return ⟨files,published⟩

/-- The worker never loads an author-specified module. Outputs are staged;
independent formal comparison and proof gates remain the caller's responsibility. -/
unsafe def run (policy : Policy) (output : String) (watch : Bool) : IO Unit := do
  let start ← IO.monoMsNow
  Lean.enableInitializersExecution
  let env ← importModules (loadExts := true) (level := .private) policy.imports {} 0
  let imported ← IO.monoMsNow
  IO.println s!"shared_import_ms={imported-start}"
  (← IO.getStdout).flush
  let packetPath := fun n : Nat => System.FilePath.mk s!"{output}/{n}.bin"
  let mut snap ← step env policy none (packetPath 0)
  if !watch then return ()
  let stdin ← IO.getStdin
  let mut counter := 1
  repeat
    (← IO.getStdout).flush
    let line ← stdin.getLine
    match line.trimAscii.toString with
    | "" | "quit" => break
    | "refresh" => snap ← step env policy (some snap) (packetPath counter)
    | "rebuild" => snap ← step env policy none (packetPath counter)
    | _ => throw <| IO.userError "expected refresh, rebuild or quit"
    counter := counter + 1

end CnLaw.Syntax.Static.Batch
