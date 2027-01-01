module

import all Lean.Shell
import Lean.Elab.Frontend
import Lean.Linter.PersistentLintLog
import Lean.Compiler.LCNF.EmitC

/-!
Experimental bounded resident frontend qualification for pinned Lean 4.36.
This mirrors the *orchestration* of Lean.Elab.runFrontend and Lean.Shell:
all parsing, elaboration, kernel checking, reference collection, module and
C serialization are the original public Lean implementation. No author
declaration is copied or synthesized here. Only a header snapshot is retained.
Not a production compiler and not an authorization to trust its artifacts.
-/

open Lean System
namespace ResidentFrontend

structure Request where
  source : String
  setup : String
  olean : String
  ilean : String
  c : String
  stdout : String
  stderr : String
  -- The first pilot only admits ordinary stock calls with this common
  -- supported flag subset. Other calls remain ordinary Lean.
  options : Array String := #[]
  deriving FromJson

/-- Same pinned frontend command-lint traversal, not an alternative linter.
See Lean/Elab/Frontend.lean collectCommandLints (Lean 4.36, Apache-2.0). -/
private partial def commandLints (t : Language.SnapshotTree) (cmdStx? : Option Syntax)
    (acc : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
  let acc := acc.push (cmdStx?, t.element.diagnostics.msgLog)
  t.children.foldl (init := acc) fun acc child =>
    commandLints child.get (child.stx? <|> cmdStx?) acc

/-- Same main-module adjustment as pinned Lean's header-snapshot load.
Private/auxiliary names must be allocated for the *actual* new module. -/
private def forModule (snap : Language.Lean.InitialSnapshot) (m : Name) :
    Language.Lean.InitialSnapshot := Id.run do
  let some parsed := snap.result? | return snap
  let processed := parsed.processedSnap.get
  let some hps := processed.result? | return snap
  if hps.cmdState.env.header.mainModule == m then return snap
  let newEnv := hps.cmdState.env.setMainModule m
  let newCmdState := { hps.cmdState with
    env := newEnv
    auxDeclNGen := { hps.cmdState.auxDeclNGen with namePrefix := mkPrivateName newEnv .anonymous } }
  let newProcessed : Language.Lean.HeaderProcessedSnapshot := { processed with
    result? := some { hps with cmdState := newCmdState } }
  { snap with result? := some { parsed with
      processedSnap := .finished none newProcessed } }

/-- As in the pinned frontend snapshot-saving path, resolve cancellation
tokens only after all diagnostics/references/artifacts have been consumed.
Never use the process-exit Runtime.forget of the full frontend snapshot. -/
private partial def resolveTokens (s : Language.SnapshotTree) : BaseIO Unit := do
  for child in s.children do
    if let some tk := child.cancelTk? then tk.set
    resolveTokens child.get

private structure Header where
  setupKey : String
  headerSyntax : Syntax
  snap : Language.Lean.InitialSnapshot

private def setupKey (s : ModuleSetup) (opts : Array String) : String :=
  (Json.arr #[toJson { s with name := .anonymous }, toJson opts]).compress

private def atomicC (path : FilePath) (name : Name) (fileName : String)
    (env : Environment) : IO Unit := do
  let pid ← Std.IO.Process.getId
  let temp := path.addExtension s!"tmp{pid.toUInt64}"
  if ← temp.pathExists then throw (IO.userError "existing pilot C staging file")
  try
    IO.FS.withFile temp .write fun out => do
      let data ← (Compiler.LCNF.emitC name).toIO' { fileName, fileMap := default } { env }
      out.write data.toUTF8
      out.flush
    IO.FS.rename temp path
  catch err =>
    if ← temp.pathExists then IO.FS.removeFile temp
    throw err

/-- No unsupported setup may enter this bounded experiment. The host must
additionally authenticate actual Lake argv, all setup/import bytes, source
files, runtime flags and output containment before running either side. -/
private def compile (r : Request) (old : Option Header) :
    IO (Option Header × Bool × Array Nat) := do
  let started ← IO.monoNanosNow
  let input ← IO.FS.readFile r.source
  let setup ← ModuleSetup.load r.setup
  unless !setup.isModule && setup.plugins.isEmpty && setup.imports?.isNone do
    throw (IO.userError "unsupported setup")
  let inputCtx := Parser.mkInputContext input r.source
  let (hdr, _, msgs) ← Parser.parseHeader inputCtx
  unless !msgs.hasErrors && !(Elab.HeaderSyntax.isModule hdr) do
    throw (IO.userError "unsupported header")
  let headerSyntax := hdr.raw.unsetTrailing
  let key := setupKey setup r.options
  let opts ← r.options.foldlM (fun opts value => Lean.setConfigOption opts value) ({} : Options)
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet opts true
  let opts := Elab.async.setIfNotSet opts true
  if let some previous := old then
    unless previous.setupKey == key && headerSyntax.eqWithInfo previous.headerSyntax do
      throw (IO.userError "cohort setup/header mismatch")
  let usedImport ← IO.mkRef false
  let configure (stx : Elab.HeaderSyntax) :
      Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) := do
    if old.isSome then
      throw (IO.userError "resident cohort attempted to re-import instead of using its authenticated header")
    liftM (usedImport.set true : IO Unit)
    liftM (setup.dynlibs.forM Lean.loadDynlib : IO Unit)
    return .ok {
      trustLevel := Lean.defaultTrustLevel
      package? := setup.package?
      mainModuleName := setup.name
      isModule := false
      imports := stx.imports
      plugins := #[]
      importArts := setup.importArts
      opts := opts.mergeBy (fun _ _ hOpt => hOpt) setup.options.toOptions
    }
  let oldSnap := old.map fun previous => forModule previous.snap setup.name
  let snap ← Language.Lean.process configure oldSnap {inputCtx with}
  let snaps := Language.toSnapshotTree snap
  let hasErrors ← snaps.runAndReport opts true {}
  let checked ← IO.monoNanosNow
  if old.isSome && (← usedImport.get) then
    throw (IO.userError "unreported import fallback")
  let some cmdState := Language.Lean.waitForFinalCmdState? snap
    | return (old,false,#[checked-started])
  let newHeader := Language.Lean.truncateToHeader snap
  if hasErrors then
    resolveTokens snaps
    return (old,false,#[checked-started])
  let mut env := cmdState.env
  let finalOpts := cmdState.scopes[0]!.opts
  let codeQualityEntryTasks := Language.Lean.foldCmdSnaps? snap #[]
    (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
  for task in codeQualityEntryTasks do
    env := Lean.Linter.codeQualityLogExt.modifyState env fun entries => entries ++ task.get
  let lints := commandLints snaps none #[]
  let lintEnv ← Linter.recordLints inputCtx.fileMap env lints
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOpts) lintEnv r.olean
  let olen ← IO.monoNanosNow
  let trees := snaps.getAll.flatMap (match ·.infoTree? with | some t => #[t] | _ => #[])
  let references := Lean.Server.findModuleRefs inputCtx.fileMap trees (localVars := false)
  let (moduleRefs, decls) ← references.toLspModuleRefs
  let ilean : Lean.Server.Ilean := {
    module := setup.name
    directImports := Server.collectImports ⟨snap.stx⟩
    references := moduleRefs
    decls
  }
  IO.FS.writeFile r.ilean (Json.compress (toJson ilean))
  let ilen ← IO.monoNanosNow
  atomicC r.c setup.name r.source env
  let clen ← IO.monoNanosNow
  resolveTokens snaps
  let header := old.orElse fun _ => some ⟨key,headerSyntax,newHeader⟩
  return (header,true,#[checked-started,olen-checked,ilen-olen,clen-ilen])

private def one (req : Request) (header : Option Header) : IO (Option Header × Bool) := do
  for path in [req.olean,req.ilean,req.c,req.stdout,req.stderr] do
    if ← (FilePath.mk path).pathExists then
      throw (IO.userError s!"existing pilot output {path}")
  let (next,ok,times) ← IO.FS.withFile req.stdout .write fun out =>
    IO.FS.withFile req.stderr .write fun err =>
      IO.withStdout (IO.FS.Stream.ofHandle out) <|
        IO.withStderr (IO.FS.Stream.ofHandle err) <| compile req header
  IO.println (Json.mkObj [("source",toJson req.source),("ok",toJson ok),("phaseNs",toJson times)]).compress
  (← IO.getStdout).flush
  return (next,ok)

unsafe def run (requests : Array Request) : IO Unit := do
  unless !requests.isEmpty && requests.size ≤ 32 do
    throw (IO.userError "bounded worker requires 1–32 requests")
  Lean.enableInitializersExecution
  let mut header := none
  let mut failed := false
  for req in requests do
    let (next,ok) ← one req header
    header := next
    failed := failed || !ok
  if failed then throw (IO.userError "resident qualification failed")

/-- Private broker transport only. A process is restricted to one exact
cohort and at most 32 actual compiler invocations. No arbitrary commands. -/
unsafe def serve : IO Unit := do
  Lean.enableInitializersExecution
  let input ← IO.getStdin
  let mut header := none
  let mut failed := false
  for _ in [:32] do
    let line ← input.getLine
    if line.isEmpty then
      if failed then throw (IO.userError "resident qualification failed")
      return
    let req : Request ← match Json.parse line >>= fromJson? with
      | .ok r => pure r
      | .error e => throw (IO.userError e)
    let (next,ok) ← one req header
    header := next
    failed := failed || !ok
  -- Broker must retire this exact bounded worker. Any additional input is rejected.
  unless (← input.getLine).isEmpty do throw (IO.userError "worker request bound exceeded")
  if failed then throw (IO.userError "resident qualification failed")

end ResidentFrontend
public unsafe def ResidentFrontend.main (args : List String) : IO Unit := do
  let (sysroot, manifest, profiling) ← match args with
    | [sysroot, manifest] => pure (sysroot, manifest, false)
    | [sysroot, manifest, mode] =>
      if mode == "--profile" && manifest != "--stream" then pure (sysroot, manifest, true)
      else throw (IO.userError "invalid private profiling mode")
    | _ => throw (IO.userError "expected trusted sysroot and reviewed pilot manifest or --stream")
  Lean.initSearchPath sysroot
  if manifest == "--stream" then return ← ResidentFrontend.serve
  let raw ← IO.FS.readFile manifest
  let requests : Array ResidentFrontend.Request ← match Json.parse raw >>= fromJson? with
    | .ok requests => pure requests
    | .error e => throw (IO.userError e)
  if profiling then
    unless requests.size == 12 && requests.all (fun req =>
        req.options.contains "profiler=true" && req.options.contains "profiler.threshold=1000000") do
      throw (IO.userError "expected exact private twelve-author cumulative profile")
  ResidentFrontend.run requests
  -- The pinned Lean Shell uses this same native cumulative exclusive timer.
  -- Only the separate diagnostic manifest emits it; the normal stream is unchanged.
  if profiling then Lean.displayCumulativeProfilingTimes
