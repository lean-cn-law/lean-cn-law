import CnLaw.Kernel.Syntax.Compiler.Static
import Lean.Elab.Import

namespace CnLaw.Syntax.Static.Direct
open Lean CnLaw.Syntax.Static.Artifact

/-- Trusted host policy. Never infer imports or allowed opens from the file. -/
structure FilePlan where
  path : String
  expectedNS : Name
  expectedName : Name
  imports : Array Import
  opens : List Name

/-- A dotted namespace opens one scope per component. An explicit end
must close a matching nonempty suffix. A fresh file may end at EOI. -/
private def popSuffix (active : Name) : Name → Option Name
  | .anonymous => some active
  | .str rest segment =>
    match active with
    | .str prefixName actual =>
      if segment == actual then popSuffix prefixName rest else none
    | _ => none
  | .num rest segment =>
    match active with
    | .num prefixName actual =>
      if segment == actual then popSuffix prefixName rest else none
    | _ => none

private def endNamespace (active : Name) (stx : Lean.Syntax) : Except String Name := do
  let `(end $[$header? $[.%$trailingDotTk?$_]?]?) := stx |
    throw "malformed end"
  let some header := header? | throw "named namespace requires a name"
  if trailingDotTk?.join.isSome || header.getId.isAnonymous || active.isAnonymous then
    throw "invalid or unmatched namespace end"
  let some remaining := popSuffix active header.getId |
    throw s!"end {header.getId} does not match namespace {active}"
  return remaining

private partial def parseFile (env : Environment) (plan : Option FilePlan)
    (input : Parser.InputContext) (ps : Parser.ModuleParserState) (msgs : MessageLog)
    (active : Name := .anonymous) (opens : List Name := [])
    (found : Option Lean.Syntax := none) : Except String Lean.Syntax := do
  let (cmd,next,ms) := Parser.parseCommand input {env, options := {}} ps msgs
  if ms.hasErrors then throw "parse error"
  if cmd.isOfKind `Lean.Parser.Command.eoi then
    let some a := found | throw "missing formalized article"
    return a
  if cmd.isOfKind `Lean.Parser.Command.end then
    unless found.isSome do throw "end before article"
    let remaining ← endNamespace active cmd
    return ← parseFile env plan input next ms remaining opens found
  if found.isSome then throw "command after article"
  if cmd.isOfKind `Lean.Parser.Command.moduleDoc then
    return ← parseFile env plan input next ms active opens found
  if cmd.isOfKind `Lean.Parser.Command.namespace then
    unless active.isAnonymous && cmd[1].isIdent do throw "unexpected namespace"
    let scope := cmd[1].getId
    if scope.isAnonymous || !(plan.all fun p => p.expectedNS == scope) then
      throw "unexpected namespace"
    return ← parseFile env plan input next ms scope opens found
  unless !active.isAnonymous && (plan.all fun p => p.expectedNS == active) do
    throw "outside author scope"
  if cmd.isOfKind `Lean.Parser.Command.open then
    unless cmd[1].isOfKind `Lean.Parser.Command.openSimple do throw "non-simple open"
    let mut seen := opens
    for n in cmd[1][0].getArgs do
      unless n.isIdent && (plan.all fun p => p.opens.contains n.getId) do throw "unexpected open"
      seen := seen ++ [n.getId]
    return ← parseFile env plan input next ms active seen found
  unless cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd && (plan.all fun p => p.opens == opens) do
    throw s!"unsupported command or open scope: {cmd.getKind}"
  unless cmd[1].isIdent && (plan.all fun p => p.expectedName == cmd[1].getId) do
    throw "unexpected article"
  parseFile env plan input next ms active opens (some cmd)

def readCommand (env : Environment) (plan : FilePlan) (s : String) : IO Lean.Syntax := do
  let input := Parser.mkInputContext s plan.path
  let (header,ps,msgs) ← Parser.parseHeader input
  unless !msgs.hasErrors && !(Lean.Elab.HeaderSyntax.isModule header) &&
      Lean.Elab.HeaderSyntax.imports header == plan.imports do
    throw <| IO.userError "wrong imports"
  match parseFile env (some plan) input ps msgs with
  | .ok a => return a
  | .error e => throw <| IO.userError s!"{plan.path}: {e}"

/-- A discovery receipt carries the actual parsed import roster and byte
boundary together. It is not a source or artifact certificate. -/
structure DiscoveredHeader where
  imports : Array Import
  headerBytes : Nat
  /-- Lean frontend reuse excludes only the final parsed trailing trivia. -/
  reuseBytes : Nat

private def discoverHeader (env : Environment) (expected : Option (Array Import))
    (path s : String) : IO (Option DiscoveredHeader) := do
  let input := Parser.mkInputContext s path
  let (header,ps,msgs) ← Parser.parseHeader input
  let imports := Lean.Elab.HeaderSyntax.imports header
  if msgs.hasErrors || Lean.Elab.HeaderSyntax.isModule header ||
      !(expected.all (· == imports)) then return none
  unless imports.any (fun dep => dep.module == `CnLaw.Kernel.Syntax.Article) do return none
  match parseFile env none input ps msgs with
  | .ok _ =>
    -- Same source-info convention as Lean.Language.Lean.process. Keep the
    -- complete raw parser extent separately for source authentication.
    let reuse := (header.raw.unsetTrailing.getTailPos?).map (·.byteIdx)
    let n := reuse.getD ps.pos.byteIdx
    return some ⟨imports,ps.pos.byteIdx,if 0 < n && n ≤ ps.pos.byteIdx then n else ps.pos.byteIdx⟩
  | .error _ => return none

/-- Automatic eligibility for the official header-cache optimization only.
The caller still runs full formal Lean compilation, source and proof audits.
A missing/unsupported command always takes the ordinary compiler path. -/
def discoverCommand (env : Environment) (imports : Array Import) (path s : String) :
    IO (Option Nat) := do
  return (← discoverHeader env (some imports) path s).map (·.headerBytes)

/-- Where the host needs to discover the import roster itself, read the exact
same header once instead of parsing identical source bytes a second time. -/
def discoverFile (env : Environment) (path s : String) : IO (Option DiscoveredHeader) :=
  discoverHeader env none path s

/-- Structural closure only. Authority, active edition, identity and ambiguity
must still be checked by the selected registry or the full history audit. -/
def verifyNames (data : Array ArticleData) : Except String Unit := do
  let mut names : NameSet := {}
  let mut required : Std.TreeMap Name NameSet Name.cmp := {}
  for a in data do
    let mut requiredHere := required.getD a.symbols {}
    for s in a.sentences do
      for r in s.rows do
        for n in r.row.names do
          for key in declarationNames a.name a.symbols n do
            names := names.insert key
        for edge in r.row.grammar.references do
          match edge with
          | .alias _ target view =>
            requiredHere := requiredHere.insert target
            if let .category sys := view then requiredHere := requiredHere.insert sys
          | .descendant _ target => requiredHere := requiredHere.insert target
          | _ => pure ()
    required := required.insert a.symbols requiredHere
  for (scope, references) in required.toList do
    for n in references do
      let resolved := lookupScopedNameAt scope n (fun key => names.contains key)
      unless names.contains resolved do throw s!"unknown reference {n}"

end CnLaw.Syntax.Static.Direct
