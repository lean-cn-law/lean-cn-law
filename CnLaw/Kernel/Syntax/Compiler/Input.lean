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

private partial def parseFile (env : Environment) (plan : FilePlan)
    (input : Parser.InputContext) (ps : Parser.ModuleParserState) (msgs : MessageLog)
    (d : Direct.Domain) (active : Name := .anonymous) (opens : List Name := [])
    (found : Option ArticleData := none) : Except String ArticleData := do
  let (cmd,next,ms) := Parser.parseCommand input {env, options := {}} ps msgs
  if ms.hasErrors then throw "parse error"
  if cmd.isOfKind `Lean.Parser.Command.eoi then
    let some a := found | throw "missing formalized article"
    return a
  if cmd.isOfKind `Lean.Parser.Command.end then
    unless found.isSome do throw "end before article"
    let remaining ← endNamespace active cmd
    return ← parseFile env plan input next ms d remaining opens found
  if found.isSome then throw "command after article"
  if cmd.isOfKind `Lean.Parser.Command.moduleDoc then
    return ← parseFile env plan input next ms d active opens found
  if cmd.isOfKind `Lean.Parser.Command.namespace then
    if !active.isAnonymous || !cmd[1].isIdent || cmd[1].getId != plan.expectedNS then throw "unexpected namespace"
    return ← parseFile env plan input next ms d plan.expectedNS opens found
  unless active == plan.expectedNS do throw "outside author scope"
  if cmd.isOfKind `Lean.Parser.Command.open then
    unless cmd[1].isOfKind `Lean.Parser.Command.openSimple do throw "non-simple open"
    let mut seen := opens
    for n in cmd[1][0].getArgs do
      unless n.isIdent && plan.opens.contains n.getId do throw "unexpected open"
      seen := seen ++ [n.getId]
    return ← parseFile env plan input next ms d active seen found
  unless cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd && opens == plan.opens do
    throw s!"unsupported command or open scope: {cmd.getKind}"
  let data ← Direct.article d cmd plan.expectedNS
  unless data.name == plan.expectedName do throw "unexpected article"
  parseFile env plan input next ms d active opens (some data)

def readFileData (env : Environment) (plan : FilePlan) (domain : Domain) (s : String) : IO ArticleData := do
  let input := Parser.mkInputContext s plan.path
  let (header,ps,msgs) ← Parser.parseHeader input
  unless !msgs.hasErrors && !(Lean.Elab.HeaderSyntax.isModule header) &&
      Lean.Elab.HeaderSyntax.imports header == plan.imports do
    throw <| IO.userError "wrong imports"
  match parseFile env plan input ps msgs domain with
  | .ok a => return a
  | .error e => throw <| IO.userError s!"{plan.path}: {e}"

/-- Structural closure only. Authority, active edition, identity and ambiguity
must still be checked by the selected registry or the full history audit. -/
def verifyNames (data : Array ArticleData) : Except String Unit := do
  let mut names : NameSet := {}
  let mut required : NameSet := {}
  for a in data do
    for s in a.sentences do
      for r in s.rows do
        for n in r.row.names do
          names := names.insert n
          names := names.insert (a.symbols ++ n)
          if !a.symbols.isAnonymous then names := names.insert (Name.mkSimple a.symbols.getString! ++ n)
        for edge in r.row.grammar.references do
          match edge with
          | .alias _ target view =>
            required := required.insert target
            if let .category sys := view then required := required.insert sys
          | .descendant _ target => required := required.insert target
          | _ => pure ()
  for n in required do
    unless names.contains n do throw s!"unknown reference {n}"

end CnLaw.Syntax.Static.Direct
