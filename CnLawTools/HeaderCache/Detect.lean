import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Compiler.Input
import Lean.Elab.Command

open Lean Elab Command
namespace CnLawTools.HeaderCache

def detect : CommandElabM Unit := do
  let some dir ← IO.getEnv "STATIC_JOB" | throwError "missing private job"
  let root : System.FilePath := dir
  let env ← getEnv
  let paths ← IO.FS.lines (root / "files")
  let mut selected : Array Json := #[]
  for file in paths do
    try
      let raw ← IO.FS.readFile file
      let (hdr,_,_) ← Parser.parseHeader (Parser.mkInputContext raw file)
      let imports := Lean.Elab.HeaderSyntax.imports hdr
      if let some offset ← CnLaw.Syntax.Static.Direct.discoverCommand env imports file raw then
        selected := selected.push (Json.mkObj [("path",toJson file),("imports",toJson imports),("headerBytes",toJson offset)])
    catch _ => pure ()
  for row in selected[:1] do
    let path ← match row.getObjValAs? String "path" with | .ok p => pure p | .error e => throwError e
    let s ← IO.FS.readFile path
    let moved := "fixtures/IndependentLaw/NewArticle.lean"
    let (hdr,_,_) ← Parser.parseHeader (Parser.mkInputContext s moved)
    let imports := Lean.Elab.HeaderSyntax.imports hdr
    let some original ← CnLaw.Syntax.Static.Direct.discoverCommand env imports moved s
      | throwError "static recognition depends on law path"
    let headerPrefix := "-- shifted header control\n\n"
    let some shifted ← CnLaw.Syntax.Static.Direct.discoverCommand env imports moved (headerPrefix ++ s)
      | throwError "shifted source no longer recognized"
    unless shifted == original + headerPrefix.utf8ByteSize do
      throwError "header shift lost source byte offset"
    for suffix in ["\nexample : True := trivial\n", "\nend invalidScope\n", "\n#check Nat\n", "\n" ++ s] do
      let text := s ++ suffix
      let (hdr,_,_) ← Parser.parseHeader (Parser.mkInputContext text path)
      if (← CnLaw.Syntax.Static.Direct.discoverCommand env (Lean.Elab.HeaderSyntax.imports hdr) path text).isSome then
        throwError "non-static command accepted"
  for sample in ["-- formalized_article X", "def s := \"formalized_article\"", "/- formalized_article X -/", "import CnLaw.Kernel.Syntax.Article\nnamespace A\nformalized_article"] do
    let (hdr,_,_) ← Parser.parseHeader (Parser.mkInputContext sample "negative")
    if (← CnLaw.Syntax.Static.Direct.discoverCommand env (Lean.Elab.HeaderSyntax.imports hdr) "negative" sample).isSome then
      throwError "lexical false positive"
  IO.FS.writeFile (root / "selected.json") (Json.arr selected).compress

end CnLawTools.HeaderCache
