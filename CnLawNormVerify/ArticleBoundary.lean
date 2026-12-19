import CnLaw.Syntax.Projection
import CnLaw.Syntax.Continuity
import CnLaw.Syntax.SharedAdjunct
import Lean.Parser.Module

/-! Inspect original commands, before macro expansion. A model emitted by the
article itself is inside the tree. Comments and test blocks are not commands. -/
namespace CnLawNormVerify.ArticleBoundary
open Lean

private def article (cmd : Syntax) : Bool :=
  cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd

private partial def containsArticle (cmd : Syntax) : Bool :=
  article cmd || cmd.getArgs.any containsArticle

-- Legacy tree expressions still elaborate in compatibility tests. In production,
-- report each original expression once, before expansion can erase its origin.
private partial def handSlot (stx : Syntax) : Bool :=
  stx.getAtomVal == "at_slot" || stx.getArgs.any handSlot

private partial def opaqueNodes (stx : Syntax) : Array Syntax :=
  if ([`CnLaw.Syntax.articleModelWord, `CnLaw.Syntax.articleParentRelationLeaf,
       `CnLaw.Syntax.articleWrittenLinkedLeaf].contains stx.getKind && handSlot stx) ||
     stx.isOfKind `CnLaw.Syntax.articleOpaqueLine ||
     stx.isOfKind `CnLaw.Syntax.articleIndentedTerm || stx[0].getAtomVal == "node_version" then
    #[stx]
  else stx.getArgs.flatMap opaqueNodes

def inspect (path src : String) : CoreM Unit := do
  let commands := (← Parser.testParseModule (← getEnv) path src)[1].getArgs
  -- These two migrated chapters also own their otherwise unmarked siblings.
  -- Inspect them before an auxiliary can be split into a sidecar module.
  let chapter := "/" ++ path.replace "\\" "/"
  unless commands.any containsArticle || chapter.contains "/CnLaw/Semantics/Constitution/1-GeneralPrinciples/" ||
      chapter.contains "/CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/" do return
  let map := src.toFileMap
  let inputs := commands.flatMap fun cmd => if article cmd then opaqueNodes cmd else #[cmd]
  for cmd in inputs do
    if [`Lean.Parser.Command.namespace, `Lean.Parser.Command.open,
        `Lean.Parser.Command.end, `Lean.Parser.Command.moduleDoc,
        `Lean.Parser.Command.eoi].contains cmd.getKind then continue
    let some start := cmd.getPos? | throwError "Missing command start in {path}"
    let some stop := cmd.getTailPos? | throwError "Missing command end in {path}"
    IO.println (Json.mkObj [("path", toJson path), ("line", toJson (map.toPosition start).line),
      ("command", toJson (String.Pos.Raw.extract src start stop))]).compress

end CnLawNormVerify.ArticleBoundary
