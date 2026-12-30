import CnLaw.Kernel.Syntax.Compiler.Grammar
import CnLaw.Kernel.Source.LawSource

namespace CnLaw.Syntax
open Lean

def articleIdValue (s : TSyntax `articleSourceNumber) : Except String ArticleId := do
  if s.raw.isOfKind `CnLaw.Syntax.articleBodySourceNumber then return ArticleId.body
  match s with
  | `(articleSourceNumber| $n:num) => return .ordinary n.getNat
  | `(articleSourceNumber| $v:str) =>
    let some k := ArticleId.parseKey? v.getString | throw "invalid article identity"
    return k
  | _ => throw "invalid source number"

def articleIdTerm (source : TSyntax `articleSourceNumber) : MacroM (TSyntax `term) := do
  let article ← match articleIdValue source with
    | .ok a => pure a
    | .error e => Macro.throwErrorAt source e
  match article.extension with
  | .plain => `(CnLaw.ArticleId.ordinary $(quote article.base))
  | .inserted suffix _ => `(CnLaw.ArticleId.inserted $(quote article.base) $(quote suffix))
  | .dotted label _ => `(CnLaw.ArticleId.dotted $(quote article.base) $(quote label))

def positionTerm (spelling : TSyntax `str) : MacroM (TSyntax `term) := do
  match CnLaw.LawSource.ArticlePosition.parse? spelling.getString with
  | some .article => `(CnLaw.LawSource.ArticlePosition.article)
  | some (.paragraph label) => `(CnLaw.LawSource.ArticlePosition.paragraph $(quote label))
  | some (.sentence label ordinal nodes) =>
    `(CnLaw.LawSource.ArticlePosition.sentence $(quote label) $(quote ordinal) $(quote nodes))
  | none => Macro.throwErrorAt spelling "invalid structural source address"

end CnLaw.Syntax
