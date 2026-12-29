import CnLaw.Kernel.Syntax.Compiler.Grammar
import CnLaw.Kernel.Source.LawSource

namespace CnLaw.Syntax
open Lean

def articleIdValue (source : TSyntax `articleSourceNumber) : MacroM CnLaw.ArticleId := do
  match source with
  | `(articleSourceNumber| $number:num) => return .ordinary number.getNat
  | `(articleSourceNumber| $label:str) =>
      let some article := CnLaw.ArticleId.parseKey? label.getString |
        Macro.throwErrorAt label "invalid printed article identity"
      return article
  | _ => Macro.throwErrorAt source "expected an article identity"

def articleIdTerm (source : TSyntax `articleSourceNumber) : MacroM (TSyntax `term) := do
  let article ← articleIdValue source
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
