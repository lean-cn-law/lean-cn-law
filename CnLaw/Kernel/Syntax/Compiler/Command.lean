import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import CnLaw.Kernel.Syntax.Compiler.StaticArticle

namespace CnLaw.Syntax
open Lean Lean.Elab Lean.Elab.Command

/-- The syntax node is only inserted as the RHS by the registered command.
The declaration refers to one typed value: no per-field term elaboration. -/
@[term_elab formalizedArticleCmd] private def elabArticleValue : Lean.Elab.Term.TermElab := fun stx _ =>
  Static.Lower.articleExpr stx

@[command_elab formalizedArticleCmd] private def elabFormalizedArticle : CommandElab :=
  adaptExpander fun stx => do
    let name : Ident := ⟨stx[1]⟩
    let body : TSyntax `term := ⟨stx⟩
    `(@[static_article] def $name := $body)

/-- Check resolved locals, so a global or shadowing binder with the same spelling is legal. -/
elab "selected_scope% " "[" forbidden:ident,* "] " value:term : term => do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize value none)
  for id in forbidden.getElems do
    if let some decl := (← getLCtx).findFromUserName? id.getId then
      if e.containsFVar decl.fvarId then
        logErrorAt id m!"model cannot read {id} outside this phrase"
  return e

end CnLaw.Syntax
