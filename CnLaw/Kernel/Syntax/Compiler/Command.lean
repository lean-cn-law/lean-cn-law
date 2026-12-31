import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import CnLaw.Kernel.Syntax.Compiler.StaticArticle

namespace CnLaw.Syntax
open Lean Lean.Elab Lean.Elab.Command

/-- The syntax node is only inserted as the RHS by the registered command.
The declaration refers to one typed value: no per-field term elaboration. -/
@[term_elab formalizedArticleCmd] private def elabArticleValue : Lean.Elab.Term.TermElab := fun stx _ =>
  Static.Lower.articleExpr stx

@[command_elab formalizedArticleCmd] private def elabFormalizedArticle : CommandElab := fun stx => do
  let name : Ident := ⟨stx[1]⟩
  let body : TSyntax `term := ⟨stx⟩
  let before ← getEnv
  let expanded ← `(def $name := $body)
  -- One immutable article is already a top-level cached constant. Do
  -- not turn every closed constructor fragment into its own native
  -- initializer. This compiler option is scoped to this generated def.
  withMacroExpansion stx expanded <|
    withScope (fun scope => { scope with opts := scope.opts.setBool `compiler.extract_closed false }) <| elabCommand expanded
  if (← get).messages.hasErrors then return
  let decl ← liftTermElabM <| resolveGlobalConstNoOverload name.raw
  unless !before.contains decl do throwErrorAt name "expected a new authored declaration"
  Static.Lower.staticArticleTag.setTag decl

/-- Check resolved locals, so a global or shadowing binder with the same spelling is legal. -/
elab "selected_scope% " "[" forbidden:ident,* "] " value:term : term => do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize value none)
  for id in forbidden.getElems do
    if let some decl := (← getLCtx).findFromUserName? id.getId then
      if e.containsFVar decl.fvarId then
        logErrorAt id m!"model cannot read {id} outside this phrase"
  return e

end CnLaw.Syntax
