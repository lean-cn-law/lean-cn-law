import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import CnLaw.Kernel.Syntax.Compiler.StaticArticle

namespace CnLaw.Syntax
open Lean Lean.Elab Lean.Elab.Command

/-- Compile registered articles through a single data-only command.
The ordinal table belongs to the instrument's edition declaration. -/
@[command_elab formalizedArticleCmd] private def elabFormalizedArticle : CommandElab :=
  adaptExpander fun stx => do
    let domain := mkIdentFrom stx[1] (Name.mkSimple "articleOrdinals")
    let ns ← getCurrNamespace
    liftMacroM <| Static.Lower.article ⟨domain.raw⟩ stx ns

/-- Check resolved locals, so a global or shadowing binder with the same spelling is legal. -/
elab "selected_scope% " "[" forbidden:ident,* "] " value:term : term => do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize value none)
  for id in forbidden.getElems do
    if let some decl := (← getLCtx).findFromUserName? id.getId then
      if e.containsFVar decl.fvarId then
        logErrorAt id m!"model cannot read {id} outside this phrase"
  return e

end CnLaw.Syntax
