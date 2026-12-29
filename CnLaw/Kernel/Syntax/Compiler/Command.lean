import CnLaw.Kernel.Syntax.Compiler.StaticArticle

namespace CnLaw.Syntax
open Lean Lean.Elab Lean.Elab.Command

/-- Compile registered articles through a single data-only command.
The ordinal table belongs to the instrument's edition declaration. -/
@[command_elab formalizedArticleCmd] private def elabFormalizedArticle : CommandElab :=
  adaptExpander fun stx => do
    let domain := mkIdentFrom stx[1] (Name.mkSimple "articleOrdinals")
    liftMacroM <| Static.Lower.article ⟨domain.raw⟩ stx

end CnLaw.Syntax
