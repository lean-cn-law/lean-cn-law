-- @audit-tag static-owner-roster
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

namespace CnLaw.StaticOwnerRosterChecks
open Lean CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Syntax.Static.Lower.StaticRoster

private def imported : List (Article Edition Label Bindings) := registered_articles%
#guard imported.length == 2 && imported.any (·.name == `article1) && imported.any (·.name == `article6)

run_meta do
  let type := mkApp3 (mkConst ``Article) (mkConst ``Edition) (mkConst ``Label) (mkConst ``Bindings)
  let m := `CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
  let actual ← expression type (some [m])
  let expected ← Meta.mkListLit type [mkConst ``GeneralPrinciple.article1]
  unless actual == expected do throwError "incorrect canonical declaration"
  let env ← getEnv
  unless canonicalArticle env ``GeneralPrinciple.article1 do throwError "missing canonical author"
  if canonicalStaticArticleBody env (mkConst ``GeneralPrinciple.article1) then
    throwError "forwarded declaration accepted as canonical data"
  for modules in [[m,m], [`CnLaw.Semantics.Constitution.Editions], [`NoSuchSourceModule]] do
    let rejected ← try
      discard <| expression type (some modules)
      pure false
    catch _ => pure true
    unless rejected do throwError "invalid source roster accepted"

end CnLaw.StaticOwnerRosterChecks
