import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.SupervisoryIdentity
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article123
  retained_from .amended2018
  where
  | S identity source 123 "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | DET "各级" .det => model levels : ScopeQuantifier := .universal
      | NOUN "监察委员会" export_term supervisoryCommissionTerm =>
          model commissions := stateOrganAccountability.supervisionCommission
    | AUX "是" .cop => model classification : NKind := .definition
    | NOUN
      | NOUN .adjunction .nmod
        | NOUN "国家" => use_term stateNature.prcTerm as state
        | PART "的" .case
      | NOUN "监察机关" export_term supervisoryOrganTerm =>
          model supervisory := identity.commissions
    | PUNCT "。"

end CnLaw.Semantics.Constitution.SupervisoryIdentity
