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

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«123-SupervisoryIdentity»

namespace CheckArticle123Source
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.SupervisoryIdentity
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- Independently pinned text and sites in every edition, with one registry.
#guard (checkedSites [article123] article123).any (fun rows =>
  rows.length == 1 && rows.all (fun row =>
    row.source.provision.article == .ordinary 123 &&
    row.source.provision.edition == "2018-03-11")) &&
  [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004].all
    (fun e => (indexed article123 e).any List.isEmpty)
end CheckArticle123Source
CNLAW-END-TESTS -/
