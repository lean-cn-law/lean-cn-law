import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article114
  retained_from .enacted1982
  source 114
  where
  | S executiveOffice source "1"
    | NOUN .nsubj
      | NOUN
        | NOUN "自治区" .nmod => use_term divisionOutline.autonomousRegionTerm as regionKind
        | NOUN "主席" => model chair : ObjectId := ⟨"cn.constitution.art114.regionChair"⟩
      | PUNCT "、"
      | NOUN .conj
        | NOUN "自治州" .nmod => use_term divisionOutline.autonomousPrefectureTerm as prefectureKind
        | NOUN "州长" => model governor : ObjectId := ⟨"cn.constitution.art114.prefectureGovernor"⟩
      | PUNCT "、"
      | NOUN .conj
        | NOUN "自治县" .nmod => use_term divisionOutline.autonomousCountyTerm as countyKind
        | NOUN "县长" => model magistrate : ObjectId := ⟨"cn.constitution.art114.countyHead"⟩
    | VERB model dutyKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "由" => model role : ArgumentStructure.ThetaRole := .agent
        | NOUN .obl
          | NOUN .adjunction .nmod
            | S .adjunction .acl
              | VERB "实行" => model regionalImplement := regionalAutonomy.implement
              | NOUN "区域自治" .obj => model regionalSystem := regionalAutonomy.autonomy
              | PART "的" .mark
            | NOUN "民族" => use_term ethnicEquality.communityTerm as autonomousEthnicCommunity
            | PART "的" .case
          | NOUN "公民" => use_term protectListedOwnership.citizenTerm as citizen
      | VERB "担任" => model hold : ObjectId := ⟨"cn.constitution.art113.holdOffice"⟩ => { explanation := "各地对应的职位资格，不确认特定公民已经任职。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«114-AutonomousExecutiveOffices»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article114] article114).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
CNLAW-END-TESTS -/
