import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十一条：体育组织的发展与国际交流

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十一条：

国家鼓励、支持体育组织依照法律法规和章程开展体育活动，推动体育事业发展。

国家鼓励体育组织积极参加国际体育交流合作，参与国际体育运动规则的制定。

本模块核验第61条：国家鼓励、支持体育组织依照法律法规和章程开展体育活动 ∧ 推动体育事业发展 ∧ 国家鼓励体育组织参加国际体育交流合作 ∧ 参与国际体育运动规则制定 → 第61条要求成立。
各项鼓励支持与国际交流合作的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsOrganizationsDevelopment

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 61, "1"⟩
  quotation := "国家鼓励、支持体育组织依照法律法规和章程开展体育活动，推动体育事业发展。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 61, "2"⟩
  quotation := "国家鼓励体育组织积极参加国际体育交流合作，参与国际体育运动规则的制定。"

@[legal_model] structure SportsOrganizationsDevelopmentFacts where
  /-- 国家鼓励、支持体育组织依照法律法规和章程开展体育活动。 -/
  encouragesSportsOrganizationsActivitiesPerLawsAndCharters : FactStatus
  /-- 推动体育事业发展。 -/
  promotesDevelopmentOfSportsCause : FactStatus
  /-- 国家鼓励体育组织积极参加国际体育交流合作。 -/
  encouragesParticipationInInternationalSportsExchangesAndCooperation : FactStatus
  /-- 参与国际体育运动规则的制定。 -/
  participatesInFormulationOfInternationalSportsRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art61SportsOrganizationsDevelopment :
    LegalModel (SportsOrganizationsDevelopmentFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定国家鼓励体育组织参加国际体育交流合作并参与国际体育运动规则制定。"⟩]
     conclusion := "鼓励支持体育组织依规开展体育活动 ∧ 推动体育事业发展 ∧ 鼓励参加国际体育交流合作 ∧ 参与国际体育运动规则制定的，第61条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第61条四要件：鼓励支持、国际交流合作与规则制定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否鼓励、支持体育组织依照法律法规和章程开展体育活动，是否推动体育事业发展，是否鼓励体育组织参加国际体育交流合作，是否参与国际体育运动规则制定。"] },
   fun f =>
     ((f.encouragesSportsOrganizationsActivitiesPerLawsAndCharters.and
        f.promotesDevelopmentOfSportsCause).and
        f.encouragesParticipationInInternationalSportsExchangesAndCooperation).and
        f.participatesInFormulationOfInternationalSportsRules⟩

theorem art61_sports_organizations_development_iff (f : SportsOrganizationsDevelopmentFacts) :
    art61SportsOrganizationsDevelopment.expected f = .established ↔
      (f.encouragesSportsOrganizationsActivitiesPerLawsAndCharters = .established ∧
        f.promotesDevelopmentOfSportsCause = .established ∧
        f.encouragesParticipationInInternationalSportsExchangesAndCooperation = .established ∧
        f.participatesInFormulationOfInternationalSportsRules = .established) := by
  unfold art61SportsOrganizationsDevelopment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art61_sports_organizations_development_negated_iff (f : SportsOrganizationsDevelopmentFacts) :
    art61SportsOrganizationsDevelopment.expected f = .negated ↔
      (f.encouragesSportsOrganizationsActivitiesPerLawsAndCharters = .negated ∨
        f.promotesDevelopmentOfSportsCause = .negated ∨
        f.encouragesParticipationInInternationalSportsExchangesAndCooperation = .negated ∨
        f.participatesInFormulationOfInternationalSportsRules = .negated) := by
  unfold art61SportsOrganizationsDevelopment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art61_sports_organizations_development_edges :
    art61SportsOrganizationsDevelopment.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art61SportsOrganizationsDevelopment.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art61SportsOrganizationsDevelopment.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art61SportsOrganizationsDevelopment.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art61SportsOrganizationsDevelopment.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art61SportsOrganizationsDevelopment.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art61_supporting_provision :
    paragraph2Text.provision.article.base = 61 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art61SportsOrganizationsDevelopment.reading.source.provision.article.base,
        art61SportsOrganizationsDevelopment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(61, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsOrganizationsDevelopment
