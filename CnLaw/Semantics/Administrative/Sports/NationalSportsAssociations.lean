import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十五条：全国性单项体育协会

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十五条：

全国性单项体育协会是依法登记的体育社会组织，代表中国参加相应的国际单项体育组织，根据章程加入中华全国体育总会、派代表担任中国奥林匹克委员会委员。

全国性单项体育协会负责相应项目的普及与提高，制定相应项目技术规范、竞赛规则、团体标准，规范体育赛事活动。

本模块核验第65条：全国性单项体育协会是依法登记的体育社会组织 ∧ 代表中国参加相应的国际单项体育组织 ∧ 根据章程加入中华全国体育总会并派代表担任中国奥林匹克委员会委员 ∧ 负责相应项目的普及与提高 ∧ 制定项目技术规范、竞赛规则、团体标准 ∧ 规范体育赛事活动 → 第65条要求成立。
各项职责与身份资格认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 65, "1"⟩
  quotation := "全国性单项体育协会是依法登记的体育社会组织，代表中国参加相应的国际单项体育组织，根据章程加入中华全国体育总会、派代表担任中国奥林匹克委员会委员。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 65, "2"⟩
  quotation := "全国性单项体育协会负责相应项目的普及与提高，制定相应项目技术规范、竞赛规则、团体标准，规范体育赛事活动。"

@[legal_model] structure NationalSportsAssociationsFacts where
  /-- 全国性单项体育协会是依法登记的体育社会组织。 -/
  isLawfullyRegisteredSportsSocialOrganization : FactStatus
  /-- 代表中国参加相应的国际单项体育组织。 -/
  representsChinaInInternationalSingleSportsOrganizations : FactStatus
  /-- 根据章程加入中华全国体育总会、派代表担任中国奥林匹克委员会委员。 -/
  joinsAllChinaSportsFederationAndCocPerCharter : FactStatus
  /-- 负责相应项目的普及与提高。 -/
  responsibleForPopularizationAndImprovement : FactStatus
  /-- 制定相应项目技术规范、竞赛规则、团体标准。 -/
  formulatesTechnicalSpecificationsRulesAndStandards : FactStatus
  /-- 规范体育赛事活动。 -/
  regulatesSportsEventActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art65NationalSportsAssociations :
    LegalModel (NationalSportsAssociationsFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定全国性单项体育协会负责项目普及提高、制定技术规范竞赛规则团体标准并规范赛事活动。"⟩]
     conclusion := "依法登记体育社会组织 ∧ 代表中国参加国际单项体育组织 ∧ 依章程加入中华全国体育总会并任中国奥委会委员 ∧ 负责项目普及提高 ∧ 制定技术规范竞赛规则团体标准 ∧ 规范赛事活动的，第65条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第65条六要件：登记、国际代表、章程入会、普及提高与规范制定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法登记的体育社会组织，是否代表中国参加相应国际单项体育组织，是否根据章程加入中华全国体育总会并派代表担任中国奥委会委员，是否负责相应项目普及与提高，是否制定技术规范竞赛规则团体标准，是否规范体育赛事活动。"] },
   fun f =>
     (((((f.isLawfullyRegisteredSportsSocialOrganization.and
        f.representsChinaInInternationalSingleSportsOrganizations).and
        f.joinsAllChinaSportsFederationAndCocPerCharter).and
        f.responsibleForPopularizationAndImprovement).and
        f.formulatesTechnicalSpecificationsRulesAndStandards).and
        f.regulatesSportsEventActivities)⟩

theorem art65_national_sports_associations_iff (f : NationalSportsAssociationsFacts) :
    art65NationalSportsAssociations.expected f = .established ↔
      (f.isLawfullyRegisteredSportsSocialOrganization = .established ∧
        f.representsChinaInInternationalSingleSportsOrganizations = .established ∧
        f.joinsAllChinaSportsFederationAndCocPerCharter = .established ∧
        f.responsibleForPopularizationAndImprovement = .established ∧
        f.formulatesTechnicalSpecificationsRulesAndStandards = .established ∧
        f.regulatesSportsEventActivities = .established) := by
  unfold art65NationalSportsAssociations
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art65_national_sports_associations_negated_iff (f : NationalSportsAssociationsFacts) :
    art65NationalSportsAssociations.expected f = .negated ↔
      (f.isLawfullyRegisteredSportsSocialOrganization = .negated ∨
        f.representsChinaInInternationalSingleSportsOrganizations = .negated ∨
        f.joinsAllChinaSportsFederationAndCocPerCharter = .negated ∨
        f.responsibleForPopularizationAndImprovement = .negated ∨
        f.formulatesTechnicalSpecificationsRulesAndStandards = .negated ∨
        f.regulatesSportsEventActivities = .negated) := by
  unfold art65NationalSportsAssociations
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art65_national_sports_associations_edges :
    art65NationalSportsAssociations.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art65NationalSportsAssociations.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art65NationalSportsAssociations.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art65NationalSportsAssociations.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art65NationalSportsAssociations.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art65NationalSportsAssociations.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art65NationalSportsAssociations.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art65NationalSportsAssociations.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art65_supporting_provision :
    paragraph2Text.provision.article.base = 65 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art65NationalSportsAssociations.reading.source.provision.article.base,
        art65NationalSportsAssociations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(65, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.NationalSportsAssociations
