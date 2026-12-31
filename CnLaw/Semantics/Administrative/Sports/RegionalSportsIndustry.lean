import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十三条：区域体育产业协调与特色发展

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十三条：

国家建立健全区域体育产业协调互动机制，推动区域间体育产业资源交流共享，促进区域体育协调发展。

国家支持地方发挥资源优势，发展具有区域特色、民族特色的体育产业。

本模块核验第73条：建立健全区域体育产业协调互动机制 ∧ 推动区域间体育产业资源交流共享 ∧ 促进区域体育协调发展 ∧ 支持地方发挥资源优势 ∧ 发展具有区域特色、民族特色的体育产业 → 第73条要求成立。
各项机制与特色产业的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 73, "1"⟩
  quotation := "国家建立健全区域体育产业协调互动机制，推动区域间体育产业资源交流共享，促进区域体育协调发展。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 73, "2"⟩
  quotation := "国家支持地方发挥资源优势，发展具有区域特色、民族特色的体育产业。"

@[legal_model] structure RegionalSportsIndustryFacts where
  /-- 建立健全区域体育产业协调互动机制。 -/
  establishesRegionalSportsIndustryCoordinationMechanism : FactStatus
  /-- 推动区域间体育产业资源交流共享。 -/
  promotesInterregionalResourceExchangeAndSharing : FactStatus
  /-- 促进区域体育协调发展。 -/
  promotesCoordinatedRegionalSportsDevelopment : FactStatus
  /-- 支持地方发挥资源优势。 -/
  supportsLocalitiesToLeverageResourceAdvantages : FactStatus
  /-- 发展具有区域特色、民族特色的体育产业。 -/
  developsRegionalAndEthnicCharacteristicSportsIndustry : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art73RegionalSportsIndustry :
    LegalModel (RegionalSportsIndustryFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定国家支持地方发挥资源优势并发展区域特色、民族特色体育产业。"⟩]
     conclusion := "建立区域体育产业协调互动机制 ∧ 推动资源交流共享 ∧ 促进区域协调发展 ∧ 支持地方发挥资源优势 ∧ 发展区域特色民族特色产业的，第73条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第73条五要件：协调互动机制、资源共享、区域协调与特色产业认定的由外部事实或有权解释核定。"
     externalFacts := ["是否建立健全区域体育产业协调互动机制，是否推动资源交流共享，是否促进区域体育协调发展，是否支持地方发挥资源优势，是否发展区域特色民族特色体育产业。"] },
   fun f =>
     (((f.establishesRegionalSportsIndustryCoordinationMechanism.and
        f.promotesInterregionalResourceExchangeAndSharing).and
        f.promotesCoordinatedRegionalSportsDevelopment).and
        f.supportsLocalitiesToLeverageResourceAdvantages).and
        f.developsRegionalAndEthnicCharacteristicSportsIndustry⟩

theorem art73_regional_sports_industry_iff (f : RegionalSportsIndustryFacts) :
    art73RegionalSportsIndustry.expected f = .established ↔
      (f.establishesRegionalSportsIndustryCoordinationMechanism = .established ∧
        f.promotesInterregionalResourceExchangeAndSharing = .established ∧
        f.promotesCoordinatedRegionalSportsDevelopment = .established ∧
        f.supportsLocalitiesToLeverageResourceAdvantages = .established ∧
        f.developsRegionalAndEthnicCharacteristicSportsIndustry = .established) := by
  unfold art73RegionalSportsIndustry
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art73_regional_sports_industry_negated_iff (f : RegionalSportsIndustryFacts) :
    art73RegionalSportsIndustry.expected f = .negated ↔
      (f.establishesRegionalSportsIndustryCoordinationMechanism = .negated ∨
        f.promotesInterregionalResourceExchangeAndSharing = .negated ∨
        f.promotesCoordinatedRegionalSportsDevelopment = .negated ∨
        f.supportsLocalitiesToLeverageResourceAdvantages = .negated ∨
        f.developsRegionalAndEthnicCharacteristicSportsIndustry = .negated) := by
  unfold art73RegionalSportsIndustry
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art73_regional_sports_industry_edges :
    art73RegionalSportsIndustry.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art73RegionalSportsIndustry.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art73RegionalSportsIndustry.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art73RegionalSportsIndustry.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art73RegionalSportsIndustry.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art73RegionalSportsIndustry.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art73RegionalSportsIndustry.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art73_supporting_provision :
    paragraph2Text.provision.article.base = 73 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art73RegionalSportsIndustry.reading.source.provision.article.base,
        art73RegionalSportsIndustry.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(73, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.RegionalSportsIndustry
