import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第十一条：科学研究、海洋作业活动的批准与处理

现行《中华人民共和国领海及毗连区法》（`cn_02_022`，1992-02-25 通过并施行）第十一条：

任何国际组织、外国的组织或者个人，在中华人民共和国领海内进行科学研究、海洋作业等活动，须经中华人民共和国政府或者其有关主管部门批准，遵守中华人民共和国法律、法规。

违反前款规定，非法进入中华人民共和国领海进行科学研究、海洋作业等活动的，由中华人民共和国有关机关依法处理。

本模块分两款核验第11条：
- 第1款：国际组织、外国组织或个人 ∧ 在中国领海内进行科学研究、海洋作业等活动 ∧ 经中国政府或有关主管部门批准 ∧ 遵守中国法律法规。
- 第2款：违反前款规定 ∧ 非法进入中国领海进行科学研究、海洋作业等活动 ∧ 由中国有关机关依法处理。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", 11, "1"⟩
  quotation := "任何国际组织、外国的组织或者个人，在中华人民共和国领海内进行科学研究、海洋作业等活动，须经中华人民共和国政府或者其有关主管部门批准，遵守中华人民共和国法律、法规。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_022", "1992-02-25", 11, "2"⟩
  quotation := "违反前款规定，非法进入中华人民共和国领海进行科学研究、海洋作业等活动的，由中华人民共和国有关机关依法处理。"

@[legal_model] structure ResearchActivitiesFacts where
  /-- 国际组织、外国的组织或者个人。 -/
  internationalForeignOrgOrIndividual : FactStatus
  /-- 在中国领海内进行科学研究、海洋作业等活动。 -/
  conductsResearchOrMarineOperationsInPRCTerritorialSea : FactStatus
  /-- 经中国政府或者其有关主管部门批准。 -/
  approvedByPRCGovernmentOrCompetentDepartment : FactStatus
  /-- 遵守中国法律、法规。 -/
  compliesWithPRCLawsAndRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11ResearchActivities :
    LegalModel (ResearchActivitiesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "国际组织、外国组织或个人 ∧ 在中国领海内进行科研海洋作业等活动 ∧ 经批准 ∧ 遵守中国法律法规的，第11条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第11条第1款四要件：主体、活动、批准与遵守法律法规的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国际组织、外国的组织或者个人，是否在中国领海内进行科学研究、海洋作业等活动，是否经中国政府或其有关主管部门批准，是否遵守中国法律、法规。"] },
   fun f =>
     ((f.internationalForeignOrgOrIndividual.and
        f.conductsResearchOrMarineOperationsInPRCTerritorialSea).and
        f.approvedByPRCGovernmentOrCompetentDepartment).and
        f.compliesWithPRCLawsAndRegulations⟩

theorem art11_research_activities_iff (f : ResearchActivitiesFacts) :
    art11ResearchActivities.expected f = .established ↔
      (f.internationalForeignOrgOrIndividual = .established ∧
        f.conductsResearchOrMarineOperationsInPRCTerritorialSea = .established ∧
        f.approvedByPRCGovernmentOrCompetentDepartment = .established ∧
        f.compliesWithPRCLawsAndRegulations = .established) := by
  unfold art11ResearchActivities
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_research_activities_negated_iff (f : ResearchActivitiesFacts) :
    art11ResearchActivities.expected f = .negated ↔
      (f.internationalForeignOrgOrIndividual = .negated ∨
        f.conductsResearchOrMarineOperationsInPRCTerritorialSea = .negated ∨
        f.approvedByPRCGovernmentOrCompetentDepartment = .negated ∨
        f.compliesWithPRCLawsAndRegulations = .negated) := by
  unfold art11ResearchActivities
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_research_activities_edges :
    art11ResearchActivities.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art11ResearchActivities.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art11ResearchActivities.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art11ResearchActivities.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art11ResearchActivities.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art11ResearchActivities.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure IllegalResearchHandlingFacts where
  /-- 违反第11条第1款规定。 -/
  violatesPrecedingParagraph : FactStatus
  /-- 非法进入中国领海进行科学研究、海洋作业等活动。 -/
  illegallyEntersForResearchOrMarineOperations : FactStatus
  /-- 由中国有关机关依法处理。 -/
  handledByPRCRelevantAuthoritiesPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art11IllegalResearchHandling :
    LegalModel (IllegalResearchHandlingFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "违反前款规定 ∧ 非法进入中国领海进行科研海洋作业等活动 ∧ 由中国有关机关依法处理的，第11条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第11条第2款三要件：违规、非法进入活动与依法处理的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反前款规定，是否非法进入中国领海进行科学研究、海洋作业等活动，是否由中国有关机关依法处理。"] },
   fun f =>
     (f.violatesPrecedingParagraph.and
        f.illegallyEntersForResearchOrMarineOperations).and
        f.handledByPRCRelevantAuthoritiesPerLaw⟩

theorem art11_illegal_research_handling_iff (f : IllegalResearchHandlingFacts) :
    art11IllegalResearchHandling.expected f = .established ↔
      (f.violatesPrecedingParagraph = .established ∧
        f.illegallyEntersForResearchOrMarineOperations = .established ∧
        f.handledByPRCRelevantAuthoritiesPerLaw = .established) := by
  unfold art11IllegalResearchHandling
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art11_illegal_research_handling_negated_iff (f : IllegalResearchHandlingFacts) :
    art11IllegalResearchHandling.expected f = .negated ↔
      (f.violatesPrecedingParagraph = .negated ∨
        f.illegallyEntersForResearchOrMarineOperations = .negated ∨
        f.handledByPRCRelevantAuthoritiesPerLaw = .negated) := by
  unfold art11IllegalResearchHandling
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art11_illegal_research_handling_edges :
    art11IllegalResearchHandling.expected ⟨.established, .established, .established⟩ = .established ∧
    art11IllegalResearchHandling.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art11IllegalResearchHandling.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art11IllegalResearchHandling.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art11IllegalResearchHandling.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art11ResearchActivities.reading.source.provision.article.base,
        art11ResearchActivities.reading.source.provision.paragraph),
     (art11IllegalResearchHandling.reading.source.provision.article.base,
        art11IllegalResearchHandling.reading.source.provision.paragraph)] =
      [(11, "1"), (11, "2")] := rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.ResearchAndMarineOperations
