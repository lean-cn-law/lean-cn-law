import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十八条：全民健身计划与工作协调机制

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十八条：

国家推行全民健身计划，制定和实施体育锻炼标准，定期开展公民体质监测和全民健身活动状况调查，开展科学健身指导工作。

国家建立全民健身工作协调机制。

县级以上人民政府应当定期组织有关部门对全民健身计划实施情况进行评估，并将评估情况向社会公开。

本模块核验第18条：推行全民健身计划 ∧ 制定和实施体育锻炼标准 ∧ 定期开展公民体质监测和全民健身活动状况调查 ∧ 开展科学健身指导工作 ∧ 建立全民健身工作协调机制 ∧ 县级以上人民政府定期组织有关部门评估全民健身计划实施情况 ∧ 将评估情况向社会公开 → 第18条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 18, "1"⟩
  quotation := "国家推行全民健身计划，制定和实施体育锻炼标准，定期开展公民体质监测和全民健身活动状况调查，开展科学健身指导工作。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 18, "2"⟩
  quotation := "国家建立全民健身工作协调机制。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 18, "3"⟩
  quotation := "县级以上人民政府应当定期组织有关部门对全民健身计划实施情况进行评估，并将评估情况向社会公开。"

@[legal_model] structure NationalFitnessPlanFacts where
  /-- 国家推行全民健身计划。 -/
  implementsNationalFitnessPlan : FactStatus
  /-- 制定和实施体育锻炼标准。 -/
  formulatesAndImplementsPhysicalExerciseStandards : FactStatus
  /-- 定期开展公民体质监测和全民健身活动状况调查。 -/
  regularlyConductsPhysiqueMonitoringAndFitnessSurvey : FactStatus
  /-- 开展科学健身指导工作。 -/
  carriesOutScientificFitnessGuidance : FactStatus
  /-- 国家建立全民健身工作协调机制。 -/
  establishesNationalFitnessCoordinationMechanism : FactStatus
  /-- 县级以上人民政府定期组织有关部门对全民健身计划实施情况进行评估。 -/
  countyLevelOrAboveGovernmentRegularlyOrganizesEvaluation : FactStatus
  /-- 将评估情况向社会公开。 -/
  disclosesEvaluationToPublic : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art18NationalFitnessPlan :
    LegalModel (NationalFitnessPlanFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定国家建立全民健身工作协调机制。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定县级以上人民政府定期组织评估并将评估情况向社会公开。"⟩]
     conclusion := "推行全民健身计划 ∧ 制定和实施体育锻炼标准 ∧ 定期开展公民体质监测和全民健身活动状况调查 ∧ 开展科学健身指导工作 ∧ 建立全民健身工作协调机制 ∧ 县级以上人民政府定期组织评估 ∧ 将评估情况向社会公开的，第18条要求成立；七要件之一不成立的不成立。"
     scopeNote := "只核第18条七项要求：体育锻炼标准、体质监测、评估与公开等具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否推行全民健身计划，是否制定和实施体育锻炼标准，是否定期开展公民体质监测和全民健身活动状况调查，是否开展科学健身指导工作，是否建立全民健身工作协调机制，是否县级以上人民政府定期组织有关部门评估，是否将评估情况向社会公开。"] },
   fun f =>
     ((((((f.implementsNationalFitnessPlan.and
        f.formulatesAndImplementsPhysicalExerciseStandards).and
        f.regularlyConductsPhysiqueMonitoringAndFitnessSurvey).and
        f.carriesOutScientificFitnessGuidance).and
        f.establishesNationalFitnessCoordinationMechanism).and
        f.countyLevelOrAboveGovernmentRegularlyOrganizesEvaluation).and
        f.disclosesEvaluationToPublic)⟩

theorem art18_national_fitness_plan_iff (f : NationalFitnessPlanFacts) :
    art18NationalFitnessPlan.expected f = .established ↔
      (f.implementsNationalFitnessPlan = .established ∧
        f.formulatesAndImplementsPhysicalExerciseStandards = .established ∧
        f.regularlyConductsPhysiqueMonitoringAndFitnessSurvey = .established ∧
        f.carriesOutScientificFitnessGuidance = .established ∧
        f.establishesNationalFitnessCoordinationMechanism = .established ∧
        f.countyLevelOrAboveGovernmentRegularlyOrganizesEvaluation = .established ∧
        f.disclosesEvaluationToPublic = .established) := by
  unfold art18NationalFitnessPlan
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art18_national_fitness_plan_negated_iff (f : NationalFitnessPlanFacts) :
    art18NationalFitnessPlan.expected f = .negated ↔
      (f.implementsNationalFitnessPlan = .negated ∨
        f.formulatesAndImplementsPhysicalExerciseStandards = .negated ∨
        f.regularlyConductsPhysiqueMonitoringAndFitnessSurvey = .negated ∨
        f.carriesOutScientificFitnessGuidance = .negated ∨
        f.establishesNationalFitnessCoordinationMechanism = .negated ∨
        f.countyLevelOrAboveGovernmentRegularlyOrganizesEvaluation = .negated ∨
        f.disclosesEvaluationToPublic = .negated) := by
  unfold art18NationalFitnessPlan
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art18_national_fitness_plan_edges :
    art18NationalFitnessPlan.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art18NationalFitnessPlan.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art18NationalFitnessPlan.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art18_supporting_provisions :
    (paragraph2Text.provision.article.base = 18 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 18 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art18NationalFitnessPlan.reading.source.provision.article.base,
        art18NationalFitnessPlan.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(18, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.NationalFitnessPlan
