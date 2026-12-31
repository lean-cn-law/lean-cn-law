import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十三条：科学、文明训练与运动员身心健康

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十三条：

国家加强体育训练科学技术研究、开发和应用，对运动员实行科学、文明的训练，维护运动员身心健康。

本模块核验第43条：国家加强体育训练科学技术研究、开发和应用 ∧ 对运动员实行科学、文明的训练 ∧ 维护运动员身心健康 → 第43条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ScientificTraining

open CnLaw CnLaw.Organization

@[legal_model] structure ScientificTrainingFacts where
  /-- 国家加强体育训练科学技术研究、开发和应用。 -/
  stateStrengthensSportsTrainingScienceTechnologyResearchAndApplication : FactStatus
  /-- 对运动员实行科学、文明的训练。 -/
  implementsScientificAndCivilizedTrainingForAthletes : FactStatus
  /-- 维护运动员身心健康。 -/
  safeguardsAthletesPhysicalAndMentalHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43ScientificTraining :
    LegalModel (ScientificTrainingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 43 "1"
       "国家加强体育训练科学技术研究、开发和应用，对运动员实行科学、文明的训练，维护运动员身心健康。"
     methods := [.literal]
     conclusion := "加强体育训练科学技术研究、开发和应用 ∧ 对运动员实行科学、文明的训练 ∧ 维护运动员身心健康的，第43条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第43条三要件：科技研究开发应用、科学文明训练与身心健康的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强体育训练科学技术研究、开发和应用，是否对运动员实行科学、文明的训练，是否维护运动员身心健康。"] },
   fun f =>
     (f.stateStrengthensSportsTrainingScienceTechnologyResearchAndApplication.and
        f.implementsScientificAndCivilizedTrainingForAthletes).and
        f.safeguardsAthletesPhysicalAndMentalHealth⟩

theorem art43_scientific_training_iff (f : ScientificTrainingFacts) :
    art43ScientificTraining.expected f = .established ↔
      (f.stateStrengthensSportsTrainingScienceTechnologyResearchAndApplication = .established ∧
        f.implementsScientificAndCivilizedTrainingForAthletes = .established ∧
        f.safeguardsAthletesPhysicalAndMentalHealth = .established) := by
  unfold art43ScientificTraining
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art43_scientific_training_negated_iff (f : ScientificTrainingFacts) :
    art43ScientificTraining.expected f = .negated ↔
      (f.stateStrengthensSportsTrainingScienceTechnologyResearchAndApplication = .negated ∨
        f.implementsScientificAndCivilizedTrainingForAthletes = .negated ∨
        f.safeguardsAthletesPhysicalAndMentalHealth = .negated) := by
  unfold art43ScientificTraining
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art43_scientific_training_edges :
    art43ScientificTraining.expected ⟨.established, .established, .established⟩ = .established ∧
    art43ScientificTraining.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art43ScientificTraining.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art43ScientificTraining.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art43ScientificTraining.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art43ScientificTraining.reading.source.provision.article.base,
        art43ScientificTraining.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(43, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ScientificTraining
