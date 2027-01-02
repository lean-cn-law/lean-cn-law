import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第十七条：科学健身理念

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第十七条：

国家倡导公民树立和践行科学健身理念，主动学习健身知识，积极参加健身活动。

本模块核验第17条：树立和践行科学健身理念 ∧ 主动学习健身知识 ∧ 积极参加健身活动 → 第17条要求成立。
“科学健身理念”“健身知识”“健身活动”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy

open CnLaw CnLaw.Organization

@[legal_model] structure ScientificFitnessAdvocacyFacts where
  /-- 公民树立和践行科学健身理念。 -/
  establishesAndPractisesScientificFitnessConcept : FactStatus
  /-- 主动学习健身知识。 -/
  proactivelyLearnsFitnessKnowledge : FactStatus
  /-- 积极参加健身活动。 -/
  activelyParticipatesInFitnessActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ScientificFitnessAdvocacy :
    LegalModel (ScientificFitnessAdvocacyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 17 "1"
       "国家倡导公民树立和践行科学健身理念，主动学习健身知识，积极参加健身活动。"
     methods := [.literal]
     conclusion := "公民树立和践行科学健身理念 ∧ 主动学习健身知识 ∧ 积极参加健身活动的，第17条倡导的要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第17条三项倡导要求：“科学健身理念”“健身知识”“健身活动”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否树立和践行科学健身理念，是否主动学习健身知识，是否积极参加健身活动。"] },
   fun f =>
     (f.establishesAndPractisesScientificFitnessConcept.and
        f.proactivelyLearnsFitnessKnowledge).and
        f.activelyParticipatesInFitnessActivities⟩

theorem art17_scientific_fitness_advocacy_iff (f : ScientificFitnessAdvocacyFacts) :
    art17ScientificFitnessAdvocacy.expected f = .established ↔
      (f.establishesAndPractisesScientificFitnessConcept = .established ∧
        f.proactivelyLearnsFitnessKnowledge = .established ∧
        f.activelyParticipatesInFitnessActivities = .established) := by
  unfold art17ScientificFitnessAdvocacy
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art17_scientific_fitness_advocacy_negated_iff (f : ScientificFitnessAdvocacyFacts) :
    art17ScientificFitnessAdvocacy.expected f = .negated ↔
      (f.establishesAndPractisesScientificFitnessConcept = .negated ∨
        f.proactivelyLearnsFitnessKnowledge = .negated ∨
        f.activelyParticipatesInFitnessActivities = .negated) := by
  unfold art17ScientificFitnessAdvocacy
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art17_scientific_fitness_advocacy_edges :
    art17ScientificFitnessAdvocacy.expected ⟨.established, .established, .established⟩ = .established ∧
    art17ScientificFitnessAdvocacy.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art17ScientificFitnessAdvocacy.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art17ScientificFitnessAdvocacy.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art17ScientificFitnessAdvocacy.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17ScientificFitnessAdvocacy.reading.source.provision.article.base,
        art17ScientificFitnessAdvocacy.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ScientificFitnessAdvocacy
