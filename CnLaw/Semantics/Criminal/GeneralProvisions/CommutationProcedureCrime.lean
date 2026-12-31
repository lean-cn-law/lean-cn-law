import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十九条：减刑程序

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十九条：

对于犯罪分子的减刑，由执行机关向中级以上人民法院提出减刑建议书。人民法院应当组成合议庭进行审理，对确有悔改或者立功事实的，裁定予以减刑。非经法定程序不得减刑。

本模块核验第79条的两项规则：
减刑程序：执行机关向中级以上人民法院提出减刑建议书 ∧ 人民法院组成合议庭进行审理 ∧ 确有悔改或者立功事实 → 裁定予以减刑；
法定程序要求：非经法定程序不得减刑（仅经法定程序的，减刑的法定程序要件成立）。
“执行机关”“中级以上人民法院”“确有悔改或者立功事实”“法定程序”的认定，第78条减刑条件与限度，不在本模型。

本模块不认定立法缺陷。“执行机关”“中级以上人民法院”“确有悔改或者立功事实”“法定程序”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCommutationProcedure

open CnLaw CnLaw.Organization

/-! ## 一、第79条：减刑建议、合议庭审理与裁定 -/

@[legal_model] structure CommutationProcedureFacts where
  /-- 执行机关向中级以上人民法院提出减刑建议书。 -/
  executingAuthoritySubmitsProposal : FactStatus
  /-- 人民法院组成合议庭进行审理。 -/
  courtFormsCollegialPanel : FactStatus
  /-- 确有悔改或者立功事实。 -/
  reformOrMeritEstablished : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79CommutationProcedure :
    LegalModel (CommutationProcedureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 79 "1"
       "对于犯罪分子的减刑，由执行机关向中级以上人民法院提出减刑建议书。人民法院应当组成合议庭进行审理，对确有悔改或者立功事实的，裁定予以减刑。非经法定程序不得减刑。"
     methods := [.literal]
     conclusion := "执行机关向中级以上人民法院提出减刑建议书 ∧ 人民法院组成合议庭进行审理 ∧ 确有悔改或者立功事实的，第79条应当裁定予以减刑；三要件之一不成立的不适用。"
     scopeNote := "只核第79条减刑程序的要件：“执行机关”“中级以上人民法院”“确有悔改或者立功事实”的认定由外部事实或有权解释核定；第78条减刑条件与限度不在本模型。"
     externalFacts := ["执行机关是否向中级以上人民法院提出减刑建议书，人民法院是否组成合议庭进行审理，是否确有悔改或者立功事实。"] },
   fun f =>
     (f.executingAuthoritySubmitsProposal.and f.courtFormsCollegialPanel).and
       f.reformOrMeritEstablished⟩

theorem art79_commutation_procedure_iff (f : CommutationProcedureFacts) :
    art79CommutationProcedure.expected f = .established ↔
      (f.executingAuthoritySubmitsProposal = .established ∧
        f.courtFormsCollegialPanel = .established ∧
        f.reformOrMeritEstablished = .established) := by
  unfold art79CommutationProcedure
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art79_commutation_procedure_negated_iff (f : CommutationProcedureFacts) :
    art79CommutationProcedure.expected f = .negated ↔
      (f.executingAuthoritySubmitsProposal = .negated ∨
        f.courtFormsCollegialPanel = .negated ∨
        f.reformOrMeritEstablished = .negated) := by
  unfold art79CommutationProcedure
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art79_commutation_procedure_edges :
    art79CommutationProcedure.expected ⟨.established, .established, .established⟩ = .established ∧
    art79CommutationProcedure.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art79CommutationProcedure.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art79CommutationProcedure.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art79CommutationProcedure.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art79CommutationProcedure.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第79条：非经法定程序不得减刑 -/

@[legal_model] structure LegalProcedureRequirementFacts where
  /-- 经法定程序。 -/
  legalProcedureFollowed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art79LegalProcedureRequirement :
    LegalModel (LegalProcedureRequirementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 79 "1"
       "非经法定程序不得减刑。"
     methods := [.literal]
     conclusion := "经法定程序的，第79条减刑的法定程序要件成立；未经法定程序的不成立（非经法定程序不得减刑）。"
     scopeNote := "只核第79条“非经法定程序不得减刑”的法定程序要件：“法定程序”的具体内容由外部事实或有权解释核定。"
     externalFacts := ["是否经法定程序。"] },
   fun f => f.legalProcedureFollowed⟩

theorem art79_legal_procedure_requirement_iff (f : LegalProcedureRequirementFacts) :
    art79LegalProcedureRequirement.expected f = .established ↔
      f.legalProcedureFollowed = .established := by
  unfold art79LegalProcedureRequirement
  rfl

theorem art79_legal_procedure_requirement_negated_iff (f : LegalProcedureRequirementFacts) :
    art79LegalProcedureRequirement.expected f = .negated ↔
      f.legalProcedureFollowed = .negated := by
  unfold art79LegalProcedureRequirement
  rfl

theorem art79_legal_procedure_requirement_edges :
    art79LegalProcedureRequirement.expected ⟨.established⟩ = .established ∧
    art79LegalProcedureRequirement.expected ⟨.negated⟩ = .negated ∧
    art79LegalProcedureRequirement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art79CommutationProcedure.reading.source.provision.article.base,
        art79CommutationProcedure.reading.source.provision.paragraph),
      (art79LegalProcedureRequirement.reading.source.provision.article.base,
        art79LegalProcedureRequirement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(79, "1"), (79, "1")] := rfl

end CnLaw.Semantics.CriminalCommutationProcedure
