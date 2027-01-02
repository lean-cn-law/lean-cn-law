import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十四条：司法工作人员的范围

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十四条：

本法所称司法工作人员，是指有侦查、检察、审判、监管职责的工作人员。

本模块核验第94条司法工作人员的四类职责范围：具有侦查、检察、审判、监管职责之一的工作人员，属于司法工作人员。
具体人员身份与职责的事实判断、第93条国家工作人员范围不在本模型。

本模块不认定立法缺陷。“侦查职责”“检察职责”“审判职责”“监管职责”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalJudicialPersonnelDefinition

open CnLaw CnLaw.Organization

/-! ## 第94条：司法工作人员的范围 -/

@[legal_model] structure JudicialPersonnelFacts where
  /-- 有侦查职责。 -/
  hasInvestigationDuty : FactStatus
  /-- 有检察职责。 -/
  hasProsecutionDuty : FactStatus
  /-- 有审判职责。 -/
  hasTrialDuty : FactStatus
  /-- 有监管职责。 -/
  hasSupervisionDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art94JudicialPersonnel :
    LegalModel (JudicialPersonnelFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 94 "1"
       "本法所称司法工作人员，是指有侦查、检察、审判、监管职责的工作人员。"
     methods := [.literal]
     conclusion := "具有侦查、检察、审判、监管职责之一的工作人员，属于第94条司法工作人员；四类职责均不具备的不属于。"
     scopeNote := "只核第94条司法工作人员的四类职责范围：“侦查”“检察”“审判”“监管”职责的认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有侦查、检察、审判、监管职责之一。"] },
   fun f =>
     ((f.hasInvestigationDuty.or f.hasProsecutionDuty).or
       f.hasTrialDuty).or f.hasSupervisionDuty⟩

theorem art94_judicial_personnel_iff (f : JudicialPersonnelFacts) :
    art94JudicialPersonnel.expected f = .established ↔
      (f.hasInvestigationDuty = .established ∨
        f.hasProsecutionDuty = .established ∨
        f.hasTrialDuty = .established ∨
        f.hasSupervisionDuty = .established) := by
  unfold art94JudicialPersonnel
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art94_judicial_personnel_negated_iff (f : JudicialPersonnelFacts) :
    art94JudicialPersonnel.expected f = .negated ↔
      (f.hasInvestigationDuty = .negated ∧
        f.hasProsecutionDuty = .negated ∧
        f.hasTrialDuty = .negated ∧
        f.hasSupervisionDuty = .negated) := by
  unfold art94JudicialPersonnel
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art94_judicial_personnel_edges :
    art94JudicialPersonnel.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art94JudicialPersonnel.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art94JudicialPersonnel.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art94JudicialPersonnel.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art94JudicialPersonnel.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art94JudicialPersonnel.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art94JudicialPersonnel.expected ⟨.negated, .negated, .negated, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art94JudicialPersonnel.reading.source.provision.article.base,
        art94JudicialPersonnel.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(94, "1")] := rfl

end CnLaw.Semantics.CriminalJudicialPersonnelDefinition
