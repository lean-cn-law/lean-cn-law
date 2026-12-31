import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十六条：违反国家规定的定义

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十六条：

本法所称违反国家规定，是指违反全国人民代表大会及其常务委员会制定的法律和决定，国务院制定的行政法规、规定的行政措施、发布的决定和命令。

本模块核验第96条“违反国家规定”的两类范围：违反全国人民代表大会及其常务委员会制定的法律和决定，或者违反国务院制定的行政法规、规定的行政措施、发布的决定和命令的，属于违反国家规定。
具体规范文件的效力、位阶与适用的认定不在本模型。

本模块不认定立法缺陷。“全国人民代表大会及其常务委员会制定的法律和决定”“国务院制定的行政法规、规定的行政措施、发布的决定和命令”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalViolatingStateRegulations

open CnLaw CnLaw.Organization

/-! ## 第96条：违反国家规定的两类范围 -/

@[legal_model] structure ViolatingStateRegulationsFacts where
  /-- 违反全国人民代表大会及其常务委员会制定的法律和决定。 -/
  violatesNpcLawsAndDecisions : FactStatus
  /-- 违反国务院制定的行政法规、规定的行政措施、发布的决定和命令。 -/
  violatesStateCouncilRegulations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96ViolatingStateRegulations :
    LegalModel (ViolatingStateRegulationsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 96 "1"
       "本法所称违反国家规定，是指违反全国人民代表大会及其常务委员会制定的法律和决定，国务院制定的行政法规、规定的行政措施、发布的决定和命令。"
     methods := [.literal]
     conclusion := "违反全国人民代表大会及其常务委员会制定的法律和决定 ∨ 违反国务院制定的行政法规、规定的行政措施、发布的决定和命令的，属于第96条违反国家规定；二者均不成立的不属于。"
     scopeNote := "只核第96条违反国家规定的两类范围：“全国人民代表大会及其常务委员会制定的法律和决定”“国务院制定的行政法规、规定的行政措施、发布的决定和命令”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反全国人民代表大会及其常务委员会制定的法律和决定，是否违反国务院制定的行政法规、规定的行政措施、发布的决定和命令。"] },
   fun f =>
     f.violatesNpcLawsAndDecisions.or f.violatesStateCouncilRegulations⟩

theorem art96_violating_state_regulations_iff (f : ViolatingStateRegulationsFacts) :
    art96ViolatingStateRegulations.expected f = .established ↔
      (f.violatesNpcLawsAndDecisions = .established ∨
        f.violatesStateCouncilRegulations = .established) := by
  unfold art96ViolatingStateRegulations
  simp only [FactStatus.or_eq_established_iff]

theorem art96_violating_state_regulations_negated_iff (f : ViolatingStateRegulationsFacts) :
    art96ViolatingStateRegulations.expected f = .negated ↔
      (f.violatesNpcLawsAndDecisions = .negated ∧
        f.violatesStateCouncilRegulations = .negated) := by
  unfold art96ViolatingStateRegulations
  simp only [FactStatus.or_eq_negated_iff]

theorem art96_violating_state_regulations_edges :
    art96ViolatingStateRegulations.expected ⟨.established, .negated⟩ = .established ∧
    art96ViolatingStateRegulations.expected ⟨.negated, .established⟩ = .established ∧
    art96ViolatingStateRegulations.expected ⟨.negated, .negated⟩ = .negated ∧
    art96ViolatingStateRegulations.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art96ViolatingStateRegulations.expected ⟨.undetermined, .established⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art96ViolatingStateRegulations.reading.source.provision.article.base,
        art96ViolatingStateRegulations.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(96, "1")] := rfl

end CnLaw.Semantics.CriminalViolatingStateRegulations
