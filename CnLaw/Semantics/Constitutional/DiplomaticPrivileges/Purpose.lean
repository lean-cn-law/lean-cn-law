import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第一条：立法目的

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第一条：

为确定外国驻中国使馆和使馆人员的外交特权与豁免，便于外国驻中国使馆代表其国家有效地执行职务，特制定本条例。

本模块核验第1条：确定外国驻中国使馆和使馆人员的外交特权与豁免 ∧ 便于外国驻中国使馆代表其国家有效执行职务 → 第1条要求成立。
上述目的的实现及具体认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 确定外国驻中国使馆和使馆人员的外交特权与豁免。 -/
  determinesDiplomaticPrivilegesAndImmunities : FactStatus
  /-- 便于外国驻中国使馆代表其国家有效地执行职务。 -/
  facilitatesEffectivePerformanceOfFunctions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 1 "1"
       "为确定外国驻中国使馆和使馆人员的外交特权与豁免，便于外国驻中国使馆代表其国家有效地执行职务，特制定本条例。"
     methods := [.literal]
     conclusion := "确定外国驻中国使馆和使馆人员外交特权与豁免 ∧ 便于外国驻中国使馆代表其国家有效执行职务的，第1条要求成立；两项目的之一不成立的不成立。"
     scopeNote := "只核第1条两项目的：外交特权豁免确定与使馆有效执行职务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否确定外国驻中国使馆和使馆人员的外交特权与豁免，是否便于外国驻中国使馆代表其国家有效地执行职务。"] },
   fun f =>
     f.determinesDiplomaticPrivilegesAndImmunities.and
       f.facilitatesEffectivePerformanceOfFunctions⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.determinesDiplomaticPrivilegesAndImmunities = .established ∧
        f.facilitatesEffectivePerformanceOfFunctions = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.determinesDiplomaticPrivilegesAndImmunities = .negated ∨
        f.facilitatesEffectivePerformanceOfFunctions = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Purpose
