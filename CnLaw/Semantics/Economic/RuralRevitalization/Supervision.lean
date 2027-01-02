import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第七十二条：投入与资金的部门监督

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第七十二条：

县级以上人民政府发展改革、财政、农业农村、审计等部门按照各自职责对农业农村投入优先保障机制落实情况、乡村振兴资金使用情况和绩效等实施监督。

本模块核验第72条三类监督对象：农业农村投入优先保障机制落实情况、乡村振兴资金使用情况、乡村振兴资金绩效等。
本模块不认定立法缺陷；监督行为与监督结论，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.Supervision

open CnLaw CnLaw.Organization

@[legal_model] structure Art72Facts where
  /-- 对农业农村投入优先保障机制落实情况实施监督。 -/
  supervisesImplementationOfPriorityGuaranteeMechanismForAgricultureAndRuralInputs : FactStatus
  /-- 对乡村振兴资金使用情况实施监督。 -/
  supervisesUseOfRuralRevitalizationFunds : FactStatus
  /-- 对乡村振兴资金绩效等实施监督。 -/
  supervisesPerformanceOfRuralRevitalizationFunds : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art72 :
    LegalModel (Art72Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 72 "1"
       "县级以上人民政府发展改革、财政、农业农村、审计等部门按照各自职责对农业农村投入优先保障机制落实情况、乡村振兴资金使用情况和绩效等实施监督。"
     methods := [.literal]
     conclusion := "第72条三类监督对象均受到监督的，第72条要求成立；任一类未监督的不成立。"
     scopeNote := "只核第72条三类监督对象：监督主体（县级以上人民政府发展改革、财政、农业农村、审计等部门）及“按照各自职责”“绩效等”的分工和范围，由外部事实或有权解释核定；部门类型不另作主体门控；“等”为不穷尽列举。"
     externalFacts := ["是否对农业农村投入优先保障机制落实情况实施监督", "是否对乡村振兴资金使用情况实施监督", "是否对乡村振兴资金绩效等实施监督"] },
   fun f =>
     (f.supervisesImplementationOfPriorityGuaranteeMechanismForAgricultureAndRuralInputs.and
        f.supervisesUseOfRuralRevitalizationFunds).and
        f.supervisesPerformanceOfRuralRevitalizationFunds⟩

theorem art72_iff (f : Art72Facts) :
    art72.expected f = .established ↔
      (f.supervisesImplementationOfPriorityGuaranteeMechanismForAgricultureAndRuralInputs = .established ∧
        f.supervisesUseOfRuralRevitalizationFunds = .established ∧
        f.supervisesPerformanceOfRuralRevitalizationFunds = .established) := by
  unfold art72
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art72_negated_iff (f : Art72Facts) :
    art72.expected f = .negated ↔
      (f.supervisesImplementationOfPriorityGuaranteeMechanismForAgricultureAndRuralInputs = .negated ∨
        f.supervisesUseOfRuralRevitalizationFunds = .negated ∨
        f.supervisesPerformanceOfRuralRevitalizationFunds = .negated) := by
  unfold art72
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art72_edges :
    art72.expected ⟨.established, .established, .established⟩ = .established ∧
    art72.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art72.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art72.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art72.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art72.reading.source.provision.article.base,
      art72.reading.source.provision.paragraph) = (72, "1") := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.Supervision
