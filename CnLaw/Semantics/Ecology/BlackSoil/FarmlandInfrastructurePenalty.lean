import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国黑土地保护法》第三十条：非法占用或损毁农田基础设施的处罚

现行《中华人民共和国黑土地保护法》（`cn_07_021`，2022-06-24 通过，2022-08-01 施行）第三十条：

非法占用或者损毁黑土地农田基础设施的，由县级以上地方人民政府农业农村、水行政等部门责令停止违法行为，限期恢复原状，处恢复费用一倍以上三倍以下罚款。

本模块采用强克莱尼条件规范模型核验第30条：非法占用或损毁黑土地农田基础设施的，须责令停止违法行为、限期恢复原状，并处恢复费用一倍以上三倍以下罚款（精确 Nat 罚款范围：`恢复费用 ≤ 罚款 ≤ 3 × 恢复费用`）。
本模块不认定立法缺陷；非法占用或损毁、责令、恢复原状及恢复费用，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.BlackSoil.FarmlandInfrastructurePenalty

open CnLaw CnLaw.Organization

@[legal_model] structure Art30Facts where
  /-- 非法占用或者损毁黑土地农田基础设施。 -/
  illegallyOccupiesOrDamagesBlackSoilFarmlandInfrastructure : FactStatus
  /-- 责令停止违法行为。 -/
  ordersStopIllegalAct : FactStatus
  /-- 限期恢复原状。 -/
  ordersRestorationToOriginalStateWithinTimeLimit : FactStatus
  /-- 恢复费用（元，精确 Nat）。 -/
  restorationCost : Nat
  /-- 罚款金额（元，精确 Nat）。 -/
  fineAmount : Nat
  deriving DecidableEq, Repr

@[legal_model] def art30 :
    LegalModel (Art30Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_021", "2022-06-24"⟩ 30 "1"
       "非法占用或者损毁黑土地农田基础设施的，由县级以上地方人民政府农业农村、水行政等部门责令停止违法行为，限期恢复原状，处恢复费用一倍以上三倍以下罚款。"
     methods := [.literal]
     conclusion := "非法占用或损毁黑土地农田基础设施的，须责令停止违法行为 ∧ 限期恢复原状 ∧ 罚款金额在恢复费用一倍以上三倍以下（精确 Nat）；条件不成立视为未触发。"
     scopeNote := "只核第30条责令停止、恢复原状及罚款范围：非法占用或损毁、恢复费用及罚款金额的认定由外部事实或有权解释核定；精确 Nat 连接词 `恢复费用 ≤ 罚款 ≤ 3 × 恢复费用`，边界值 1 倍与 3 倍均含。"
     externalFacts := ["是否非法占用或者损毁黑土地农田基础设施", "是否责令停止违法行为", "是否限期恢复原状", "恢复费用（元）", "罚款金额（元）"] },
   fun f =>
     f.illegallyOccupiesOrDamagesBlackSoilFarmlandInfrastructure.not.or
       ((f.ordersStopIllegalAct.and
          f.ordersRestorationToOriginalStateWithinTimeLimit).and
          (FactStatus.ofBool (decide (f.restorationCost ≤ f.fineAmount ∧
            f.fineAmount ≤ 3 * f.restorationCost))))⟩

theorem art30_iff (f : Art30Facts) :
    art30.expected f = .established ↔
      (f.illegallyOccupiesOrDamagesBlackSoilFarmlandInfrastructure = .negated ∨
        (f.ordersStopIllegalAct = .established ∧
          f.ordersRestorationToOriginalStateWithinTimeLimit = .established ∧
          f.restorationCost ≤ f.fineAmount ∧
          f.fineAmount ≤ 3 * f.restorationCost)) := by
  unfold art30
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art30_negated_iff (f : Art30Facts) :
    art30.expected f = .negated ↔
      (f.illegallyOccupiesOrDamagesBlackSoilFarmlandInfrastructure = .established ∧
        (f.ordersStopIllegalAct = .negated ∨
          f.ordersRestorationToOriginalStateWithinTimeLimit = .negated ∨
          f.fineAmount < f.restorationCost ∨
          f.fineAmount > 3 * f.restorationCost)) := by
  unfold art30
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  grind

theorem art30_edges :
    art30.expected ⟨.negated, .negated, .negated, 0, 0⟩ = .established ∧
    art30.expected ⟨.established, .established, .established, 100, 100⟩ = .established ∧
    art30.expected ⟨.established, .established, .established, 100, 200⟩ = .established ∧
    art30.expected ⟨.established, .established, .established, 100, 300⟩ = .established ∧
    art30.expected ⟨.established, .established, .established, 100, 99⟩ = .negated ∧
    art30.expected ⟨.established, .established, .established, 100, 301⟩ = .negated ∧
    art30.expected ⟨.established, .established, .established, 50, 50⟩ = .established ∧
    art30.expected ⟨.established, .established, .established, 50, 150⟩ = .established ∧
    art30.expected ⟨.established, .established, .established, 50, 200⟩ = .negated ∧
    art30.expected ⟨.established, .negated, .established, 100, 100⟩ = .negated ∧
    art30.expected ⟨.established, .established, .negated, 100, 100⟩ = .negated ∧
    art30.expected ⟨.undetermined, .established, .established, 100, 100⟩ = .established ∧
    art30.expected ⟨.undetermined, .negated, .established, 100, 100⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    (art30.reading.source.provision.article.base,
      art30.reading.source.provision.paragraph) = (30, "1") := rfl

end CnLaw.Semantics.BlackSoil.FarmlandInfrastructurePenalty
