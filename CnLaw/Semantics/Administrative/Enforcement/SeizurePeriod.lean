import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 《行政强制法》第 25 条：检测期间整段排除后，查封扣押期间没有上界

《中华人民共和国行政强制法》（2011-06-30 通过，2012-01-01 施行），全国骨架 `cn_04_057`。

- 第 25 条第 1 款：查封、扣押的期限不得超过三十日；情况复杂经批准可以延长，但延长期限不得超过三十日。
- 第 25 条第 2 款：延长决定应当及时书面告知当事人，并说明理由。
- 第 25 条第 3 款：对物品需要检测、检验、检疫或者技术鉴定的，**查封、扣押的期间不包括**检测、检验、检疫
  或者技术鉴定的期间；该期间应当明确并书面告知当事人，费用由行政机关承担。
- 第 27 条：应当及时查清事实，在**本法第二十五条规定的期限内**作出处理决定。
- 第 28 条第（四）项：查封、扣押期限已经届满的，应当及时解除。

本模块核验的是算术后果：第 25 条第 1 款给出 30 + 30 日的名义封顶，第 25 条第 3 款却把检测期间整段排除，
且对该期间只要求「明确并书面告知」，**未设任何上限**。于是：

1. 实际占有财物的日数 = 名义期间 + 检测期间，检测期间无上界时实际日数也无上界；
2. 第 27 条的处理期限以同一「第二十五条规定的期限」为基准，随之无上界；
3. 第 28 条第（四）项的解除条件以同一期限届满为前提，期限不到即不解除，解除义务同样被推迟。

这不是说封顶条款本身失效（第 1 款的 60 日封顶在无检测时成立），而是说封顶的计算基数被第 3 款挖空。

边界：
- 不判断个案检测是否确有必要、期间是否真实，只核对「期间可无上界」这一算术结构；
- 不判断第 3 款「期间应当明确」是否隐含合理期限（那属解释问题），也不判断其他法律、行政法规的特别规定；
- 不涉及第 26 条保管、第 28 条其余四项解除事由与拍卖变卖后的补偿。
-/

namespace CnLaw.Semantics.EnforcementSeizurePeriod

open CnLaw CnLaw.Interpretation

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 25, "1"⟩
  quotation := "查封、扣押的期限不得超过三十日；情况复杂的，经行政机关负责人批准，可以延长，但是延长期限不得超过三十日。法律、行政法规另有规定的除外。"

@[legal_source] def art25p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 25, "3"⟩
  quotation := "对物品需要进行检测、检验、检疫或者技术鉴定的，查封、扣押的期间不包括检测、检验、检疫或者技术鉴定的期间。检测、检验、检疫或者技术鉴定的期间应当明确，并书面告知当事人。检测、检验、检疫或者技术鉴定的费用由行政机关承担。"

@[legal_source] def art27 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 27, "1"⟩
  quotation := "行政机关采取查封、扣押措施后，应当及时查清事实，在本法第二十五条规定的期限内作出处理决定。"

@[legal_source] def art28p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 28, "1.4"⟩
  quotation := "（四）查封、扣押期限已经届满；"

/-! ## 一、名义期间 -/

/-- 第 25 条第 1 款的名义期间：基准 30 日，经批准延长不超过 30 日。 -/
@[legal_model] def nominalPeriod (extended : Bool) : Nat :=
  if extended then 60 else 30

@[legal_model] def art25p1Model : LegalModel (Bool → Nat) :=
  ⟨{ source := art25p1
     methods := [.literal]
     conclusion := "未延长时名义期间为 30 日，经批准延长后为 60 日，两者都是上界。"
     scopeNote := "只核对第 1 款的两个上界，不判断延长批准是否实际作出，也不涵盖「法律、行政法规另有规定」。"
     externalFacts := ["是否经行政机关负责人批准延长。"] },
   nominalPeriod⟩

/-- 名义期间的上界：无论是否延长都不超过 60 日。防误报；不作为缺陷入库；待法学复核。 -/
theorem nominal_bounded (extended : Bool) :
    nominalPeriod extended ≤ 60 := by
  cases extended <;> decide

/-- 未延长恰为 30 日，延长恰为 60 日。防误报；不作为缺陷入库；待法学复核。 -/
theorem nominal_values :
    nominalPeriod false = 30 ∧ nominalPeriod true = 60 := by
  decide

/-! ## 二、第 25 条第 3 款的排除 -/

/-- 实际占有财物的日数：名义期间加上检测、检验、检疫或技术鉴定的日数。 -/
@[legal_model] def actualPeriod (extended : Bool) (inspectionDays : Nat) : Nat :=
  nominalPeriod extended + inspectionDays

@[legal_model] def art25p3Model : LegalModel (Bool → Nat → Nat) :=
  ⟨{ source := art25p3
     methods := [.literal]
     conclusion := "查封、扣押的期间不包括检测、检验、检疫或者技术鉴定的期间，故实际日数为名义期间加检测日数。"
     scopeNote := "只核对第 3 款的排除效果；该款只要求期间「明确并书面告知」，未设上限，本模型不额外添加合理期限。"
     externalFacts := ["是否经批准延长、检测等期间的实际日数。"] },
   actualPeriod⟩

/-- 检测期间整段排除后，实际期间无上界：对任意上限都存在使实际期间超过它的检测日数。
防误报；不作为缺陷入库；待法学复核。 -/
theorem actual_unbounded (bound : Nat) :
    ∃ inspectionDays : Nat, bound < actualPeriod false inspectionDays :=
  ⟨bound + 1, by unfold actualPeriod nominalPeriod; omega⟩

/-- 名义封顶仍成立：无检测时实际期间不超过 60 日。问题在基数被排除，不在封顶失效。
防误报；不作为缺陷入库；待法学复核。 -/
theorem nominal_cap_holds_without_inspection (extended : Bool) :
    actualPeriod extended 0 ≤ 60 := by
  unfold actualPeriod
  rw [Nat.add_zero]
  exact nominal_bounded extended

/-- 具体算例：未延长、检测 120 日，实际期间 150 日，远超 60 日封顶。
防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_witness :
    actualPeriod false 120 = 150 ∧ 60 < actualPeriod false 120 := by
  decide

/-! ## 三、第 27 条处理期限与第 28 条第（四）项解除条件 -/

/-- 第 27 条的处理期限以「第二十五条规定的期限」为基准。 -/
@[legal_model] def decisionDeadline (extended : Bool) (inspectionDays : Nat) : Nat :=
  actualPeriod extended inspectionDays

@[legal_model] def art27Model : LegalModel (Bool → Nat → Nat) :=
  ⟨{ source := art27
     methods := [.systematic]
     supporting := [⟨art25p3, .relatedProvision, "第 27 条援引第二十五条的期限，该期限按第 3 款扣除检测期间。"⟩]
     conclusion := "第 27 条的处理期限与第 25 条实际期间同步，检测期间被排除时处理期限同样后移。"
     scopeNote := "只核对第 27 条援引的期限基准，不判断「及时查清事实」本身是否另有独立约束。"
     externalFacts := ["是否经批准延长、检测等期间的实际日数。"] },
   decisionDeadline⟩

/-- 处理期限同样无上界。防误报；不作为缺陷入库；待法学复核。 -/
theorem decision_deadline_unbounded (bound : Nat) :
    ∃ inspectionDays : Nat, bound < decisionDeadline false inspectionDays := by
  refine ⟨bound + 1, ?_⟩
  unfold decisionDeadline actualPeriod nominalPeriod
  omega

/-- 第 28 条第（四）项的解除条件：期间届满才解除。 -/
@[legal_model] def releaseDue (elapsed limit : Nat) : Bool :=
  decide (limit ≤ elapsed)

@[legal_model] def art28p4Model : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := art28p4
     methods := [.literal]
     conclusion := "只有查封、扣押期限已经届满，才触发第（四）项的解除。"
     scopeNote := "只核对第（四）项，不涵盖第 28 条其余四项解除事由与退还、补偿规则。"
     externalFacts := ["已经过的日数与适用的期间上界。"] },
   releaseDue⟩

/-- 期限未满时不触发第（四）项解除。防误报；不作为缺陷入库；待法学复核。 -/
theorem no_release_before_expiry (elapsed limit : Nat) (h : elapsed < limit) :
    releaseDue elapsed limit = false := by
  unfold releaseDue
  simp [Nat.not_le.mpr h]

/-- 期限届满时触发解除。防误报；不作为缺陷入库；待法学复核。 -/
theorem release_on_expiry (limit : Nat) :
    releaseDue limit limit = true := by
  unfold releaseDue
  exact decide_eq_true (Nat.le_refl limit)

/-- 排除检测期间后，解除义务被推迟到检测结束之后：检测尚未结束时第（四）项不触发，
即使已经过去的名义日数超过 60 日。防误报；不作为缺陷入库；待法学复核。 -/
theorem release_deferred_by_inspection (inspectionDays elapsed : Nat)
    (hElapsed : elapsed < 30 + inspectionDays) :
    releaseDue elapsed (actualPeriod false inspectionDays) = false := by
  have hNom : nominalPeriod false = 30 := rfl
  unfold releaseDue actualPeriod
  rw [hNom, decide_eq_false_iff_not]
  omega

/-! ## 四、并列解释候选（均不进入现行规则集） -/

/-- 「期间应当明确」是否隐含合理上限，条文未写。 -/
@[legal_model] def impliedCapCandidate : Candidate Nat where
  id := "enforcement-25-inspection-implied-cap"
  provisionId := "cn_04_057#art25p3"
  methods := [.purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "把「期间应当明确」读作隐含合理上限的待复核假设"
             effectiveDate := some 20120101
             scopeNote := "条文只要求明确并书面告知，未写上限，此读法属目的解释候选。" }
  status := .unverified
  applies := fun _ => true
  holds := fun inspectionDays => inspectionDays ≤ 60

/-- 字面读法：排除期间不设上限，实际期间随检测日数增长。 -/
@[legal_model] def literalNoCapCandidate : Candidate Nat where
  id := "enforcement-25-inspection-literal-no-cap"
  provisionId := "cn_04_057#art25p3"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国行政强制法第 25 条第 3 款"
             effectiveDate := some 20120101
             scopeNote := "按原文，排除期间只受「明确并告知」约束，不受 30 日或 60 日约束。" }
  status := .unverified
  applies := fun _ => true
  holds := fun inspectionDays => 60 < actualPeriod false inspectionDays

@[legal_model] def inspectionCandidates (_ : Unit) : List (Candidate Nat) :=
  [impliedCapCandidate, literalNoCapCandidate]

@[legal_model] def inspectionCandidatesModel :
    LegalModel (Unit → List (Candidate Nat)) :=
  ⟨{ source := art25p3
     methods := [.literal, .purposive]
     conclusion := "就检测期间是否有隐含上限并列两项候选：字面读法无上限，目的读法读入合理上限。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["检测等期间的实际日数。"] },
   inspectionCandidates⟩

/-- 两候选在检测超过 60 日时给出相反结果。防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_readings_disagree :
    DisagreeOn (fun _ : Nat => True)
      (fun inspectionDays => impliedCapCandidate.holds inspectionDays)
      (fun inspectionDays => literalNoCapCandidate.holds inspectionDays) := by
  refine ⟨121, trivial, Or.inr ⟨?_, ?_⟩⟩
  · unfold literalNoCapCandidate actualPeriod nominalPeriod
    decide
  · intro h
    have : 121 ≤ 60 := h
    omega

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem inspection_candidates_pending :
    (inspectionCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    impliedCapCandidate.isCurrent = false ∧ literalNoCapCandidate.isCurrent = false := by
  simp [inspectionCandidatesModel, inspectionCandidates, impliedCapCandidate,
    literalNoCapCandidate, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.EnforcementSeizurePeriod
