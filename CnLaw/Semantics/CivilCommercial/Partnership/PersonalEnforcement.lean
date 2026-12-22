import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 个人债权人可以执行合伙份额，为什么不能直接抵销？

《中华人民共和国合伙企业法》2006-08-27 修订，2007-06-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html

限普通合伙企业的自然人合伙人或有限合伙企业的自然人有限合伙人。
按一笔已核定的个人金钱债务，区分禁止手段、法定清偿路径、执行阶段的权利和当然退伙。
各判断只及明列的法条路径。执行申请、实际执行、已对全部份额强制执行是不同事实。
-/

namespace CnLaw.Semantics.Partnership.PersonalEnforcement
open CnLaw CnLaw.Organization

@[legal_source] def creditorText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 41, "1"⟩
  quotation := "合伙人发生与合伙企业无关的债务，相关债权人不得以其债权抵销其对合伙企业的债务；也不得代位行使合伙人在合伙企业中的权利。"

@[legal_source] def recourseText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 42, "1"⟩
  quotation := "合伙人的自有财产不足清偿其与合伙企业无关的债务的，该合伙人可以以其从合伙企业中分取的收益用于清偿；债权人也可以依法请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿。"

@[legal_source] def limitedRecourseText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 74, "1"⟩
  quotation := "有限合伙人的自有财产不足清偿其与合伙企业无关的债务的，该合伙人可以以其从有限合伙企业中分取的收益用于清偿；债权人也可以依法请求人民法院强制执行该合伙人在有限合伙企业中的财产份额用于清偿。"

@[legal_source] def executionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 42, "2"⟩
  quotation := "人民法院强制执行合伙人的财产份额时，应当通知全体合伙人，其他合伙人有优先购买权；其他合伙人未购买，又不同意将该财产份额转让给他人的，依照本法第五十一条的规定为该合伙人办理退伙结算，或者办理削减该合伙人相应财产份额的结算。"

@[legal_source] def limitedExecutionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 74, "2"⟩
  quotation := "人民法院强制执行有限合伙人的财产份额时，应当通知全体合伙人。在同等条件下，其他合伙人有优先购买权。"

@[legal_source] def inabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 48, "1.2"⟩
  quotation := "（二）个人丧失偿债能力；"

@[legal_source] def entireText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 48, "1.5"⟩
  quotation := "（五）合伙人在合伙企业中的全部财产份额被人民法院强制执行。"

@[legal_source] def limitedExitText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2006-08-27", 78, "1"⟩
  quotation := "有限合伙人有本法第四十八条第一款第一项、第三项至第五项所列情形之一的，当然退伙。"

/-- 普通合伙中，相关债权人以其对合伙人的债权抵销对企业的债务，
或代位行使合伙人在企业中的权利。两项分别按实际行为认定。 -/
@[legal_model] def prohibited : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := creditorText
     methods := [.literal]
     conclusion := "债务与企业无关且债权人实施所列任一行为，即命中第41条禁止。"
     scopeNote := "限普通合伙。不得代位行使合伙人权利，不妨碍核验第42条的申请执行路径。"
     externalFacts := ["债务与合伙企业无关", "抵销的债权债务方向", "代位行为"] },
   fun unrelated setoff subrogation => unrelated.and (setoff.or subrogation)⟩

theorem prohibition_iff (u s r : FactStatus) :
    prohibited.expected u s r = .established ↔
      u = .established ∧ (s = .established ∨ r = .established) := by
  cases u <;> cases s <;> cases r <;> decide

theorem no_imputed_act (u : FactStatus) :
    prohibited.expected u .negated .negated = .negated := by cases u <;> rfl

/-- 债额和可用于该债的自有财产价值均按分，已扣除实际受偿。
只核两项清偿路径的共同门槛，未获价值不能当作零资产。 -/
@[legal_model] def recourse : LegalModel (FactStatus → Nat → Option Nat → FactStatus) :=
  ⟨{ source := recourseText
     methods := [.literal, .systematic]
     supporting := [⟨limitedRecourseText, .relatedProvision,
       "第74条第1款对有限合伙人的同两项路径规定相同门槛。"⟩]
     conclusion := "无关债务且自有财产不足时，合伙人可用分取收益清偿，债权人也可依法请求法院执行财产份额。"
     scopeNote := "不要求先以收益清偿。未判断收益实有、执行依据、受理与实际受偿。零余额不存在不足。"
     externalFacts := ["债务与企业的关系", "同一时点的剩余债额及依法核定的可用自有财产价值"] },
   fun unrelated debt assets => unrelated.and (match assets with
     | none => if debt = 0 then .negated else .undetermined
     | some a => FactStatus.ofBool (decide (a < debt)))⟩

theorem recourse_iff (u : FactStatus) (d a : Nat) :
    recourse.expected u d (some a) = .established ↔ u = .established ∧ a < d := by
  change u.and (FactStatus.ofBool (decide (a < d))) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  by_cases h : a < d <;> simp [h, FactStatus.ofBool]

theorem sufficient_assets (u : FactStatus) (d a : Nat) (h : d ≤ a) :
    recourse.expected u d (some a) = .negated := by
  change u.and (FactStatus.ofBool (decide (a < d))) = .negated
  rw [decide_eq_false (Nat.not_lt.mpr h)]
  cases u <;> rfl

theorem unknown_assets (d : Nat) :
    recourse.expected .established (d+1) none = .undetermined ∧
    recourse.expected .negated (d+1) none = .negated ∧
    recourse.expected .established 0 none = .negated := by exact ⟨rfl, rfl, rfl⟩

theorem unclassified_debt (d a : Nat) (h : a < d) :
    recourse.expected .undetermined d (some a) = .undetermined ∧
    recourse.expected .negated d (some a) = .negated := by
  change FactStatus.undetermined.and (FactStatus.ofBool (decide (a < d))) = .undetermined ∧
    FactStatus.negated.and (FactStatus.ofBool (decide (a < d))) = .negated
  rw [decide_eq_true h]
  exact ⟨rfl, rfl⟩

theorem one_cent_boundary (a : Nat) :
    recourse.expected .established a (some a) = .negated ∧
    recourse.expected .established (a+1) (some a) = .established :=
  ⟨sufficient_assets _ _ _ (Nat.le_refl _), (recourse_iff _ _ _).mpr ⟨rfl, Nat.lt_succ_self _⟩⟩

theorem prohibited_despite_recourse (a : Nat) (r : FactStatus) :
    prohibited.expected .established .established r = .established ∧
    recourse.expected .established (a+1) (some a) = .established :=
  ⟨(prohibition_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩, (one_cent_boundary a).2⟩

/-- 通知义务在实际强制执行时触发，缺少通知证据不表示已经违反。 -/
@[legal_model] def noticeFailure (executing notifiedAll : FactStatus) :=
  executing.and notifiedAll.not

/-- 普通合伙其他合伙人的购买和同意转给他人均按依法确定的整体结果输入。
只输出进入两种结算路径的条件，不自行选择退伙或削减。 -/
@[legal_model] def settlement (executing bought consent : FactStatus) :=
  executing.and (bought.not.and consent.not)

@[legal_model] def ordinaryProcedure := LegalModel.mk
  { source := executionText
    methods := [.literal]
    conclusion := "实际执行须通知全体。其他合伙人有优先购买权，既未购买又不同意外转时须退伙结算或削减相应份额结算。"
    scopeNote := "限普通合伙。第51条退伙结算的金额与等待条件另核。沉默不直接视作不同意。"
    externalFacts := ["强制执行阶段", "是否已通知全体", "优先购买结果和外转同意情况"] }
  (noticeFailure, settlement)

@[legal_model] def limitedPriority (executing sameTerms : FactStatus) :=
  executing.and sameTerms

@[legal_model] def limitedProcedure := LegalModel.mk
  { source := limitedExecutionText
    methods := [.literal]
    conclusion := "有限合伙人份额被执行时同样须通知全体，其他合伙人的优先购买权以同等条件为限。"
    scopeNote := "第74条未明述结算二选一，不在此决定能否经第60条补充适用第42条。"
    externalFacts := ["强制执行阶段", "全体通知", "交易条件是否同等"] }
  (noticeFailure, limitedPriority)

theorem notice_failure_iff (e n : FactStatus) :
    noticeFailure e n = .established ↔ e = .established ∧ n = .negated := by
  cases e <;> cases n <;> decide

theorem settlement_iff (e b c : FactStatus) :
    settlement e b c = .established ↔
      e = .established ∧ b = .negated ∧ c = .negated := by
  cases e <;> cases b <;> cases c <;> decide

theorem consent_matters (c : FactStatus) :
    settlement .established .negated c = c.not ∧
    settlement .established .established c = .negated := by
  cases c <;> decide

theorem limited_priority_iff (e t : FactStatus) :
    limitedPriority e t = .established ↔ e = .established ∧ t = .established :=
  FactStatus.and_eq_established_iff _ _

theorem notice_does_not_set_priority (n t : FactStatus) :
    noticeFailure .established n = n.not ∧ limitedPriority .established t = t :=
  ⟨by cases n <;> rfl, by cases t <;> rfl⟩

theorem no_execution_yet (n b c t : FactStatus) :
    noticeFailure .negated n = .negated ∧ settlement .negated b c = .negated ∧
    limitedPriority .negated t = .negated := by exact ⟨rfl, rfl, rfl⟩

/-- limited 为真限有限合伙人。只核个人丧失偿债能力与全部份额已被执行两项事由。
自有财产不足本身不被当作丧失偿债能力。 -/
@[legal_model] def exitGround : LegalModel (Bool → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := entireText
     methods := [.literal, .systematic]
     supporting := [⟨inabilityText, .relatedProvision, "另列普通合伙人的个人丧失偿债能力。"⟩,
       ⟨limitedExitText, .relatedProvision, "有限合伙人承接第五项但没有承接第二项。"⟩]
     conclusion := "全部份额已被强制执行在两类身份均属当然退伙事由，丧失偿债能力只在普通合伙人分支独立触发。"
     scopeNote := "身份已核实。局部执行不等于全部，其他退伙事由及生效日期另查。"
     externalFacts := ["合伙人身份", "丧失偿债能力", "全部份额实际被法院强制执行"] },
   fun limited inability entire => if limited then entire else entire.or inability⟩

theorem entire_execution_suffices (limited : Bool) (i : FactStatus) :
    exitGround.expected limited i .established = .established := by
  cases limited <;> rfl

theorem ordinary_ground_iff (i e : FactStatus) :
    exitGround.expected false i e = .established ↔
      e = .established ∨ i = .established := by cases i <;> cases e <;> decide

theorem limited_only_entire (i e : FactStatus) :
    exitGround.expected true i e = e := rfl

theorem inability_distinguishes (e : FactStatus) :
    exitGround.expected false .established e = .established ∧
    exitGround.expected true .established e = e := by cases e <;> decide

theorem shortfall_not_exit (a : Nat) :
    recourse.expected .established (a+1) (some a) = .established ∧
    exitGround.expected false .negated .negated = .negated :=
  ⟨(one_cent_boundary a).2, rfl⟩

/-! ## 逐条原文机器对照投影（NormVerify） -/

/-- 第39、41、42、48、74、78条的结构化规范条款类型。 -/
@[legal_model, legal_non_action] inductive PersonalEnforcementNormClause where
  | art39p1UnlimitedJointLiability
  | art41p1NoSetoff
  | art41p1NoSubrogation
  | art42p1OwnAssetsPrefix
  | art42p1ProfitRecourse
  | art42p1CourtExecutionRight
  | art42p2NotifyAll
  | art42p2PriorityPurchase
  | art42p2SettleOrReduce
  | art48p1Intro
  | art48p1Item1
  | art48p1Item2
  | art48p1Item3
  | art48p1Item4
  | art48p1Item5
  | art48p2ConvertLimited
  | art48p2ExitIfNotUnanimous
  | art48p3EffectiveDate
  | art74p1OwnAssetsPrefix
  | art74p1ProfitRecourse
  | art74p1CourtExecutionRight
  | art74p2NotifyAll
  | art74p2PriorityPurchase
  | art78p1LimitedAutomaticExit
  deriving DecidableEq

@[legal_model] def art39p1Model : LegalModel (List PersonalEnforcementNormClause) :=
  (creditorText.atPosition 39 "1"
    "合伙企业不能清偿到期债务的，合伙人承担无限连带责任。").literalModel
    "合伙企业不能清偿到期债务的，普通合伙人承担无限连带责任。"
    "仅核对第39条第1款。"
    [.art39p1UnlimitedJointLiability]

@[legal_model] def art39p1Mapping : LegalModel.EnumerationMapping art39p1Model :=
  art39p1Model.mapSingleExplicit "合伙企业不能清偿到期债务的，合伙人承担无限连带责任" [.art39p1UnlimitedJointLiability]

@[norm_projection] def art39p1Projection : LegalModel.EnumerationProjection art39p1Model :=
  art39p1Mapping.statement .duty "合伙人"
    (decode := art39p1Mapping.decodeExact
      "承担无限连带责任"
      "合伙企业不能清偿到期债务的，合伙人承担无限连带责任")
    (prerequisites := ["合伙企业不能清偿到期债务"])

@[legal_model] def art41p1SetoffModel : LegalModel (List PersonalEnforcementNormClause) :=
  (creditorText.atPosition 41 "1"
    "合伙人发生与合伙企业无关的债务，相关债权人不得以其债权抵销其对合伙企业的债务").literalModel
    "合伙人发生无关债务时，相关债权人不得以其债权抵销对合伙企业的债务。"
    "仅核对第41条第1款前句。"
    [.art41p1NoSetoff]

@[legal_model] def art41p1SetoffMapping : LegalModel.EnumerationMapping art41p1SetoffModel :=
  art41p1SetoffModel.mapSingleExplicit "合伙人发生与合伙企业无关的债务，相关债权人不得以其债权抵销其对合伙企业的债务" [.art41p1NoSetoff]

@[norm_projection] def art41p1SetoffProjection : LegalModel.EnumerationProjection art41p1SetoffModel :=
  art41p1SetoffMapping.statement .prohibition "相关债权人"
    (decode := art41p1SetoffMapping.decodeExact
      "以其债权抵销其对合伙企业的债务"
      "合伙人发生与合伙企业无关的债务，相关债权人不得以其债权抵销其对合伙企业的债务")
    (prerequisites := ["合伙人发生与合伙企业无关的债务"])

@[legal_model] def art41p1SubrogationModel : LegalModel (List PersonalEnforcementNormClause) :=
  (creditorText.atPosition 41 "1"
    "也不得代位行使合伙人在合伙企业中的权利。").literalModel
    "相关债权人也不得代位行使合伙人在合伙企业中的权利。"
    "仅核对第41条第1款后句。"
    [.art41p1NoSubrogation]

@[legal_model] def art41p1SubrogationMapping : LegalModel.EnumerationMapping art41p1SubrogationModel :=
  art41p1SubrogationModel.mapSingleExplicit "也不得代位行使合伙人在合伙企业中的权利" [.art41p1NoSubrogation]

@[norm_projection] def art41p1SubrogationProjection : LegalModel.EnumerationProjection art41p1SubrogationModel :=
  art41p1SubrogationMapping.statement .prohibition "相关债权人"
    (decode := art41p1SubrogationMapping.decodeExact
      "代位行使合伙人在合伙企业中的权利"
      "也不得代位行使合伙人在合伙企业中的权利")
    (prerequisites := ["合伙人发生与合伙企业无关的债务"])

@[legal_model] def art42p1PrefixModel : LegalModel (List PersonalEnforcementNormClause) :=
  (recourseText.atPosition 42 "1"
    "合伙人的自有财产不足清偿其与合伙企业无关的债务的，").literalModel
    "第42条第1款前提条件为合伙人自有财产不足清偿与合伙企业无关的债务。"
    "覆盖第42条第1款前提分句（上游抽取未收入引文但原文具备实质前提条件）。"
    [.art42p1OwnAssetsPrefix]

@[legal_model] def art42p1PrefixMapping : LegalModel.EnumerationMapping art42p1PrefixModel :=
  art42p1PrefixModel.mapSingleExplicit "合伙人的自有财产不足清偿其与合伙企业无关的债务的" [.art42p1OwnAssetsPrefix]

@[legal_model] def art42p1ProfitModel : LegalModel (List PersonalEnforcementNormClause) :=
  (recourseText.atPosition 42 "1"
    "该合伙人可以以其从合伙企业中分取的收益用于清偿").literalModel
    "合伙人可以以其从合伙企业中分取的收益用于清偿无关个人债务。"
    "仅核对第42条第1款前项路径。"
    [.art42p1ProfitRecourse]

@[legal_model] def art42p1ProfitMapping : LegalModel.EnumerationMapping art42p1ProfitModel :=
  art42p1ProfitModel.mapSingleExplicit "该合伙人可以以其从合伙企业中分取的收益用于清偿" [.art42p1ProfitRecourse]

@[norm_projection] def art42p1ProfitProjection : LegalModel.EnumerationProjection art42p1ProfitModel :=
  art42p1ProfitMapping.statement .permission "合伙人"
    (decode := art42p1ProfitMapping.decodeExact
      "以其从合伙企业中分取的收益用于清偿"
      "该合伙人可以以其从合伙企业中分取的收益用于清偿")
    (prerequisites := ["合伙人的自有财产不足清偿其与合伙企业无关的债务"])

@[legal_model] def art42p1ExecModel : LegalModel (List PersonalEnforcementNormClause) :=
  (recourseText.atPosition 42 "1"
    "债权人也可以依法请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿。").literalModel
    "债权人也可以依法请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿。"
    "仅核对第42条第1款后项路径。"
    [.art42p1CourtExecutionRight]

@[legal_model] def art42p1ExecMapping : LegalModel.EnumerationMapping art42p1ExecModel :=
  art42p1ExecModel.mapSingleExplicit "债权人也可以依法请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿" [.art42p1CourtExecutionRight]

@[norm_projection] def art42p1ExecProjection : LegalModel.EnumerationProjection art42p1ExecModel :=
  art42p1ExecMapping.statement .right "债权人"
    (decode := art42p1ExecMapping.decodeExact
      "请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿"
      "债权人也可以依法请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿")
    (prerequisites := ["合伙人的自有财产不足清偿其与合伙企业无关的债务"])

@[legal_model] def art42p2NotifyModel : LegalModel (List PersonalEnforcementNormClause) :=
  (executionText.atPosition 42 "2"
    "人民法院强制执行合伙人的财产份额时，应当通知全体合伙人").literalModel
    "人民法院强制执行合伙人财产份额时应当通知全体合伙人。"
    "仅核对第42条第2款首句。"
    [.art42p2NotifyAll]

@[legal_model] def art42p2NotifyMapping : LegalModel.EnumerationMapping art42p2NotifyModel :=
  art42p2NotifyModel.mapSingleExplicit "人民法院强制执行合伙人的财产份额时，应当通知全体合伙人" [.art42p2NotifyAll]

@[norm_projection] def art42p2NotifyProjection : LegalModel.EnumerationProjection art42p2NotifyModel :=
  art42p2NotifyMapping.statement .duty "人民法院"
    (decode := art42p2NotifyMapping.decodeExact
      "通知全体合伙人"
      "人民法院强制执行合伙人的财产份额时，应当通知全体合伙人")
    (prerequisites := ["人民法院强制执行合伙人的财产份额"])

@[legal_model] def art42p2PriorityModel : LegalModel (List PersonalEnforcementNormClause) :=
  (executionText.atPosition 42 "2"
    "其他合伙人有优先购买权").literalModel
    "强制执行合伙人财产份额时其他合伙人有优先购买权。"
    "仅核对第42条第2款中句。"
    [.art42p2PriorityPurchase]

@[legal_model] def art42p2PriorityMapping : LegalModel.EnumerationMapping art42p2PriorityModel :=
  art42p2PriorityModel.mapSingleExplicit "其他合伙人有优先购买权" [.art42p2PriorityPurchase]

@[norm_projection] def art42p2PriorityProjection : LegalModel.EnumerationProjection art42p2PriorityModel :=
  art42p2PriorityMapping.statement .right "其他合伙人"
    (decode := art42p2PriorityMapping.decodeExact
      "优先购买权"
      "其他合伙人有优先购买权")
    (prerequisites := ["人民法院强制执行合伙人的财产份额"])

@[legal_model] def art42p2SettleModel : LegalModel (List PersonalEnforcementNormClause) :=
  (executionText.atPosition 42 "2"
    "其他合伙人未购买，又不同意将该财产份额转让给他人的，依照本法第五十一条的规定为该合伙人办理退伙结算，或者办理削减该合伙人相应财产份额的结算。").literalModel
    "其他合伙人未购买且不同意外转的，依第51条办理退伙结算或削减相应财产份额结算。"
    "仅核对第42条第2款后句。"
    [.art42p2SettleOrReduce]

@[legal_model] def art42p2SettleMapping : LegalModel.EnumerationMapping art42p2SettleModel :=
  art42p2SettleModel.mapSingleExplicit "其他合伙人未购买，又不同意将该财产份额转让给他人的，依照本法第五十一条的规定为该合伙人办理退伙结算，或者办理削减该合伙人相应财产份额的结算"
  [.art42p2SettleOrReduce]

@[norm_projection] def art42p2SettleProjection : LegalModel.EnumerationProjection art42p2SettleModel :=
  art42p2SettleMapping.statement .procedure "合伙企业"
    (decode := art42p2SettleMapping.decodeExact
      "依照本法第五十一条的规定为该合伙人办理退伙结算，或者办理削减该合伙人相应财产份额的结算"
      "其他合伙人未购买，又不同意将该财产份额转让给他人的，依照本法第五十一条的规定为该合伙人办理退伙结算，或者办理削减该合伙人相应财产份额的结算")
    (prerequisites := ["其他合伙人未购买，又不同意将该财产份额转让给他人"])

@[legal_model] def art48p1IntroModel : LegalModel (List PersonalEnforcementNormClause) :=
  (entireText.atPosition 48 "1"
    "合伙人有下列情形之一的，当然退伙：").literalModel
    "第48条第1款统领句规定具备所列情形之一即当然退伙。"
    "仅核对第48条第1款统领句。"
    [.art48p1Intro]

@[legal_model] def art48p1IntroMapping : LegalModel.EnumerationMapping art48p1IntroModel :=
  art48p1IntroModel.mapSingleExplicit "合伙人有下列情形之一的，当然退伙" [.art48p1Intro]

@[norm_projection] def art48p1IntroProjection : LegalModel.EnumerationProjection art48p1IntroModel :=
  art48p1IntroMapping.statement .effect "合伙人"
    (decode := art48p1IntroMapping.decodeExact
      "当然退伙"
      "合伙人有下列情形之一的，当然退伙")
    (prerequisites := ["有下列情形之一：作为合伙人的自然人死亡或者被依法宣告死亡；个人丧失偿债能力；作为合伙人的法人或者其他组织依法被吊销营业执照、责令关闭、撤销，或者被宣告破产；法律规定或者合伙协议约定合伙人必须具有相关资格而丧失该资格；合伙人在合伙企业中的全部财产份额被人民法院强制执行"])

@[legal_model] def art48p1ItemsModel : LegalModel (List PersonalEnforcementNormClause) :=
  LegalModel.literal
    (entireText.atPosition 48 "1"
      "合伙人有下列情形之一的，当然退伙：\n（一）作为合伙人的自然人死亡或者被依法宣告死亡；\n（二）个人丧失偿债能力；\n（三）作为合伙人的法人或者其他组织依法被吊销营业执照、责令关闭、撤销，或者被宣告破产；\n（四）法律规定或者合伙协议约定合伙人必须具有相关资格而丧失该资格；\n（五）合伙人在合伙企业中的全部财产份额被人民法院强制执行。")
    "第48条第1款列明五项当然退伙法定情形。"
    "逐项覆盖第48条第1款第1项至第5项全部实质原文。"
    [.art48p1Item1, .art48p1Item2, .art48p1Item3, .art48p1Item4, .art48p1Item5]
    (supporting := [
      .related (entireText.atPosition 48 "1.1" "（一）作为合伙人的自然人死亡或者被依法宣告死亡；") "第48条第1款第1项",
      .related inabilityText "第48条第1款第2项",
      .related (entireText.atPosition 48 "1.3" "（三）作为合伙人的法人或者其他组织依法被吊销营业执照、责令关闭、撤销，或者被宣告破产；") "第48条第1款第3项",
      .related (entireText.atPosition 48 "1.4" "（四）法律规定或者合伙协议约定合伙人必须具有相关资格而丧失该资格；") "第48条第1款第4项",
      .related entireText "第48条第1款第5项"])

@[legal_model] def art48p1ItemsMapping : LegalModel.EnumerationMapping art48p1ItemsModel :=
  art48p1ItemsModel.mapAtoms [
    ("作为合伙人的自然人死亡或者被依法宣告死亡", .art48p1Item1),
    ("个人丧失偿债能力", .art48p1Item2),
    ("作为合伙人的法人或者其他组织依法被吊销营业执照、责令关闭、撤销，或者被宣告破产", .art48p1Item3),
    ("法律规定或者合伙协议约定合伙人必须具有相关资格而丧失该资格", .art48p1Item4),
    ("合伙人在合伙企业中的全部财产份额被人民法院强制执行", .art48p1Item5)]

@[legal_model] def art48p2ConvertModel : LegalModel (List PersonalEnforcementNormClause) :=
  (entireText.atPosition 48 "2"
    "合伙人被依法认定为无民事行为能力人或者限制民事行为能力人的，经其他合伙人一致同意，可以依法转为有限合伙人，普通合伙企业依法转为有限合伙企业。").literalModel
    "合伙人被认定为无或限制民事行为能力人的，经其他合伙人一致同意可转为有限合伙人且企业转为有限合伙企业。"
    "仅核对第48条第2款前句。"
    [.art48p2ConvertLimited]

@[legal_model] def art48p2ConvertMapping : LegalModel.EnumerationMapping art48p2ConvertModel :=
  art48p2ConvertModel.mapSingleExplicit "合伙人被依法认定为无民事行为能力人或者限制民事行为能力人的，经其他合伙人一致同意，可以依法转为有限合伙人，普通合伙企业依法转为有限合伙企业"
  [.art48p2ConvertLimited]

@[norm_projection] def art48p2ConvertProjection : LegalModel.EnumerationProjection art48p2ConvertModel :=
  art48p2ConvertMapping.statement .permission "合伙人"
    (decode := art48p2ConvertMapping.decodeExact
      "依法转为有限合伙人，普通合伙企业依法转为有限合伙企业"
      "合伙人被依法认定为无民事行为能力人或者限制民事行为能力人的，经其他合伙人一致同意，可以依法转为有限合伙人，普通合伙企业依法转为有限合伙企业")
    (prerequisites := ["合伙人被依法认定为无民事行为能力人或者限制民事行为能力人", "经其他合伙人一致同意"])

@[legal_model] def art48p2ExitModel : LegalModel (List PersonalEnforcementNormClause) :=
  (entireText.atPosition 48 "2"
    "其他合伙人未能一致同意的，该无民事行为能力或者限制民事行为能力的合伙人退伙。").literalModel
    "其他合伙人未能一致同意的，该无或限制民事行为能力合伙人退伙。"
    "仅核对第48条第2款后句。"
    [.art48p2ExitIfNotUnanimous]

@[legal_model] def art48p2ExitMapping : LegalModel.EnumerationMapping art48p2ExitModel :=
  art48p2ExitModel.mapSingleExplicit "其他合伙人未能一致同意的，该无民事行为能力或者限制民事行为能力的合伙人退伙" [.art48p2ExitIfNotUnanimous]

@[norm_projection] def art48p2ExitProjection : LegalModel.EnumerationProjection art48p2ExitModel :=
  art48p2ExitMapping.statement .effect "无民事行为能力或者限制民事行为能力的合伙人"
    (decode := art48p2ExitMapping.decodeExact
      "退伙"
      "其他合伙人未能一致同意的，该无民事行为能力或者限制民事行为能力的合伙人退伙")
    (prerequisites := ["其他合伙人未能一致同意"])

@[legal_model] def art48p3Model : LegalModel (List PersonalEnforcementNormClause) :=
  (entireText.atPosition 48 "3"
    "退伙事由实际发生之日为退伙生效日。").literalModel
    "退伙事由实际发生之日为退伙生效日。"
    "仅核对第48条第3款。"
    [.art48p3EffectiveDate]

@[legal_model] def art48p3Mapping : LegalModel.EnumerationMapping art48p3Model :=
  art48p3Model.mapSingleExplicit "退伙事由实际发生之日为退伙生效日" [.art48p3EffectiveDate]

@[norm_projection] def art48p3Projection : LegalModel.EnumerationProjection art48p3Model :=
  art48p3Mapping.statement .effect "退伙人"
    (decode := art48p3Mapping.decodeExact
      "退伙生效日为退伙事由实际发生之日"
      "退伙事由实际发生之日为退伙生效日")
    (prerequisites := ["退伙事由实际发生"])
    (proceduralTiming := some "退伙事由实际发生之日")

@[legal_model] def art74p1PrefixModel : LegalModel (List PersonalEnforcementNormClause) :=
  (limitedRecourseText.atPosition 74 "1"
    "有限合伙人的自有财产不足清偿其与合伙企业无关的债务的，").literalModel
    "第74条第1款前提条件为有限合伙人自有财产不足清偿与合伙企业无关的债务。"
    "覆盖第74条第1款前提分句（上游抽取未收入引文但原文具备实质前提条件）。"
    [.art74p1OwnAssetsPrefix]

@[legal_model] def art74p1PrefixMapping : LegalModel.EnumerationMapping art74p1PrefixModel :=
  art74p1PrefixModel.mapSingleExplicit "有限合伙人的自有财产不足清偿其与合伙企业无关的债务的" [.art74p1OwnAssetsPrefix]

@[legal_model] def art74p1ProfitModel : LegalModel (List PersonalEnforcementNormClause) :=
  (limitedRecourseText.atPosition 74 "1"
    "该合伙人可以以其从有限合伙企业中分取的收益用于清偿").literalModel
    "有限合伙人可以以其从有限合伙企业中分取的收益用于清偿无关个人债务。"
    "仅核对第74条第1款前项路径。"
    [.art74p1ProfitRecourse]

@[legal_model] def art74p1ProfitMapping : LegalModel.EnumerationMapping art74p1ProfitModel :=
  art74p1ProfitModel.mapSingleExplicit "该合伙人可以以其从有限合伙企业中分取的收益用于清偿" [.art74p1ProfitRecourse]

@[norm_projection] def art74p1ProfitProjection : LegalModel.EnumerationProjection art74p1ProfitModel :=
  art74p1ProfitMapping.statement .permission "有限合伙人"
    (decode := art74p1ProfitMapping.decodeExact
      "以其从有限合伙企业中分取的收益用于清偿"
      "该合伙人可以以其从有限合伙企业中分取的收益用于清偿")
    (prerequisites := ["有限合伙人的自有财产不足清偿其与合伙企业无关的债务"])

@[legal_model] def art74p1ExecModel : LegalModel (List PersonalEnforcementNormClause) :=
  (limitedRecourseText.atPosition 74 "1"
    "债权人也可以依法请求人民法院强制执行该合伙人在有限合伙企业中的财产份额用于清偿。").literalModel
    "债权人也可以依法请求人民法院强制执行该有限合伙人在有限合伙企业中的财产份额用于清偿。"
    "仅核对第74条第1款后项路径。"
    [.art74p1CourtExecutionRight]

@[legal_model] def art74p1ExecMapping : LegalModel.EnumerationMapping art74p1ExecModel :=
  art74p1ExecModel.mapSingleExplicit "债权人也可以依法请求人民法院强制执行该合伙人在有限合伙企业中的财产份额用于清偿" [.art74p1CourtExecutionRight]

@[norm_projection] def art74p1ExecProjection : LegalModel.EnumerationProjection art74p1ExecModel :=
  art74p1ExecMapping.statement .right "债权人"
    (decode := art74p1ExecMapping.decodeExact
      "依法请求人民法院强制执行该合伙人在有限合伙企业中的财产份额用于清偿"
      "债权人也可以依法请求人民法院强制执行该合伙人在有限合伙企业中的财产份额用于清偿")
    (prerequisites := ["有限合伙人的自有财产不足清偿其与合伙企业无关的债务"])

@[legal_model] def art74p2NotifyModel : LegalModel (List PersonalEnforcementNormClause) :=
  (limitedExecutionText.atPosition 74 "2"
    "人民法院强制执行有限合伙人的财产份额时，应当通知全体合伙人。").literalModel
    "人民法院强制执行有限合伙人财产份额时应当通知全体合伙人。"
    "仅核对第74条第2款前句。"
    [.art74p2NotifyAll]

@[legal_model] def art74p2NotifyMapping : LegalModel.EnumerationMapping art74p2NotifyModel :=
  art74p2NotifyModel.mapSingleExplicit "人民法院强制执行有限合伙人的财产份额时，应当通知全体合伙人" [.art74p2NotifyAll]

@[norm_projection] def art74p2NotifyProjection : LegalModel.EnumerationProjection art74p2NotifyModel :=
  art74p2NotifyMapping.statement .duty "人民法院"
    (decode := art74p2NotifyMapping.decodeExact
      "通知全体合伙人"
      "人民法院强制执行有限合伙人的财产份额时，应当通知全体合伙人")
    (prerequisites := ["强制执行有限合伙人的财产份额时"])

@[legal_model] def art74p2PriorityModel : LegalModel (List PersonalEnforcementNormClause) :=
  (limitedExecutionText.atPosition 74 "2"
    "在同等条件下，其他合伙人有优先购买权。").literalModel
    "在同等条件下其他合伙人有优先购买权。"
    "仅核对第74条第2款后句。"
    [.art74p2PriorityPurchase]

@[legal_model] def art74p2PriorityMapping : LegalModel.EnumerationMapping art74p2PriorityModel :=
  art74p2PriorityModel.mapSingleExplicit "在同等条件下，其他合伙人有优先购买权" [.art74p2PriorityPurchase]

@[norm_projection] def art74p2PriorityProjection : LegalModel.EnumerationProjection art74p2PriorityModel :=
  art74p2PriorityMapping.statement .right "其他合伙人"
    (decode := art74p2PriorityMapping.decodeExact
      "优先购买权"
      "在同等条件下，其他合伙人有优先购买权")
    (prerequisites := ["人民法院强制执行有限合伙人的财产份额时"])
    (proceduralTiming := some "在同等条件下")

@[legal_model] def art78p1Model : LegalModel (List PersonalEnforcementNormClause) :=
  limitedExitText.literalModel
    "有限合伙人有第48条第1款第1项、第3项至第5项情形之一的，当然退伙。"
    "仅核对第78条第1款。"
    [.art78p1LimitedAutomaticExit]

@[legal_model] def art78p1Mapping : LegalModel.EnumerationMapping art78p1Model :=
  art78p1Model.mapSingleExplicit "有限合伙人有本法第四十八条第一款第一项、第三项至第五项所列情形之一的，当然退伙" [.art78p1LimitedAutomaticExit]

@[norm_projection] def art78p1Projection : LegalModel.EnumerationProjection art78p1Model :=
  art78p1Mapping.statement .effect "有限合伙人"
    (decode := art78p1Mapping.decodeExact
      "当然退伙"
      "有限合伙人有本法第四十八条第一款第一项、第三项至第五项所列情形之一的，当然退伙")
    (prerequisites := ["有本法第四十八条第一款第一项、第三项至第五项所列情形之一"])

end CnLaw.Semantics.Partnership.PersonalEnforcement
