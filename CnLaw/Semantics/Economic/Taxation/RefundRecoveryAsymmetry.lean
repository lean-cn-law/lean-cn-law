import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 《税收征收管理法》第 51、52 条：多缴退税与少缴追征的金钱后果不对称

《中华人民共和国税收征收管理法》（2015-04-24 修正），全国骨架 `cn_05_012`。

- 第 51 条：纳税人超过应纳税额缴纳的税款，**税务机关发现后应当立即退还**；纳税人自结算缴纳税款之日起
  三年内发现的，可以要求退还多缴的税款**并加算银行同期存款利息**。
- 第 52 条第 1 款：因**税务机关的责任**致使未缴或者少缴税款的，三年内可以要求补缴，**但是不得加收滞纳金**。
- 第 52 条第 2 款：因纳税人计算错误等失误的，三年内可以追征税款、**滞纳金**；特殊情况延长到五年。
- 第 52 条第 3 款：偷税、抗税、骗税的，追征税款、滞纳金不受前款期限限制。
- 第 32 条：滞纳金按日加收滞纳税款**万分之五**。
- 《税收征收管理法实施细则》第 83 条：第 52 条的补缴和追征期限，自应缴未缴或者少缴税款之日起计算。
- 《税收征收管理法实施细则》第 78 条第 3 款：退税利息按办理退税手续当天中国人民银行规定的**活期存款利率**计算。

本模块核验三处不对称，均只做文本与算术核对，不判断制度设计是否合理：

1. **发现主体不同，退税的利息后果不同**：税务机关自己发现多缴时只退还本金，纳税人在三年内发现时才加算利息；
   而少缴方向无论谁发现，只要失误在纳税人，滞纳金都从应缴之日起算。
2. **利率不同**：退税按活期存款利率，追征按日万分之五。同一笔税款、同样天数，后者远大于前者。
3. **期限起算点不同**：退税请求期自纳税人「发现」之日起算，追征期自「应缴未缴或者少缴税款之日」起算。
   同一笔税款，发现越晚，退税窗口越靠后，而追征窗口不随发现日移动。

边界：不判断个案属于哪一类失误，不判断活期存款利率的具体取值，不判断第 51 条「税务机关发现」是否另生利息义务，
也不判断不对称是否属于立法有意设计。金额以整数分计，利率以「万分之一/日」为整数单位，不使用浮点。
-/

namespace CnLaw.Semantics.TaxRefundRecoveryAsymmetry

open CnLaw CnLaw.Interpretation

@[legal_source] def art51 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", ArticleId.ordinary 51, "1"⟩
  quotation := "纳税人超过应纳税额缴纳的税款，税务机关发现后应当立即退还；纳税人自结算缴纳税款之日起三年内发现的，可以向税务机关要求退还多缴的税款并加算银行同期存款利息，税务机关及时查实后应当立即退还；涉及从国库中退库的，依照法律、行政法规有关国库管理的规定退还。"

@[legal_source] def art52p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", ArticleId.ordinary 52, "1"⟩
  quotation := "因税务机关的责任，致使纳税人、扣缴义务人未缴或者少缴税款的，税务机关在三年内可以要求纳税人、扣缴义务人补缴税款，但是不得加收滞纳金。"

@[legal_source] def art52p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", ArticleId.ordinary 52, "2"⟩
  quotation := "因纳税人、扣缴义务人计算错误等失误，未缴或者少缴税款的，税务机关在三年内可以追征税款、滞纳金；有特殊情况的，追征期可以延长到五年。"

@[legal_source] def art52p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", ArticleId.ordinary 52, "3"⟩
  quotation := "对偷税、抗税、骗税的，税务机关追征其未缴或者少缴的税款、滞纳金或者所骗取的税款，不受前款规定期限的限制。"

@[legal_source] def art32 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_012", "2015-04-24", ArticleId.ordinary 32, "1"⟩
  quotation := "纳税人未按照规定期限缴纳税款的，扣缴义务人未按照规定期限解缴税款的，税务机关除责令限期缴纳外，从滞纳税款之日起，按日加收滞纳税款万分之五的滞纳金。"

@[legal_source] def rules83 : LawSource.SourceText where
  provision := ⟨.pending "行政法规/税收征收管理法实施细则" "税收征收管理法实施细则", "2016-02-06", ArticleId.ordinary 83, "1"⟩
  quotation := "税收征管法第五十二条规定的补缴和追征税款、滞纳金的期限，自纳税人、扣缴义务人应缴未缴或者少缴税款之日起计算。"

@[legal_source] def rules78p3 : LawSource.SourceText where
  provision := ⟨.pending "行政法规/税收征收管理法实施细则" "税收征收管理法实施细则", "2016-02-06", ArticleId.ordinary 78, "3"⟩
  quotation := "退税利息按照税务机关办理退税手续当天中国人民银行规定的活期存款利率计算。"

/-! ## 一、发现主体与利息后果 -/

/-- 多缴税款由谁发现。两项都是第 51 条的原文词项。 -/
@[legal_model, legal_non_action] inductive Discoverer where
  | taxAuthority
  | taxpayer
  deriving DecidableEq, Repr

@[legal_model] def discoverers : LegalModel (List Discoverer) :=
  ⟨{ source := art51
     methods := [.literal]
     conclusion := "第 51 条只区分「税务机关发现」与「纳税人发现」两种情形。"
     scopeNote := "只登记该条出现的两种发现主体，不涵盖第三人举报等其他来源。"
     externalFacts := ["多缴税款由谁发现。"] },
   [.taxAuthority, .taxpayer]⟩

@[legal_model] def discoverersMapping : LegalModel.EnumerationMapping discoverers :=
  { entries := [("税务机关发现", [.taxAuthority]), ("纳税人", [.taxpayer])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 51 条的利息后果：只有纳税人发现才加算银行同期存款利息。 -/
@[legal_model] def refundInterestDue : Discoverer → Bool
  | .taxAuthority => false
  | .taxpayer => true

@[legal_model] def art51Model : LegalModel (Discoverer → Bool) :=
  ⟨{ source := art51
     methods := [.literal]
     conclusion := "税务机关发现多缴的，只退还本金；纳税人发现的，退还本金并加算银行同期存款利息。"
     scopeNote := "只核对该条写明的利息后果，不判断「立即退还」的期限与国库退库程序。"
     externalFacts := ["多缴税款由谁发现。"] },
   refundInterestDue⟩

/-- 利息只随纳税人发现。防误报；不作为缺陷入库；待法学复核。 -/
theorem interest_iff_taxpayer (d : Discoverer) :
    refundInterestDue d = true ↔ d = .taxpayer := by
  cases d <;> simp [refundInterestDue]

/-! ## 二、少缴一方的责任归属与滞纳金 -/

/-- 第 52 条区分的三类成因，均为原文用语。 -/
@[legal_model, legal_non_action] inductive Fault where
  | agency
  | taxpayerMistake
  | evasion
  deriving DecidableEq, Repr

@[legal_model] def faults : LegalModel (List Fault) :=
  ⟨{ source := art52p2
     methods := [.literal]
     supporting := [⟨art52p1, .relatedProvision, "第 1 款单列税务机关责任。"⟩,
       ⟨art52p3, .relatedProvision, "第 3 款单列偷税、抗税、骗税。"⟩]
     conclusion := "第 52 条区分税务机关责任、纳税人失误与偷税抗税骗税三类成因。"
     scopeNote := "只登记该条写明的三类成因，不涵盖扣缴义务人自身失误等其他情形。"
     externalFacts := ["少缴税款的成因归属。"] },
   [.agency, .taxpayerMistake, .evasion]⟩

@[legal_model] def faultsMapping : LegalModel.EnumerationMapping faults :=
  { entries := [("税务机关的责任", [.agency]), ("计算错误等失误", [.taxpayerMistake]),
      ("偷税、抗税、骗税", [.evasion])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 滞纳金是否加收：税务机关责任不加收，纳税人失误与偷税等加收。 -/
@[legal_model] def surchargeDue : Fault → Bool
  | .agency => false
  | .taxpayerMistake => true
  | .evasion => true

@[legal_model] def art52Model : LegalModel (Fault → Bool) :=
  ⟨{ source := art52p2
     methods := [.literal]
     supporting := [⟨art52p1, .relatedProvision, "第 1 款明文「不得加收滞纳金」。"⟩,
       ⟨art32, .relatedProvision, "滞纳金按日万分之五。"⟩]
     conclusion := "税务机关责任致使少缴的不加收滞纳金；纳税人失误与偷税抗税骗税的追征包含滞纳金。"
     scopeNote := "只核对滞纳金是否加收，不判断追征期与追征金额。"
     externalFacts := ["少缴税款的成因归属。"] },
   surchargeDue⟩

/-- 只有税务机关责任不加收滞纳金。防误报；不作为缺陷入库；待法学复核。 -/
theorem no_surcharge_iff_agency (f : Fault) :
    surchargeDue f = false ↔ f = .agency := by
  cases f <;> simp [surchargeDue]

/-! ## 三、同一发现主体，两个方向的后果相反 -/

/-- 税务机关自己发现时：多缴只退本金，少缴（纳税人失误）要加收滞纳金。
这是本专题的核心不对称。防误报；不作为缺陷入库；待法学复核。 -/
theorem agency_discovers_both_directions :
    refundInterestDue .taxAuthority = false ∧ surchargeDue .taxpayerMistake = true := by
  decide

/-- 对称性不成立：不存在同一成因下两个方向都加收或都不加收。防误报；不作为缺陷入库；待法学复核。 -/
theorem no_mirror_treatment :
    refundInterestDue .taxAuthority ≠ surchargeDue .taxpayerMistake := by
  decide

/-! ## 四、利率与期间的算术 -/

/-- 追征滞纳金（缩放 10000 倍的分·日）：本金 × 日数 × 5。 -/
@[legal_model] def surchargeScaled (principalFen days : Nat) : Nat :=
  principalFen * days * 5

@[legal_model] def art32Model : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := art32
     methods := [.literal]
     conclusion := "滞纳金按日万分之五计收，以万分之一分为单位即本金 × 日数 × 5。"
     scopeNote := "只核对按日万分之五的乘式，不判断滞纳起算日与是否加收。"
     externalFacts := ["滞纳税款本金（分）与滞纳日数。"] },
   surchargeScaled⟩

/-- 退税利息（缩放 10000 倍的分·日）：本金 × 日数 × 活期日利率（万分之一单位）。 -/
@[legal_model] def interestScaled (principalFen days dailyRatePerTenThousand : Nat) : Nat :=
  principalFen * days * dailyRatePerTenThousand

@[legal_model] def rules78p3Model : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := rules78p3
     methods := [.literal]
     conclusion := "退税利息按活期存款利率计算，以万分之一/日为整数单位即本金 × 日数 × 日利率。"
     scopeNote := "只给出乘式；活期存款利率的具体取值由外部核定，本模型不硬编码。"
     externalFacts := ["多缴税款本金（分）、计息日数与办理退税当天的活期日利率。"] },
   interestScaled⟩

/-- 日利率低于万分之五时，同样本金与天数下退税利息严格小于追征滞纳金。
防误报；不作为缺陷入库；待法学复核。 -/
theorem interest_below_surcharge (principalFen days dailyRate : Nat)
    (hP : 0 < principalFen) (hD : 0 < days) (hR : dailyRate < 5) :
    interestScaled principalFen days dailyRate < surchargeScaled principalFen days := by
  unfold interestScaled surchargeScaled
  have hPos : 0 < principalFen * days := Nat.mul_pos hP hD
  exact Nat.mul_lt_mul_of_pos_left hR hPos

/-- 具体算例：本金 100 万元（100,000,000 分）、滞纳 365 日、活期日利率 0.1/10000，
滞纳金 1,825,000 元，利息 3,650 元。防误报；不作为缺陷入库；待法学复核。 -/
theorem rate_witness :
    surchargeScaled 100000000 365 = 182500000000 ∧
    interestScaled 100000000 365 1 = 36500000000 := by
  decide

/-- 日利率恰为万分之五时，退税利息与追征滞纳金同额。防误报；不作为缺陷入库；待法学复核。 -/
theorem rate_equal_at_five (principalFen days : Nat) :
    surchargeScaled principalFen days = interestScaled principalFen days 5 := by
  unfold surchargeScaled interestScaled
  rw [Nat.mul_assoc]

/-! ## 五、期限起算点不同 -/

/-- 第 51 条的退税请求期自纳税人「发现」之日起算三年。 -/
@[legal_model] def refundDeadline (discoveryDay : Nat) : Nat :=
  discoveryDay + 3 * 365

@[legal_model] def art51DeadlineModel : LegalModel (Nat → Nat) :=
  ⟨{ source := art51
     methods := [.literal]
     conclusion := "纳税人发现多缴的，请求期自发现之日起三年。"
     scopeNote := "只核对起算点与三年长度，不判断实际日历末日与中断；税务机关发现分支不设请求期。"
     externalFacts := ["纳税人发现多缴的日期。"] },
   refundDeadline⟩

/-- 第 52 条的追征期自「应缴未缴或者少缴税款之日」起算三年（实施细则第 83 条）。 -/
@[legal_model] def recoveryDeadline (dueDay : Nat) : Nat :=
  dueDay + 3 * 365

@[legal_model] def rules83Model : LegalModel (Nat → Nat) :=
  ⟨{ source := rules83
     methods := [.literal]
     conclusion := "追征期与滞纳金期限自应缴未缴或者少缴税款之日起算，不随发现日移动。"
     scopeNote := "只核对起算点，不判断三年与五年的实际末日，也不判断中断与延长。"
     externalFacts := ["应缴未缴或者少缴税款之日。"] },
   recoveryDeadline⟩

/-- 发现日晚于应缴日时，退税窗口整体后移，追征窗口不动。防误报；不作为缺陷入库；待法学复核。 -/
theorem windows_offset (dueDay offset : Nat) (hOffset : 0 < offset) :
    refundDeadline (dueDay + offset) > recoveryDeadline dueDay := by
  unfold refundDeadline recoveryDeadline
  omega

/-- 具体算例：应缴日后 1,000 日才发现多缴，退税窗口比追征窗口晚 1,000 日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem window_witness :
    refundDeadline 1000 = 2095 ∧ recoveryDeadline 0 = 1095 := by
  decide

/-- 税务机关自行发现多缴时不受三年请求期约束（第 51 条对该分支只写「立即退还」）。
本模型只记录该分支不设请求期，不判断「立即」的具体天数。防误报；不作为缺陷入库；待法学复核。 -/
theorem agency_discovery_has_no_request_window (d : Discoverer) :
    (d = .taxAuthority → refundInterestDue d = false) ∧
      (d = .taxpayer → refundInterestDue d = true) := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; rw [h]; rfl

/-! ## 六、并列解释候选（均不进入现行规则集） -/

/-- 「税务机关发现」分支是否也应付利息，条文只写「立即退还」。 -/
@[legal_model] def agencyInterestCandidate : Candidate Discoverer where
  id := "tax-51-agency-discovery-interest"
  provisionId := "cn_05_012#art51"
  methods := [.purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "把「税务机关发现后应当立即退还」读作同样应付利息的待复核假设"
             effectiveDate := some 20150424
             scopeNote := "条文只在纳税人发现分支写「并加算银行同期存款利息」。" }
  status := .unverified
  applies := fun _ => true
  holds := fun d => d = .taxAuthority

@[legal_model] def literalInterestCandidate : Candidate Discoverer where
  id := "tax-51-literal-interest-branch"
  provisionId := "cn_05_012#art51"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国税收征收管理法第 51 条"
             effectiveDate := some 20150424
             scopeNote := "按原文，利息只写在纳税人发现分支。" }
  status := .unverified
  applies := fun _ => true
  holds := fun d => d = .taxpayer

@[legal_model] def interestCandidates (_ : Unit) : List (Candidate Discoverer) :=
  [agencyInterestCandidate, literalInterestCandidate]

@[legal_model] def interestCandidatesModel :
    LegalModel (Unit → List (Candidate Discoverer)) :=
  ⟨{ source := art51
     methods := [.literal, .purposive]
     conclusion := "就税务机关发现多缴是否应付利息并列两项候选，二者在同一发现主体上给出相反结果。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["多缴税款由谁发现。"] },
   interestCandidates⟩

/-- 两候选在税务机关发现时相反。防误报；不作为缺陷入库；待法学复核。 -/
theorem interest_readings_disagree :
    DisagreeOn (fun _ : Discoverer => True)
      (fun d => agencyInterestCandidate.holds d)
      (fun d => literalInterestCandidate.holds d) :=
  ⟨.taxAuthority, trivial, Or.inl ⟨rfl, fun h => by cases h⟩⟩

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem interest_candidates_pending :
    (interestCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    agencyInterestCandidate.isCurrent = false ∧ literalInterestCandidate.isCurrent = false := by
  simp [interestCandidatesModel, interestCandidates, agencyInterestCandidate,
    literalInterestCandidate, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.TaxRefundRecoveryAsymmetry
