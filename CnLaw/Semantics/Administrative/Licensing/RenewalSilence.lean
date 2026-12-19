import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 《行政许可法》第 50 条第 2 款与第 70 条第（一）项：视为准予延续与注销的衔接

《中华人民共和国行政许可法》（2019-04-23 修正施行），全国骨架 `cn_04_043`。

第 50 条第 2 款：「行政机关应当根据被许可人的申请，在该行政许可有效期届满前作出是否准予延续的决定；
**逾期未作决定的，视为准予延续**。」
第 70 条第（一）项：「行政许可有效期届满未延续的」，行政机关应当办理注销手续。

本模块把这两条接起来，核验三件事：

1. 第 50 条第 2 款的三个出口（届满前准予、届满前不予、逾期未决）互斥且穷尽，逾期未决即视为准予延续；
2. 视为准予延续之后，许可不再属于第 70 条第（一）项的「届满未延续」，注销条件不成立；
3. 视为准予延续的效力期间条文未写。按「延续」的字面（原许可剩余期限）与按「原有效期长度重新计算」
   两种读法，在同一逾期日给出不同的届满日，属解释空白候选，不作定性。

边界：
- 不判断个案是否应当准予延续，不判断申请是否在届满 30 日前提出（第 50 条第 1 款另见 `e9757eca06f3` 的既有证明）；
- 不判断「法律、法规、规章另有规定」的特别规则；
- 不判断视为准予延续是否需要换发证件、是否影响第 8 条的补偿，以及第 70 条其余五项事由。
-/

namespace CnLaw.Semantics.LicensingRenewalSilence

open CnLaw CnLaw.Interpretation

@[legal_source] def art50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 50, "1"⟩
  quotation := "被许可人需要延续依法取得的行政许可的有效期的，应当在该行政许可有效期届满三十日前向作出行政许可决定的行政机关提出申请。但是，法律、法规、规章另有规定的，依照其规定。"

@[legal_source] def art50p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 50, "2"⟩
  quotation := "行政机关应当根据被许可人的申请，在该行政许可有效期届满前作出是否准予延续的决定；逾期未作决定的，视为准予延续。"

@[legal_source] def art70p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_043", "2019-04-23", ArticleId.ordinary 70, "1.1"⟩
  quotation := "（一）行政许可有效期届满未延续的；"

/-! ## 一、第 50 条第 2 款的拟制 -/

/-- 届满前对延续申请的处理。`decided` 区分是否已经作出决定，`granted` 只在已决定时有意义。 -/
@[legal_model] structure Decision where
  decided : Bool
  granted : Bool
  deriving DecidableEq, Repr

/-- 「逾期未作决定的，视为准予延续」：未决定与明示准予同效，明示不予不同效。 -/
@[legal_model] def deemedGranted (d : Decision) : Bool :=
  !d.decided || d.granted

@[legal_model] def art50p2Model : LegalModel (Decision → Bool) :=
  ⟨{ source := art50p2
     methods := [.literal]
     conclusion := "逾期未作决定与明示准予延续都使许可延续；明示不予延续不延续。"
     scopeNote := "只核对该款的拟制效果，不判断逾期未决是否另生程序责任。"
     externalFacts := ["届满前是否作出决定及决定内容。"] },
   deemedGranted⟩

/-- 拟制的充要条件：未决定或明示准予。防误报；不作为缺陷入库；待法学复核。 -/
theorem deemed_iff (d : Decision) :
    deemedGranted d = true ↔ d.decided = false ∨ d.granted = true := by
  unfold deemedGranted
  cases h : d.decided <;> cases g : d.granted <;> simp

/-! ## 二、与第 70 条第（一）项的衔接 -/

/-- 第 70 条第（一）项的注销条件：有效期届满且未延续。 -/
@[legal_model] def cancellationDue (expired : Bool) (continued : Bool) : Bool :=
  expired && !continued

@[legal_model] def art70p1Model : LegalModel (Bool → Bool → Bool) :=
  ⟨{ source := art70p1
     methods := [.literal]
     conclusion := "注销以「有效期届满」与「未延续」两个条件同时成立为前提。"
     scopeNote := "只核对第（一）项的两个条件，不涵盖第 70 条其余五项事由。"
     externalFacts := ["有效期是否届满、是否已经延续。"] },
   cancellationDue⟩

/-- 视为准予延续后，第 70 条第（一）项的注销条件不成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem deemed_grant_blocks_cancellation (expired granted : Bool) :
    cancellationDue expired (deemedGranted ⟨false, granted⟩) = false := by
  simp [cancellationDue, deemedGranted]

/-- 明示不予延续且已届满时，注销条件成立。防误报；不作为缺陷入库；待法学复核。 -/
theorem refusal_triggers_cancellation :
    cancellationDue true (deemedGranted ⟨true, false⟩) = true := by
  decide

/-- 全称核对：已届满时，只有「已决定且不予延续」才落入第 70 条第（一）项。
防误报；不作为缺陷入库；待法学复核。 -/
theorem cancellation_iff_refused (d : Decision) :
    cancellationDue true (deemedGranted d) = true ↔ d.decided = true ∧ d.granted = false := by
  unfold cancellationDue deemedGranted
  cases h : d.decided <;> cases g : d.granted <;> simp

/-! ## 三、视为准予延续的期间：条文未写 -/

/-- 剩余期限口径：原许可已经过去 `used` 日，剩余 `length - used` 日。 -/
@[legal_model] def continuedExpiryRemainder (original : Nat) (length used : Nat) : Nat :=
  original + (length - used)

/-- 原期长度口径：不论已经过去多少日，按原有效期长度重新计算。 -/
@[legal_model] def continuedExpiryFullTerm (original : Nat) (length _used : Nat) : Nat :=
  original + length

/-- 已用去正数日数时，两种口径给出不同届满日。防误报；不作为缺陷入库；待法学复核。 -/
theorem period_readings_disagree (original length used : Nat)
    (hUsed : 0 < used) (hLen : used < length) :
    continuedExpiryRemainder original length used <
      continuedExpiryFullTerm original length used := by
  unfold continuedExpiryRemainder continuedExpiryFullTerm
  omega

/-- 具体算例：原届满日 100、原期 30 日、已用 20 日，剩余口径给 110，全期口径给 130。
防误报；不作为缺陷入库；待法学复核。 -/
theorem period_readings_witness :
    continuedExpiryRemainder 100 30 20 = 110 ∧ continuedExpiryFullTerm 100 30 20 = 130 := by
  decide

/-- 适用域上两读法给出相反结果。防误报；不作为缺陷入库；待法学复核。 -/
theorem period_readings_disagree_on_used :
    DisagreeOn (fun p : Nat × Nat × Nat => 0 < p.2.2 ∧ p.2.2 < p.2.1)
      (fun p => continuedExpiryRemainder p.1 p.2.1 p.2.2 = 110)
      (fun p => continuedExpiryFullTerm p.1 p.2.1 p.2.2 = 110) := by
  refine ⟨⟨100, 30, 20⟩, ⟨by decide, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩

/-! ## 四、并列解释候选（均不进入现行规则集） -/

@[legal_model] def remainderCandidate : Candidate (Nat × Nat × Nat) where
  id := "licensing-50-renewal-remainder"
  provisionId := "cn_04_043#art50p2"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国行政许可法第 50 条第 2 款"
             effectiveDate := some 20190423
             scopeNote := "按「延续」的字面，把原剩余期限接续。" }
  status := .unverified
  applies := fun p => 0 < p.2.2
  holds := fun p => continuedExpiryRemainder p.1 p.2.1 p.2.2 = 110

@[legal_model] def fullTermCandidate : Candidate (Nat × Nat × Nat) where
  id := "licensing-50-renewal-full-term"
  provisionId := "cn_04_043#art50p2"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "按原有效期长度重新计算延续期间的待复核假设"
             effectiveDate := some 20190423
             scopeNote := "条文未写期间计算规则，此读法属体系解释候选。" }
  status := .unverified
  applies := fun p => 0 < p.2.2
  holds := fun p => continuedExpiryFullTerm p.1 p.2.1 p.2.2 = 110

@[legal_model] def periodCandidates (_ : Unit) : List (Candidate (Nat × Nat × Nat)) :=
  [remainderCandidate, fullTermCandidate]

@[legal_model] def periodCandidatesModel :
    LegalModel (Unit → List (Candidate (Nat × Nat × Nat))) :=
  ⟨{ source := art50p2
     methods := [.literal, .systematic]
     conclusion := "就视为准予延续后的期间计算并列两项候选，二者在已用去正数日数时给出不同届满日。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["原届满日、原有效期长度、已用去日数。"] },
   periodCandidates⟩

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem period_candidates_pending :
    (periodCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    remainderCandidate.isCurrent = false ∧ fullTermCandidate.isCurrent = false := by
  simp [periodCandidatesModel, periodCandidates, remainderCandidate, fullTermCandidate,
    Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.LicensingRenewalSilence
