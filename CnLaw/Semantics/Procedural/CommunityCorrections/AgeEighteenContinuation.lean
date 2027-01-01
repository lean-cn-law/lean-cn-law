import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十八条：在矫正期间年满十八周岁继续按未成年人规定执行

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十八条：

未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

本条的义务取决于当事人的未成年社区矫正对象身份及其在矫正期间满十八周岁的事件。
是否继续按未成年人规定执行另作核验。当前周岁数只用于算术比较，不代替上述事实。

本模块不认定立法缺陷。上述认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation

open CnLaw CnLaw.Organization

/-! ## 一、继续适用未成年人规定的义务 -/

@[legal_model] structure AgeEighteenContinuationFacts where
  /-- 满十八周岁前是否已为未成年社区矫正对象。 -/
  minorUnderCorrection : FactStatus
  /-- 达到十八周岁的事件是否发生在所核社区矫正期间。 -/
  agedEighteenDuringCorrection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Continuation :
    LegalModel (AgeEighteenContinuationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 58 "1"
       "未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。"
     methods := [.literal]
     conclusion := "未成年社区矫正对象在矫正期间满十八周岁时，应当继续按未成年人社区矫正有关规定执行。任一前提被否定，本条不触发该义务。"
     scopeNote := "核对达到十八周岁的事件与矫正期间的关系。实际执行情况不影响本条义务是否发生。"
     externalFacts := ["未成年社区矫正对象身份、满十八周岁的时间及其与本次矫正期间的关系。"] },
   fun f => f.minorUnderCorrection.and f.agedEighteenDuringCorrection⟩

theorem art58_continuation_iff (f : AgeEighteenContinuationFacts) :
    art58Continuation.expected f = .established ↔
      f.minorUnderCorrection = .established ∧ f.agedEighteenDuringCorrection = .established := by
  unfold art58Continuation
  simp only [FactStatus.and_eq_established_iff]

theorem art58_continuation_negated_iff (f : AgeEighteenContinuationFacts) :
    art58Continuation.expected f = .negated ↔
      f.minorUnderCorrection = .negated ∨ f.agedEighteenDuringCorrection = .negated := by
  unfold art58Continuation
  simp only [FactStatus.and_eq_negated_iff]

theorem art58_continuation_edges :
    art58Continuation.expected ⟨.established, .established⟩ = .established ∧
    art58Continuation.expected ⟨.negated, .negated⟩ = .negated ∧
    art58Continuation.expected ⟨.negated, .established⟩ = .negated ∧
    art58Continuation.expected ⟨.established, .negated⟩ = .negated ∧
    art58Continuation.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art58Continuation.expected ⟨.undetermined, .established⟩ = .undetermined := by decide

/-! ## 二、分别核验履行和违反 -/

@[legal_model] structure ContinuationPerformanceFacts where
  trigger : AgeEighteenContinuationFacts
  /-- 是否实际继续按照未成年人社区矫正有关规定执行。 -/
  continuesApplyingMinorRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Performance :
    LegalModel (ContinuationPerformanceFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 58 "1"
       "未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。"
     methods := [.literal]
     conclusion := "本条义务已发生且实际继续适用时确认履行，义务已发生而明确未继续适用时确认违反。"
     scopeNote := "依次输出履行、违反。义务被排除时两项都不成立，不能据此推断机构实际采取了何种措施。证据不足不等于拒绝履行。"
     externalFacts := ["本条义务的两项前提，以及是否实际继续适用未成年人规定。"] },
   fun f =>
     let duty := art58Continuation.expected f.trigger
     (duty.and f.continuesApplyingMinorRules, duty.and f.continuesApplyingMinorRules.not)⟩

theorem art58_performance_iff (f : ContinuationPerformanceFacts) :
    ((art58Performance.expected f).1 = .established ↔
      art58Continuation.expected f.trigger = .established ∧ f.continuesApplyingMinorRules = .established) ∧
    ((art58Performance.expected f).2 = .established ↔
      art58Continuation.expected f.trigger = .established ∧ f.continuesApplyingMinorRules = .negated) := by
  unfold art58Performance
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_self]

theorem art58_performance_negated_iff (f : ContinuationPerformanceFacts) :
    ((art58Performance.expected f).1 = .negated ↔
      art58Continuation.expected f.trigger = .negated ∨ f.continuesApplyingMinorRules = .negated) ∧
    ((art58Performance.expected f).2 = .negated ↔
      art58Continuation.expected f.trigger = .negated ∨ f.continuesApplyingMinorRules = .established) := by
  unfold art58Performance
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, and_self]

theorem art58_performance_edges :
    art58Performance.expected ⟨⟨.established, .established⟩, .established⟩ = (.established, .negated) ∧
    art58Performance.expected ⟨⟨.established, .established⟩, .negated⟩ = (.negated, .established) ∧
    art58Performance.expected ⟨⟨.established, .established⟩, .undetermined⟩ = (.undetermined, .undetermined) ∧
    art58Performance.expected ⟨⟨.established, .negated⟩, .negated⟩ = (.negated, .negated) ∧
    art58Performance.expected ⟨⟨.established, .undetermined⟩, .undetermined⟩ = (.undetermined, .undetermined) ∧
    art58Performance.expected ⟨⟨.undetermined, .negated⟩, .established⟩ = (.negated, .negated) := by decide

/-! ## 三、年龄比较仅作辅助 -/

@[legal_auxiliary "整数周岁比较不能单独回答满十八周岁的事件是否发生在矫正期间"]
def art58EighteenAgeThreshold (ageInFullYears : Nat) : Bool := decide (18 ≤ ageInFullYears)

@[legal_auxiliary "刻画周岁数的算术比较，不单独登记为条文覆盖"]
theorem art58_eighteen_age_threshold_iff (age : Nat) :
    art58EighteenAgeThreshold age = true ↔ 18 ≤ age := by
  simp [art58EighteenAgeThreshold]

@[legal_auxiliary "核对阈值两侧的整数算例"]
theorem art58_eighteen_age_threshold_edges :
    art58EighteenAgeThreshold 17 = false ∧ art58EighteenAgeThreshold 18 = true ∧
    art58EighteenAgeThreshold 25 = true := by decide

example :
    (art58Continuation.reading.source.provision.article.base,
     art58Continuation.reading.source.provision.paragraph) = (58, "1") ∧
    (art58Performance.reading.source.provision.article.base,
     art58Performance.reading.source.provision.paragraph) = (58, "1") := by decide

end CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation
