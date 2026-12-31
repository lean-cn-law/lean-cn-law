import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十八条：在矫正期间年满十八周岁继续按未成年人规定执行

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十八条：

未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

本模块核验第58条的两组要件：
继续适用未成年人规定：在社区矫正期间年满十八周岁 ∧ 继续按照未成年人社区矫正有关规定执行 → 第58条要求成立；
年龄阈值（Nat 模型）：年龄满 18 周岁成立；不满 18 周岁否定（边界 17/18）。
“在社区矫正期间年满十八周岁”的周岁计算与“未成年人社区矫正有关规定”的具体条款，不在本模型。

本模块不认定立法缺陷。上述认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation

open CnLaw CnLaw.Organization

/-! ## 一、第58条：继续按照未成年人社区矫正有关规定执行 -/

@[legal_model] structure AgeEighteenContinuationFacts where
  /-- 未成年社区矫正对象在社区矫正期间年满十八周岁。 -/
  agedEighteenDuringCorrection : FactStatus
  /-- 继续按照未成年人社区矫正有关规定执行。 -/
  continuesApplyingMinorRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art58Continuation :
    LegalModel (AgeEighteenContinuationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 58 "1"
       "未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。"
     methods := [.literal]
     conclusion := "在社区矫正期间年满十八周岁 ∧ 继续按照未成年人社区矫正有关规定执行的，第58条要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第58条的二要件：“在社区矫正期间年满十八周岁”“继续按照未成年人社区矫正有关规定执行”的认定由外部事实或有权解释核定。"
     externalFacts := ["未成年社区矫正对象是否在社区矫正期间年满十八周岁，是否继续按照未成年人社区矫正有关规定执行。"] },
   fun f =>
     f.agedEighteenDuringCorrection.and f.continuesApplyingMinorRules⟩

theorem art58_continuation_iff (f : AgeEighteenContinuationFacts) :
    art58Continuation.expected f = .established ↔
      (f.agedEighteenDuringCorrection = .established ∧
        f.continuesApplyingMinorRules = .established) := by
  unfold art58Continuation
  simp only [FactStatus.and_eq_established_iff]

theorem art58_continuation_negated_iff (f : AgeEighteenContinuationFacts) :
    art58Continuation.expected f = .negated ↔
      (f.agedEighteenDuringCorrection = .negated ∨
        f.continuesApplyingMinorRules = .negated) := by
  unfold art58Continuation
  simp only [FactStatus.and_eq_negated_iff]

theorem art58_continuation_edges :
    art58Continuation.expected ⟨.established, .established⟩ = .established ∧
    art58Continuation.expected ⟨.negated, .established⟩ = .negated ∧
    art58Continuation.expected ⟨.established, .negated⟩ = .negated ∧
    art58Continuation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第58条：年满十八周岁的年龄阈值（Nat 模型） -/

@[legal_model] structure EighteenAgeFacts where
  /-- 年龄（周岁）。 -/
  ageInFullYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art58EighteenAgeThreshold :
    LegalModel (EighteenAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 58 "1"
       "未成年社区矫正对象在社区矫正期间年满十八周岁的"
     methods := [.literal]
     conclusion := "年龄满 18 周岁的，属于第58条“年满十八周岁”情形；不满 18 周岁的不属于。"
     scopeNote := "只核第58条“年满十八周岁”的年龄阈值：周岁计算与矫正期间认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象的周岁年龄。"] },
   fun f => FactStatus.ofBool (decide (18 ≤ f.ageInFullYears))⟩

theorem art58_eighteen_age_threshold_iff (f : EighteenAgeFacts) :
    art58EighteenAgeThreshold.expected f = .established ↔
      18 ≤ f.ageInFullYears := by
  unfold art58EighteenAgeThreshold
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art58_eighteen_age_threshold_negated_iff (f : EighteenAgeFacts) :
    art58EighteenAgeThreshold.expected f = .negated ↔
      f.ageInFullYears < 18 := by
  unfold art58EighteenAgeThreshold
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art58_eighteen_age_threshold_edges :
    art58EighteenAgeThreshold.expected ⟨17⟩ = .negated ∧
    art58EighteenAgeThreshold.expected ⟨18⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art58Continuation.reading.source.provision.article.base,
        art58Continuation.reading.source.provision.paragraph),
      (art58EighteenAgeThreshold.reading.source.provision.article.base,
        art58EighteenAgeThreshold.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(58, "1"), (58, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.AgeEighteenContinuation
