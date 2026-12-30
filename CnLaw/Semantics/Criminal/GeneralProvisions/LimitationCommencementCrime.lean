import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十九条：追诉期限的起算与中断

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第八十九条：

第一款：追诉期限从犯罪之日起计算；犯罪行为有连续或者继续状态的，从犯罪行为终了之日起计算。

第二款：在追诉期限以内又犯罪的，前罪追诉的期限从犯后罪之日起计算。

本模块按「起算日规则 → 中断后重新起算」核验第89条：
第一款：犯罪行为有连续或者继续状态的，从犯罪行为终了之日起计算；无连续或者继续状态的，从犯罪之日起计算（两种起算规则互斥）。
第二款：在追诉期限以内又犯罪的，前罪追诉的期限从犯后罪之日起计算；否则不从犯后罪之日起重新起算（两种情形互斥）。
第87条追诉期限本身、第88条不受追诉期限限制的情形不在本模型。

本模块不认定立法缺陷。“连续或者继续状态”“犯罪行为终了之日”“追诉期限以内又犯罪”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLimitationCommencement

open CnLaw CnLaw.Organization

/-! ## 一、第89条第一款：从犯罪之日或者犯罪行为终了之日起计算 -/

@[legal_model] structure LimitationCommencementFacts where
  /-- 犯罪行为有连续或者继续状态。 -/
  hasContinuousOrContinuingState : FactStatus
  deriving DecidableEq, Repr

/-- 第89条第一款起算规则分量：第一分量为“从犯罪之日起计算”（无连续或者继续状态），
第二分量为“从犯罪行为终了之日起计算”（有连续或者继续状态）（两规则互斥）。 -/
@[legal_model] def art89CommencementTiers :
    LegalModel (LimitationCommencementFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 89 "1"
       "追诉期限从犯罪之日起计算；犯罪行为有连续或者继续状态的，从犯罪行为终了之日起计算。"
     methods := [.literal, .systematic]
     conclusion := "犯罪行为有连续或者继续状态的，追诉期限从犯罪行为终了之日起计算；无连续或者继续状态的，从犯罪之日起计算。"
     scopeNote := "只核第89条第一款两种起算规则的互斥选择；“连续或者继续状态”“犯罪行为终了之日”的认定由外部事实或有权解释核定。"
     externalFacts := ["犯罪行为是否有连续或者继续状态。"] },
   fun f =>
     (f.hasContinuousOrContinuingState.not, f.hasContinuousOrContinuingState)⟩

theorem art89_commencement_tiers_iff (f : LimitationCommencementFacts) :
    ((art89CommencementTiers.expected f).1 = .established ↔
      f.hasContinuousOrContinuingState = .negated) ∧
    ((art89CommencementTiers.expected f).2 = .established ↔
      f.hasContinuousOrContinuingState = .established) := by
  unfold art89CommencementTiers
  simp [FactStatus.not_eq_established_iff]

theorem art89_commencement_tiers_negated_iff (f : LimitationCommencementFacts) :
    ((art89CommencementTiers.expected f).1 = .negated ↔
      f.hasContinuousOrContinuingState = .established) ∧
    ((art89CommencementTiers.expected f).2 = .negated ↔
      f.hasContinuousOrContinuingState = .negated) := by
  unfold art89CommencementTiers
  simp [FactStatus.not_eq_negated_iff]

theorem art89_commencement_tiers_exclusive (f : LimitationCommencementFacts) :
    ¬ ((art89CommencementTiers.expected f).1 = .established ∧
        (art89CommencementTiers.expected f).2 = .established) := by
  cases f with
  | mk c => cases c <;> decide

theorem art89_commencement_tiers_edges :
    (art89CommencementTiers.expected ⟨.negated⟩).1 = .established ∧
    (art89CommencementTiers.expected ⟨.negated⟩).2 = .negated ∧
    (art89CommencementTiers.expected ⟨.established⟩).1 = .negated ∧
    (art89CommencementTiers.expected ⟨.established⟩).2 = .established ∧
    (art89CommencementTiers.expected ⟨.undetermined⟩).1 = .undetermined ∧
    (art89CommencementTiers.expected ⟨.undetermined⟩).2 = .undetermined := by
  decide

/-! ## 二、第89条第二款：追诉期限以内又犯罪的重新起算 -/

@[legal_model] structure LimitationRestartFacts where
  /-- 在追诉期限以内又犯罪。 -/
  commitsAnotherCrimeWithinLimitation : FactStatus
  deriving DecidableEq, Repr

/-- 第89条第二款重新起算分量：第一分量为“不从犯后罪之日起重新起算”，
第二分量为“前罪追诉的期限从犯后罪之日起计算”（两种情形互斥）。 -/
@[legal_model] def art89RestartTiers :
    LegalModel (LimitationRestartFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 89 "2"
       "在追诉期限以内又犯罪的，前罪追诉的期限从犯后罪之日起计算。"
     methods := [.literal, .systematic]
     conclusion := "在追诉期限以内又犯罪的，前罪追诉的期限从犯后罪之日起计算；否则不从犯后罪之日起重新起算。"
     scopeNote := "只核第89条第二款“在追诉期限以内又犯罪”时前罪追诉期限是否从犯后罪之日起计算；“追诉期限以内又犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在追诉期限以内又犯罪。"] },
   fun f =>
     (f.commitsAnotherCrimeWithinLimitation.not,
      f.commitsAnotherCrimeWithinLimitation)⟩

theorem art89_restart_tiers_iff (f : LimitationRestartFacts) :
    ((art89RestartTiers.expected f).1 = .established ↔
      f.commitsAnotherCrimeWithinLimitation = .negated) ∧
    ((art89RestartTiers.expected f).2 = .established ↔
      f.commitsAnotherCrimeWithinLimitation = .established) := by
  unfold art89RestartTiers
  simp [FactStatus.not_eq_established_iff]

theorem art89_restart_tiers_negated_iff (f : LimitationRestartFacts) :
    ((art89RestartTiers.expected f).1 = .negated ↔
      f.commitsAnotherCrimeWithinLimitation = .established) ∧
    ((art89RestartTiers.expected f).2 = .negated ↔
      f.commitsAnotherCrimeWithinLimitation = .negated) := by
  unfold art89RestartTiers
  simp [FactStatus.not_eq_negated_iff]

theorem art89_restart_tiers_exclusive (f : LimitationRestartFacts) :
    ¬ ((art89RestartTiers.expected f).1 = .established ∧
        (art89RestartTiers.expected f).2 = .established) := by
  cases f with
  | mk c => cases c <;> decide

theorem art89_restart_tiers_edges :
    (art89RestartTiers.expected ⟨.established⟩).1 = .negated ∧
    (art89RestartTiers.expected ⟨.established⟩).2 = .established ∧
    (art89RestartTiers.expected ⟨.negated⟩).1 = .established ∧
    (art89RestartTiers.expected ⟨.negated⟩).2 = .negated ∧
    (art89RestartTiers.expected ⟨.undetermined⟩).1 = .undetermined ∧
    (art89RestartTiers.expected ⟨.undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art89CommencementTiers.reading.source.provision.article.base,
        art89CommencementTiers.reading.source.provision.paragraph),
      (art89RestartTiers.reading.source.provision.article.base,
        art89RestartTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(89, "1"), (89, "2")] := rfl

end CnLaw.Semantics.CriminalLimitationCommencement
