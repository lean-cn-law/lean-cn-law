import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十三条：缓刑考验期限

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十三条：

拘役的缓刑考验期限为原判刑期以上一年以下，但是不能少于二个月。

有期徒刑的缓刑考验期限为原判刑期以上五年以下，但是不能少于一年。

缓刑考验期限，从判决确定之日起计算。

本模块按「缓刑考验期限区间」核验第73条：
第一款：拘役的缓刑考验期须“原判刑期以上一年以下，但是不能少于二个月”，依第99条“以上、以下”包括本数，即闭区间 [max(原判刑期, 2), 12] 个月；
第二款：有期徒刑的缓刑考验期须“原判刑期以上五年以下，但是不能少于一年”，即闭区间 [max(原判刑期, 12), 60] 个月。
第三款起算日与第72条缓刑适用条件不在本模型。

本模块不认定立法缺陷。“原判刑期”与考验期的宣告、缓刑撤销、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProbationPeriod

open CnLaw CnLaw.Organization

/-! ## 一、第73条第一款：拘役的缓刑考验期限 -/

@[legal_model] structure SuspendedDetentionProbationFacts where
  /-- 原判拘役刑期（月，1 年 = 12 个月）。 -/
  originalDetentionMonths : Nat
  /-- 缓刑考验期限（月）。 -/
  probationMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art73DetentionProbationBounds :
    LegalModel (SuspendedDetentionProbationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 73 "1"
       "拘役的缓刑考验期限为原判刑期以上一年以下，但是不能少于二个月。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故“原判刑期以上一年以下”为闭区间 [原判刑期, 12] 个月，“不能少于二个月”即不少于 2 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "拘役的缓刑考验期月数须满足：原判拘役刑期 ≤ 缓刑考验期 ≤ 12，且缓刑考验期 ≥ 2。"
     scopeNote := "只核第73条第一款拘役缓刑考验期的闭区间（第99条以上以下包括本数）；第三款起算日与第72条缓刑适用条件不在本模型。"
     assumptions := ["一年按12个月折算，期限以整月表示。"]
     externalFacts := ["原判拘役刑期月数，拟宣告的缓刑考验期限月数。"] },
   fun f =>
     FactStatus.ofBool (decide (f.originalDetentionMonths ≤ f.probationMonths ∧
       f.probationMonths ≤ 12 ∧ 2 ≤ f.probationMonths))⟩

theorem art73_detention_probation_bounds_iff (f : SuspendedDetentionProbationFacts) :
    art73DetentionProbationBounds.expected f = .established ↔
      f.originalDetentionMonths ≤ f.probationMonths ∧
        f.probationMonths ≤ 12 ∧ 2 ≤ f.probationMonths := by
  unfold art73DetentionProbationBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art73_detention_probation_bounds_negated_iff (f : SuspendedDetentionProbationFacts) :
    art73DetentionProbationBounds.expected f = .negated ↔
      f.probationMonths < f.originalDetentionMonths ∨
        12 < f.probationMonths ∨ f.probationMonths < 2 := by
  unfold art73DetentionProbationBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art73_detention_probation_bounds_edges :
    art73DetentionProbationBounds.expected ⟨3, 2⟩ = .negated ∧
    art73DetentionProbationBounds.expected ⟨3, 3⟩ = .established ∧
    art73DetentionProbationBounds.expected ⟨3, 12⟩ = .established ∧
    art73DetentionProbationBounds.expected ⟨3, 13⟩ = .negated ∧
    art73DetentionProbationBounds.expected ⟨1, 1⟩ = .negated ∧
    art73DetentionProbationBounds.expected ⟨1, 2⟩ = .established := by
  decide

/-! ## 二、第73条第二款：有期徒刑的缓刑考验期限 -/

@[legal_model] structure SuspendedFixedTermProbationFacts where
  /-- 原判有期徒刑刑期（月，1 年 = 12 个月）。 -/
  originalFixedTermMonths : Nat
  /-- 缓刑考验期限（月）。 -/
  probationMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art73FixedTermProbationBounds :
    LegalModel (SuspendedFixedTermProbationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 73 "2"
       "有期徒刑的缓刑考验期限为原判刑期以上五年以下，但是不能少于一年。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故“原判刑期以上五年以下”为闭区间 [原判刑期, 60] 个月，“不能少于一年”即不少于 12 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "有期徒刑的缓刑考验期月数须满足：原判有期徒刑刑期 ≤ 缓刑考验期 ≤ 60，且缓刑考验期 ≥ 12。"
     scopeNote := "只核第73条第二款有期徒刑缓刑考验期的闭区间（第99条以上以下包括本数）；第三款起算日与第72条缓刑适用条件不在本模型。"
     assumptions := ["一年按12个月折算，期限以整月表示。"]
     externalFacts := ["原判有期徒刑刑期月数，拟宣告的缓刑考验期限月数。"] },
   fun f =>
     FactStatus.ofBool (decide (f.originalFixedTermMonths ≤ f.probationMonths ∧
       f.probationMonths ≤ 60 ∧ 12 ≤ f.probationMonths))⟩

theorem art73_fixed_term_probation_bounds_iff (f : SuspendedFixedTermProbationFacts) :
    art73FixedTermProbationBounds.expected f = .established ↔
      f.originalFixedTermMonths ≤ f.probationMonths ∧
        f.probationMonths ≤ 60 ∧ 12 ≤ f.probationMonths := by
  unfold art73FixedTermProbationBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art73_fixed_term_probation_bounds_negated_iff (f : SuspendedFixedTermProbationFacts) :
    art73FixedTermProbationBounds.expected f = .negated ↔
      f.probationMonths < f.originalFixedTermMonths ∨
        60 < f.probationMonths ∨ f.probationMonths < 12 := by
  unfold art73FixedTermProbationBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art73_fixed_term_probation_bounds_edges :
    art73FixedTermProbationBounds.expected ⟨24, 11⟩ = .negated ∧
    art73FixedTermProbationBounds.expected ⟨24, 12⟩ = .negated ∧
    art73FixedTermProbationBounds.expected ⟨24, 24⟩ = .established ∧
    art73FixedTermProbationBounds.expected ⟨24, 60⟩ = .established ∧
    art73FixedTermProbationBounds.expected ⟨24, 61⟩ = .negated ∧
    art73FixedTermProbationBounds.expected ⟨6, 12⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art73DetentionProbationBounds.reading.source.provision.article.base,
        art73DetentionProbationBounds.reading.source.provision.paragraph),
      (art73FixedTermProbationBounds.reading.source.provision.article.base,
        art73FixedTermProbationBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(73, "1"), (73, "2")] := rfl

-- 核对辅助法源条号（第99条），防止辅助法源条文错位。
example : art73DetentionProbationBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl
example : art73FixedTermProbationBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalProbationPeriod
