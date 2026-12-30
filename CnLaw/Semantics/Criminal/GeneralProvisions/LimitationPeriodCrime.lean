import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十七条：追诉期限

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第八十七条：

犯罪经过下列期限不再追诉：

（一）法定最高刑为不满五年有期徒刑的，经过五年；

（二）法定最高刑为五年以上不满十年有期徒刑的，经过十年；

（三）法定最高刑为十年以上有期徒刑的，经过十五年；

（四）法定最高刑为无期徒刑、死刑的，经过二十年。如果二十年以后认为必须追诉的，须报请最高人民检察院核准。

本模块按「法定最高刑档次 → 追诉期限」核验第87条：
法定最高刑为有期徒刑时（第45条：六个月以上十五年以下，即 6–180 个月），依“不满五年（<60 个月）→ 5 年；五年以上不满十年（60–119 个月）→ 10 年；十年以上（120–180 个月）→ 15 年”分段；
法定最高刑为无期徒刑、死刑时，追诉期限为 20 年。
“二十年以后认为必须追诉的，须报请最高人民检察院核准”与第88条、第89条的追诉期限延长与起算不在本模型。

本模块不认定立法缺陷。“法定最高刑”的确定、“经过”年数的计算、核准追诉与追诉时效的裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLimitationPeriod

open CnLaw CnLaw.Organization

/-! ## 一、第87条第一项至第三项：法定最高刑为有期徒刑时的追诉期限 -/

@[legal_model] structure LimitationFixedTermFacts where
  /-- 法定最高刑的有期徒刑月数（1 年 = 12 个月；第45条六个月以上十五年以下）。 -/
  statutoryMaxMonths : Nat
  /-- 追诉期限（年）。 -/
  limitationYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art87FixedTermLimitation :
    LegalModel (LimitationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 87 "1"
       "犯罪经过下列期限不再追诉"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，法定最高刑为有期徒刑时月数在 6 至 180 之间。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 87 "1"
         "法定最高刑为不满五年有期徒刑的，经过五年",
         .relatedProvision,
         "第87条第一项：法定最高刑不满五年有期徒刑（<60 个月）→ 追诉期限 5 年。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 87 "1"
         "法定最高刑为五年以上不满十年有期徒刑的，经过十年",
         .relatedProvision,
         "第87条第二项：法定最高刑五年以上不满十年有期徒刑（60–119 个月）→ 追诉期限 10 年。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 87 "1"
         "法定最高刑为十年以上有期徒刑的，经过十五年",
         .relatedProvision,
         "第87条第三项：法定最高刑十年以上有期徒刑（120–180 个月）→ 追诉期限 15 年。"⟩]
     methods := [.literal, .systematic]
     conclusion := "法定最高刑为有期徒刑时：不满五年（<60 个月）→ 追诉期限 5 年；五年以上不满十年（60–119 个月）→ 10 年；十年以上（120–180 个月）→ 15 年。"
     scopeNote := "只核第87条第一至三项法定最高刑为有期徒刑时的追诉期限分段；第88条延长、第89条起算与核准追诉不在本模型。"
     externalFacts := ["法定最高刑的有期徒刑月数，追诉期限年数。"] },
   fun f =>
     FactStatus.ofBool (decide (6 ≤ f.statutoryMaxMonths ∧ f.statutoryMaxMonths ≤ 15 * 12 ∧
       f.limitationYears = (if f.statutoryMaxMonths < 60 then 5
         else if f.statutoryMaxMonths < 120 then 10 else 15)))⟩

theorem art87_fixed_term_limitation_iff (f : LimitationFixedTermFacts) :
    art87FixedTermLimitation.expected f = .established ↔
      (6 ≤ f.statutoryMaxMonths ∧ f.statutoryMaxMonths ≤ 15 * 12 ∧
        f.limitationYears = (if f.statutoryMaxMonths < 60 then 5
          else if f.statutoryMaxMonths < 120 then 10 else 15)) := by
  unfold art87FixedTermLimitation
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art87_fixed_term_limitation_negated_iff (f : LimitationFixedTermFacts) :
    art87FixedTermLimitation.expected f = .negated ↔
      (f.statutoryMaxMonths < 6 ∨ 15 * 12 < f.statutoryMaxMonths ∨
        f.limitationYears ≠ (if f.statutoryMaxMonths < 60 then 5
          else if f.statutoryMaxMonths < 120 then 10 else 15)) := by
  unfold art87FixedTermLimitation
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  by_cases h1 : f.statutoryMaxMonths < 60
  · simp only [h1, ite_true]
    omega
  · simp only [h1, ite_false]
    by_cases h2 : f.statutoryMaxMonths < 120
    · simp only [h2, ite_true]
      omega
    · simp only [h2, ite_false]
      omega

theorem art87_fixed_term_limitation_edges :
    art87FixedTermLimitation.expected ⟨59, 5⟩ = .established ∧
    art87FixedTermLimitation.expected ⟨59, 10⟩ = .negated ∧
    art87FixedTermLimitation.expected ⟨60, 10⟩ = .established ∧
    art87FixedTermLimitation.expected ⟨119, 10⟩ = .established ∧
    art87FixedTermLimitation.expected ⟨120, 15⟩ = .established ∧
    art87FixedTermLimitation.expected ⟨15 * 12, 15⟩ = .established ∧
    art87FixedTermLimitation.expected ⟨15 * 12, 10⟩ = .negated ∧
    art87FixedTermLimitation.expected ⟨5, 5⟩ = .negated := by
  decide

/-! ## 二、第87条第四项：法定最高刑为无期徒刑、死刑时的追诉期限 -/

@[legal_model] structure LimitationLifeOrDeathFacts where
  /-- 追诉期限（年）。 -/
  limitationYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art87LifeOrDeathLimitation :
    LegalModel (LimitationLifeOrDeathFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 87 "1"
       "法定最高刑为无期徒刑、死刑的，经过二十年。如果二十年以后认为必须追诉的，须报请最高人民检察院核准。"
     methods := [.literal]
     conclusion := "法定最高刑为无期徒刑、死刑的，追诉期限为 20 年。"
     scopeNote := "只核第87条第四项法定最高刑为无期徒刑、死刑时的追诉期限为 20 年；二十年以后报请最高人民检察院核准不在本模型。"
     externalFacts := ["追诉期限年数。"] },
   fun f => FactStatus.ofBool (decide (f.limitationYears = 20))⟩

theorem art87_life_or_death_limitation_iff (f : LimitationLifeOrDeathFacts) :
    art87LifeOrDeathLimitation.expected f = .established ↔ f.limitationYears = 20 := by
  unfold art87LifeOrDeathLimitation
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art87_life_or_death_limitation_negated_iff (f : LimitationLifeOrDeathFacts) :
    art87LifeOrDeathLimitation.expected f = .negated ↔
      f.limitationYears < 20 ∨ 20 < f.limitationYears := by
  unfold art87LifeOrDeathLimitation
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art87_life_or_death_limitation_edges :
    art87LifeOrDeathLimitation.expected ⟨19⟩ = .negated ∧
    art87LifeOrDeathLimitation.expected ⟨20⟩ = .established ∧
    art87LifeOrDeathLimitation.expected ⟨21⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art87FixedTermLimitation.reading.source.provision.article.base,
        art87FixedTermLimitation.reading.source.provision.paragraph),
      (art87LifeOrDeathLimitation.reading.source.provision.article.base,
        art87LifeOrDeathLimitation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(87, "1"), (87, "1")] := rfl

-- 核对辅助法源条号（第45条、第87条各项）。
example : art87FixedTermLimitation.supporting.map
    (fun s => s.provision.article.base) = [45, 87, 87, 87] := rfl

end CnLaw.Semantics.CriminalLimitationPeriod
