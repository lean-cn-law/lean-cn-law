import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三条：罪刑法定原则

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三条：

法律明文规定为犯罪行为的，依照法律定罪处刑；法律没有明文规定为犯罪行为的，不得定罪处刑。

本模块核验第3条罪刑法定的两档：法律明文规定为犯罪行为 → 依照法律定罪处刑；法律没有明文规定为犯罪行为 → 不得定罪处刑；两档互斥且穷尽。
“法律明文规定”的范围、法律解释（含类推禁止）与具体罪名的构成要件，不在本模型。

本模块不认定立法缺陷。“法律明文规定”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLegalityPrinciple

open CnLaw CnLaw.Organization

/-! ## 第3条：罪刑法定的两档 -/

@[legal_model] structure LegalityFacts where
  /-- 法律明文规定为犯罪行为。 -/
  lawExpresslyProvidesCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第3条罪刑法定的两档：第一分量为“法律明文规定为犯罪行为的，依照法律定罪处刑”；
第二分量为“法律没有明文规定为犯罪行为的，不得定罪处刑”。 -/
@[legal_model] def art3LegalityTiers :
    LegalModel (LegalityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 3 "1"
       "法律明文规定为犯罪行为的，依照法律定罪处刑；法律没有明文规定为犯罪行为的，不得定罪处刑。"
     methods := [.literal, .systematic]
     conclusion := "法律明文规定为犯罪行为的，依照法律定罪处刑；法律没有明文规定为犯罪行为的，不得定罪处刑；两档互斥且穷尽。"
     scopeNote := "只核第3条罪刑法定的两档刻画：“法律明文规定”的范围与法律解释由外部事实或有权解释核定。"
     externalFacts := ["法律是否明文规定为犯罪行为。"] },
   fun f => (f.lawExpresslyProvidesCrime, f.lawExpresslyProvidesCrime.not)⟩

theorem art3_legality_tiers_iff (f : LegalityFacts) :
    ((art3LegalityTiers.expected f).1 = .established ↔
      f.lawExpresslyProvidesCrime = .established) ∧
    ((art3LegalityTiers.expected f).2 = .established ↔
      f.lawExpresslyProvidesCrime = .negated) := by
  unfold art3LegalityTiers
  simp only [FactStatus.not_eq_established_iff]
  constructor <;> grind

theorem art3_legality_tiers_negated_iff (f : LegalityFacts) :
    ((art3LegalityTiers.expected f).1 = .negated ↔
      f.lawExpresslyProvidesCrime = .negated) ∧
    ((art3LegalityTiers.expected f).2 = .negated ↔
      f.lawExpresslyProvidesCrime = .established) := by
  unfold art3LegalityTiers
  simp only [FactStatus.not_eq_negated_iff]
  constructor <;> grind

theorem art3_legality_tiers_exclusive (f : LegalityFacts) :
    ¬ ((art3LegalityTiers.expected f).1 = .established ∧
        (art3LegalityTiers.expected f).2 = .established) := by
  cases f with
  | mk a => cases a <;> decide

theorem art3_legality_tiers_edges :
    (art3LegalityTiers.expected ⟨.established⟩).1 = .established ∧
    (art3LegalityTiers.expected ⟨.established⟩).2 = .negated ∧
    (art3LegalityTiers.expected ⟨.negated⟩).1 = .negated ∧
    (art3LegalityTiers.expected ⟨.negated⟩).2 = .established ∧
    (art3LegalityTiers.expected ⟨.undetermined⟩).1 = .undetermined ∧
    (art3LegalityTiers.expected ⟨.undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3LegalityTiers.reading.source.provision.article.base,
        art3LegalityTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.CriminalLegalityPrinciple
