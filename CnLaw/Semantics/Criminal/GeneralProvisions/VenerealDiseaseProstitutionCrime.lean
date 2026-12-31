import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十条：传播性病罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百六十条：

明知自己患有梅毒、淋病等严重性病卖淫、嫖娼的，处五年以下有期徒刑、拘役或者管制，并处罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第360条：
构成要件为“明知自己患有梅毒、淋病等严重性病 ∧ （卖淫 ∨ 嫖娼）”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）；拘役、管制与罚金不在本模型。

本模块不认定立法缺陷。“梅毒、淋病等严重性病”“明知”“卖淫”“嫖娼”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalVenerealDiseaseProstitution

open CnLaw CnLaw.Organization

/-! ## 一、第360条：传播性病罪的构成要件 -/

@[legal_model] structure VenerealDiseaseProstitutionFacts where
  /-- 明知自己患有梅毒、淋病等严重性病。 -/
  knowsHasSeriousVenerealDisease : FactStatus
  /-- 卖淫。 -/
  engagesInProstitution : FactStatus
  /-- 嫖娼。 -/
  solicitsProstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art360Elements :
    LegalModel (VenerealDiseaseProstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 360 "1"
       "明知自己患有梅毒、淋病等严重性病卖淫、嫖娼的，处五年以下有期徒刑、拘役或者管制，并处罚金。"
     methods := [.literal]
     conclusion := "明知自己患有梅毒、淋病等严重性病 ∧ （卖淫 ∨ 嫖娼）的，第360条传播性病罪的构成要件成立；不明知或者既未卖淫也未嫖娼的不成立。"
     scopeNote := "只核第360条的构成要件：“梅毒、淋病等严重性病”“明知”“卖淫”“嫖娼”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否明知自己患有梅毒、淋病等严重性病，是否卖淫或者嫖娼。"] },
   fun f => f.knowsHasSeriousVenerealDisease.and
     (f.engagesInProstitution.or f.solicitsProstitution)⟩

theorem art360_elements_iff (f : VenerealDiseaseProstitutionFacts) :
    art360Elements.expected f = .established ↔
      (f.knowsHasSeriousVenerealDisease = .established ∧
        (f.engagesInProstitution = .established ∨ f.solicitsProstitution = .established)) := by
  unfold art360Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art360_elements_negated_iff (f : VenerealDiseaseProstitutionFacts) :
    art360Elements.expected f = .negated ↔
      (f.knowsHasSeriousVenerealDisease = .negated ∨
        (f.engagesInProstitution = .negated ∧ f.solicitsProstitution = .negated)) := by
  unfold art360Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art360_elements_edges :
    art360Elements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art360Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art360Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art360Elements.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art360Elements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art360Elements.expected ⟨.established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第360条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure VenerealDiseaseProstitutionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art360FixedTermBounds :
    LegalModel (VenerealDiseaseProstitutionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 360 "1"
       "处五年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第360条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第360条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第360条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art360_fixed_term_bounds_iff (f : VenerealDiseaseProstitutionFixedTermFacts) :
    art360FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art360FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art360_fixed_term_bounds_negated_iff (f : VenerealDiseaseProstitutionFixedTermFacts) :
    art360FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art360FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art360_fixed_term_bounds_edges :
    art360FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art360FixedTermBounds.expected ⟨6⟩ = .established ∧
    art360FixedTermBounds.expected ⟨60⟩ = .established ∧
    art360FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art360Elements.reading.source.provision.article.base,
        art360Elements.reading.source.provision.paragraph),
      (art360FixedTermBounds.reading.source.provision.article.base,
        art360FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(360, "1"), (360, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art360FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalVenerealDiseaseProstitution
