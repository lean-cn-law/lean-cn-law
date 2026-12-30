import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十四条：非法使用窃听、窃照专用器材罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
非法使用窃听、窃照专用器材，造成严重后果的，处二年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验第284条：
构成要件为“非法使用窃听、窃照专用器材 ∧ 造成严重后果”；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月），拘役、管制不在本模型。

本模块不认定立法缺陷。“窃听、窃照专用器材”“非法使用”“造成严重后果”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEavesdroppingEquipment

open CnLaw CnLaw.Organization

/-! ## 一、第284条：非法使用窃听、窃照专用器材罪的构成要件 -/

@[legal_model] structure EavesdroppingEquipmentFacts where
  /-- 非法使用窃听、窃照专用器材。 -/
  illegallyUsesEavesdroppingEquipment : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art284EavesdroppingEquipmentElements :
    LegalModel (EavesdroppingEquipmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 284 "1"
       "非法使用窃听、窃照专用器材，造成严重后果的，处二年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "非法使用窃听、窃照专用器材，造成严重后果的，第284条非法使用窃听、窃照专用器材罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第284条的构成要件：非法使用窃听、窃照专用器材 ∧ 造成严重后果；“窃听、窃照专用器材”“非法使用”“造成严重后果”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法使用窃听、窃照专用器材，是否造成严重后果。"] },
   fun f =>
     f.illegallyUsesEavesdroppingEquipment.and f.causesSeriousConsequences⟩

theorem art284_eavesdropping_equipment_elements_iff (f : EavesdroppingEquipmentFacts) :
    art284EavesdroppingEquipmentElements.expected f = .established ↔
      f.illegallyUsesEavesdroppingEquipment = .established ∧
        f.causesSeriousConsequences = .established := by
  unfold art284EavesdroppingEquipmentElements
  simp only [FactStatus.and_eq_established_iff]

theorem art284_eavesdropping_equipment_elements_negated_iff (f : EavesdroppingEquipmentFacts) :
    art284EavesdroppingEquipmentElements.expected f = .negated ↔
      f.illegallyUsesEavesdroppingEquipment = .negated ∨
        f.causesSeriousConsequences = .negated := by
  unfold art284EavesdroppingEquipmentElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art284_eavesdropping_equipment_elements_edges :
    art284EavesdroppingEquipmentElements.expected ⟨.established, .established⟩ = .established ∧
    art284EavesdroppingEquipmentElements.expected ⟨.negated, .established⟩ = .negated ∧
    art284EavesdroppingEquipmentElements.expected ⟨.established, .negated⟩ = .negated ∧
    art284EavesdroppingEquipmentElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第284条有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure EavesdroppingEquipmentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art284FixedTermBounds :
    LegalModel (EavesdroppingEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 284 "1"
       "处二年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第284条二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第284条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第284条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art284_fixed_term_bounds_iff (f : EavesdroppingEquipmentFixedTermFacts) :
    art284FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art284FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art284_fixed_term_bounds_negated_iff (f : EavesdroppingEquipmentFixedTermFacts) :
    art284FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art284FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art284_fixed_term_bounds_edges :
    art284FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art284FixedTermBounds.expected ⟨6⟩ = .established ∧
    art284FixedTermBounds.expected ⟨24⟩ = .established ∧
    art284FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art284EavesdroppingEquipmentElements.reading.source.provision.article.base,
        art284EavesdroppingEquipmentElements.reading.source.provision.paragraph),
      (art284FixedTermBounds.reading.source.provision.article.base,
        art284FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(284, "1"), (284, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art284FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalEavesdroppingEquipment
