import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十一条：遗失武器装备罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十一条：

遗失武器装备，不及时报告或者有其他严重情节的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第441条：
构成要件为“遗失武器装备 ∧ （不及时报告 ∨ 有其他严重情节）”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）。拘役不在本模型。

本模块不认定立法缺陷。“武器装备”“遗失”“不及时报告”“其他严重情节”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLosingWeaponsEquipment

open CnLaw CnLaw.Organization

/-! ## 一、第441条：遗失武器装备罪的构成要件 -/

@[legal_model] structure LosingWeaponsEquipmentFacts where
  /-- 遗失武器装备。 -/
  losesWeaponsEquipment : FactStatus
  /-- 不及时报告。 -/
  failsToReportTimely : FactStatus
  /-- 有其他严重情节。 -/
  hasOtherSeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art441Elements :
    LegalModel (LosingWeaponsEquipmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 441 "1"
       "遗失武器装备，不及时报告或者有其他严重情节的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "遗失武器装备 ∧ （不及时报告 ∨ 有其他严重情节）的，第441条遗失武器装备罪的构成要件成立；遗失未成立或者两种加重情形均不成立的不成立。"
     scopeNote := "只核第441条的构成要件：“武器装备”“遗失”“不及时报告”“其他严重情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否遗失武器装备，是否不及时报告或者有其他严重情节。"] },
   fun f =>
     f.losesWeaponsEquipment.and (f.failsToReportTimely.or f.hasOtherSeriousCircumstances)⟩

theorem art441_elements_iff (f : LosingWeaponsEquipmentFacts) :
    art441Elements.expected f = .established ↔
      (f.losesWeaponsEquipment = .established ∧
        (f.failsToReportTimely = .established ∨
          f.hasOtherSeriousCircumstances = .established)) := by
  unfold art441Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art441_elements_negated_iff (f : LosingWeaponsEquipmentFacts) :
    art441Elements.expected f = .negated ↔
      (f.losesWeaponsEquipment = .negated ∨
        (f.failsToReportTimely = .negated ∧ f.hasOtherSeriousCircumstances = .negated)) := by
  unfold art441Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art441_elements_edges :
    art441Elements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art441Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art441Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art441Elements.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art441Elements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art441Elements.expected ⟨.established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第441条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure LosingWeaponsEquipmentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art441FixedTermBounds :
    LegalModel (LosingWeaponsEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 441 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第441条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第441条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第441条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art441_fixed_term_bounds_iff (f : LosingWeaponsEquipmentFixedTermFacts) :
    art441FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art441FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art441_fixed_term_bounds_negated_iff (f : LosingWeaponsEquipmentFixedTermFacts) :
    art441FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art441FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art441_fixed_term_bounds_edges :
    art441FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art441FixedTermBounds.expected ⟨6⟩ = .established ∧
    art441FixedTermBounds.expected ⟨36⟩ = .established ∧
    art441FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art441Elements.reading.source.provision.article.base,
        art441Elements.reading.source.provision.paragraph),
      (art441FixedTermBounds.reading.source.provision.article.base,
        art441FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(441, "1"), (441, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art441FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalLosingWeaponsEquipment
