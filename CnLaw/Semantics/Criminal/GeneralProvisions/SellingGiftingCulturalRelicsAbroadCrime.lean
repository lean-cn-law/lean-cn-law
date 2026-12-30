import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十五条：非法向外国人出售、赠送珍贵文物罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百二十五条（两款）：

第一款：违反文物保护法规，将收藏的国家禁止出口的珍贵文物私自出售或者私自赠送给外国人的，处五年以下有期徒刑或者拘役，可以并处罚金。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度 → 单位犯罪」核验第325条：
第一款构成要件为“违反文物保护法规 ∧ （将收藏的国家禁止出口的珍贵文物私自出售 ∨ 私自赠送给外国人）”；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）；拘役与“可以并处罚金”不在本模型。
第二款以“单位 ∧ 犯第1款之罪”为单位犯罪适用条件。

本模块不认定立法缺陷。“文物保护法规”“收藏的国家禁止出口的珍贵文物”“私自出售”“私自赠送”“外国人”
“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSellingGiftingCulturalRelicsAbroad

open CnLaw CnLaw.Organization

/-! ## 一、第325条第1款：非法向外国人出售、赠送珍贵文物罪的构成要件 -/

@[legal_model] structure CulturalRelicSaleGiftAbroadFacts where
  /-- 违反文物保护法规。 -/
  violatesCulturalRelicsProtectionRegulations : FactStatus
  /-- 将收藏的国家禁止出口的珍贵文物私自出售。 -/
  privatelySellsCollectedPreciousCulturalRelic : FactStatus
  /-- 将收藏的国家禁止出口的珍贵文物私自赠送给外国人。 -/
  privatelyGivesCollectedPreciousCulturalRelicToForeigner : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art325Elements :
    LegalModel (CulturalRelicSaleGiftAbroadFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 325 "1"
       "违反文物保护法规，将收藏的国家禁止出口的珍贵文物私自出售或者私自赠送给外国人的，处五年以下有期徒刑或者拘役，可以并处罚金。"
     methods := [.literal]
     conclusion := "违反文物保护法规 ∧ （将收藏的国家禁止出口的珍贵文物私自出售 ∨ 私自赠送给外国人）的，第325条第1款非法向外国人出售、赠送珍贵文物罪的构成要件成立；不违反文物保护法规或者两种行为均不成立的不成立。"
     scopeNote := "只核第325条第1款的构成要件：违反文物保护法规 ∧ （私自出售 ∨ 私自赠送给外国人）“收藏的国家禁止出口的珍贵文物”“私自出售”“私自赠送”“外国人”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反文物保护法规，是否将收藏的国家禁止出口的珍贵文物私自出售或者私自赠送给外国人。"] },
   fun f =>
     f.violatesCulturalRelicsProtectionRegulations.and
       (f.privatelySellsCollectedPreciousCulturalRelic.or
         f.privatelyGivesCollectedPreciousCulturalRelicToForeigner)⟩

theorem art325_elements_iff (f : CulturalRelicSaleGiftAbroadFacts) :
    art325Elements.expected f = .established ↔
      (f.violatesCulturalRelicsProtectionRegulations = .established ∧
        (f.privatelySellsCollectedPreciousCulturalRelic = .established ∨
          f.privatelyGivesCollectedPreciousCulturalRelicToForeigner = .established)) := by
  unfold art325Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art325_elements_negated_iff (f : CulturalRelicSaleGiftAbroadFacts) :
    art325Elements.expected f = .negated ↔
      (f.violatesCulturalRelicsProtectionRegulations = .negated ∨
        (f.privatelySellsCollectedPreciousCulturalRelic = .negated ∧
          f.privatelyGivesCollectedPreciousCulturalRelicToForeigner = .negated)) := by
  unfold art325Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art325_elements_edges :
    art325Elements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art325Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art325Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art325Elements.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art325Elements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art325Elements.expected ⟨.established, .undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第325条第1款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure CulturalRelicSaleGiftAbroadFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art325FixedTermBounds :
    LegalModel (CulturalRelicSaleGiftAbroadFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 325 "1"
       "处五年以下有期徒刑或者拘役，可以并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第325条第1款五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第325条第1款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役与“可以并处罚金”不在本模型。"
     scopeNote := "只核第325条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与“可以并处罚金”不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art325_fixed_term_bounds_iff (f : CulturalRelicSaleGiftAbroadFixedTermFacts) :
    art325FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art325FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art325_fixed_term_bounds_negated_iff (f : CulturalRelicSaleGiftAbroadFixedTermFacts) :
    art325FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art325FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art325_fixed_term_bounds_edges :
    art325FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art325FixedTermBounds.expected ⟨6⟩ = .established ∧
    art325FixedTermBounds.expected ⟨60⟩ = .established ∧
    art325FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第325条第2款：单位犯罪 -/

@[legal_model] structure CulturalRelicSaleGiftAbroadUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第325条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art325UnitCrime :
    LegalModel (CulturalRelicSaleGiftAbroadUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 325 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第325条第1款之罪的，第325条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第325条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第325条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art325_unit_crime_iff (f : CulturalRelicSaleGiftAbroadUnitFacts) :
    art325UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art325UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art325_unit_crime_negated_iff (f : CulturalRelicSaleGiftAbroadUnitFacts) :
    art325UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art325UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art325_unit_crime_edges :
    art325UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art325UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art325UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art325UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art325Elements.reading.source.provision.article.base,
        art325Elements.reading.source.provision.paragraph),
      (art325FixedTermBounds.reading.source.provision.article.base,
        art325FixedTermBounds.reading.source.provision.paragraph),
      (art325UnitCrime.reading.source.provision.article.base,
        art325UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(325, "1"), (325, "1"), (325, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art325FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalSellingGiftingCulturalRelicsAbroad
