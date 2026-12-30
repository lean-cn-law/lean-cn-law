import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十一条：非法生产、买卖警用装备罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械，情节严重的，
处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。
单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度 → 单位犯罪」核验第281条：
构成要件为“非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役、管制、罚金不在本模型；
第2款以“单位 ∧ 犯第1款罪”为单位犯罪适用条件。

本模块不认定立法缺陷。“人民警察制式服装、车辆号牌等专用标志、警械”“非法生产、买卖”“情节严重”
“单位”“直接负责的主管人员和其他直接责任人员”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPoliceEquipmentProductionSale

open CnLaw CnLaw.Organization

/-! ## 一、第281条第1款：非法生产、买卖警用装备罪的构成要件 -/

@[legal_model] structure PoliceEquipmentFacts where
  /-- 非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械。 -/
  illegallyProducesOrSellsPoliceEquipmentOrMarks : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art281PoliceEquipmentElements :
    LegalModel (PoliceEquipmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 281 "1"
       "非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械，情节严重的，第281条第1款非法生产、买卖警用装备罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第281条第1款的构成要件：非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械 ∧ 情节严重；“人民警察制式服装、车辆号牌等专用标志、警械”“非法生产、买卖”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法生产、买卖人民警察制式服装、车辆号牌等专用标志、警械，是否情节严重。"] },
   fun f =>
     f.illegallyProducesOrSellsPoliceEquipmentOrMarks.and f.seriousCircumstances⟩

theorem art281_police_equipment_elements_iff (f : PoliceEquipmentFacts) :
    art281PoliceEquipmentElements.expected f = .established ↔
      f.illegallyProducesOrSellsPoliceEquipmentOrMarks = .established ∧
        f.seriousCircumstances = .established := by
  unfold art281PoliceEquipmentElements
  simp only [FactStatus.and_eq_established_iff]

theorem art281_police_equipment_elements_negated_iff (f : PoliceEquipmentFacts) :
    art281PoliceEquipmentElements.expected f = .negated ↔
      f.illegallyProducesOrSellsPoliceEquipmentOrMarks = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art281PoliceEquipmentElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art281_police_equipment_elements_edges :
    art281PoliceEquipmentElements.expected ⟨.established, .established⟩ = .established ∧
    art281PoliceEquipmentElements.expected ⟨.negated, .established⟩ = .negated ∧
    art281PoliceEquipmentElements.expected ⟨.established, .negated⟩ = .negated ∧
    art281PoliceEquipmentElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第281条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure PoliceEquipmentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art281FixedTermBounds :
    LegalModel (PoliceEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 281 "1"
       "处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第281条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第281条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、罚金不在本模型。"
     scopeNote := "只核第281条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art281_fixed_term_bounds_iff (f : PoliceEquipmentFixedTermFacts) :
    art281FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art281FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art281_fixed_term_bounds_negated_iff (f : PoliceEquipmentFixedTermFacts) :
    art281FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art281FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art281_fixed_term_bounds_edges :
    art281FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art281FixedTermBounds.expected ⟨6⟩ = .established ∧
    art281FixedTermBounds.expected ⟨36⟩ = .established ∧
    art281FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第281条第2款：单位犯罪 -/

@[legal_model] structure PoliceEquipmentUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第281条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art281UnitCrime :
    LegalModel (PoliceEquipmentUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 281 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第281条第1款之罪的，第281条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第281条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第281条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art281_unit_crime_iff (f : PoliceEquipmentUnitFacts) :
    art281UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art281UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art281_unit_crime_negated_iff (f : PoliceEquipmentUnitFacts) :
    art281UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art281UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art281_unit_crime_edges :
    art281UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art281UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art281UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art281UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art281PoliceEquipmentElements.reading.source.provision.article.base,
        art281PoliceEquipmentElements.reading.source.provision.paragraph),
      (art281FixedTermBounds.reading.source.provision.article.base,
        art281FixedTermBounds.reading.source.provision.paragraph),
      (art281UnitCrime.reading.source.provision.article.base,
        art281UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(281, "1"), (281, "1"), (281, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art281FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPoliceEquipmentProductionSale
