import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十八条：扰乱无线电通讯管理秩序罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
违反国家规定，擅自设置、使用无线电台（站），或者擅自使用无线电频率，干扰无线电通讯秩序，
情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节特别严重的，
处三年以上七年以下有期徒刑，并处罚金。
单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款有期徒刑幅度 → 第2款单位犯罪」核验第288条：
第1款构成要件为“违反国家规定 ∧（擅自设置、使用无线电台（站） ∨ 擅自使用无线电频率） ∧
干扰无线电通讯秩序 ∧ 情节严重”；
第1款两档法定刑为三年以下（基本档）与三年以上七年以下（情节特别严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）；罚金不在本模型；
第2款以“单位 ∧ 犯第1款罪”为单位犯罪适用条件。

本模块不认定立法缺陷。“违反国家规定”“擅自设置、使用无线电台（站）”“擅自使用无线电频率”
“干扰无线电通讯秩序”“情节严重”“情节特别严重”“单位”“直接负责的主管人员和其他直接责任人员”
的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRadioCommunicationOrder

open CnLaw CnLaw.Organization

/-! ## 一、第288条第1款：扰乱无线电通讯管理秩序罪的构成要件 -/

@[legal_model] structure RadioCommunicationOrderFacts where
  /-- 违反国家规定。 -/
  violatesNationalRegulations : FactStatus
  /-- 擅自设置、使用无线电台（站）。 -/
  setsUpOrUsesRadioStationWithoutAuthorization : FactStatus
  /-- 擅自使用无线电频率。 -/
  usesRadioFrequencyWithoutAuthorization : FactStatus
  /-- 干扰无线电通讯秩序。 -/
  interferesWithRadioCommunicationOrder : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art288RadioCommunicationElements :
    LegalModel (RadioCommunicationOrderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 288 "1"
       "违反国家规定，擅自设置、使用无线电台（站），或者擅自使用无线电频率，干扰无线电通讯秩序，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "违反国家规定，擅自设置、使用无线电台（站）或者擅自使用无线电频率，干扰无线电通讯秩序，情节严重的，第288条第1款扰乱无线电通讯管理秩序罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第288条第1款的构成要件：违反国家规定 ∧（擅自设置、使用无线电台（站） ∨ 擅自使用无线电频率） ∧ 干扰无线电通讯秩序 ∧ 情节严重；“违反国家规定”“擅自设置、使用无线电台（站）”“擅自使用无线电频率”“干扰无线电通讯秩序”“情节严重”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否违反国家规定，是否擅自设置、使用无线电台（站），是否擅自使用无线电频率，是否干扰无线电通讯秩序，是否情节严重。"] },
   fun f =>
     (((f.violatesNationalRegulations.and
       (f.setsUpOrUsesRadioStationWithoutAuthorization.or
         f.usesRadioFrequencyWithoutAuthorization)).and
       f.interferesWithRadioCommunicationOrder).and f.seriousCircumstances)⟩

theorem art288_radio_communication_elements_iff (f : RadioCommunicationOrderFacts) :
    art288RadioCommunicationElements.expected f = .established ↔
      f.violatesNationalRegulations = .established ∧
      (f.setsUpOrUsesRadioStationWithoutAuthorization = .established ∨
        f.usesRadioFrequencyWithoutAuthorization = .established) ∧
      f.interferesWithRadioCommunicationOrder = .established ∧
      f.seriousCircumstances = .established := by
  unfold art288RadioCommunicationElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art288_radio_communication_elements_negated_iff (f : RadioCommunicationOrderFacts) :
    art288RadioCommunicationElements.expected f = .negated ↔
      f.violatesNationalRegulations = .negated ∨
      (f.setsUpOrUsesRadioStationWithoutAuthorization = .negated ∧
        f.usesRadioFrequencyWithoutAuthorization = .negated) ∨
      f.interferesWithRadioCommunicationOrder = .negated ∨
      f.seriousCircumstances = .negated := by
  unfold art288RadioCommunicationElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art288_radio_communication_elements_edges :
    art288RadioCommunicationElements.expected ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art288RadioCommunicationElements.expected ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art288RadioCommunicationElements.expected ⟨.negated, .established, .negated, .established, .established⟩ = .negated ∧
    art288RadioCommunicationElements.expected ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art288RadioCommunicationElements.expected ⟨.established, .established, .negated, .negated, .established⟩ = .negated ∧
    art288RadioCommunicationElements.expected ⟨.established, .established, .negated, .established, .negated⟩ = .negated ∧
    art288RadioCommunicationElements.expected ⟨.established, .undetermined, .negated, .established, .established⟩ = .undetermined ∧
    art288RadioCommunicationElements.expected ⟨.undetermined, .established, .negated, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第288条第1款两档法定刑：基本档与情节特别严重的加重档 -/

@[legal_model] structure RadioCommunicationPenaltyFacts where
  /-- 第288条第1款的构成要件成立（含情节严重）。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第288条第1款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制”基本档，
第二分量为“情节特别严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art288PenaltyTiers :
    LegalModel (RadioCommunicationPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 288 "1"
       "违反国家规定，擅自设置、使用无线电台（站），或者擅自使用无线电频率，干扰无线电通讯秩序，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非特别严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。构成要件成立且情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。"
     scopeNote := "只核第288条第1款的两档选择。罚金适用方式依原文列明，不由本模型判定。“情节特别严重”的认定、具体刑种及罚金数额由外部核定。"
     externalFacts := ["第288条第1款的构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art288_penalty_tiers_iff (f : RadioCommunicationPenaltyFacts) :
    ((art288PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art288PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art288PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art288_penalty_tiers_negated_iff (f : RadioCommunicationPenaltyFacts) :
    ((art288PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art288PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art288PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art288_penalty_tiers_exclusive (f : RadioCommunicationPenaltyFacts) :
    ¬ ((art288PenaltyTiers.expected f).1 = .established ∧
        (art288PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art288_penalty_tiers_edges :
    (art288PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art288PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art288PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art288PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art288PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art288PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art288PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art288PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第288条第1款有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure RadioCommunicationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art288BasicFixedTermBounds :
    LegalModel (RadioCommunicationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 288 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第288条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、罚金不在本模型。"
     scopeNote := "只核第288条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art288_basic_fixed_term_bounds_iff (f : RadioCommunicationFixedTermFacts) :
    art288BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art288BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art288_basic_fixed_term_bounds_negated_iff (f : RadioCommunicationFixedTermFacts) :
    art288BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art288BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art288_basic_fixed_term_bounds_edges :
    art288BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art288BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art288BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art288BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art288AggravatedFixedTermBounds :
    LegalModel (RadioCommunicationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 288 "1"
       "情节特别严重的，处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第288条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；并处罚金不在本模型。"
     scopeNote := "只核第288条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art288_aggravated_fixed_term_bounds_iff (f : RadioCommunicationFixedTermFacts) :
    art288AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art288AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art288_aggravated_fixed_term_bounds_negated_iff (f : RadioCommunicationFixedTermFacts) :
    art288AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art288AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art288_aggravated_fixed_term_bounds_edges :
    art288AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art288AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art288AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art288AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第288条第2款：单位犯罪 -/

@[legal_model] structure RadioCommunicationUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第288条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art288UnitCrime :
    LegalModel (RadioCommunicationUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 288 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第288条第1款之罪的，第288条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第288条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第288条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art288_unit_crime_iff (f : RadioCommunicationUnitFacts) :
    art288UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art288UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art288_unit_crime_negated_iff (f : RadioCommunicationUnitFacts) :
    art288UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art288UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art288_unit_crime_edges :
    art288UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art288UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art288UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art288UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art288RadioCommunicationElements.reading.source.provision.article.base,
        art288RadioCommunicationElements.reading.source.provision.paragraph),
      (art288PenaltyTiers.reading.source.provision.article.base,
        art288PenaltyTiers.reading.source.provision.paragraph),
      (art288BasicFixedTermBounds.reading.source.provision.article.base,
        art288BasicFixedTermBounds.reading.source.provision.paragraph),
      (art288AggravatedFixedTermBounds.reading.source.provision.article.base,
        art288AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art288UnitCrime.reading.source.provision.article.base,
        art288UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(288, "1"), (288, "1"), (288, "1"), (288, "1"), (288, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art288BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art288AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalRadioCommunicationOrder
