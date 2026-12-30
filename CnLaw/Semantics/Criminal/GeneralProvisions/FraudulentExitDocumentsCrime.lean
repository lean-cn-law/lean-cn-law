import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十九条：骗取出境证件罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百一十九条（两款）：

第一款：以劳务输出、经贸往来或者其他名义，弄虚作假，骗取护照、签证等出境证件，为组织他人偷越国（边）境使用的，处三年以下有期徒刑，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 单位犯罪」核验第319条：
第一款构成要件为“以劳务输出、经贸往来或者其他名义 ∧ 弄虚作假 ∧ 骗取护照、签证等出境证件 ∧ 为组织他人偷越国（边）境使用”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月）；本条无拘役、管制。
第二款以“单位 ∧ 犯第1款之罪”为单位犯罪适用条件。

本模块不认定立法缺陷。“劳务输出、经贸往来或者其他名义”“弄虚作假”“出境证件”“为组织他人偷越国（边）境使用”
“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFraudulentExitDocuments

open CnLaw CnLaw.Organization

/-! ## 一、第319条第1款：骗取出境证件罪的构成要件 -/

@[legal_model] structure FraudulentExitDocumentsFacts where
  /-- 以劳务输出、经贸往来或者其他名义。 -/
  underLaborExportTradeOrOtherPretext : FactStatus
  /-- 弄虚作假。 -/
  usesDeception : FactStatus
  /-- 骗取护照、签证等出境证件。 -/
  fraudulentlyObtainsExitDocuments : FactStatus
  /-- 为组织他人偷越国（边）境使用。 -/
  forUseInOrganizingOthersToCrossBorderIllegally : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art319Elements :
    LegalModel (FraudulentExitDocumentsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 319 "1"
       "以劳务输出、经贸往来或者其他名义，弄虚作假，骗取护照、签证等出境证件，为组织他人偷越国（边）境使用的，处三年以下有期徒刑，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "以劳务输出、经贸往来或者其他名义 ∧ 弄虚作假 ∧ 骗取护照、签证等出境证件 ∧ 为组织他人偷越国（边）境使用的，第319条第1款骗取出境证件罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第319条第1款的构成要件：“劳务输出、经贸往来或者其他名义”“弄虚作假”“出境证件”“为组织他人偷越国（边）境使用”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以劳务输出、经贸往来或者其他名义，是否弄虚作假，是否骗取护照、签证等出境证件，是否为组织他人偷越国（边）境使用。"] },
   fun f =>
     ((f.underLaborExportTradeOrOtherPretext.and f.usesDeception).and
       f.fraudulentlyObtainsExitDocuments).and
       f.forUseInOrganizingOthersToCrossBorderIllegally⟩

theorem art319_elements_iff (f : FraudulentExitDocumentsFacts) :
    art319Elements.expected f = .established ↔
      (f.underLaborExportTradeOrOtherPretext = .established ∧
        f.usesDeception = .established ∧
          f.fraudulentlyObtainsExitDocuments = .established ∧
            f.forUseInOrganizingOthersToCrossBorderIllegally = .established) := by
  unfold art319Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art319_elements_negated_iff (f : FraudulentExitDocumentsFacts) :
    art319Elements.expected f = .negated ↔
      (f.underLaborExportTradeOrOtherPretext = .negated ∨
        f.usesDeception = .negated ∨
          f.fraudulentlyObtainsExitDocuments = .negated ∨
            f.forUseInOrganizingOthersToCrossBorderIllegally = .negated) := by
  unfold art319Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art319_elements_edges :
    art319Elements.expected ⟨.established, .established, .established, .established⟩ =
        .established ∧
    art319Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art319Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art319Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art319Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art319Elements.expected ⟨.undetermined, .established, .established, .established⟩ =
        .undetermined ∧
    art319Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第319条第1款两档法定刑：基本档与情节严重档 -/

@[legal_model] structure FraudulentExitDocumentsPenaltyFacts where
  /-- 第319条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第319条第1款两档法定刑分量：第一分量为“三年以下有期徒刑，并处罚金”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art319PenaltyTiers :
    LegalModel (FraudulentExitDocumentsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 319 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 319 "1"
         "处三年以下有期徒刑，并处罚金",
         .relatedProvision,
         "第319条第1款前半句规定基本档三年以下有期徒刑，并处罚金；后半句规定情节严重的，处三年以上十年以下有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑，并处罚金；构成要件成立且情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     scopeNote := "只核第319条第1款的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第319条第1款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art319_penalty_tiers_iff (f : FraudulentExitDocumentsPenaltyFacts) :
    ((art319PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art319PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art319PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art319_penalty_tiers_negated_iff (f : FraudulentExitDocumentsPenaltyFacts) :
    ((art319PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art319PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art319PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art319_penalty_tiers_exclusive (f : FraudulentExitDocumentsPenaltyFacts) :
    ¬ ((art319PenaltyTiers.expected f).1 = .established ∧
        (art319PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art319_penalty_tiers_edges :
    (art319PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art319PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art319PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art319PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art319PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art319PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art319PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art319PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第319条第1款有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月（第45条、第99条） -/

@[legal_model] structure FraudulentExitDocumentsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art319BasicFixedTermBounds :
    LegalModel (FraudulentExitDocumentsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 319 "1"
       "处三年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第319条第1款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第319条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第319条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art319_basic_fixed_term_bounds_iff (f : FraudulentExitDocumentsFixedTermFacts) :
    art319BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art319BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art319_basic_fixed_term_bounds_negated_iff (f : FraudulentExitDocumentsFixedTermFacts) :
    art319BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art319BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art319_basic_fixed_term_bounds_edges :
    art319BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art319BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art319BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art319BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art319AggravatedFixedTermBounds :
    LegalModel (FraudulentExitDocumentsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 319 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第319条第1款情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第319条第1款情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art319_aggravated_fixed_term_bounds_iff (f : FraudulentExitDocumentsFixedTermFacts) :
    art319AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art319AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art319_aggravated_fixed_term_bounds_negated_iff
    (f : FraudulentExitDocumentsFixedTermFacts) :
    art319AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art319AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art319_aggravated_fixed_term_bounds_edges :
    art319AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art319AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art319AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art319AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第319条第2款：单位犯罪 -/

@[legal_model] structure FraudulentExitDocumentsUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第319条第1款之罪。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art319UnitCrime :
    LegalModel (FraudulentExitDocumentsUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 319 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第319条第1款之罪的，第319条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第319条第2款的适用条件：单位 ∧ 犯第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第319条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneCrime⟩

theorem art319_unit_crime_iff (f : FraudulentExitDocumentsUnitFacts) :
    art319UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneCrime = .established := by
  unfold art319UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art319_unit_crime_negated_iff (f : FraudulentExitDocumentsUnitFacts) :
    art319UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneCrime = .negated := by
  unfold art319UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art319_unit_crime_edges :
    art319UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art319UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art319UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art319UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art319Elements.reading.source.provision.article.base,
        art319Elements.reading.source.provision.paragraph),
      (art319PenaltyTiers.reading.source.provision.article.base,
        art319PenaltyTiers.reading.source.provision.paragraph),
      (art319BasicFixedTermBounds.reading.source.provision.article.base,
        art319BasicFixedTermBounds.reading.source.provision.paragraph),
      (art319AggravatedFixedTermBounds.reading.source.provision.article.base,
        art319AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art319UnitCrime.reading.source.provision.article.base,
        art319UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(319, "1"), (319, "1"), (319, "1"), (319, "1"), (319, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art319BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art319AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第1款基本档）。
example : art319PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [319] := rfl

end CnLaw.Semantics.CriminalFraudulentExitDocuments
