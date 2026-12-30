import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十一条：违规披露、不披露重要信息罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十一条：

第一款：依法负有信息披露义务的公司、企业向股东和社会公众提供虚假的或者隐瞒重要事实的财务会计报告，或者对依法应当披露的其他重要信息不按照规定披露，严重损害股东或者其他人利益，或者有其他严重情节的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。

第二款：前款规定的公司、企业的控股股东、实际控制人实施或者组织、指使实施前款行为的，或者隐瞒相关事项导致前款规定的情形发生的，依照前款的规定处罚。

第三款：犯前款罪的控股股东、实际控制人是单位的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第161条：
第一款构成要件为“依法负有信息披露义务的公司、企业 ∧ 违规披露或者不按规定披露（聚合条文明列的行为方式） ∧ 严重损害股东或者其他人利益或者有其他严重情节 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员”；
法定刑分基本档与情节特别严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上十年以下 = 60 至 120 个月）。拘役、罚金不在本模型；
第二款控股股东、实际控制人的依照前款处罚与第三款单位控股股东、实际控制人犯罪不在本模型。

本模块不认定立法缺陷。“信息披露义务”“虚假的或者隐瞒重要事实的财务会计报告”“不按照规定披露”“严重损害股东或者其他人利益”
“其他严重情节”“情节特别严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDisclosureViolation

open CnLaw CnLaw.Organization

/-! ## 一、第161条第一款：违规披露、不披露重要信息罪的构成要件 -/

@[legal_model] structure DisclosureViolationFacts where
  /-- 依法负有信息披露义务的公司、企业。 -/
  isDisclosureObligatedCompany : FactStatus
  /-- 向股东和社会公众提供虚假的或者隐瞒重要事实的财务会计报告，或者对依法应当披露的其他重要信息不按照规定披露（聚合条文明列的行为方式）。 -/
  violatesDisclosureObligation : FactStatus
  /-- 严重损害股东或者其他人利益，或者有其他严重情节（聚合条文明列的情形）。 -/
  seriouslyHarmsOrSeriousCircumstances : FactStatus
  /-- 处罚对象为直接负责的主管人员和其他直接责任人员。 -/
  isDirectlyResponsiblePersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art161Elements :
    LegalModel (DisclosureViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 161 "1"
       "依法负有信息披露义务的公司、企业向股东和社会公众提供虚假的或者隐瞒重要事实的财务会计报告，或者对依法应当披露的其他重要信息不按照规定披露，严重损害股东或者其他人利益，或者有其他严重情节的，对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "依法负有信息披露义务的公司、企业 ∧ 实施违规披露或者不按规定披露行为 ∧ 严重损害股东或者其他人利益或者有其他严重情节 ∧ 处罚对象为直接负责的主管人员和其他直接责任人员的，第161条第一款违规披露、不披露重要信息罪的构成要件成立；四要件之一不成立的不成立。"
     scopeNote := "只核第161条第一款的构成要件：“信息披露义务”“虚假的或者隐瞒重要事实的财务会计报告”“不按照规定披露”“严重损害股东或者其他人利益”“其他严重情节”“直接负责的主管人员和其他直接责任人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法负有信息披露义务的公司、企业，是否实施违规披露或者不按规定披露行为，是否严重损害股东或者其他人利益或者有其他严重情节，是否为直接负责的主管人员和其他直接责任人员。"] },
   fun f =>
     (((f.isDisclosureObligatedCompany.and f.violatesDisclosureObligation).and
       f.seriouslyHarmsOrSeriousCircumstances).and f.isDirectlyResponsiblePersonnel)⟩

theorem art161_elements_iff (f : DisclosureViolationFacts) :
    art161Elements.expected f = .established ↔
      (f.isDisclosureObligatedCompany = .established ∧
        f.violatesDisclosureObligation = .established ∧
        f.seriouslyHarmsOrSeriousCircumstances = .established ∧
        f.isDirectlyResponsiblePersonnel = .established) := by
  unfold art161Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art161_elements_negated_iff (f : DisclosureViolationFacts) :
    art161Elements.expected f = .negated ↔
      (f.isDisclosureObligatedCompany = .negated ∨
        f.violatesDisclosureObligation = .negated ∨
        f.seriouslyHarmsOrSeriousCircumstances = .negated ∨
        f.isDirectlyResponsiblePersonnel = .negated) := by
  unfold art161Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art161_elements_edges :
    art161Elements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art161Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art161Elements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art161Elements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art161Elements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art161Elements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art161Elements.expected ⟨.established, .established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第161条第一款两档法定刑：基本档与情节特别严重档 -/

@[legal_model] structure DisclosureViolationPenaltyFacts where
  /-- 第161条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第161条第一款两档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处或者单处罚金”基本档，
第二分量为“情节特别严重的，处五年以上十年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art161PenaltyTiers :
    LegalModel (DisclosureViolationPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 161 "1"
       "情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 161 "1"
         "处五年以下有期徒刑或者拘役，并处或者单处罚金",
         .relatedProvision,
         "第161条第一款前半句规定基本档五年以下有期徒刑或者拘役；后半句规定情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节未达特别严重的，处五年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立且情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     scopeNote := "只核第161条第一款基本档与情节特别严重档的选择；“情节特别严重”的认定与宣告刑裁量由外部核定；拘役、罚金不在本模型。"
     externalFacts := ["第161条第一款构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art161_penalty_tiers_iff (f : DisclosureViolationPenaltyFacts) :
    ((art161PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .negated) ∧
    ((art161PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art161PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art161_penalty_tiers_negated_iff (f : DisclosureViolationPenaltyFacts) :
    ((art161PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .established) ∧
    ((art161PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art161PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art161_penalty_tiers_exclusive (f : DisclosureViolationPenaltyFacts) :
    ¬ ((art161PenaltyTiers.expected f).1 = .established ∧
        (art161PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art161_penalty_tiers_edges :
    (art161PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art161PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art161PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art161PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art161PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art161PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art161PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art161PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第161条有期徒刑幅度：基本档 6–60 月、加重档 60–120 月（第45条、第99条） -/

@[legal_model] structure DisclosureViolationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art161BasicFixedTermBounds :
    LegalModel (DisclosureViolationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 161 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第161条第一款基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第161条第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第161条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art161_basic_fixed_term_bounds_iff (f : DisclosureViolationFixedTermFacts) :
    art161BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art161BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art161_basic_fixed_term_bounds_negated_iff (f : DisclosureViolationFixedTermFacts) :
    art161BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art161BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art161_basic_fixed_term_bounds_edges :
    art161BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art161BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art161BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art161BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art161AggravatedFixedTermBounds :
    LegalModel (DisclosureViolationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 161 "1"
       "情节特别严重的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第161条第一款情节特别严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第161条第一款情节特别严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art161_aggravated_fixed_term_bounds_iff (f : DisclosureViolationFixedTermFacts) :
    art161AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art161AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art161_aggravated_fixed_term_bounds_negated_iff (f : DisclosureViolationFixedTermFacts) :
    art161AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art161AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art161_aggravated_fixed_term_bounds_edges :
    art161AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art161AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art161AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art161AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art161Elements.reading.source.provision.article.base,
        art161Elements.reading.source.provision.paragraph),
      (art161PenaltyTiers.reading.source.provision.article.base,
        art161PenaltyTiers.reading.source.provision.paragraph),
      (art161BasicFixedTermBounds.reading.source.provision.article.base,
        art161BasicFixedTermBounds.reading.source.provision.paragraph),
      (art161AggravatedFixedTermBounds.reading.source.provision.article.base,
        art161AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(161, "1"), (161, "1"), (161, "1"), (161, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art161BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art161AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art161PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [161] := rfl

end CnLaw.Semantics.CriminalDisclosureViolation
