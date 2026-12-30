import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百六十四条：对非国家工作人员行贿罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一百六十四条：

第一款：为谋取不正当利益，给予公司、企业或者其他单位的工作人员以财物，数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大的，处三年以上十年以下有期徒刑，并处罚金。

第二款：为谋取不正当商业利益，给予外国公职人员或者国际公共组织官员以财物的，依照前款的规定处罚。

第三款：单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。

第四款：行贿人在被追诉前主动交待行贿行为的，可以减轻处罚或者免除处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第164条：
第一款构成要件为“为谋取不正当利益 ∧ 给予公司、企业或者其他单位的工作人员以财物 ∧ 数额较大”；
法定刑分基本档与数额巨大档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月）。拘役、罚金不在本模型；
第二款构成要件为“为谋取不正当商业利益 ∧ 给予外国公职人员或者国际公共组织官员以财物”（依照第一款的规定处罚）。
第三款单位犯罪、第四款被追诉前主动交待的减轻或者免除处罚不在本模型。

本模块不认定立法缺陷。“谋取不正当利益”“谋取不正当商业利益”“公司、企业或者其他单位的工作人员”“外国公职人员或者国际公共组织官员”
“数额较大”“数额巨大”“在被追诉前主动交待”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBribingCompanyEmployees

open CnLaw CnLaw.Organization

/-! ## 一、第164条第一款：对非国家工作人员行贿罪的构成要件 -/

@[legal_model] structure BribingCompanyEmployeesFacts where
  /-- 为谋取不正当利益。 -/
  seeksImproperBenefits : FactStatus
  /-- 给予公司、企业或者其他单位的工作人员以财物。 -/
  givesPropertyToCompanyEmployee : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art164Elements :
    LegalModel (BribingCompanyEmployeesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 164 "1"
       "为谋取不正当利益，给予公司、企业或者其他单位的工作人员以财物，数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "为谋取不正当利益 ∧ 给予公司、企业或者其他单位的工作人员以财物 ∧ 数额较大的，第164条第一款对非国家工作人员行贿罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第164条第一款的构成要件：“谋取不正当利益”“公司、企业或者其他单位的工作人员”“数额较大”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为谋取不正当利益，是否给予公司、企业或者其他单位的工作人员以财物，是否数额较大。"] },
   fun f =>
     (f.seeksImproperBenefits.and f.givesPropertyToCompanyEmployee).and
       f.amountRelativelyLarge⟩

theorem art164_elements_iff (f : BribingCompanyEmployeesFacts) :
    art164Elements.expected f = .established ↔
      (f.seeksImproperBenefits = .established ∧
        f.givesPropertyToCompanyEmployee = .established ∧
        f.amountRelativelyLarge = .established) := by
  unfold art164Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art164_elements_negated_iff (f : BribingCompanyEmployeesFacts) :
    art164Elements.expected f = .negated ↔
      (f.seeksImproperBenefits = .negated ∨
        f.givesPropertyToCompanyEmployee = .negated ∨
        f.amountRelativelyLarge = .negated) := by
  unfold art164Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art164_elements_edges :
    art164Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art164Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art164Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art164Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art164Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art164Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第164条第一款两档法定刑：基本档与数额巨大档 -/

@[legal_model] structure BribingCompanyEmployeesPenaltyFacts where
  /-- 第164条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第164条第一款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处罚金”基本档，
第二分量为“数额巨大的，处三年以上十年以下有期徒刑，并处罚金”加重档。 -/
@[legal_model] def art164PenaltyTiers :
    LegalModel (BribingCompanyEmployeesPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 164 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 164 "1"
         "处三年以下有期徒刑或者拘役，并处罚金",
         .relatedProvision,
         "第164条第一款前半句规定基本档三年以下有期徒刑或者拘役；后半句规定数额巨大的，处三年以上十年以下有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且数额未达巨大的，处三年以下有期徒刑或者拘役，并处罚金；构成要件成立且数额巨大的，处三年以上十年以下有期徒刑，并处罚金。"
     scopeNote := "只核第164条第一款基本档与数额巨大档的选择；“数额巨大”的认定与宣告刑裁量由外部核定；拘役、罚金不在本模型。"
     externalFacts := ["第164条第一款构成要件是否成立，是否数额巨大。"] },
   fun f =>
     (f.elementsEstablished.and f.amountHuge.not,
      f.elementsEstablished.and f.amountHuge)⟩

theorem art164_penalty_tiers_iff (f : BribingCompanyEmployeesPenaltyFacts) :
    ((art164PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .negated) ∧
    ((art164PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .established) := by
  unfold art164PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art164_penalty_tiers_negated_iff (f : BribingCompanyEmployeesPenaltyFacts) :
    ((art164PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established) ∧
    ((art164PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .negated) := by
  unfold art164PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art164_penalty_tiers_exclusive (f : BribingCompanyEmployeesPenaltyFacts) :
    ¬ ((art164PenaltyTiers.expected f).1 = .established ∧
        (art164PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art164_penalty_tiers_edges :
    (art164PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art164PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art164PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art164PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art164PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art164PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art164PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art164PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第164条有期徒刑幅度：基本档 6–36 月、加重档 36–120 月（第45条、第99条） -/

@[legal_model] structure BribingCompanyEmployeesFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art164BasicFixedTermBounds :
    LegalModel (BribingCompanyEmployeesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 164 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第164条第一款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第164条第一款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第164条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art164_basic_fixed_term_bounds_iff (f : BribingCompanyEmployeesFixedTermFacts) :
    art164BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art164BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art164_basic_fixed_term_bounds_negated_iff (f : BribingCompanyEmployeesFixedTermFacts) :
    art164BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art164BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art164_basic_fixed_term_bounds_edges :
    art164BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art164BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art164BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art164BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art164AggravatedFixedTermBounds :
    LegalModel (BribingCompanyEmployeesFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 164 "1"
       "数额巨大的，处三年以上十年以下有期徒刑"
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
     conclusion := "第164条第一款数额巨大档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第164条第一款数额巨大档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art164_aggravated_fixed_term_bounds_iff (f : BribingCompanyEmployeesFixedTermFacts) :
    art164AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art164AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art164_aggravated_fixed_term_bounds_negated_iff
    (f : BribingCompanyEmployeesFixedTermFacts) :
    art164AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art164AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art164_aggravated_fixed_term_bounds_edges :
    art164AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art164AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art164AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art164AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第164条第二款：对外国公职人员、国际公共组织官员行贿 -/

@[legal_model] structure BribingForeignOfficialsFacts where
  /-- 为谋取不正当商业利益。 -/
  seeksImproperBusinessBenefits : FactStatus
  /-- 给予外国公职人员或者国际公共组织官员以财物。 -/
  givesPropertyToForeignOfficial : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art164ForeignOfficialElements :
    LegalModel (BribingForeignOfficialsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 164 "2"
       "为谋取不正当商业利益，给予外国公职人员或者国际公共组织官员以财物的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "为谋取不正当商业利益 ∧ 给予外国公职人员或者国际公共组织官员以财物的，第164条第二款依照前款的规定处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第164条第二款的构成要件（依照前款的规定处罚）：“谋取不正当商业利益”“外国公职人员或者国际公共组织官员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为谋取不正当商业利益，是否给予外国公职人员或者国际公共组织官员以财物。"] },
   fun f => f.seeksImproperBusinessBenefits.and f.givesPropertyToForeignOfficial⟩

theorem art164_foreign_official_elements_iff (f : BribingForeignOfficialsFacts) :
    art164ForeignOfficialElements.expected f = .established ↔
      f.seeksImproperBusinessBenefits = .established ∧
        f.givesPropertyToForeignOfficial = .established := by
  unfold art164ForeignOfficialElements
  simp only [FactStatus.and_eq_established_iff]

theorem art164_foreign_official_elements_negated_iff (f : BribingForeignOfficialsFacts) :
    art164ForeignOfficialElements.expected f = .negated ↔
      f.seeksImproperBusinessBenefits = .negated ∨
        f.givesPropertyToForeignOfficial = .negated := by
  unfold art164ForeignOfficialElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art164_foreign_official_elements_edges :
    art164ForeignOfficialElements.expected ⟨.established, .established⟩ = .established ∧
    art164ForeignOfficialElements.expected ⟨.negated, .established⟩ = .negated ∧
    art164ForeignOfficialElements.expected ⟨.established, .negated⟩ = .negated ∧
    art164ForeignOfficialElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art164Elements.reading.source.provision.article.base,
        art164Elements.reading.source.provision.paragraph),
      (art164PenaltyTiers.reading.source.provision.article.base,
        art164PenaltyTiers.reading.source.provision.paragraph),
      (art164BasicFixedTermBounds.reading.source.provision.article.base,
        art164BasicFixedTermBounds.reading.source.provision.paragraph),
      (art164AggravatedFixedTermBounds.reading.source.provision.article.base,
        art164AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art164ForeignOfficialElements.reading.source.provision.article.base,
        art164ForeignOfficialElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(164, "1"), (164, "1"), (164, "1"), (164, "1"), (164, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art164BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art164AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第一款基本档）。
example : art164PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [164] := rfl

end CnLaw.Semantics.CriminalBribingCompanyEmployees
