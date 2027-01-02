import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十八条：违规出具金融票证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百八十八条：银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、
票据、存单、资信证明，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上
有期徒刑。

单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的
规定处罚。

本模块核验第188条：第1款构成要件（银行或者其他金融机构的工作人员 ∧ 违反规定 ∧ 为他人出具 ∧
（信用证 ∨ 其他保函 ∨ 票据 ∨ 存单 ∨ 资信证明） ∧ 情节严重）、第1款两档法定刑（基本档与
情节特别严重的加重档）、第1款两档有期徒刑幅度（基本档 6–60 个月、加重档 60–180 个月，
第45条、第99条）、第2款单位犯前款罪的双罚转致。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“违反规定”“为他人出具”“信用证”
“其他保函”“票据”“存单”“资信证明”“情节严重”“情节特别严重”“单位”“直接负责的主管
人员和其他直接责任人员”的认定，拘役、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权
解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalFinancialInstruments

open CnLaw CnLaw.Organization

/-! ## 一、第188条第1款：违规出具金融票证罪的构成要件 -/

@[legal_model] structure Art188ElementsFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  financialInstitutionStaff : FactStatus
  /-- 违反规定。 -/
  violatesRegulations : FactStatus
  /-- 为他人出具。 -/
  issuesForOthers : FactStatus
  /-- 信用证。 -/
  issuesLetterOfCredit : FactStatus
  /-- 其他保函。 -/
  issuesOtherGuaranteeLetter : FactStatus
  /-- 票据。 -/
  issuesNegotiableInstrument : FactStatus
  /-- 存单。 -/
  issuesCertificateOfDeposit : FactStatus
  /-- 资信证明。 -/
  issuesCreditReferenceCertificate : FactStatus
  /-- 情节严重。 -/
  circumstancesSerious : FactStatus
  deriving DecidableEq, Repr

/-- 第188条第1款五种金融票证（信用证 ∨ 其他保函 ∨ 票据 ∨ 存单 ∨ 资信证明）的三值强 Kleene
析取：任一种成立即成立，五种均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第188条第1款信用证或者其他保函、票据、存单、资信证明五种金融票证的三值析取辅助函数"]
def art188QualifyingInstruments (f : Art188ElementsFacts) : FactStatus :=
  (f.issuesLetterOfCredit.or f.issuesOtherGuaranteeLetter).or
    (f.issuesNegotiableInstrument.or
      (f.issuesCertificateOfDeposit.or f.issuesCreditReferenceCertificate))

theorem art188_qualifying_instruments_established_iff (f : Art188ElementsFacts) :
    art188QualifyingInstruments f = .established ↔
      f.issuesLetterOfCredit = .established ∨
        f.issuesOtherGuaranteeLetter = .established ∨
          f.issuesNegotiableInstrument = .established ∨
            f.issuesCertificateOfDeposit = .established ∨
              f.issuesCreditReferenceCertificate = .established := by
  unfold art188QualifyingInstruments
  simp only [FactStatus.or_eq_established_iff] <;> grind

theorem art188_qualifying_instruments_negated_iff (f : Art188ElementsFacts) :
    art188QualifyingInstruments f = .negated ↔
      f.issuesLetterOfCredit = .negated ∧
        f.issuesOtherGuaranteeLetter = .negated ∧
          f.issuesNegotiableInstrument = .negated ∧
            f.issuesCertificateOfDeposit = .negated ∧
              f.issuesCreditReferenceCertificate = .negated := by
  unfold art188QualifyingInstruments
  simp only [FactStatus.or_eq_negated_iff] <;> grind

@[legal_model] def art188Elements :
    LegalModel (Art188ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的，第188条第1款违规出具金融票证罪构成要件成立；主体、违反规定、为他人出具、五种金融票证之一或情节严重任一要件不成立的不成立。"
     scopeNote := "只核第188条第1款构成要件：银行或者其他金融机构的工作人员 ∧ 违反规定 ∧ 为他人出具 ∧ （信用证 ∨ 其他保函 ∨ 票据 ∨ 存单 ∨ 资信证明） ∧ 情节严重；“银行或者其他金融机构的工作人员”“违反规定”“为他人出具”“信用证”“其他保函”“票据”“存单”“资信证明”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否违反规定，是否为他人出具，是否出具信用证、其他保函、票据、存单或资信证明，是否情节严重。"] },
   fun f => f.financialInstitutionStaff.and
     (f.violatesRegulations.and
       (f.issuesForOthers.and
         ((art188QualifyingInstruments f).and f.circumstancesSerious)))⟩

theorem art188_elements_iff (f : Art188ElementsFacts) :
    art188Elements.expected f = .established ↔
      f.financialInstitutionStaff = .established ∧
        f.violatesRegulations = .established ∧ f.issuesForOthers = .established ∧
          (art188QualifyingInstruments f) = .established ∧
            f.circumstancesSerious = .established := by
  unfold art188Elements
  simp only [FactStatus.and_eq_established_iff] <;> grind

theorem art188_elements_negated_iff (f : Art188ElementsFacts) :
    art188Elements.expected f = .negated ↔
      f.financialInstitutionStaff = .negated ∨ f.violatesRegulations = .negated ∨
        f.issuesForOthers = .negated ∨ (art188QualifyingInstruments f) = .negated ∨
          f.circumstancesSerious = .negated := by
  unfold art188Elements
  simp only [FactStatus.and_eq_negated_iff] <;> grind

theorem art188_elements_edges :
    art188Elements.expected ⟨.established, .established, .established,
        .established, .negated, .negated, .negated, .negated, .established⟩ =
        .established ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .established, .negated, .negated, .negated, .established⟩ =
        .established ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .established, .negated, .negated, .established⟩ =
        .established ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .negated, .established, .negated, .established⟩ =
        .established ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .negated, .negated, .established, .established⟩ =
        .established ∧
    art188Elements.expected ⟨.negated, .established, .established,
        .established, .negated, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art188Elements.expected ⟨.established, .negated, .established,
        .established, .negated, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art188Elements.expected ⟨.established, .established, .established,
        .established, .negated, .negated, .negated, .negated, .negated⟩ =
        .negated ∧
    art188Elements.expected ⟨.undetermined, .established, .established,
        .established, .negated, .negated, .negated, .negated, .established⟩ =
        .undetermined ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .negated, .negated, .undetermined, .established⟩ =
        .undetermined ∧
    art188Elements.expected ⟨.established, .established, .negated,
        .established, .negated, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art188Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .negated, .negated, .undetermined, .negated⟩ =
        .negated := by
  decide

/-! ## 二、第188条第1款两档法定刑：基本档与情节特别严重加重档 -/

@[legal_model] structure Art188PenaltyFacts where
  /-- 第188条第1款基本构成要件成立（含情节严重）。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  circumstancesEspeciallySerious : FactStatus
  deriving DecidableEq, Repr

/-- 第188条第1款两档法定刑分量：第一分量为“处五年以下有期徒刑或者拘役”基本档，第二分量为
“情节特别严重的，处五年以上有期徒刑”加重档。加重档情节成立时优先适用加重档，两档互斥。 -/
@[legal_model] def art188PenaltyTiers :
    LegalModel (Art188PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "银行或者其他金融机构的工作人员违反规定，为他人出具信用证或者其他保函、票据、存单、资信证明，情节严重的，处五年以下有期徒刑或者拘役；情节特别严重的，处五年以上有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "第188条第1款基本构成要件成立且情节特别严重为否定 → 基本档（处五年以下有期徒刑或者拘役）；构成要件成立且情节特别严重 → 加重档（处五年以上有期徒刑）；两档互斥。"
     scopeNote := "只核第188条第1款两档法定刑选择：情节特别严重成立进入加重档，否定且基本构成要件成立为基本档；拘役、宣告刑裁量不在本模型。"
     externalFacts := ["第188条第1款基本构成要件是否成立，情节是否特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.circumstancesEspeciallySerious.not,
      f.elementsEstablished.and f.circumstancesEspeciallySerious)⟩

theorem art188_penalty_tiers_iff (f : Art188PenaltyFacts) :
    ((art188PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.circumstancesEspeciallySerious = .negated) ∧
    ((art188PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.circumstancesEspeciallySerious = .established) := by
  unfold art188PenaltyTiers
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art188_penalty_tiers_negated_iff (f : Art188PenaltyFacts) :
    ((art188PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.circumstancesEspeciallySerious = .established) ∧
    ((art188PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.circumstancesEspeciallySerious = .negated) := by
  unfold art188PenaltyTiers
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art188_penalty_tiers_exclusive (f : Art188PenaltyFacts) :
    ¬ ((art188PenaltyTiers.expected f).1 = .established ∧
        (art188PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art188_penalty_tiers_edges :
    (art188PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art188PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art188PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art188PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art188PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art188PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art188PenaltyTiers.expected ⟨.negated, .negated⟩).1 = .negated ∧
    (art188PenaltyTiers.expected ⟨.negated, .negated⟩).2 = .negated ∧
    (art188PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art188PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined ∧
    (art188PenaltyTiers.expected ⟨.undetermined, .negated⟩).1 = .undetermined ∧
    (art188PenaltyTiers.expected ⟨.undetermined, .negated⟩).2 = .negated := by
  decide

/-! ## 三、第188条第1款两档有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure Art188FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art188BasicFixedTermBounds :
    LegalModel (Art188FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "情节严重的，处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第188条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第188条基本档“五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第188条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art188_basic_fixed_term_bounds_iff (f : Art188FixedTermFacts) :
    art188BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art188BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art188_basic_fixed_term_bounds_negated_iff (f : Art188FixedTermFacts) :
    art188BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art188BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art188_basic_fixed_term_bounds_edges :
    art188BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art188BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art188BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art188BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art188AggravatedFixedTermBounds :
    LegalModel (Art188FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "1"
       "情节特别严重的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第188条加重档“五年以上有期徒刑”的单一有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑部分以60个月为下限且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第188条加重档“五年以上有期徒刑”的有期徒刑部分宣告刑月数须在 60 至 180 个月之间（含本数，第45条十五年上限）。"
     scopeNote := "只核第188条加重档有期徒刑部分的闭区间（60个月下限、第45条十五年上限180个月）；减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art188_aggravated_fixed_term_bounds_iff (f : Art188FixedTermFacts) :
    art188AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art188AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art188_aggravated_fixed_term_bounds_negated_iff (f : Art188FixedTermFacts) :
    art188AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art188AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art188_aggravated_fixed_term_bounds_edges :
    art188AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art188AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art188AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art188AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第188条第2款：单位犯前款罪的双罚转致 -/

@[legal_model] structure Art188UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第188条第1款之罪。 -/
  commitsParagraph1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art188UnitCrime :
    LegalModel (Art188UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 188 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第188条第1款之罪的，第188条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     scopeNote := "只核第188条第2款的适用条件：单位 ∧ 犯第188条第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照前款的量刑由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第188条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraph1Crime⟩

theorem art188_unit_crime_iff (f : Art188UnitCrimeFacts) :
    art188UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraph1Crime = .established := by
  unfold art188UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art188_unit_crime_negated_iff (f : Art188UnitCrimeFacts) :
    art188UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraph1Crime = .negated := by
  unfold art188UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art188_unit_crime_edges :
    art188UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art188UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art188UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art188UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art188UnitCrime.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art188Elements.reading.source.provision.article.base,
        art188Elements.reading.source.provision.paragraph),
      (art188PenaltyTiers.reading.source.provision.article.base,
        art188PenaltyTiers.reading.source.provision.paragraph),
      (art188BasicFixedTermBounds.reading.source.provision.article.base,
        art188BasicFixedTermBounds.reading.source.provision.paragraph),
      (art188AggravatedFixedTermBounds.reading.source.provision.article.base,
        art188AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art188UnitCrime.reading.source.provision.article.base,
        art188UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(188, "1"), (188, "1"), (188, "1"), (188, "1"), (188, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art188BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art188AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalIllegalFinancialInstruments
