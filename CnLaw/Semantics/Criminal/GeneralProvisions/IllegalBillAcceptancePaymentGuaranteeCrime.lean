import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百八十九条：对违法票据承兑、付款、保证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百八十九条：银行或者其他金融机构的工作人员在票据业务中，对违反票据法规定的票据予以
承兑、付款或者保证，造成重大损失的，处五年以下有期徒刑或者拘役；造成特别重大损失的，处
五年以上有期徒刑。

单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的
规定处罚。

本模块核验第189条：第1款构成要件（银行或者其他金融机构的工作人员 ∧ 在票据业务中 ∧ 对违反
票据法规定的票据 ∧ （予以承兑 ∨ 予以付款 ∨ 予以保证） ∧ 造成重大损失）、第1款两档法定刑
（基本档与造成特别重大损失的加重档）、第1款两档有期徒刑幅度（基本档 6–60 个月、加重档
60–180 个月，第45条、第99条）、第2款单位犯前款罪的双罚转致。

本模块不认定立法缺陷。“银行或者其他金融机构的工作人员”“在票据业务中”“违反票据法规定的
票据”“承兑”“付款”“保证”“造成重大损失”“造成特别重大损失”“单位”“直接负责的主管
人员和其他直接责任人员”的认定，拘役、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权
解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalBillAcceptancePaymentGuarantee

open CnLaw CnLaw.Organization

/-! ## 一、第189条第1款：对违法票据承兑、付款、保证罪的构成要件 -/

@[legal_model] structure Art189ElementsFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  financialInstitutionStaff : FactStatus
  /-- 在票据业务中。 -/
  inBillBusiness : FactStatus
  /-- 对违反票据法规定的票据。 -/
  billViolatesBillLaw : FactStatus
  /-- 予以承兑。 -/
  acceptsBill : FactStatus
  /-- 予以付款。 -/
  paysBill : FactStatus
  /-- 予以保证。 -/
  guaranteesBill : FactStatus
  /-- 造成重大损失。 -/
  causesMajorLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第189条第1款三项行为（予以承兑 ∨ 予以付款 ∨ 予以保证）的三值强 Kleene 析取：
任一项成立即成立，三项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第189条第1款予以承兑、付款或者保证三项行为的三值析取辅助函数"]
def art189QualifyingActs (f : Art189ElementsFacts) : FactStatus :=
  (f.acceptsBill.or f.paysBill).or f.guaranteesBill

theorem art189_qualifying_acts_established_iff (f : Art189ElementsFacts) :
    art189QualifyingActs f = .established ↔
      f.acceptsBill = .established ∨ f.paysBill = .established ∨
        f.guaranteesBill = .established := by
  unfold art189QualifyingActs
  simp only [FactStatus.or_eq_established_iff] <;> grind

theorem art189_qualifying_acts_negated_iff (f : Art189ElementsFacts) :
    art189QualifyingActs f = .negated ↔
      f.acceptsBill = .negated ∧ f.paysBill = .negated ∧
        f.guaranteesBill = .negated := by
  unfold art189QualifyingActs
  simp only [FactStatus.or_eq_negated_iff] <;> grind

@[legal_model] def art189Elements :
    LegalModel (Art189ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 189 "1"
       "银行或者其他金融机构的工作人员在票据业务中，对违反票据法规定的票据予以承兑、付款或者保证，造成重大损失的"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员在票据业务中，对违反票据法规定的票据予以承兑、付款或者保证，造成重大损失的，第189条第1款对违法票据承兑、付款、保证罪构成要件成立；主体、票据业务、违反票据法规定的票据、三项行为之一或造成重大损失任一要件不成立的不成立。"
     scopeNote := "只核第189条第1款构成要件：银行或者其他金融机构的工作人员 ∧ 在票据业务中 ∧ 对违反票据法规定的票据 ∧ （予以承兑 ∨ 予以付款 ∨ 予以保证） ∧ 造成重大损失；“银行或者其他金融机构的工作人员”“在票据业务中”“违反票据法规定的票据”“承兑”“付款”“保证”“造成重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为银行或者其他金融机构的工作人员，是否在票据业务中，是否为违反票据法规定的票据，是否予以承兑、付款或者保证，是否造成重大损失。"] },
   fun f => f.financialInstitutionStaff.and
     (f.inBillBusiness.and
       (f.billViolatesBillLaw.and
         ((art189QualifyingActs f).and f.causesMajorLoss)))⟩

theorem art189_elements_iff (f : Art189ElementsFacts) :
    art189Elements.expected f = .established ↔
      f.financialInstitutionStaff = .established ∧
        f.inBillBusiness = .established ∧ f.billViolatesBillLaw = .established ∧
          (art189QualifyingActs f) = .established ∧ f.causesMajorLoss = .established := by
  unfold art189Elements
  simp only [FactStatus.and_eq_established_iff] <;> grind

theorem art189_elements_negated_iff (f : Art189ElementsFacts) :
    art189Elements.expected f = .negated ↔
      f.financialInstitutionStaff = .negated ∨ f.inBillBusiness = .negated ∨
        f.billViolatesBillLaw = .negated ∨ (art189QualifyingActs f) = .negated ∨
          f.causesMajorLoss = .negated := by
  unfold art189Elements
  simp only [FactStatus.and_eq_negated_iff] <;> grind

theorem art189_elements_edges :
    art189Elements.expected ⟨.established, .established, .established,
        .established, .negated, .negated, .established⟩ = .established ∧
    art189Elements.expected ⟨.established, .established, .established,
        .negated, .established, .negated, .established⟩ = .established ∧
    art189Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .established, .established⟩ = .established ∧
    art189Elements.expected ⟨.negated, .established, .established,
        .established, .negated, .negated, .established⟩ = .negated ∧
    art189Elements.expected ⟨.established, .negated, .established,
        .established, .negated, .negated, .established⟩ = .negated ∧
    art189Elements.expected ⟨.established, .established, .negated,
        .established, .negated, .negated, .established⟩ = .negated ∧
    art189Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .negated, .established⟩ = .negated ∧
    art189Elements.expected ⟨.established, .established, .established,
        .established, .negated, .negated, .negated⟩ = .negated ∧
    art189Elements.expected ⟨.undetermined, .established, .established,
        .established, .negated, .negated, .established⟩ = .undetermined ∧
    art189Elements.expected ⟨.established, .established, .established,
        .negated, .undetermined, .negated, .established⟩ = .undetermined ∧
    art189Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .undetermined, .established⟩ = .undetermined ∧
    art189Elements.expected ⟨.established, .established, .established,
        .negated, .negated, .undetermined, .negated⟩ = .negated := by
  decide

/-! ## 二、第189条第1款两档法定刑：基本档与造成特别重大损失加重档 -/

@[legal_model] structure Art189PenaltyFacts where
  /-- 第189条第1款基本构成要件成立（含造成重大损失）。 -/
  elementsEstablished : FactStatus
  /-- 造成特别重大损失。 -/
  causesEspeciallyMajorLoss : FactStatus
  deriving DecidableEq, Repr

/-- 第189条第1款两档法定刑分量：第一分量为“处五年以下有期徒刑或者拘役”基本档，第二分量为
“造成特别重大损失的，处五年以上有期徒刑”加重档。加重档情节成立时优先适用加重档，两档互斥。 -/
@[legal_model] def art189PenaltyTiers :
    LegalModel (Art189PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 189 "1"
       "银行或者其他金融机构的工作人员在票据业务中，对违反票据法规定的票据予以承兑、付款或者保证，造成重大损失的，处五年以下有期徒刑或者拘役；造成特别重大损失的，处五年以上有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "第189条第1款基本构成要件成立且造成特别重大损失为否定 → 基本档（处五年以下有期徒刑或者拘役）；构成要件成立且造成特别重大损失 → 加重档（处五年以上有期徒刑）；两档互斥。"
     scopeNote := "只核第189条第1款两档法定刑选择：造成特别重大损失成立进入加重档，否定且基本构成要件成立为基本档；拘役、宣告刑裁量不在本模型。"
     externalFacts := ["第189条第1款基本构成要件是否成立，是否造成特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallyMajorLoss.not,
      f.elementsEstablished.and f.causesEspeciallyMajorLoss)⟩

theorem art189_penalty_tiers_iff (f : Art189PenaltyFacts) :
    ((art189PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLoss = .negated) ∧
    ((art189PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLoss = .established) := by
  unfold art189PenaltyTiers
  cases f with
  | mk e l => cases e <;> cases l <;> decide

theorem art189_penalty_tiers_negated_iff (f : Art189PenaltyFacts) :
    ((art189PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallyMajorLoss = .established) ∧
    ((art189PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesEspeciallyMajorLoss = .negated) := by
  unfold art189PenaltyTiers
  cases f with
  | mk e l => cases e <;> cases l <;> decide

theorem art189_penalty_tiers_exclusive (f : Art189PenaltyFacts) :
    ¬ ((art189PenaltyTiers.expected f).1 = .established ∧
        (art189PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e l => cases e <;> cases l <;> decide

theorem art189_penalty_tiers_edges :
    (art189PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art189PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art189PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art189PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art189PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art189PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art189PenaltyTiers.expected ⟨.negated, .negated⟩).1 = .negated ∧
    (art189PenaltyTiers.expected ⟨.negated, .negated⟩).2 = .negated ∧
    (art189PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art189PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined ∧
    (art189PenaltyTiers.expected ⟨.undetermined, .negated⟩).1 = .undetermined ∧
    (art189PenaltyTiers.expected ⟨.undetermined, .negated⟩).2 = .negated := by
  decide

/-! ## 三、第189条第1款两档有期徒刑幅度：基本档 6–60 月、加重档 60–180 月（第45条、第99条） -/

@[legal_model] structure Art189FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art189BasicFixedTermBounds :
    LegalModel (Art189FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 189 "1"
       "造成重大损失的，处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第189条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第189条基本档“五年以下有期徒刑或者拘役”的有期徒刑部分月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第189条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art189_basic_fixed_term_bounds_iff (f : Art189FixedTermFacts) :
    art189BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art189BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art189_basic_fixed_term_bounds_negated_iff (f : Art189FixedTermFacts) :
    art189BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art189BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art189_basic_fixed_term_bounds_edges :
    art189BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art189BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art189BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art189BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art189AggravatedFixedTermBounds :
    LegalModel (Art189FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 189 "1"
       "造成特别重大损失的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第189条加重档“五年以上有期徒刑”的单一有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑部分以60个月为下限且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第189条加重档“五年以上有期徒刑”的有期徒刑部分宣告刑月数须在 60 至 180 个月之间（含本数，第45条十五年上限）。"
     scopeNote := "只核第189条加重档有期徒刑部分的闭区间（60个月下限、第45条十五年上限180个月）；减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art189_aggravated_fixed_term_bounds_iff (f : Art189FixedTermFacts) :
    art189AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art189AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art189_aggravated_fixed_term_bounds_negated_iff (f : Art189FixedTermFacts) :
    art189AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art189AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art189_aggravated_fixed_term_bounds_edges :
    art189AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art189AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art189AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art189AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第189条第2款：单位犯前款罪的双罚转致 -/

@[legal_model] structure Art189UnitCrimeFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第189条第1款之罪。 -/
  commitsParagraph1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art189UnitCrime :
    LegalModel (Art189UnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 189 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第189条第1款之罪的，第189条第2款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     scopeNote := "只核第189条第2款的适用条件：单位 ∧ 犯第189条第1款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定、对单位判处罚金的数额与对责任人员依照前款的量刑由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第189条第1款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraph1Crime⟩

theorem art189_unit_crime_iff (f : Art189UnitCrimeFacts) :
    art189UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraph1Crime = .established := by
  unfold art189UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art189_unit_crime_negated_iff (f : Art189UnitCrimeFacts) :
    art189UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraph1Crime = .negated := by
  unfold art189UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art189_unit_crime_edges :
    art189UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art189UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art189UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art189UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art189UnitCrime.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art189Elements.reading.source.provision.article.base,
        art189Elements.reading.source.provision.paragraph),
      (art189PenaltyTiers.reading.source.provision.article.base,
        art189PenaltyTiers.reading.source.provision.paragraph),
      (art189BasicFixedTermBounds.reading.source.provision.article.base,
        art189BasicFixedTermBounds.reading.source.provision.paragraph),
      (art189AggravatedFixedTermBounds.reading.source.provision.article.base,
        art189AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art189UnitCrime.reading.source.provision.article.base,
        art189UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(189, "1"), (189, "1"), (189, "1"), (189, "1"), (189, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art189BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art189AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalIllegalBillAcceptancePaymentGuarantee
