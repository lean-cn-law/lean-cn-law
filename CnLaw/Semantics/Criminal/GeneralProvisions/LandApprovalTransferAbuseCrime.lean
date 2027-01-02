import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十条：非法批准征收、征用、占用土地罪、非法低价出让国有土地使用权罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十条：

国家机关工作人员徇私舞弊，违反土地管理法规，滥用职权，非法批准征收、征用、占用土地，或者非法低价出让国有土地使用权，情节严重的，处三年以下有期徒刑或者拘役；致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第410条：
构成要件为“国家机关工作人员徇私舞弊、滥用职权 ∧ 违反土地管理法规 ∧ （非法批准征收、征用、占用土地 ∨ 非法低价出让国有土地使用权） ∧ 情节严重”；
法定刑分基本档与致使特别重大损失档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“国家机关工作人员”“徇私舞弊”“滥用职权”“土地管理法规”“非法批准征收、征用、占用土地”
“非法低价出让国有土地使用权”“情节严重”“特别重大损失”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLandApprovalTransferAbuse

open CnLaw CnLaw.Organization

/-! ## 一、第410条：非法批准征收、征用、占用土地罪、非法低价出让国有土地使用权罪的构成要件 -/

@[legal_model] structure LandApprovalTransferAbuseFacts where
  /-- 国家机关工作人员徇私舞弊，滥用职权。 -/
  stateOrganStaffEngagesInFavoritismAndAbuseOfPower : FactStatus
  /-- 违反土地管理法规。 -/
  violatesLandAdministrationRegulations : FactStatus
  /-- 非法批准征收、征用、占用土地。 -/
  illegallyApprovesLandExpropriationRequisitionOrOccupation : FactStatus
  /-- 非法低价出让国有土地使用权。 -/
  illegallyTransfersStateOwnedLandUseRightsAtLowPrice : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art410Elements :
    LegalModel (LandApprovalTransferAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 410 "1"
       "国家机关工作人员徇私舞弊，违反土地管理法规，滥用职权，非法批准征收、征用、占用土地，或者非法低价出让国有土地使用权，情节严重的，处三年以下有期徒刑或者拘役；致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "国家机关工作人员徇私舞弊、滥用职权 ∧ 违反土地管理法规 ∧ （非法批准征收、征用、占用土地 ∨ 非法低价出让国有土地使用权） ∧ 情节严重的，第410条非法批准征收、征用、占用土地罪或非法低价出让国有土地使用权罪的构成要件成立；国家机关工作人员徇私舞弊、滥用职权被否定、违反土地管理法规被否定、情节严重被否定，或者两类行为均被否定时不成立。"
     scopeNote := "只核第410条的构成要件：“国家机关工作人员”“徇私舞弊”“滥用职权”“土地管理法规”“非法批准征收、征用、占用土地”“非法低价出让国有土地使用权”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家机关工作人员徇私舞弊、滥用职权，是否违反土地管理法规，是否非法批准征收、征用、占用土地或者非法低价出让国有土地使用权，是否情节严重。"] },
   fun f =>
     ((f.stateOrganStaffEngagesInFavoritismAndAbuseOfPower.and
       f.violatesLandAdministrationRegulations).and
       (f.illegallyApprovesLandExpropriationRequisitionOrOccupation.or
         f.illegallyTransfersStateOwnedLandUseRightsAtLowPrice)).and
       f.seriousCircumstances⟩

theorem art410_elements_iff (f : LandApprovalTransferAbuseFacts) :
    art410Elements.expected f = .established ↔
      (f.stateOrganStaffEngagesInFavoritismAndAbuseOfPower = .established ∧
        f.violatesLandAdministrationRegulations = .established ∧
        (f.illegallyApprovesLandExpropriationRequisitionOrOccupation = .established ∨
          f.illegallyTransfersStateOwnedLandUseRightsAtLowPrice = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art410Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art410_elements_negated_iff (f : LandApprovalTransferAbuseFacts) :
    art410Elements.expected f = .negated ↔
      (f.stateOrganStaffEngagesInFavoritismAndAbuseOfPower = .negated ∨
        f.violatesLandAdministrationRegulations = .negated ∨
        (f.illegallyApprovesLandExpropriationRequisitionOrOccupation = .negated ∧
          f.illegallyTransfersStateOwnedLandUseRightsAtLowPrice = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art410Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art410_elements_edges :
    art410Elements.expected
        ⟨.established, .established, .established, .negated, .established⟩ = .established ∧
    art410Elements.expected
        ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art410Elements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .negated ∧
    art410Elements.expected
        ⟨.negated, .established, .established, .negated, .established⟩ = .negated ∧
    art410Elements.expected
        ⟨.established, .negated, .established, .negated, .established⟩ = .negated ∧
    art410Elements.expected
        ⟨.established, .established, .established, .negated, .negated⟩ = .negated ∧
    art410Elements.expected
        ⟨.established, .established, .undetermined, .negated, .established⟩ = .undetermined ∧
    art410Elements.expected
        ⟨.established, .established, .undetermined, .established, .established⟩ = .established ∧
    art410Elements.expected
        ⟨.established, .established, .established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第410条两档法定刑：基本档与致使特别重大损失档 -/

@[legal_model] structure LandApprovalTransferAbusePenaltyFacts where
  /-- 第410条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致使国家或者集体利益遭受特别重大损失。 -/
  causesEspeciallyMajorLossToStateOrCollectiveInterests : FactStatus
  deriving DecidableEq, Repr

/-- 第410条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art410PenaltyTiers :
    LegalModel (LandApprovalTransferAbusePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 410 "1"
       "致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 410 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第410条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致使国家或者集体利益遭受特别重大损失的，处三年以下有期徒刑或者拘役；构成要件成立且致使特别重大损失的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第410条的基本档与特别重大损失档选择；“特别重大损失”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第410条构成要件是否成立，是否致使国家或者集体利益遭受特别重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesEspeciallyMajorLossToStateOrCollectiveInterests.not,
      f.elementsEstablished.and f.causesEspeciallyMajorLossToStateOrCollectiveInterests)⟩

theorem art410_penalty_tiers_iff (f : LandApprovalTransferAbusePenaltyFacts) :
    ((art410PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateOrCollectiveInterests = .negated) ∧
    ((art410PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.causesEspeciallyMajorLossToStateOrCollectiveInterests = .established) := by
  unfold art410PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art410_penalty_tiers_negated_iff (f : LandApprovalTransferAbusePenaltyFacts) :
    ((art410PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateOrCollectiveInterests = .established) ∧
    ((art410PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.causesEspeciallyMajorLossToStateOrCollectiveInterests = .negated) := by
  unfold art410PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art410_penalty_tiers_exclusive (f : LandApprovalTransferAbusePenaltyFacts) :
    ¬ ((art410PenaltyTiers.expected f).1 = .established ∧
        (art410PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art410_penalty_tiers_edges :
    (art410PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art410PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art410PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art410PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art410PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art410PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art410PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art410PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第410条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure LandApprovalTransferAbuseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art410BasicFixedTermBounds :
    LegalModel (LandApprovalTransferAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 410 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第410条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第410条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第410条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art410_basic_fixed_term_bounds_iff (f : LandApprovalTransferAbuseFixedTermFacts) :
    art410BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art410BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art410_basic_fixed_term_bounds_negated_iff (f : LandApprovalTransferAbuseFixedTermFacts) :
    art410BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art410BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art410_basic_fixed_term_bounds_edges :
    art410BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art410BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art410BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art410BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art410AggravatedFixedTermBounds :
    LegalModel (LandApprovalTransferAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 410 "1"
       "致使国家或者集体利益遭受特别重大损失的，处三年以上七年以下有期徒刑"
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
     conclusion := "第410条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第410条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art410_aggravated_fixed_term_bounds_iff
    (f : LandApprovalTransferAbuseFixedTermFacts) :
    art410AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art410AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art410_aggravated_fixed_term_bounds_negated_iff
    (f : LandApprovalTransferAbuseFixedTermFacts) :
    art410AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art410AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art410_aggravated_fixed_term_bounds_edges :
    art410AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art410AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art410AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art410AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art410Elements.reading.source.provision.article.base,
        art410Elements.reading.source.provision.paragraph),
      (art410PenaltyTiers.reading.source.provision.article.base,
        art410PenaltyTiers.reading.source.provision.paragraph),
      (art410BasicFixedTermBounds.reading.source.provision.article.base,
        art410BasicFixedTermBounds.reading.source.provision.paragraph),
      (art410AggravatedFixedTermBounds.reading.source.provision.article.base,
        art410AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(410, "1"), (410, "1"), (410, "1"), (410, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art410BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art410AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art410PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [410] := rfl

end CnLaw.Semantics.CriminalLandApprovalTransferAbuse
