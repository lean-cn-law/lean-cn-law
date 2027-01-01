import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十五条：办理偷越国（边）境人员出入境证件罪、放行偷越国（边）境人员罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十五条：

负责办理护照、签证以及其他出入境证件的国家机关工作人员，对明知是企图偷越国（边）境的人员，予以办理出入境证件的，或者边防、海关等国家机关工作人员，对明知是偷越国（边）境的人员，予以放行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第415条：
构成要件为“（对明知是企图偷越国（边）境的人员予以办理出入境证件 ∨ 对明知是偷越国（边）境的人员予以放行）”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上七年以下 = 36 至 84 个月）。
拘役不在本模型。

本模块不认定立法缺陷。“负责办理护照、签证以及其他出入境证件的国家机关工作人员”“边防、海关等国家机关工作人员”
“明知”“偷越国（边）境”“办理出入境证件”“放行”“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBorderCrossingStaffAbuse

open CnLaw CnLaw.Organization

/-! ## 一、第415条：办理偷越国（边）境人员出入境证件罪、放行偷越国（边）境人员罪的构成要件 -/

@[legal_model] structure BorderCrossingStaffAbuseFacts where
  /-- 负责办理出入境证件的国家机关工作人员，对明知是企图偷越国（边）境的人员，予以办理出入境证件。 -/
  issuesEntryExitDocumentToKnownIllegalCrosser : FactStatus
  /-- 边防、海关等国家机关工作人员，对明知是偷越国（边）境的人员，予以放行。 -/
  releasesKnownIllegalBorderCrosser : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art415Elements :
    LegalModel (BorderCrossingStaffAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 415 "1"
       "负责办理护照、签证以及其他出入境证件的国家机关工作人员，对明知是企图偷越国（边）境的人员，予以办理出入境证件的，或者边防、海关等国家机关工作人员，对明知是偷越国（边）境的人员，予以放行的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "（为明知是企图偷越国（边）境的人员办理出入境证件 ∨ 对明知是偷越国（边）境的人员予以放行）的，第415条办理偷越国（边）境人员出入境证件罪或放行偷越国（边）境人员罪的构成要件成立；两种行为均不成立的不成立。"
     scopeNote := "只核第415条的构成要件：两种行为择一；“负责办理护照、签证以及其他出入境证件的国家机关工作人员”“边防、海关等国家机关工作人员”“明知”“偷越国（边）境”“办理出入境证件”“放行”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否负责办理出入境证件的国家机关工作人员为明知是企图偷越国（边）境的人员办理出入境证件，是否边防、海关等国家机关工作人员对明知是偷越国（边）境的人员予以放行。"] },
   fun f =>
     f.issuesEntryExitDocumentToKnownIllegalCrosser.or
       f.releasesKnownIllegalBorderCrosser⟩

theorem art415_elements_iff (f : BorderCrossingStaffAbuseFacts) :
    art415Elements.expected f = .established ↔
      (f.issuesEntryExitDocumentToKnownIllegalCrosser = .established ∨
        f.releasesKnownIllegalBorderCrosser = .established) := by
  unfold art415Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art415_elements_negated_iff (f : BorderCrossingStaffAbuseFacts) :
    art415Elements.expected f = .negated ↔
      (f.issuesEntryExitDocumentToKnownIllegalCrosser = .negated ∧
        f.releasesKnownIllegalBorderCrosser = .negated) := by
  unfold art415Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art415_elements_edges :
    art415Elements.expected ⟨.established, .negated⟩ = .established ∧
    art415Elements.expected ⟨.negated, .established⟩ = .established ∧
    art415Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art415Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art415Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第415条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure BorderCrossingStaffAbusePenaltyFacts where
  /-- 第415条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第415条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑”情节严重档。 -/
@[legal_model] def art415PenaltyTiers :
    LegalModel (BorderCrossingStaffAbusePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 415 "1"
       "情节严重的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 415 "1"
         "处三年以下有期徒刑或者拘役",
         .relatedProvision,
         "第415条前半句规定基本档三年以下有期徒刑或者拘役；后半句规定情节严重的，处三年以上七年以下有期徒刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第415条的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第415条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art415_penalty_tiers_iff (f : BorderCrossingStaffAbusePenaltyFacts) :
    ((art415PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art415PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art415PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art415_penalty_tiers_negated_iff (f : BorderCrossingStaffAbusePenaltyFacts) :
    ((art415PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art415PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art415PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art415_penalty_tiers_exclusive (f : BorderCrossingStaffAbusePenaltyFacts) :
    ¬ ((art415PenaltyTiers.expected f).1 = .established ∧
        (art415PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art415_penalty_tiers_edges :
    (art415PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art415PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art415PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art415PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art415PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art415PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art415PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art415PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第415条有期徒刑幅度：基本档 6–36 月、情节严重档 36–84 月（第45条、第99条） -/

@[legal_model] structure BorderCrossingStaffAbuseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art415BasicFixedTermBounds :
    LegalModel (BorderCrossingStaffAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 415 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第415条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第415条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第415条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art415_basic_fixed_term_bounds_iff (f : BorderCrossingStaffAbuseFixedTermFacts) :
    art415BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art415BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art415_basic_fixed_term_bounds_negated_iff (f : BorderCrossingStaffAbuseFixedTermFacts) :
    art415BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art415BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art415_basic_fixed_term_bounds_edges :
    art415BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art415BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art415BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art415BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art415AggravatedFixedTermBounds :
    LegalModel (BorderCrossingStaffAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 415 "1"
       "情节严重的，处三年以上七年以下有期徒刑"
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
     conclusion := "第415条情节严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第415条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art415_aggravated_fixed_term_bounds_iff (f : BorderCrossingStaffAbuseFixedTermFacts) :
    art415AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art415AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art415_aggravated_fixed_term_bounds_negated_iff (f : BorderCrossingStaffAbuseFixedTermFacts) :
    art415AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art415AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art415_aggravated_fixed_term_bounds_edges :
    art415AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art415AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art415AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art415AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art415Elements.reading.source.provision.article.base,
        art415Elements.reading.source.provision.paragraph),
      (art415PenaltyTiers.reading.source.provision.article.base,
        art415PenaltyTiers.reading.source.provision.paragraph),
      (art415BasicFixedTermBounds.reading.source.provision.article.base,
        art415BasicFixedTermBounds.reading.source.provision.paragraph),
      (art415AggravatedFixedTermBounds.reading.source.provision.article.base,
        art415AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(415, "1"), (415, "1"), (415, "1"), (415, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art415BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art415AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art415PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [415] := rfl

end CnLaw.Semantics.CriminalBorderCrossingStaffAbuse
