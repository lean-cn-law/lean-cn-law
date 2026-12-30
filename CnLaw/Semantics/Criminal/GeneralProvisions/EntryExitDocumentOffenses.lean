import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十条：提供伪造、变造的出入境证件罪、出售出入境证件罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百二十条：

为他人提供伪造、变造的护照、签证等出入境证件，或者出售护照、签证等出入境证件的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第320条：
构成要件为“为他人提供伪造、变造的护照、签证等出入境证件 ∨ 出售护照、签证等出入境证件”；
法定刑分基本档与情节严重档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月；五年以上有期徒刑依第45条上限十五年 = 60 至 180 个月）。
本条无拘役、管制；罚金不在本模型。

本模块不认定立法缺陷。“伪造、变造”“出入境证件”“为他人提供”“出售”“情节严重”的认定与罚金数额，
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEntryExitDocumentOffenses

open CnLaw CnLaw.Organization

/-! ## 一、第320条：提供伪造、变造的出入境证件罪、出售出入境证件罪的构成要件 -/

@[legal_model] structure EntryExitDocumentOffenseFacts where
  /-- 为他人提供伪造、变造的护照、签证等出入境证件。 -/
  providesForgedOrAlteredEntryExitDocuments : FactStatus
  /-- 出售护照、签证等出入境证件。 -/
  sellsEntryExitDocuments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art320Elements :
    LegalModel (EntryExitDocumentOffenseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 320 "1"
       "为他人提供伪造、变造的护照、签证等出入境证件，或者出售护照、签证等出入境证件的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "为他人提供伪造、变造的护照、签证等出入境证件 ∨ 出售护照、签证等出入境证件的，第320条提供伪造、变造的出入境证件罪或出售出入境证件罪的构成要件成立；两种行为均不成立的不成立。"
     scopeNote := "只核第320条的构成要件：为他人提供伪造、变造的出入境证件 ∨ 出售出入境证件；“伪造、变造”“出入境证件”“为他人提供”“出售”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为他人提供伪造、变造的护照、签证等出入境证件，是否出售护照、签证等出入境证件。"] },
   fun f =>
     f.providesForgedOrAlteredEntryExitDocuments.or f.sellsEntryExitDocuments⟩

theorem art320_elements_iff (f : EntryExitDocumentOffenseFacts) :
    art320Elements.expected f = .established ↔
      (f.providesForgedOrAlteredEntryExitDocuments = .established ∨
        f.sellsEntryExitDocuments = .established) := by
  unfold art320Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art320_elements_negated_iff (f : EntryExitDocumentOffenseFacts) :
    art320Elements.expected f = .negated ↔
      (f.providesForgedOrAlteredEntryExitDocuments = .negated ∧
        f.sellsEntryExitDocuments = .negated) := by
  unfold art320Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art320_elements_edges :
    art320Elements.expected ⟨.established, .negated⟩ = .established ∧
    art320Elements.expected ⟨.negated, .established⟩ = .established ∧
    art320Elements.expected ⟨.negated, .negated⟩ = .negated ∧
    art320Elements.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art320Elements.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第320条两档法定刑：基本档与情节严重档 -/

@[legal_model] structure EntryExitDocumentPenaltyFacts where
  /-- 第320条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第320条两档法定刑分量：第一分量为“五年以下有期徒刑，并处罚金”基本档，
第二分量为“情节严重的，处五年以上有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art320PenaltyTiers :
    LegalModel (EntryExitDocumentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 320 "1"
       "情节严重的，处五年以上有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 320 "1"
         "处五年以下有期徒刑，并处罚金",
         .relatedProvision,
         "第320条前半句规定基本档五年以下有期徒刑，并处罚金；后半句规定情节严重的，处五年以上有期徒刑，并处罚金。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且不属情节严重的，处五年以下有期徒刑，并处罚金；构成要件成立且情节严重的，处五年以上有期徒刑，并处罚金。"
     scopeNote := "只核第320条的基本档与情节严重档选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第320条构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art320_penalty_tiers_iff (f : EntryExitDocumentPenaltyFacts) :
    ((art320PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art320PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art320PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art320_penalty_tiers_negated_iff (f : EntryExitDocumentPenaltyFacts) :
    ((art320PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art320PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art320PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art320_penalty_tiers_exclusive (f : EntryExitDocumentPenaltyFacts) :
    ¬ ((art320PenaltyTiers.expected f).1 = .established ∧
        (art320PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art320_penalty_tiers_edges :
    (art320PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art320PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art320PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art320PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art320PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art320PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art320PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art320PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第320条有期徒刑幅度：基本档 6–60 月、情节严重档 60–180 月（第45条、第99条） -/

@[legal_model] structure EntryExitDocumentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art320BasicFixedTermBounds :
    LegalModel (EntryExitDocumentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 320 "1"
       "处五年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第320条基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第320条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第320条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art320_basic_fixed_term_bounds_iff (f : EntryExitDocumentFixedTermFacts) :
    art320BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art320BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art320_basic_fixed_term_bounds_negated_iff (f : EntryExitDocumentFixedTermFacts) :
    art320BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art320BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art320_basic_fixed_term_bounds_edges :
    art320BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art320BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art320BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art320BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art320AggravatedFixedTermBounds :
    LegalModel (EntryExitDocumentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 320 "1"
       "情节严重的，处五年以上有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条情节严重档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第320条情节严重档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）；罚金不在本模型。"
     scopeNote := "只核第320条情节严重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art320_aggravated_fixed_term_bounds_iff (f : EntryExitDocumentFixedTermFacts) :
    art320AggravatedFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art320AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art320_aggravated_fixed_term_bounds_negated_iff (f : EntryExitDocumentFixedTermFacts) :
    art320AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 180 < f.sentencedMonths := by
  unfold art320AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art320_aggravated_fixed_term_bounds_edges :
    art320AggravatedFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art320AggravatedFixedTermBounds.expected ⟨60⟩ = .established ∧
    art320AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art320AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art320Elements.reading.source.provision.article.base,
        art320Elements.reading.source.provision.paragraph),
      (art320PenaltyTiers.reading.source.provision.article.base,
        art320PenaltyTiers.reading.source.provision.paragraph),
      (art320BasicFixedTermBounds.reading.source.provision.article.base,
        art320BasicFixedTermBounds.reading.source.provision.paragraph),
      (art320AggravatedFixedTermBounds.reading.source.provision.article.base,
        art320AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(320, "1"), (320, "1"), (320, "1"), (320, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art320BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art320AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条第1款基本档）。
example : art320PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [320] := rfl

end CnLaw.Semantics.CriminalEntryExitDocumentOffenses
