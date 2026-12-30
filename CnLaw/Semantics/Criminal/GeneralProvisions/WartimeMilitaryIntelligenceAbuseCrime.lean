import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十二条：隐瞒、谎报军情罪、拒传、假传军令罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十二条：

故意隐瞒、谎报军情或者拒传、假传军令，对作战造成危害的，处三年以上十年以下有期徒刑；致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第422条：
构成要件为“（故意隐瞒、谎报军情 ∨ 拒传、假传军令） ∧ 对作战造成危害”；
法定刑分基本档与致使重大损失档（两档互斥）；
有期徒刑幅度依第45条与第99条核定（三年以上十年以下 = 36 至 120 个月；十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。
无期徒刑、死刑不在本模型。

本模块不认定立法缺陷。“故意隐瞒”“谎报军情”“拒传、假传军令”“对作战造成危害”“重大损失”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeMilitaryIntelligenceAbuse

open CnLaw CnLaw.Organization

/-! ## 一、第422条：隐瞒、谎报军情罪、拒传、假传军令罪的构成要件 -/

@[legal_model] structure WartimeMilitaryIntelligenceAbuseFacts where
  /-- 故意隐瞒、谎报军情。 -/
  concealsOrFalselyReportsMilitaryIntelligence : FactStatus
  /-- 拒传、假传军令。 -/
  refusesOrFalselyTransmitsMilitaryOrders : FactStatus
  /-- 对作战造成危害。 -/
  harmsCombatOperations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art422Elements :
    LegalModel (WartimeMilitaryIntelligenceAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 422 "1"
       "故意隐瞒、谎报军情或者拒传、假传军令，对作战造成危害的，处三年以上十年以下有期徒刑；致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "（故意隐瞒、谎报军情 ∨ 拒传、假传军令） ∧ 对作战造成危害的，第422条隐瞒、谎报军情罪或拒传、假传军令罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第422条的构成要件：“故意隐瞒”“谎报军情”“拒传、假传军令”“对作战造成危害”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否故意隐瞒、谎报军情，是否拒传、假传军令，是否对作战造成危害。"] },
   fun f =>
     (f.concealsOrFalselyReportsMilitaryIntelligence.or
       f.refusesOrFalselyTransmitsMilitaryOrders).and f.harmsCombatOperations⟩

theorem art422_elements_iff (f : WartimeMilitaryIntelligenceAbuseFacts) :
    art422Elements.expected f = .established ↔
      ((f.concealsOrFalselyReportsMilitaryIntelligence = .established ∨
          f.refusesOrFalselyTransmitsMilitaryOrders = .established) ∧
        f.harmsCombatOperations = .established) := by
  unfold art422Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art422_elements_negated_iff (f : WartimeMilitaryIntelligenceAbuseFacts) :
    art422Elements.expected f = .negated ↔
      (f.concealsOrFalselyReportsMilitaryIntelligence = .negated ∧
        f.refusesOrFalselyTransmitsMilitaryOrders = .negated) ∨
      f.harmsCombatOperations = .negated := by
  unfold art422Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art422_elements_edges :
    art422Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art422Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art422Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art422Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art422Elements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art422Elements.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art422Elements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第422条两档法定刑：基本档与致使重大损失档 -/

@[legal_model] structure WartimeMilitaryIntelligenceAbusePenaltyFacts where
  /-- 第422条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 致使战斗、战役遭受重大损失。 -/
  causesMajorLossToBattleOrCampaign : FactStatus
  deriving DecidableEq, Repr

/-- 第422条两档法定刑分量：第一分量为“三年以上十年以下有期徒刑”基本档，
第二分量为“致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑”加重档。 -/
@[legal_model] def art422PenaltyTiers :
    LegalModel (WartimeMilitaryIntelligenceAbusePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 422 "1"
       "致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 422 "1"
         "处三年以上十年以下有期徒刑",
         .relatedProvision,
         "第422条前半句规定基本档三年以上十年以下有期徒刑；后半句规定致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未致使战斗、战役遭受重大损失的，处三年以上十年以下有期徒刑；构成要件成立且致使重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"
     scopeNote := "只核第422条的两档法定刑选择；“重大损失”的认定与宣告刑裁量由外部核定；无期徒刑、死刑不在本模型。"
     externalFacts := ["第422条构成要件是否成立，是否致使战斗、战役遭受重大损失。"] },
   fun f =>
     (f.elementsEstablished.and f.causesMajorLossToBattleOrCampaign.not,
      f.elementsEstablished.and f.causesMajorLossToBattleOrCampaign)⟩

theorem art422_penalty_tiers_iff (f : WartimeMilitaryIntelligenceAbusePenaltyFacts) :
    ((art422PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.causesMajorLossToBattleOrCampaign = .negated) ∧
    ((art422PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesMajorLossToBattleOrCampaign = .established) := by
  unfold art422PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art422_penalty_tiers_negated_iff (f : WartimeMilitaryIntelligenceAbusePenaltyFacts) :
    ((art422PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesMajorLossToBattleOrCampaign = .established) ∧
    ((art422PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesMajorLossToBattleOrCampaign = .negated) := by
  unfold art422PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art422_penalty_tiers_exclusive (f : WartimeMilitaryIntelligenceAbusePenaltyFacts) :
    ¬ ((art422PenaltyTiers.expected f).1 = .established ∧
        (art422PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art422_penalty_tiers_edges :
    (art422PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art422PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art422PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art422PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art422PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art422PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art422PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art422PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第422条有期徒刑幅度：基本档 36–120 月、加重档 120–180 月（第45条、第99条） -/

@[legal_model] structure WartimeMilitaryIntelligenceAbuseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art422BasicFixedTermBounds :
    LegalModel (WartimeMilitaryIntelligenceAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 422 "1"
       "处三年以上十年以下有期徒刑"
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
     conclusion := "第422条基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第422条基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art422_basic_fixed_term_bounds_iff (f : WartimeMilitaryIntelligenceAbuseFixedTermFacts) :
    art422BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art422BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art422_basic_fixed_term_bounds_negated_iff (f : WartimeMilitaryIntelligenceAbuseFixedTermFacts) :
    art422BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art422BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art422_basic_fixed_term_bounds_edges :
    art422BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art422BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art422BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art422BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art422AggravatedFixedTermBounds :
    LegalModel (WartimeMilitaryIntelligenceAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 422 "1"
       "致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条加重档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第422条加重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第422条加重档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art422_aggravated_fixed_term_bounds_iff (f : WartimeMilitaryIntelligenceAbuseFixedTermFacts) :
    art422AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art422AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art422_aggravated_fixed_term_bounds_negated_iff
    (f : WartimeMilitaryIntelligenceAbuseFixedTermFacts) :
    art422AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art422AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art422_aggravated_fixed_term_bounds_edges :
    art422AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art422AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art422AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art422AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art422Elements.reading.source.provision.article.base,
        art422Elements.reading.source.provision.paragraph),
      (art422PenaltyTiers.reading.source.provision.article.base,
        art422PenaltyTiers.reading.source.provision.paragraph),
      (art422BasicFixedTermBounds.reading.source.provision.article.base,
        art422BasicFixedTermBounds.reading.source.provision.paragraph),
      (art422AggravatedFixedTermBounds.reading.source.provision.article.base,
        art422AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(422, "1"), (422, "1"), (422, "1"), (422, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art422BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art422AggravatedFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对法定刑档次模型内的辅助法源（同条基本档）。
example : art422PenaltyTiers.supporting.map
    (fun s => s.provision.article.base) = [422] := rfl

end CnLaw.Semantics.CriminalWartimeMilitaryIntelligenceAbuse
