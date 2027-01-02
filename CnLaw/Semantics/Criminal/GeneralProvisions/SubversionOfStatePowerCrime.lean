import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百零五条：颠覆国家政权罪与煽动颠覆国家政权罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一章第一百零五条：

第一款：组织、策划、实施颠覆国家政权、推翻社会主义制度的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。

第二款：以造谣、诽谤或者其他方式煽动颠覆国家政权、推翻社会主义制度的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；首要分子或者罪行重大的，处五年以上有期徒刑。

本模块按「构成要件 → 有期徒刑幅度」核验第105条：
第一款构成要件为“组织、策划、实施 ∧ 颠覆国家政权、推翻社会主义制度”；该款三个法定刑档次（首要分子或者罪行重大的、积极参加的、其他参加的）的有期徒刑幅度依第45条与第99条核定；
第二款构成要件为“以造谣、诽谤或者其他方式 ∧ 煽动颠覆国家政权、推翻社会主义制度”；该款两个法定刑档次（基本档与首要分子或者罪行重大档）的有期徒刑幅度依第45条与第99条核定。
无期徒刑、拘役、管制、剥夺政治权利不在本模型；第一款三档与第二款两档之间的档次互斥选择未单独建模（由案情认定）。

本模块不认定立法缺陷。“组织、策划、实施”“颠覆国家政权、推翻社会主义制度”“造谣、诽谤或者其他方式”“煽动”“首要分子或者罪行重大的”“积极参加”“其他参加”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSubversionOfStatePower

open CnLaw CnLaw.Organization


/-! ## 一、第105条第一款：颠覆国家政权罪的构成要件 -/

@[legal_model] structure SubversionPlanningFacts where
  /-- 组织、策划、实施。 -/
  organizesPlansOrImplements : FactStatus
  /-- 颠覆国家政权、推翻社会主义制度。 -/
  subvertsStatePowerOrOverthrowsSocialistSystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105ParagraphOneElements :
    LegalModel (SubversionPlanningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "1"
       "组织、策划、实施颠覆国家政权、推翻社会主义制度的，对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑；对积极参加的，处三年以上十年以下有期徒刑；对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "组织、策划、实施 ∧ 颠覆国家政权、推翻社会主义制度的，第105条第一款颠覆国家政权罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第105条第一款的构成要件：“组织、策划、实施”“颠覆国家政权、推翻社会主义制度”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织、策划、实施，是否颠覆国家政权、推翻社会主义制度。"] },
   fun f => f.organizesPlansOrImplements.and f.subvertsStatePowerOrOverthrowsSocialistSystem⟩

theorem art105_paragraph_one_elements_iff (f : SubversionPlanningFacts) :
    art105ParagraphOneElements.expected f = .established ↔
      f.organizesPlansOrImplements = .established ∧
        f.subvertsStatePowerOrOverthrowsSocialistSystem = .established := by
  unfold art105ParagraphOneElements
  simp only [FactStatus.and_eq_established_iff]

theorem art105_paragraph_one_elements_negated_iff (f : SubversionPlanningFacts) :
    art105ParagraphOneElements.expected f = .negated ↔
      f.organizesPlansOrImplements = .negated ∨
        f.subvertsStatePowerOrOverthrowsSocialistSystem = .negated := by
  unfold art105ParagraphOneElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art105_paragraph_one_elements_edges :
    art105ParagraphOneElements.expected ⟨.established, .established⟩ = .established ∧
    art105ParagraphOneElements.expected ⟨.negated, .established⟩ = .negated ∧
    art105ParagraphOneElements.expected ⟨.established, .negated⟩ = .negated ∧
    art105ParagraphOneElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第105条第二款：煽动颠覆国家政权罪的构成要件 -/

@[legal_model] structure IncitementSubversionFacts where
  /-- 以造谣、诽谤或者其他方式。 -/
  usesRumorSlanderOrOtherMeans : FactStatus
  /-- 煽动颠覆国家政权、推翻社会主义制度。 -/
  incitesSubversionOrOverthrow : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art105ParagraphTwoElements :
    LegalModel (IncitementSubversionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "2"
       "以造谣、诽谤或者其他方式煽动颠覆国家政权、推翻社会主义制度的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利；首要分子或者罪行重大的，处五年以上有期徒刑。"
     methods := [.literal]
     conclusion := "以造谣、诽谤或者其他方式 ∧ 煽动颠覆国家政权、推翻社会主义制度的，第105条第二款煽动颠覆国家政权罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第105条第二款的构成要件：“造谣、诽谤或者其他方式”“煽动颠覆国家政权、推翻社会主义制度”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以造谣、诽谤或者其他方式，是否煽动颠覆国家政权、推翻社会主义制度。"] },
   fun f => f.usesRumorSlanderOrOtherMeans.and f.incitesSubversionOrOverthrow⟩

theorem art105_paragraph_two_elements_iff (f : IncitementSubversionFacts) :
    art105ParagraphTwoElements.expected f = .established ↔
      f.usesRumorSlanderOrOtherMeans = .established ∧
        f.incitesSubversionOrOverthrow = .established := by
  unfold art105ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art105_paragraph_two_elements_negated_iff (f : IncitementSubversionFacts) :
    art105ParagraphTwoElements.expected f = .negated ↔
      f.usesRumorSlanderOrOtherMeans = .negated ∨
        f.incitesSubversionOrOverthrow = .negated := by
  unfold art105ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art105_paragraph_two_elements_edges :
    art105ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art105ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art105ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art105ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide


/-! ## 三、第105条各法定刑档次的有期徒刑幅度（第45条、第99条） -/

@[legal_model] structure SubversionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr


@[legal_model] def art105RingleaderTierBounds :
    LegalModel (SubversionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "1"
       "对首要分子或者罪行重大的，处无期徒刑或者十年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第105条第一款首要分子或者罪行重大档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第105条第一款首要分子或者罪行重大档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art105_ringleader_tier_bounds_iff (f : SubversionFixedTermFacts) :
    art105RingleaderTierBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art105RingleaderTierBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art105_ringleader_tier_bounds_negated_iff (f : SubversionFixedTermFacts) :
    art105RingleaderTierBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art105RingleaderTierBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art105_ringleader_tier_bounds_edges :
    art105RingleaderTierBounds.expected ⟨119⟩ = .negated ∧
    art105RingleaderTierBounds.expected ⟨120⟩ = .established ∧
    art105RingleaderTierBounds.expected ⟨15 * 12⟩ = .established ∧
    art105RingleaderTierBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide


@[legal_model] def art105ActiveParticipantTierBounds :
    LegalModel (SubversionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "1"
       "对积极参加的，处三年以上十年以下有期徒刑"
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
     conclusion := "第105条第一款积极参加档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第105条第一款积极参加档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art105_active_participant_tier_bounds_iff (f : SubversionFixedTermFacts) :
    art105ActiveParticipantTierBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art105ActiveParticipantTierBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art105_active_participant_tier_bounds_negated_iff (f : SubversionFixedTermFacts) :
    art105ActiveParticipantTierBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art105ActiveParticipantTierBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art105_active_participant_tier_bounds_edges :
    art105ActiveParticipantTierBounds.expected ⟨35⟩ = .negated ∧
    art105ActiveParticipantTierBounds.expected ⟨36⟩ = .established ∧
    art105ActiveParticipantTierBounds.expected ⟨120⟩ = .established ∧
    art105ActiveParticipantTierBounds.expected ⟨121⟩ = .negated := by
  decide


@[legal_model] def art105OtherParticipantTierBounds :
    LegalModel (SubversionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "1"
       "对其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第105条第一款其他参加档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第105条第一款其他参加档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art105_other_participant_tier_bounds_iff (f : SubversionFixedTermFacts) :
    art105OtherParticipantTierBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art105OtherParticipantTierBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art105_other_participant_tier_bounds_negated_iff (f : SubversionFixedTermFacts) :
    art105OtherParticipantTierBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art105OtherParticipantTierBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art105_other_participant_tier_bounds_edges :
    art105OtherParticipantTierBounds.expected ⟨5⟩ = .negated ∧
    art105OtherParticipantTierBounds.expected ⟨6⟩ = .established ∧
    art105OtherParticipantTierBounds.expected ⟨36⟩ = .established ∧
    art105OtherParticipantTierBounds.expected ⟨37⟩ = .negated := by
  decide


@[legal_model] def art105IncitementBasicBounds :
    LegalModel (SubversionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "2"
       "处五年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第105条第二款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第105条第二款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art105_incitement_basic_bounds_iff (f : SubversionFixedTermFacts) :
    art105IncitementBasicBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art105IncitementBasicBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art105_incitement_basic_bounds_negated_iff (f : SubversionFixedTermFacts) :
    art105IncitementBasicBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art105IncitementBasicBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art105_incitement_basic_bounds_edges :
    art105IncitementBasicBounds.expected ⟨5⟩ = .negated ∧
    art105IncitementBasicBounds.expected ⟨6⟩ = .established ∧
    art105IncitementBasicBounds.expected ⟨60⟩ = .established ∧
    art105IncitementBasicBounds.expected ⟨61⟩ = .negated := by
  decide


@[legal_model] def art105IncitementAggravatedBounds :
    LegalModel (SubversionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 105 "2"
       "首要分子或者罪行重大的，处五年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档“五年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故五年以上有期徒刑的下界为60个月且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第105条第二款首要分子或者罪行重大档“五年以上有期徒刑”的宣告刑月数须在 60 至 180 个月之间（含本数，上限依第45条十五年）。"
     scopeNote := "只核第105条第二款首要分子或者罪行重大档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art105_incitement_aggravated_bounds_iff (f : SubversionFixedTermFacts) :
    art105IncitementAggravatedBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art105IncitementAggravatedBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art105_incitement_aggravated_bounds_negated_iff (f : SubversionFixedTermFacts) :
    art105IncitementAggravatedBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art105IncitementAggravatedBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art105_incitement_aggravated_bounds_edges :
    art105IncitementAggravatedBounds.expected ⟨59⟩ = .negated ∧
    art105IncitementAggravatedBounds.expected ⟨60⟩ = .established ∧
    art105IncitementAggravatedBounds.expected ⟨15 * 12⟩ = .established ∧
    art105IncitementAggravatedBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide


-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art105ParagraphOneElements.reading.source.provision.article.base,
        art105ParagraphOneElements.reading.source.provision.paragraph),
      (art105ParagraphTwoElements.reading.source.provision.article.base,
        art105ParagraphTwoElements.reading.source.provision.paragraph),
      (art105RingleaderTierBounds.reading.source.provision.article.base,
        art105RingleaderTierBounds.reading.source.provision.paragraph),
      (art105ActiveParticipantTierBounds.reading.source.provision.article.base,
        art105ActiveParticipantTierBounds.reading.source.provision.paragraph),
      (art105OtherParticipantTierBounds.reading.source.provision.article.base,
        art105OtherParticipantTierBounds.reading.source.provision.paragraph),
      (art105IncitementBasicBounds.reading.source.provision.article.base,
        art105IncitementBasicBounds.reading.source.provision.paragraph),
      (art105IncitementAggravatedBounds.reading.source.provision.article.base,
        art105IncitementAggravatedBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(105, "1"), (105, "2"), (105, "1"), (105, "1"), (105, "1"), (105, "2"), (105, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条）。
example : art105RingleaderTierBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art105ActiveParticipantTierBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art105OtherParticipantTierBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art105IncitementBasicBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art105IncitementAggravatedBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalSubversionOfStatePower
