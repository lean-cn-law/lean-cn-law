import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十四条：传播淫秽物品罪、组织播放淫秽音像制品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百六十四条第一款：传播淫秽的书刊、影片、音像、图片或者其他淫秽物品，情节严重的，
处二年以下有期徒刑、拘役或者管制。
第二款：组织播放淫秽的电影、录像等音像制品的，处三年以下有期徒刑、拘役或者管制，并处罚金；
情节严重的，处三年以上十年以下有期徒刑，并处罚金。
第三款：制作、复制淫秽的电影、录像等音像制品组织播放的，依照第二款的规定从重处罚。
第四款：向不满十八周岁的未成年人传播淫秽物品的，从重处罚。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款构成要件 → 第2款两档法定刑 →
第2款基本档、加重档有期徒刑幅度 → 第3款制作、复制并组织播放从重规则 →
第4款向未成年人传播从重规则」核验第364条：
第1款构成要件为“传播淫秽物品 ∧ 情节严重”；
第1款法定刑为二年以下有期徒刑、拘役或者管制（无罚金）；
第2款构成要件为“组织播放淫秽的电影、录像等音像制品”；
第2款两档法定刑为基本档（三年以下）与情节严重档（三年以上十年以下），互斥；
第3款为“制作、复制淫秽的电影、录像等音像制品 ∧ 组织播放 → 依照第2款的规定从重处罚”；
第4款为“向不满十八周岁的未成年人传播淫秽物品 → 从重处罚”；
有期徒刑月数依第45条与第99条核定（第1款 6–24 个月、第2款基本档 6–36 个月、
第2款加重档 36–120 个月）；拘役、管制、罚金与从重处罚的具体幅度不在本模型。

本模块不认定立法缺陷。“传播”“淫秽物品”“情节严重”“组织播放”“淫秽的电影、录像等音像制品”
“制作、复制”“不满十八周岁的未成年人”的认定与从重处罚的具体幅度，均由外部事实或有权解释核定。
第366条（单位犯罪）与第367条（淫秽物品的定义）不在本模块。
-/

namespace CnLaw.Semantics.CriminalDisseminatingObsceneItems

open CnLaw CnLaw.Organization

/-! ## 一、第364条第1款：传播淫秽物品罪的构成要件 -/

@[legal_model] structure DisseminatingObsceneItemsFacts where
  /-- 传播淫秽的书刊、影片、音像、图片或者其他淫秽物品。 -/
  disseminatesObsceneItems : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art364_1Elements :
    LegalModel (DisseminatingObsceneItemsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "1"
       "传播淫秽的书刊、影片、音像、图片或者其他淫秽物品，情节严重的，处二年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "传播淫秽的书刊、影片、音像、图片或者其他淫秽物品，并且情节严重的，第364条第1款传播淫秽物品罪的构成要件成立；传播行为或者情节严重任一不成立的不成立。"
     scopeNote := "只核第364条第1款的构成要件：传播淫秽物品 ∧ 情节严重；“传播”“淫秽物品”“情节严重”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否传播淫秽的书刊、影片、音像、图片或者其他淫秽物品，是否情节严重。"] },
   fun f => f.disseminatesObsceneItems.and f.seriousCircumstances⟩

theorem art364_1_elements_iff (f : DisseminatingObsceneItemsFacts) :
    art364_1Elements.expected f = .established ↔
      f.disseminatesObsceneItems = .established ∧
        f.seriousCircumstances = .established := by
  unfold art364_1Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art364_1_elements_negated_iff (f : DisseminatingObsceneItemsFacts) :
    art364_1Elements.expected f = .negated ↔
      f.disseminatesObsceneItems = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art364_1Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art364_1_elements_edges :
    art364_1Elements.expected ⟨.established, .established⟩ = .established ∧
    art364_1Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art364_1Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art364_1Elements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art364_1Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 二、第364条第1款有期徒刑幅度：二年以下 6–24 月（第45条、第99条） -/

@[legal_model] structure DisseminatingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art364_1FixedTermBounds :
    LegalModel (DisseminatingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "1"
       "处二年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第364条第1款“二年以下”的闭区间为6至24个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下为6至24个月且上限24个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第364条第1款“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型；第1款未规定罚金。"
     scopeNote := "只核第364条第1款有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役与管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art364_1_fixed_term_bounds_iff (f : DisseminatingFixedTermFacts) :
    art364_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art364_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art364_1_fixed_term_bounds_negated_iff (f : DisseminatingFixedTermFacts) :
    art364_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art364_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art364_1_fixed_term_bounds_edges :
    art364_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art364_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art364_1FixedTermBounds.expected ⟨24⟩ = .established ∧
    art364_1FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

/-! ## 三、第364条第2款：组织播放淫秽音像制品罪的构成要件 -/

@[legal_model] structure OrganizingObscenePlaybackFacts where
  /-- 组织播放淫秽的电影、录像等音像制品。 -/
  organizesObscenePlayback : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art364_2Elements :
    LegalModel (OrganizingObscenePlaybackFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "2"
       "组织播放淫秽的电影、录像等音像制品的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "组织播放淫秽的电影、录像等音像制品的，第364条第2款组织播放淫秽音像制品罪的构成要件成立；不组织播放的不成立。"
     scopeNote := "只核第364条第2款的构成要件：组织播放淫秽的电影、录像等音像制品；“组织播放”“淫秽的电影、录像等音像制品”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织播放淫秽的电影、录像等音像制品。"] },
   fun f => f.organizesObscenePlayback⟩

theorem art364_2_elements_iff (f : OrganizingObscenePlaybackFacts) :
    art364_2Elements.expected f = .established ↔
      f.organizesObscenePlayback = .established := by
  unfold art364_2Elements
  exact Iff.rfl

theorem art364_2_elements_negated_iff (f : OrganizingObscenePlaybackFacts) :
    art364_2Elements.expected f = .negated ↔
      f.organizesObscenePlayback = .negated := by
  unfold art364_2Elements
  exact Iff.rfl

theorem art364_2_elements_edges :
    art364_2Elements.expected ⟨.established⟩ = .established ∧
    art364_2Elements.expected ⟨.negated⟩ = .negated ∧
    art364_2Elements.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第364条第2款：两档法定刑（基本档与情节严重档） -/

@[legal_model] structure PlaybackPenaltyFacts where
  /-- 第364条第2款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第364条第2款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制，并处罚金”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art364_2PenaltyTiers :
    LegalModel (PlaybackPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "2"
       "组织播放淫秽的电影、录像等音像制品的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "第364条第2款构成要件成立且不构成情节严重的 → 三年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立且情节严重的 → 三年以上十年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第364条第2款两档法定刑选择；“情节严重”的认定、拘役、管制、罚金与宣告刑裁量不在本模型。"
     externalFacts := ["第364条第2款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art364_2_penalty_tiers_iff (f : PlaybackPenaltyFacts) :
    ((art364_2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art364_2PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art364_2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art364_2_penalty_tiers_negated_iff (f : PlaybackPenaltyFacts) :
    ((art364_2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art364_2PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art364_2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art364_2_penalty_tiers_exclusive (f : PlaybackPenaltyFacts) :
    ¬ ((art364_2PenaltyTiers.expected f).1 = .established ∧
        (art364_2PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art364_2_penalty_tiers_edges :
    (art364_2PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art364_2PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art364_2PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art364_2PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art364_2PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art364_2PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art364_2PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art364_2PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 五、第364条第2款有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月（第45条、第99条） -/

@[legal_model] def art364_2BasicFixedTermBounds :
    LegalModel (DisseminatingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "2"
       "处三年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第364条第2款基本档“三年以下”的闭区间为6至36个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下为6至36个月且上限36个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第364条第2款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第364条第2款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art364_2_basic_fixed_term_bounds_iff (f : DisseminatingFixedTermFacts) :
    art364_2BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art364_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art364_2_basic_fixed_term_bounds_negated_iff
    (f : DisseminatingFixedTermFacts) :
    art364_2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art364_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art364_2_basic_fixed_term_bounds_edges :
    art364_2BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art364_2BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art364_2BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art364_2BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art364_2AggravatedFixedTermBounds :
    LegalModel (DisseminatingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "2"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第364条第2款情节严重档“三年以上十年以下”的闭区间为36至120个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第364条第2款情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第364条第2款情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art364_2_aggravated_fixed_term_bounds_iff
    (f : DisseminatingFixedTermFacts) :
    art364_2AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art364_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art364_2_aggravated_fixed_term_bounds_negated_iff
    (f : DisseminatingFixedTermFacts) :
    art364_2AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art364_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art364_2_aggravated_fixed_term_bounds_edges :
    art364_2AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art364_2AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art364_2AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art364_2AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 六、第364条第3款：制作、复制淫秽音像制品组织播放的从重规则 -/

@[legal_model] structure ProductionPlaybackAggravationFacts where
  /-- 制作、复制淫秽的电影、录像等音像制品。 -/
  producesOrCopiesObsceneAudiovisual : FactStatus
  /-- 组织播放。 -/
  organizesPlayback : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art364_3ProductionPlaybackAggravation :
    LegalModel (ProductionPlaybackAggravationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "3"
       "制作、复制淫秽的电影、录像等音像制品组织播放的，依照第二款的规定从重处罚。"
     methods := [.literal]
     conclusion := "制作、复制淫秽的电影、录像等音像制品，组织播放的，第364条第3款从重处罚规则成立，依照第2款的规定从重处罚；制作、复制或者组织播放任一不成立的不成立。"
     scopeNote := "只核第364条第3款从重处罚规则的适用条件：制作、复制淫秽的电影、录像等音像制品 ∧ 组织播放；“制作、复制”“组织播放”的认定与从重处罚的具体幅度由外部事实或有权解释核定。"
     externalFacts := ["是否制作、复制淫秽的电影、录像等音像制品，是否组织播放。"] },
   fun f => f.producesOrCopiesObsceneAudiovisual.and f.organizesPlayback⟩

theorem art364_3_production_playback_aggravation_iff
    (f : ProductionPlaybackAggravationFacts) :
    art364_3ProductionPlaybackAggravation.expected f = .established ↔
      f.producesOrCopiesObsceneAudiovisual = .established ∧
        f.organizesPlayback = .established := by
  unfold art364_3ProductionPlaybackAggravation
  simp only [FactStatus.and_eq_established_iff]

theorem art364_3_production_playback_aggravation_negated_iff
    (f : ProductionPlaybackAggravationFacts) :
    art364_3ProductionPlaybackAggravation.expected f = .negated ↔
      f.producesOrCopiesObsceneAudiovisual = .negated ∨
        f.organizesPlayback = .negated := by
  unfold art364_3ProductionPlaybackAggravation
  simp only [FactStatus.and_eq_negated_iff]

theorem art364_3_production_playback_aggravation_edges :
    art364_3ProductionPlaybackAggravation.expected ⟨.established, .established⟩ = .established ∧
    art364_3ProductionPlaybackAggravation.expected ⟨.negated, .established⟩ = .negated ∧
    art364_3ProductionPlaybackAggravation.expected ⟨.established, .negated⟩ = .negated ∧
    art364_3ProductionPlaybackAggravation.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art364_3ProductionPlaybackAggravation.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 七、第364条第4款：向不满十八周岁的未成年人传播淫秽物品的从重规则 -/

@[legal_model] structure DisseminatingToMinorFacts where
  /-- 向不满十八周岁的未成年人传播淫秽物品。 -/
  disseminatesObsceneItemsToMinor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art364_4MinorAggravationRule :
    LegalModel (DisseminatingToMinorFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 364 "4"
       "向不满十八周岁的未成年人传播淫秽物品的，从重处罚。"
     methods := [.literal]
     conclusion := "向不满十八周岁的未成年人传播淫秽物品的，第364条第4款从重处罚规则成立；不向不满十八周岁的未成年人传播淫秽物品的不成立。"
     scopeNote := "只核第364条第4款从重处罚规则的适用条件：向不满十八周岁的未成年人传播淫秽物品；“传播”“淫秽物品”“不满十八周岁的未成年人”的认定与从重处罚的具体幅度由外部事实或有权解释核定。"
     externalFacts := ["是否向不满十八周岁的未成年人传播淫秽物品。"] },
   fun f => f.disseminatesObsceneItemsToMinor⟩

theorem art364_4_minor_aggravation_rule_iff (f : DisseminatingToMinorFacts) :
    art364_4MinorAggravationRule.expected f = .established ↔
      f.disseminatesObsceneItemsToMinor = .established := by
  unfold art364_4MinorAggravationRule
  exact Iff.rfl

theorem art364_4_minor_aggravation_rule_negated_iff (f : DisseminatingToMinorFacts) :
    art364_4MinorAggravationRule.expected f = .negated ↔
      f.disseminatesObsceneItemsToMinor = .negated := by
  unfold art364_4MinorAggravationRule
  exact Iff.rfl

theorem art364_4_minor_aggravation_rule_edges :
    art364_4MinorAggravationRule.expected ⟨.established⟩ = .established ∧
    art364_4MinorAggravationRule.expected ⟨.negated⟩ = .negated ∧
    art364_4MinorAggravationRule.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art364_1Elements.reading.source.provision.article.base,
        art364_1Elements.reading.source.provision.paragraph),
      (art364_1FixedTermBounds.reading.source.provision.article.base,
        art364_1FixedTermBounds.reading.source.provision.paragraph),
      (art364_2Elements.reading.source.provision.article.base,
        art364_2Elements.reading.source.provision.paragraph),
      (art364_2PenaltyTiers.reading.source.provision.article.base,
        art364_2PenaltyTiers.reading.source.provision.paragraph),
      (art364_2BasicFixedTermBounds.reading.source.provision.article.base,
        art364_2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art364_2AggravatedFixedTermBounds.reading.source.provision.article.base,
        art364_2AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art364_3ProductionPlaybackAggravation.reading.source.provision.article.base,
        art364_3ProductionPlaybackAggravation.reading.source.provision.paragraph),
      (art364_4MinorAggravationRule.reading.source.provision.article.base,
        art364_4MinorAggravationRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(364, "1"), (364, "1"), (364, "2"), (364, "2"),
       (364, "2"), (364, "2"), (364, "3"), (364, "4")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art364_1FixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art364_2BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art364_2AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalDisseminatingObsceneItems
