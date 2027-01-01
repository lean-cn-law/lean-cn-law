import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十九条：非法处置进口的固体废物罪、擅自进口固体废物罪与走私废物转致

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百三十九条：

第一款：违反国家规定，将境外的固体废物进境倾倒、堆放、处置的，处五年以下有期徒刑或者拘役，并处罚金；造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以上十年以下有期徒刑，并处罚金；后果特别严重的，处十年以上有期徒刑，并处罚金。

第二款：未经国务院有关主管部门许可，擅自进口固体废物用作原料，造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以下有期徒刑或者拘役，并处罚金；后果特别严重的，处五年以上十年以下有期徒刑，并处罚金。

第三款：以原料利用为名，进口不能用作原料的固体废物、液态废物和气态废物的，依照本法第一百五十二条第二款、第三款的规定定罪处罚。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度 → 转致」核验第339条：
第一款三档：基本档（未造成重大环境污染事故）、重大环境污染事故档（五年以上十年以下）、后果特别严重档（十年以上），三档互斥；
第二款两档：基本档（造成重大环境污染事故）、后果特别严重档（五年以上十年以下），两档互斥；
第三款转致第152条第二款、第三款（走私废物罪）；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6–60 个月；五年以上十年以下 = 60–120 个月；十年以上 = 120–180 个月）。

本模块不认定立法缺陷。“违反国家规定”“境外的固体废物”“倾倒、堆放、处置”“重大环境污染事故”“公私财产遭受重大损失或者严重危害人体健康”“后果特别严重”“国务院有关主管部门许可”“不能用作原料的固体废物、液态废物和气态废物”的认定、拘役、罚金、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSolidWasteImports

open CnLaw CnLaw.Organization

@[legal_model] structure Para1ElementsFacts where
  /-- 违反国家规定。 -/
  violatesStateRegulations : FactStatus
  /-- 将境外的固体废物进境。 -/
  importsOverseasSolidWaste : FactStatus
  /-- 倾倒、堆放、处置。 -/
  dumpsStacksOrDisposes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art339Para1Elements :
    LegalModel (Para1ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "违反国家规定，将境外的固体废物进境倾倒、堆放、处置的，处五年以下有期徒刑或者拘役，并处罚金；造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以上十年以下有期徒刑，并处罚金；后果特别严重的，处十年以上有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "违反国家规定 ∧ 将境外的固体废物进境 ∧ 倾倒、堆放、处置的，第339条第一款非法处置进口的固体废物罪构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第339条第一款的构成要件：“违反国家规定”“境外的固体废物”“倾倒、堆放、处置”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反国家规定，是否将境外的固体废物进境，是否倾倒、堆放、处置。"] },
   fun f => (f.violatesStateRegulations.and f.importsOverseasSolidWaste).and f.dumpsStacksOrDisposes⟩

theorem art339_para1_elements_iff (f : Para1ElementsFacts) :
    art339Para1Elements.expected f = .established ↔
      (f.violatesStateRegulations = .established ∧
        f.importsOverseasSolidWaste = .established ∧
        f.dumpsStacksOrDisposes = .established) := by
  unfold art339Para1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art339_para1_elements_negated_iff (f : Para1ElementsFacts) :
    art339Para1Elements.expected f = .negated ↔
      (f.violatesStateRegulations = .negated ∨
        f.importsOverseasSolidWaste = .negated ∨
        f.dumpsStacksOrDisposes = .negated) := by
  unfold art339Para1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art339_para1_elements_edges :
    art339Para1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art339Para1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art339Para1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art339Para1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art339Para1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art339Para1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Para1TierFacts where
  /-- 第339条第一款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康。 -/
  majorAccidentAndLoss : FactStatus
  /-- 后果特别严重。 -/
  especiallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art339Para1BasicTier :
    LegalModel (Para1TierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "处五年以下有期徒刑或者拘役，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 未造成重大环境污染事故 ∧ 未达后果特别严重的，第339条第一款基本档（五年以下有期徒刑或者拘役，并处罚金）；三要件之一不成立的不适用基本档。"
     scopeNote := "只核第339条第一款基本档的适用条件（未造成重大环境污染事故、未达后果特别严重）；“重大环境污染事故”“后果特别严重”的认定由外部事实或有权解释核定。"
     assumptions := ["“后果特别严重”按第339条第一款三档法定刑文义视为与“重大环境污染事故”互斥的独立档次。"]
     externalFacts := ["第一款构成要件是否成立，是否造成重大环境污染事故，是否后果特别严重。"] },
   fun f => (f.elementsEstablished.and f.majorAccidentAndLoss.not).and f.especiallySeriousConsequences.not⟩

theorem art339_para1_basic_tier_iff (f : Para1TierFacts) :
    art339Para1BasicTier.expected f = .established ↔
      (f.elementsEstablished = .established ∧ f.majorAccidentAndLoss = .negated ∧
        f.especiallySeriousConsequences = .negated) := by
  unfold art339Para1BasicTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art339_para1_basic_tier_negated_iff (f : Para1TierFacts) :
    art339Para1BasicTier.expected f = .negated ↔
      (f.elementsEstablished = .negated ∨ f.majorAccidentAndLoss = .established ∨
        f.especiallySeriousConsequences = .established) := by
  unfold art339Para1BasicTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art339_para1_basic_tier_edges :
    art339Para1BasicTier.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art339Para1BasicTier.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art339Para1BasicTier.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art339Para1BasicTier.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art339Para1BasicTier.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] def art339Para1AccidentTier :
    LegalModel (Para1TierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 造成重大环境污染事故 ∧ 未达后果特别严重的，第339条第一款重大环境污染事故档（五年以上十年以下有期徒刑，并处罚金）；三要件之一不成立的不适用本档。"
     scopeNote := "只核第339条第一款重大环境污染事故档的适用条件；“重大环境污染事故”“后果特别严重”的认定由外部事实或有权解释核定。"
     assumptions := ["“后果特别严重”按第339条第一款三档法定刑文义视为与“重大环境污染事故”互斥的独立档次。"]
     externalFacts := ["第一款构成要件是否成立，是否造成重大环境污染事故，是否后果特别严重。"] },
   fun f => (f.elementsEstablished.and f.majorAccidentAndLoss).and f.especiallySeriousConsequences.not⟩

theorem art339_para1_accident_tier_iff (f : Para1TierFacts) :
    art339Para1AccidentTier.expected f = .established ↔
      (f.elementsEstablished = .established ∧ f.majorAccidentAndLoss = .established ∧
        f.especiallySeriousConsequences = .negated) := by
  unfold art339Para1AccidentTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art339_para1_accident_tier_negated_iff (f : Para1TierFacts) :
    art339Para1AccidentTier.expected f = .negated ↔
      (f.elementsEstablished = .negated ∨ f.majorAccidentAndLoss = .negated ∨
        f.especiallySeriousConsequences = .established) := by
  unfold art339Para1AccidentTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art339_para1_accident_tier_edges :
    art339Para1AccidentTier.expected ⟨.established, .established, .negated⟩ = .established ∧
    art339Para1AccidentTier.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art339Para1AccidentTier.expected ⟨.established, .established, .established⟩ = .negated ∧
    art339Para1AccidentTier.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art339Para1AccidentTier.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] def art339Para1EspeciallySeriousTier :
    LegalModel (Para1TierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "后果特别严重的，处十年以上有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑十五年以下的总则上限，故“十年以上有期徒刑”以十五年为上限（15 × 12 个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，十年以上以120个月为下界。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 后果特别严重的，第339条第一款后果特别严重档（十年以上有期徒刑，并处罚金）；二要件之一不成立的不适用本档。"
     scopeNote := "只核第339条第一款后果特别严重档的适用条件；“后果特别严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["第一款构成要件是否成立，是否后果特别严重。"] },
   fun f => f.elementsEstablished.and f.especiallySeriousConsequences⟩

theorem art339_para1_especially_serious_tier_iff (f : Para1TierFacts) :
    art339Para1EspeciallySeriousTier.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .established := by
  unfold art339Para1EspeciallySeriousTier
  simp only [FactStatus.and_eq_established_iff]

theorem art339_para1_especially_serious_tier_negated_iff (f : Para1TierFacts) :
    art339Para1EspeciallySeriousTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .negated := by
  unfold art339Para1EspeciallySeriousTier
  simp only [FactStatus.and_eq_negated_iff]

theorem art339_para1_especially_serious_tier_edges :
    art339Para1EspeciallySeriousTier.expected ⟨.established, .negated, .established⟩ = .established ∧
    art339Para1EspeciallySeriousTier.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art339Para1EspeciallySeriousTier.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art339Para1EspeciallySeriousTier.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

theorem art339_para1_tiers_exclusive (f : Para1TierFacts) :
    ¬ (art339Para1BasicTier.expected f = .established ∧
        art339Para1AccidentTier.expected f = .established) ∧
    ¬ (art339Para1BasicTier.expected f = .established ∧
        art339Para1EspeciallySeriousTier.expected f = .established) ∧
    ¬ (art339Para1AccidentTier.expected f = .established ∧
        art339Para1EspeciallySeriousTier.expected f = .established) := by
  cases f with
  | mk e a s => cases e <;> cases a <;> cases s <;> decide

@[legal_model] structure FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art339Para1BasicFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第339条第一款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第339条第一款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art339Para1BasicFixedTermBounds_iff (f : FixedTermFacts) :
    art339Para1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art339Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art339Para1BasicFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art339Para1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art339Para1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art339Para1BasicFixedTermBounds_edges :
    art339Para1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art339Para1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art339Para1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art339Para1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art339Para1AccidentFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第339条第一款重大环境污染事故档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第339条第一款重大环境污染事故档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12))⟩

theorem art339Para1AccidentFixedTermBounds_iff (f : FixedTermFacts) :
    art339Para1AccidentFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12 := by
  unfold art339Para1AccidentFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art339Para1AccidentFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art339Para1AccidentFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 10 * 12 < f.sentencedMonths := by
  unfold art339Para1AccidentFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art339Para1AccidentFixedTermBounds_edges :
    art339Para1AccidentFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art339Para1AccidentFixedTermBounds.expected ⟨60⟩ = .established ∧
    art339Para1AccidentFixedTermBounds.expected ⟨120⟩ = .established ∧
    art339Para1AccidentFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art339Para1EspeciallySeriousFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "1"
       "处十年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑十五年以下的总则上限，故“十年以上有期徒刑”以十五年为上限（15 × 12 个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第339条第一款后果特别严重档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（第45条十五年上限、第99条以上包括本数）。"
     scopeNote := "只核第339条第一款后果特别严重档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (10 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art339Para1EspeciallySeriousFixedTermBounds_iff (f : FixedTermFacts) :
    art339Para1EspeciallySeriousFixedTermBounds.expected f = .established ↔
      10 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art339Para1EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art339Para1EspeciallySeriousFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art339Para1EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 10 * 12 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art339Para1EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art339Para1EspeciallySeriousFixedTermBounds_edges :
    art339Para1EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art339Para1EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art339Para1EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art339Para1EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] structure Para2ElementsFacts where
  /-- 未经国务院有关主管部门许可。 -/
  withoutPermissionOfCompetentDepartment : FactStatus
  /-- 擅自进口固体废物用作原料。 -/
  importsSolidWasteAsRawMaterial : FactStatus
  /-- 造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康。 -/
  causesMajorAccidentAndLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art339Para2Elements :
    LegalModel (Para2ElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "2"
       "未经国务院有关主管部门许可，擅自进口固体废物用作原料，造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，处五年以下有期徒刑或者拘役，并处罚金；后果特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "未经国务院有关主管部门许可 ∧ 擅自进口固体废物用作原料 ∧ 造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康的，第339条第二款擅自进口固体废物罪构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第339条第二款的构成要件：“未经国务院有关主管部门许可”“擅自进口固体废物用作原料”“造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未经国务院有关主管部门许可，是否擅自进口固体废物用作原料，是否造成重大环境污染事故，致使公私财产遭受重大损失或者严重危害人体健康。"] },
   fun f => (f.withoutPermissionOfCompetentDepartment.and f.importsSolidWasteAsRawMaterial).and f.causesMajorAccidentAndLoss⟩

theorem art339_para2_elements_iff (f : Para2ElementsFacts) :
    art339Para2Elements.expected f = .established ↔
      (f.withoutPermissionOfCompetentDepartment = .established ∧
        f.importsSolidWasteAsRawMaterial = .established ∧
        f.causesMajorAccidentAndLoss = .established) := by
  unfold art339Para2Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art339_para2_elements_negated_iff (f : Para2ElementsFacts) :
    art339Para2Elements.expected f = .negated ↔
      (f.withoutPermissionOfCompetentDepartment = .negated ∨
        f.importsSolidWasteAsRawMaterial = .negated ∨
        f.causesMajorAccidentAndLoss = .negated) := by
  unfold art339Para2Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art339_para2_elements_edges :
    art339Para2Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art339Para2Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art339Para2Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art339Para2Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art339Para2Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art339Para2Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure Para2TierFacts where
  /-- 第339条第二款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 后果特别严重。 -/
  especiallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art339Para2BasicTier :
    LegalModel (Para2TierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "2"
       "处五年以下有期徒刑或者拘役，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 未达后果特别严重的，第339条第二款基本档（五年以下有期徒刑或者拘役，并处罚金）；二要件之一不成立的不适用基本档。"
     scopeNote := "只核第339条第二款基本档的适用条件（未达后果特别严重）；“后果特别严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["第二款构成要件是否成立，是否后果特别严重。"] },
   fun f => f.elementsEstablished.and f.especiallySeriousConsequences.not⟩

theorem art339_para2_basic_tier_iff (f : Para2TierFacts) :
    art339Para2BasicTier.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .negated := by
  unfold art339Para2BasicTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art339_para2_basic_tier_negated_iff (f : Para2TierFacts) :
    art339Para2BasicTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .established := by
  unfold art339Para2BasicTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art339_para2_basic_tier_edges :
    art339Para2BasicTier.expected ⟨.established, .negated⟩ = .established ∧
    art339Para2BasicTier.expected ⟨.established, .established⟩ = .negated ∧
    art339Para2BasicTier.expected ⟨.negated, .negated⟩ = .negated ∧
    art339Para2BasicTier.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model] def art339Para2EspeciallySeriousTier :
    LegalModel (Para2TierFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "2"
       "后果特别严重的，处五年以上十年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立 ∧ 后果特别严重的，第339条第二款后果特别严重档（五年以上十年以下有期徒刑，并处罚金）；二要件之一不成立的不适用本档。"
     scopeNote := "只核第339条第二款后果特别严重档的适用条件；“后果特别严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["第二款构成要件是否成立，是否后果特别严重。"] },
   fun f => f.elementsEstablished.and f.especiallySeriousConsequences⟩

theorem art339_para2_especially_serious_tier_iff (f : Para2TierFacts) :
    art339Para2EspeciallySeriousTier.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .established := by
  unfold art339Para2EspeciallySeriousTier
  simp only [FactStatus.and_eq_established_iff]

theorem art339_para2_especially_serious_tier_negated_iff (f : Para2TierFacts) :
    art339Para2EspeciallySeriousTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .negated := by
  unfold art339Para2EspeciallySeriousTier
  simp only [FactStatus.and_eq_negated_iff]

theorem art339_para2_especially_serious_tier_edges :
    art339Para2EspeciallySeriousTier.expected ⟨.established, .established⟩ = .established ∧
    art339Para2EspeciallySeriousTier.expected ⟨.negated, .established⟩ = .negated ∧
    art339Para2EspeciallySeriousTier.expected ⟨.established, .negated⟩ = .negated ∧
    art339Para2EspeciallySeriousTier.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

theorem art339_para2_tiers_exclusive (f : Para2TierFacts) :
    ¬ (art339Para2BasicTier.expected f = .established ∧
        art339Para2EspeciallySeriousTier.expected f = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

@[legal_model] def art339Para2BasicFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "2"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第339条第二款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第339条第二款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art339Para2BasicFixedTermBounds_iff (f : FixedTermFacts) :
    art339Para2BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art339Para2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art339Para2BasicFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art339Para2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art339Para2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art339Para2BasicFixedTermBounds_edges :
    art339Para2BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art339Para2BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art339Para2BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art339Para2BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art339Para2EspeciallySeriousFixedTermBounds :
    LegalModel (FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "2"
       "处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，闭区间端点包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第339条第二款后果特别严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第339条第二款后果特别严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12))⟩

theorem art339Para2EspeciallySeriousFixedTermBounds_iff (f : FixedTermFacts) :
    art339Para2EspeciallySeriousFixedTermBounds.expected f = .established ↔
      5 * 12 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 10 * 12 := by
  unfold art339Para2EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art339Para2EspeciallySeriousFixedTermBounds_negated_iff (f : FixedTermFacts) :
    art339Para2EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 5 * 12 ∨ 10 * 12 < f.sentencedMonths := by
  unfold art339Para2EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art339Para2EspeciallySeriousFixedTermBounds_edges :
    art339Para2EspeciallySeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art339Para2EspeciallySeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art339Para2EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art339Para2EspeciallySeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] structure Para3ReferralFacts where
  /-- 以原料利用为名。 -/
  usesRawMaterialUseAsPretext : FactStatus
  /-- 进口不能用作原料的固体废物、液态废物和气态废物。 -/
  importsNonUsableWaste : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art339Para3Referral :
    LegalModel (Para3ReferralFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 339 "3"
       "以原料利用为名，进口不能用作原料的固体废物、液态废物和气态废物的，依照本法第一百五十二条第二款、第三款的规定定罪处罚。"
     methods := [.literal]
     conclusion := "以原料利用为名 ∧ 进口不能用作原料的固体废物、液态废物和气态废物的，第339条第三款依照第152条第二款、第三款的规定定罪处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第339条第三款的构成要件（依照第152条第二款、第三款定罪处罚）：“以原料利用为名”“不能用作原料的固体废物、液态废物和气态废物”的认定由外部事实或有权解释核定；第152条第二款、第三款的构成要件与量刑不在本模型。"
     externalFacts := ["是否以原料利用为名，是否进口不能用作原料的固体废物、液态废物和气态废物。"] },
   fun f => f.usesRawMaterialUseAsPretext.and f.importsNonUsableWaste⟩

theorem art339_para3_referral_iff (f : Para3ReferralFacts) :
    art339Para3Referral.expected f = .established ↔
      f.usesRawMaterialUseAsPretext = .established ∧
        f.importsNonUsableWaste = .established := by
  unfold art339Para3Referral
  simp only [FactStatus.and_eq_established_iff]

theorem art339_para3_referral_negated_iff (f : Para3ReferralFacts) :
    art339Para3Referral.expected f = .negated ↔
      f.usesRawMaterialUseAsPretext = .negated ∨
        f.importsNonUsableWaste = .negated := by
  unfold art339Para3Referral
  simp only [FactStatus.and_eq_negated_iff]

theorem art339_para3_referral_edges :
    art339Para3Referral.expected ⟨.established, .established⟩ = .established ∧
    art339Para3Referral.expected ⟨.negated, .established⟩ = .negated ∧
    art339Para3Referral.expected ⟨.established, .negated⟩ = .negated ∧
    art339Para3Referral.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art339Para1Elements.reading.source.provision.article.base,
        art339Para1Elements.reading.source.provision.paragraph),
      (art339Para1BasicTier.reading.source.provision.article.base,
        art339Para1BasicTier.reading.source.provision.paragraph),
      (art339Para1AccidentTier.reading.source.provision.article.base,
        art339Para1AccidentTier.reading.source.provision.paragraph),
      (art339Para1EspeciallySeriousTier.reading.source.provision.article.base,
        art339Para1EspeciallySeriousTier.reading.source.provision.paragraph),
      (art339Para1BasicFixedTermBounds.reading.source.provision.article.base,
        art339Para1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art339Para1AccidentFixedTermBounds.reading.source.provision.article.base,
        art339Para1AccidentFixedTermBounds.reading.source.provision.paragraph),
      (art339Para1EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art339Para1EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art339Para2Elements.reading.source.provision.article.base,
        art339Para2Elements.reading.source.provision.paragraph),
      (art339Para2BasicTier.reading.source.provision.article.base,
        art339Para2BasicTier.reading.source.provision.paragraph),
      (art339Para2EspeciallySeriousTier.reading.source.provision.article.base,
        art339Para2EspeciallySeriousTier.reading.source.provision.paragraph),
      (art339Para2BasicFixedTermBounds.reading.source.provision.article.base,
        art339Para2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art339Para2EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art339Para2EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art339Para3Referral.reading.source.provision.article.base,
        art339Para3Referral.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(339, "1"), (339, "1"), (339, "1"), (339, "1"),
       (339, "1"), (339, "1"), (339, "1"),
       (339, "2"), (339, "2"), (339, "2"), (339, "2"), (339, "2"),
       (339, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art339Para1BasicTier.supporting.map
    (fun s => s.provision.article.base) = [45] := rfl
example : art339Para1AccidentTier.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para1EspeciallySeriousTier.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para1BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para1AccidentFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para1EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para2BasicTier.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para2EspeciallySeriousTier.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para2BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art339Para2EspeciallySeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalSolidWasteImports
