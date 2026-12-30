import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十四条：战时临阵脱逃罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十四条：

战时临阵脱逃的，处三年以下有期徒刑；情节严重的，处三年以上十年以下有期徒刑；致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。

本模块按「构成要件 → 法定刑档次 → 有期徒刑幅度」核验第424条：
构成要件为“战时 ∧ 临阵脱逃”；
法定刑分基本档、情节严重档与致使战斗、战役遭受重大损失档；
模型以“情节严重 ∧ 未致重大损失”为情节严重档、“构成要件成立 ∧ 致使战斗、战役遭受重大损失”为第三档（两档互斥，不以“情节严重”为第三档前提）；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月；三年以上十年以下 = 36 至 120 个月；
十年以上有期徒刑依第45条上限十五年 = 120 至 180 个月）。无期徒刑、死刑不在本模型。

本模块不认定立法缺陷。“战时”“临阵脱逃”“情节严重”“致使战斗、战役遭受重大损失”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDesertionBeforeBattle

open CnLaw CnLaw.Organization

/-! ## 一、第424条：战时临阵脱逃罪的构成要件 -/

@[legal_model] structure DesertionBeforeBattleFacts where
  /-- 战时。 -/
  inWartime : FactStatus
  /-- 临阵脱逃。 -/
  desertsBeforeBattle : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art424Elements :
    LegalModel (DesertionBeforeBattleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 424 "1"
       "战时临阵脱逃的，处三年以下有期徒刑；情节严重的，处三年以上十年以下有期徒刑；致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "战时 ∧ 临阵脱逃的，第424条战时临阵脱逃罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第424条的构成要件：“战时”“临阵脱逃”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否战时，是否临阵脱逃。"] },
   fun f => f.inWartime.and f.desertsBeforeBattle⟩

theorem art424_elements_iff (f : DesertionBeforeBattleFacts) :
    art424Elements.expected f = .established ↔
      f.inWartime = .established ∧ f.desertsBeforeBattle = .established := by
  unfold art424Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art424_elements_negated_iff (f : DesertionBeforeBattleFacts) :
    art424Elements.expected f = .negated ↔
      f.inWartime = .negated ∨ f.desertsBeforeBattle = .negated := by
  unfold art424Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art424_elements_edges :
    art424Elements.expected ⟨.established, .established⟩ = .established ∧
    art424Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art424Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art424Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第424条加重档次：情节严重档与致重大损失档 -/

@[legal_model] structure DesertionBeforeBattleTierFacts where
  /-- 第424条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 致使战斗、战役遭受重大损失。 -/
  causesMajorLossInBattle : FactStatus
  deriving DecidableEq, Repr

/-- 第424条两档加重档次分量：第一分量为“情节严重的，处三年以上十年以下有期徒刑”，
第二分量为“致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑”。 -/
@[legal_model] def art424Tiers :
    LegalModel (DesertionBeforeBattleTierFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 424 "1"
       "情节严重的，处三年以上十年以下有期徒刑；致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 424 "1"
         "处三年以下有期徒刑",
         .relatedProvision,
         "第424条前半句规定基本档三年以下有期徒刑；其后规定情节严重档与致重大损失档。"⟩]
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重而未致重大损失的，处三年以上十年以下有期徒刑；构成要件成立且致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑。"
     scopeNote := "只核第424条的情节严重档与致重大损失档；“情节严重”“致使战斗、战役遭受重大损失”的认定与宣告刑裁量由外部核定；无期徒刑、死刑不在本模型。"
     externalFacts := ["第424条构成要件是否成立，是否情节严重，是否致使战斗、战役遭受重大损失。"] },
   fun f =>
     ((f.elementsEstablished.and f.seriousCircumstances).and
        (FactStatus.not f.causesMajorLossInBattle),
      f.elementsEstablished.and f.causesMajorLossInBattle)⟩

theorem art424_tiers_iff (f : DesertionBeforeBattleTierFacts) :
    ((art424Tiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.causesMajorLossInBattle = .negated) ∧
    ((art424Tiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.causesMajorLossInBattle = .established) := by
  unfold art424Tiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art424_tiers_negated_iff (f : DesertionBeforeBattleTierFacts) :
    ((art424Tiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.causesMajorLossInBattle = .established) ∧
    ((art424Tiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.causesMajorLossInBattle = .negated) := by
  unfold art424Tiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art424_tiers_exclusive (f : DesertionBeforeBattleTierFacts) :
    ¬ ((art424Tiers.expected f).1 = .established ∧
        (art424Tiers.expected f).2 = .established) := by
  cases f with
  | mk e s m => cases e <;> cases s <;> cases m <;> simp [art424Tiers, FactStatus.and, FactStatus.not]

theorem art424_tiers_edges :
    (art424Tiers.expected ⟨.established, .established, .negated⟩).1 = .established ∧
    (art424Tiers.expected ⟨.established, .established, .negated⟩).2 = .negated ∧
    (art424Tiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art424Tiers.expected ⟨.established, .established, .established⟩).2 = .established ∧
    (art424Tiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art424Tiers.expected ⟨.established, .negated, .established⟩).2 = .established ∧
    (art424Tiers.expected ⟨.established, .established, .undetermined⟩).1 = .undetermined ∧
    (art424Tiers.expected ⟨.established, .established, .undetermined⟩).2 = .undetermined := by
  unfold art424Tiers
  decide

/-! ## 三、第424条有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月、致重大损失档 120–180 月（第45条、第99条） -/

@[legal_model] structure DesertionBeforeBattleFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art424BasicFixedTermBounds :
    LegalModel (DesertionBeforeBattleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 424 "1"
       "处三年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第424条基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第424条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；本条基本档未设拘役。"
     scopeNote := "只核第424条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条基本档仅设“三年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art424_basic_fixed_term_bounds_iff (f : DesertionBeforeBattleFixedTermFacts) :
    art424BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art424BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art424_basic_fixed_term_bounds_negated_iff (f : DesertionBeforeBattleFixedTermFacts) :
    art424BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art424BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art424_basic_fixed_term_bounds_edges :
    art424BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art424BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art424BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art424BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art424SeriousFixedTermBounds :
    LegalModel (DesertionBeforeBattleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 424 "1"
       "情节严重的，处三年以上十年以下有期徒刑"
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
     conclusion := "第424条情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第424条情节严重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art424_serious_fixed_term_bounds_iff (f : DesertionBeforeBattleFixedTermFacts) :
    art424SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art424SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art424_serious_fixed_term_bounds_negated_iff (f : DesertionBeforeBattleFixedTermFacts) :
    art424SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art424SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art424_serious_fixed_term_bounds_edges :
    art424SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art424SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art424SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art424SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art424MajorLossFixedTermBounds :
    LegalModel (DesertionBeforeBattleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 424 "1"
       "致使战斗、战役遭受重大损失的，处十年以上有期徒刑、无期徒刑或者死刑"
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
     conclusion := "第424条致重大损失档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑、死刑不在本模型。"
     scopeNote := "只核第424条致重大损失档有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑、死刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art424_major_loss_fixed_term_bounds_iff (f : DesertionBeforeBattleFixedTermFacts) :
    art424MajorLossFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art424MajorLossFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art424_major_loss_fixed_term_bounds_negated_iff
    (f : DesertionBeforeBattleFixedTermFacts) :
    art424MajorLossFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art424MajorLossFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art424_major_loss_fixed_term_bounds_edges :
    art424MajorLossFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art424MajorLossFixedTermBounds.expected ⟨120⟩ = .established ∧
    art424MajorLossFixedTermBounds.expected ⟨180⟩ = .established ∧
    art424MajorLossFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art424Elements.reading.source.provision.article.base,
        art424Elements.reading.source.provision.paragraph),
      (art424Tiers.reading.source.provision.article.base,
        art424Tiers.reading.source.provision.paragraph),
      (art424BasicFixedTermBounds.reading.source.provision.article.base,
        art424BasicFixedTermBounds.reading.source.provision.paragraph),
      (art424SeriousFixedTermBounds.reading.source.provision.article.base,
        art424SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art424MajorLossFixedTermBounds.reading.source.provision.article.base,
        art424MajorLossFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(424, "1"), (424, "1"), (424, "1"), (424, "1"), (424, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art424BasicFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art424SeriousFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl
example : art424MajorLossFixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

-- 核对加重档次模型内的辅助法源（同条基本档）。
example : art424Tiers.supporting.map
    (fun s => s.provision.article.base) = [424] := rfl

end CnLaw.Semantics.CriminalDesertionBeforeBattle
