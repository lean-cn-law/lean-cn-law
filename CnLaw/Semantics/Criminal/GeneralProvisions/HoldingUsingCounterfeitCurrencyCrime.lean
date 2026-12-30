import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十二条：持有、使用假币罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十二条：明知是伪造的货币而持有、使用，数额较大的，
处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，
处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额特别巨大的，
处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。

本模块按「第172条构成要件（明知是伪造的货币而持有、使用之二行为之一 ∧ 数额较大）→
三档法定刑（基本档、数额巨大档、数额特别巨大档）→ 三档有期徒刑幅度 → 三档罚金幅度」核验第172条：
“明知是伪造的货币而持有、使用”两项行为按三值强 Kleene 析取判断，任一项成立即可，两项均否定时否定；
三档法定刑按数额特别巨大优先于数额巨大、数额巨大优先于基本档排他划分，三档互斥；
基本档“三年以下”有期徒刑幅度为 6–36 个月，数额巨大档“三年以上十年以下”为 36–120 个月，
数额特别巨大档“十年以上有期徒刑”为 120–180 个月（第45条、第99条，本档不含无期徒刑）；
基本档罚金为“一万元以上十万元以下”（1_000_000 至 10_000_000 分，并处或者单处），
数额巨大档罚金为“二万元以上二十万元以下”（2_000_000 至 20_000_000 分），
数额特别巨大档罚金为“五万元以上五十万元以下”（5_000_000 至 50_000_000 分，或者没收财产），
以整数分精确表示。

本模块不认定立法缺陷。“明知”“伪造的货币”“持有”“使用”“数额较大”“数额巨大”“数额特别巨大”的认定
（含具体数额标准），拘役、没收财产、罚金的具体适用、“并处或者单处”的裁量、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalHoldingUsingCounterfeitCurrency

open CnLaw CnLaw.Organization

/-! ## 一、第172条：持有、使用假币罪的构成要件 -/

@[legal_model] structure HoldingUsingCurrencyFacts where
  /-- 明知是伪造的货币而持有。 -/
  knowinglyHoldsForgedCurrency : FactStatus
  /-- 明知是伪造的货币而使用。 -/
  knowinglyUsesForgedCurrency : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

/-- 第172条两项行为（明知是伪造的货币而持有、使用）的三值强 Kleene 析取：
任一项成立即成立，两项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第172条明知是伪造的货币而持有、使用两项行为的三值析取辅助函数"]
def art172AnyConduct (f : HoldingUsingCurrencyFacts) : FactStatus :=
  f.knowinglyHoldsForgedCurrency.or f.knowinglyUsesForgedCurrency

theorem art172_any_conduct_established_iff (f : HoldingUsingCurrencyFacts) :
    art172AnyConduct f = .established ↔
      f.knowinglyHoldsForgedCurrency = .established ∨
        f.knowinglyUsesForgedCurrency = .established := by
  unfold art172AnyConduct
  simp only [FactStatus.or_eq_established_iff]

theorem art172_any_conduct_negated_iff (f : HoldingUsingCurrencyFacts) :
    art172AnyConduct f = .negated ↔
      f.knowinglyHoldsForgedCurrency = .negated ∧
        f.knowinglyUsesForgedCurrency = .negated := by
  unfold art172AnyConduct
  simp only [FactStatus.or_eq_negated_iff]

@[legal_model] def art172Elements :
    LegalModel (HoldingUsingCurrencyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "明知是伪造的货币而持有、使用，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额特别巨大的，处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal]
     conclusion := "明知是伪造的货币而持有或者使用（三值强 Kleene 析取），且数额较大的，第172条构成要件成立；两项行为均不成立或者数额较大不成立的不成立。"
     scopeNote := "只核第172条的构成要件：明知是伪造的货币而持有 ∨ 使用（三值强 Kleene 析取） ∧ 数额较大；“明知”“伪造的货币”“持有”“使用”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否明知是伪造的货币而持有，是否明知是伪造的货币而使用，是否达到数额较大。"] },
   fun f => (art172AnyConduct f).and f.amountRelativelyLarge⟩

theorem art172_elements_iff (f : HoldingUsingCurrencyFacts) :
    art172Elements.expected f = .established ↔
      art172AnyConduct f = .established ∧ f.amountRelativelyLarge = .established := by
  unfold art172Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art172_elements_negated_iff (f : HoldingUsingCurrencyFacts) :
    art172Elements.expected f = .negated ↔
      art172AnyConduct f = .negated ∨ f.amountRelativelyLarge = .negated := by
  unfold art172Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art172_elements_edges :
    art172Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art172Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art172Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art172Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art172Elements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art172Elements.expected ⟨.negated, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第172条三档法定刑：基本档、数额巨大档与数额特别巨大档 -/

@[legal_model] structure Art172PenaltyFacts where
  /-- 第172条构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第172条三档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金”
基本档，第二分量为“数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金”
数额巨大档，第三分量为“数额特别巨大的，处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产”
数额特别巨大档。特别巨大优先于巨大，三档互斥。 -/
@[legal_model] def art172PenaltyTiers :
    LegalModel (Art172PenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "明知是伪造的货币而持有、使用，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额特别巨大的，处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "第172条构成要件成立且数额巨大、数额特别巨大均为否定 → 基本档（三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金）；构成要件成立且数额巨大成立、数额特别巨大否定 → 数额巨大档（三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金）；构成要件成立且数额特别巨大成立 → 数额特别巨大档（十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第172条三档法定刑选择：数额特别巨大优先于数额巨大，三档按特别巨大 → 巨大 → 基本档排他划分；拘役、没收财产、罚金适用与宣告刑裁量不在本模型。"
     externalFacts := ["第172条构成要件是否成立，是否数额巨大，是否数额特别巨大。"] },
   fun f =>
     (f.elementsEstablished.and (f.amountHuge.not.and f.amountEspeciallyHuge.not),
      f.elementsEstablished.and (f.amountHuge.and f.amountEspeciallyHuge.not),
      f.elementsEstablished.and f.amountEspeciallyHuge)⟩

theorem art172_penalty_tiers_iff (f : Art172PenaltyFacts) :
    ((art172PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .negated ∧
        f.amountEspeciallyHuge = .negated) ∧
    ((art172PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .established ∧
        f.amountEspeciallyHuge = .negated) ∧
    ((art172PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.amountEspeciallyHuge = .established) := by
  unfold art172PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art172_penalty_tiers_negated_iff (f : Art172PenaltyFacts) :
    ((art172PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established ∨
        f.amountEspeciallyHuge = .established) ∧
    ((art172PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .negated ∨
        f.amountEspeciallyHuge = .established) ∧
    ((art172PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountEspeciallyHuge = .negated) := by
  unfold art172PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art172_penalty_tiers_exclusive (f : Art172PenaltyFacts) :
    ¬ ((art172PenaltyTiers.expected f).1 = .established ∧
        (art172PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art172PenaltyTiers.expected f).1 = .established ∧
        (art172PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art172PenaltyTiers.expected f).2.1 = .established ∧
        (art172PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e h t => cases e <;> cases h <;> cases t <;> decide

theorem art172_penalty_tiers_edges :
    (art172PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art172PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art172PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art172PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art172PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art172PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art172PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art172PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art172PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第172条三档有期徒刑幅度：基本档 6–36 月、数额巨大档 36–120 月、数额特别巨大档 120–180 月 -/

@[legal_model] structure Currency172FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art172BasicFixedTermBounds :
    LegalModel (Currency172FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第172条基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第172条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第172条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art172_basic_fixed_term_bounds_iff (f : Currency172FixedTermFacts) :
    art172BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art172BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art172_basic_fixed_term_bounds_negated_iff (f : Currency172FixedTermFacts) :
    art172BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art172BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art172_basic_fixed_term_bounds_edges :
    art172BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art172BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art172BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art172BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art172HugeFixedTermBounds :
    LegalModel (Currency172FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第172条数额巨大档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第172条数额巨大档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第172条数额巨大档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art172_huge_fixed_term_bounds_iff (f : Currency172FixedTermFacts) :
    art172HugeFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art172HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art172_huge_fixed_term_bounds_negated_iff (f : Currency172FixedTermFacts) :
    art172HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art172HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art172_huge_fixed_term_bounds_edges :
    art172HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art172HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art172HugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art172HugeFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art172EspeciallyHugeFixedTermBounds :
    LegalModel (Currency172FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "数额特别巨大的，处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第172条数额特别巨大档“十年以上有期徒刑”上限为十五年（180个月）；本档不含无期徒刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第172条数额特别巨大档“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；本档不设无期徒刑；罚金、没收财产不在本模型。"
     scopeNote := "只核第172条数额特别巨大档“十年以上有期徒刑”的闭区间（120个月下限、第45条十五年上限180个月）；罚金、没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art172_especially_huge_fixed_term_bounds_iff (f : Currency172FixedTermFacts) :
    art172EspeciallyHugeFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art172EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art172_especially_huge_fixed_term_bounds_negated_iff (f : Currency172FixedTermFacts) :
    art172EspeciallyHugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art172EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art172_especially_huge_fixed_term_bounds_edges :
    art172EspeciallyHugeFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art172EspeciallyHugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art172EspeciallyHugeFixedTermBounds.expected ⟨180⟩ = .established ∧
    art172EspeciallyHugeFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第172条三档罚金幅度：基本档一万元以上十万元以下、数额巨大档二万元以上二十万元以下、数额特别巨大档五万元以上五十万元以下 -/

@[legal_model] structure Currency172FineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art172BasicFineRange :
    LegalModel (Currency172FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "并处或者单处一万元以上十万元以下罚金"
     methods := [.literal]
     conclusion := "第172条基本档罚金须在一万元以上十万元以下（1_000_000 ≤ 罚金 ≤ 10_000_000 分，含本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     scopeNote := "只核第172条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，1万元=1_000_000分，10万元=10_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000))⟩

theorem art172_basic_fine_range_iff (f : Currency172FineFacts) :
    art172BasicFineRange.expected f = .established ↔
      1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000 := by
  unfold art172BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art172_basic_fine_range_negated_iff (f : Currency172FineFacts) :
    art172BasicFineRange.expected f = .negated ↔
      f.fineFen < 1_000_000 ∨ 10_000_000 < f.fineFen := by
  unfold art172BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art172_basic_fine_range_edges :
    art172BasicFineRange.expected ⟨999_999⟩ = .negated ∧
    art172BasicFineRange.expected ⟨1_000_000⟩ = .established ∧
    art172BasicFineRange.expected ⟨10_000_000⟩ = .established ∧
    art172BasicFineRange.expected ⟨10_000_001⟩ = .negated := by
  decide

@[legal_model] def art172HugeFineRange :
    LegalModel (Currency172FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第172条数额巨大档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第172条数额巨大档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art172_huge_fine_range_iff (f : Currency172FineFacts) :
    art172HugeFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art172HugeFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art172_huge_fine_range_negated_iff (f : Currency172FineFacts) :
    art172HugeFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art172HugeFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art172_huge_fine_range_edges :
    art172HugeFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art172HugeFineRange.expected ⟨2_000_000⟩ = .established ∧
    art172HugeFineRange.expected ⟨20_000_000⟩ = .established ∧
    art172HugeFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art172EspeciallyHugeFineRange :
    LegalModel (Currency172FineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 172 "1"
       "数额特别巨大的，处十年以上有期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第172条数额特别巨大档罚金须在五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；该档“没收财产”不在本模型。"
     scopeNote := "只核第172条数额特别巨大档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art172_especially_huge_fine_range_iff (f : Currency172FineFacts) :
    art172EspeciallyHugeFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art172EspeciallyHugeFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art172_especially_huge_fine_range_negated_iff (f : Currency172FineFacts) :
    art172EspeciallyHugeFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art172EspeciallyHugeFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art172_especially_huge_fine_range_edges :
    art172EspeciallyHugeFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art172EspeciallyHugeFineRange.expected ⟨5_000_000⟩ = .established ∧
    art172EspeciallyHugeFineRange.expected ⟨50_000_000⟩ = .established ∧
    art172EspeciallyHugeFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art172Elements.reading.source.provision.article.base,
        art172Elements.reading.source.provision.paragraph),
      (art172PenaltyTiers.reading.source.provision.article.base,
        art172PenaltyTiers.reading.source.provision.paragraph),
      (art172BasicFixedTermBounds.reading.source.provision.article.base,
        art172BasicFixedTermBounds.reading.source.provision.paragraph),
      (art172HugeFixedTermBounds.reading.source.provision.article.base,
        art172HugeFixedTermBounds.reading.source.provision.paragraph),
      (art172EspeciallyHugeFixedTermBounds.reading.source.provision.article.base,
        art172EspeciallyHugeFixedTermBounds.reading.source.provision.paragraph),
      (art172BasicFineRange.reading.source.provision.article.base,
        art172BasicFineRange.reading.source.provision.paragraph),
      (art172HugeFineRange.reading.source.provision.article.base,
        art172HugeFineRange.reading.source.provision.paragraph),
      (art172EspeciallyHugeFineRange.reading.source.provision.article.base,
        art172EspeciallyHugeFineRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(172, "1"), (172, "1"), (172, "1"), (172, "1"), (172, "1"), (172, "1"), (172, "1"), (172, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art172BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art172HugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art172EspeciallyHugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalHoldingUsingCounterfeitCurrency
