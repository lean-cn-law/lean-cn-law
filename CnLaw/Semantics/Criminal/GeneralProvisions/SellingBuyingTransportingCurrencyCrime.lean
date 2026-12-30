import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十一条：出售、购买、运输假币罪与金融工作人员购买假币、以假币换取货币罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十一条：出售、购买伪造的货币或者明知是伪造的货币而运输，数额较大的，
处三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大的，
处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，
处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。
银行或者其他金融机构的工作人员购买伪造的货币或者利用职务上的便利，以伪造的货币换取货币的，
处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，
处十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产；情节较轻的，
处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金。
伪造货币并出售或者运输伪造的货币的，依照本法第一百七十条的规定定罪从重处罚。

本模块分三部分核验第171条：
一、第1款出售、购买、运输假币罪：三项行为之一（出售伪造货币、购买伪造货币、明知是伪造货币而运输）
按三值强 Kleene 析取判断，且数额较大；三档法定刑（基本档、数额巨大档、数额特别巨大档）互斥；
有期徒刑幅度依次为 6–36、36–120、120–180 个月（第45条、第99条）；
基本档罚金二万元以上二十万元以下，数额巨大档与数额特别巨大档五万元以上五十万元以下；
二、第2款金融工作人员购买假币、以假币换取货币罪：主体“银行或者其他金融机构的工作人员” ∧
（购买伪造的货币 ∨ 利用职务上的便利以伪造的货币换取货币）；三档法定刑（基本档三年以上十年以下、
情节较轻档、数额巨大或者有其他严重情节档）互斥，按数额巨大或者有其他严重情节优先、
情节较轻次之、其余为基本档划分；有期徒刑幅度依次为 36–120、6–36、120–180 个月；
基本档与加重档罚金二万元以上二十万元以下，情节较轻档并处或者单处一万元以上十万元以下；
三、第3款转致：伪造货币并出售或者运输伪造的货币的，依照第170条定罪从重处罚。

本模块不认定立法缺陷。“出售”“购买”“明知”“运输”“伪造的货币”“银行或者其他金融机构的工作人员”
“利用职务上的便利”“数额较大”“数额巨大”“数额特别巨大”“其他严重情节”“情节较轻”
“伪造货币”的认定（含具体数额标准），拘役、无期徒刑、没收财产、罚金的具体适用、“从重处罚”的幅度、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCurrencyTradingTransport

open CnLaw CnLaw.Organization

/-! ## 一、第171条第1款：出售、购买、运输假币罪的构成要件 -/

@[legal_model] structure SellingBuyingTransportFacts where
  /-- 出售伪造的货币。 -/
  sellsForgedCurrency : FactStatus
  /-- 购买伪造的货币。 -/
  buysForgedCurrency : FactStatus
  /-- 明知是伪造的货币而运输。 -/
  transportsKnowingForged : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第1款三项行为（出售、购买、明知伪造而运输）的三值强 Kleene 析取：
任一项成立即成立，三项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第171条第1款出售、购买、运输三项行为的三值析取辅助函数"]
def art171AnyConduct (f : SellingBuyingTransportFacts) : FactStatus :=
  f.sellsForgedCurrency.or (f.buysForgedCurrency.or f.transportsKnowingForged)

theorem art171_any_conduct_established_iff (f : SellingBuyingTransportFacts) :
    art171AnyConduct f = .established ↔
      f.sellsForgedCurrency = .established ∨
        (f.buysForgedCurrency = .established ∨
          f.transportsKnowingForged = .established) := by
  unfold art171AnyConduct
  simp only [FactStatus.or_eq_established_iff]

theorem art171_any_conduct_negated_iff (f : SellingBuyingTransportFacts) :
    art171AnyConduct f = .negated ↔
      f.sellsForgedCurrency = .negated ∧
        (f.buysForgedCurrency = .negated ∧
          f.transportsKnowingForged = .negated) := by
  unfold art171AnyConduct
  simp only [FactStatus.or_eq_negated_iff]

@[legal_model] def art171Elements :
    LegalModel (SellingBuyingTransportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "出售、购买伪造的货币或者明知是伪造的货币而运输，数额较大的，处三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal]
     conclusion := "第171条第1款出售、购买伪造的货币或者明知是伪造的货币而运输三项行为之一成立，且数额较大的，第171条第1款构成要件成立；三项行为均不成立或者数额较大不成立的不成立。"
     scopeNote := "只核第171条第1款的构成要件：出售、购买伪造的货币或者明知是伪造的货币而运输（三值强 Kleene 析取） ∧ 数额较大；“明知”“伪造的货币”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["是否出售伪造的货币，是否购买伪造的货币，是否明知是伪造的货币而运输，是否达到数额较大。"] },
   fun f => (art171AnyConduct f).and f.amountRelativelyLarge⟩

theorem art171_elements_iff (f : SellingBuyingTransportFacts) :
    art171Elements.expected f = .established ↔
      art171AnyConduct f = .established ∧ f.amountRelativelyLarge = .established := by
  unfold art171Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art171_elements_negated_iff (f : SellingBuyingTransportFacts) :
    art171Elements.expected f = .negated ↔
      art171AnyConduct f = .negated ∨ f.amountRelativelyLarge = .negated := by
  unfold art171Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art171_elements_edges :
    art171Elements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art171Elements.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art171Elements.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    art171Elements.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art171Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art171Elements.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    art171Elements.expected ⟨.negated, .negated, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第171条第1款三档法定刑：基本档、数额巨大档与数额特别巨大档 -/

@[legal_model] structure Art171PenaltyFacts where
  /-- 第171条第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大。 -/
  amountHuge : FactStatus
  /-- 数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第1款三档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金”
基本档，第二分量为“数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金”
数额巨大档，第三分量为“数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金
或者没收财产”数额特别巨大档。特别巨大优先于巨大，三档互斥。 -/
@[legal_model] def art171PenaltyTiers :
    LegalModel (Art171PenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "出售、购买伪造的货币或者明知是伪造的货币而运输，数额较大的，处三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "第171条第1款构成要件成立且数额巨大、数额特别巨大均为否定 → 基本档（三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金）；构成要件成立且数额巨大成立、数额特别巨大否定 → 数额巨大档（三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；构成要件成立且数额特别巨大成立 → 数额特别巨大档（十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第171条第1款三档法定刑选择：数额特别巨大优先于数额巨大，三档按特别巨大 → 巨大 → 基本档排他划分；拘役、无期徒刑、没收财产、罚金适用与宣告刑裁量不在本模型。"
     externalFacts := ["第171条第1款构成要件是否成立，是否数额巨大，是否数额特别巨大。"] },
   fun f =>
     (f.elementsEstablished.and (f.amountHuge.not.and f.amountEspeciallyHuge.not),
      f.elementsEstablished.and (f.amountHuge.and f.amountEspeciallyHuge.not),
      f.elementsEstablished.and f.amountEspeciallyHuge)⟩

theorem art171_penalty_tiers_iff (f : Art171PenaltyFacts) :
    ((art171PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .negated ∧
        f.amountEspeciallyHuge = .negated) ∧
    ((art171PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.amountHuge = .established ∧
        f.amountEspeciallyHuge = .negated) ∧
    ((art171PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.amountEspeciallyHuge = .established) := by
  unfold art171PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art171_penalty_tiers_negated_iff (f : Art171PenaltyFacts) :
    ((art171PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .established ∨
        f.amountEspeciallyHuge = .established) ∧
    ((art171PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountHuge = .negated ∨
        f.amountEspeciallyHuge = .established) ∧
    ((art171PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.amountEspeciallyHuge = .negated) := by
  unfold art171PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art171_penalty_tiers_exclusive (f : Art171PenaltyFacts) :
    ¬ ((art171PenaltyTiers.expected f).1 = .established ∧
        (art171PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art171PenaltyTiers.expected f).1 = .established ∧
        (art171PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art171PenaltyTiers.expected f).2.1 = .established ∧
        (art171PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e h t => cases e <;> cases h <;> cases t <;> decide

theorem art171_penalty_tiers_edges :
    (art171PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art171PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art171PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art171PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art171PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art171PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art171PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art171PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art171PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第171条第1款三档有期徒刑幅度：基本档 6–36 月、数额巨大档 36–120 月、数额特别巨大档有期徒刑部分 120–180 月 -/

@[legal_model] structure CurrencyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art171BasicFixedTermBounds :
    LegalModel (CurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "数额较大的，处三年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第171条第1款基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第171条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第171条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art171_basic_fixed_term_bounds_iff (f : CurrencyFixedTermFacts) :
    art171BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art171BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_basic_fixed_term_bounds_negated_iff (f : CurrencyFixedTermFacts) :
    art171BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art171BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_basic_fixed_term_bounds_edges :
    art171BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art171BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art171BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art171BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art171HugeFixedTermBounds :
    LegalModel (CurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "数额巨大的，处三年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第171条第1款数额巨大档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第171条第1款数额巨大档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第171条第1款数额巨大档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art171_huge_fixed_term_bounds_iff (f : CurrencyFixedTermFacts) :
    art171HugeFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art171HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_huge_fixed_term_bounds_negated_iff (f : CurrencyFixedTermFacts) :
    art171HugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art171HugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_huge_fixed_term_bounds_edges :
    art171HugeFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art171HugeFixedTermBounds.expected ⟨36⟩ = .established ∧
    art171HugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art171HugeFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art171EspeciallyHugeFixedTermBounds :
    LegalModel (CurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第171条第1款数额特别巨大档有期徒刑部分上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑部分以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第171条第1款数额特别巨大档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第171条第1款数额特别巨大档有期徒刑部分的闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数（无期徒刑不在本模型）。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art171_especially_huge_fixed_term_bounds_iff (f : CurrencyFixedTermFacts) :
    art171EspeciallyHugeFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art171EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_especially_huge_fixed_term_bounds_negated_iff (f : CurrencyFixedTermFacts) :
    art171EspeciallyHugeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art171EspeciallyHugeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_especially_huge_fixed_term_bounds_edges :
    art171EspeciallyHugeFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art171EspeciallyHugeFixedTermBounds.expected ⟨120⟩ = .established ∧
    art171EspeciallyHugeFixedTermBounds.expected ⟨180⟩ = .established ∧
    art171EspeciallyHugeFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第171条第1款罚金：基本档二万元以上二十万元以下；数额巨大档与数额特别巨大档五万元以上五十万元以下 -/

@[legal_model] structure CurrencyFineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art171BasicFineRange :
    LegalModel (CurrencyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第171条第1款基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第171条第1款基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art171_basic_fine_range_iff (f : CurrencyFineFacts) :
    art171BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art171BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_basic_fine_range_negated_iff (f : CurrencyFineFacts) :
    art171BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art171BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_basic_fine_range_edges :
    art171BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art171BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art171BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art171BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art171AggravatedFineRange :
    LegalModel (CurrencyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "1"
       "并处五万元以上五十万元以下罚金；数额特别巨大的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第171条第1款数额巨大档与数额特别巨大档罚金均为五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；数额特别巨大档的“没收财产”不在本模型。"
     scopeNote := "只核第171条第1款数额巨大档与数额特别巨大档“五万元以上五十万元以下”罚金幅度（两档数值区间相同）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art171_aggravated_fine_range_iff (f : CurrencyFineFacts) :
    art171AggravatedFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art171AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_aggravated_fine_range_negated_iff (f : CurrencyFineFacts) :
    art171AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art171AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_aggravated_fine_range_edges :
    art171AggravatedFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art171AggravatedFineRange.expected ⟨5_000_000⟩ = .established ∧
    art171AggravatedFineRange.expected ⟨50_000_000⟩ = .established ∧
    art171AggravatedFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

/-! ## 五、第171条第2款：金融工作人员购买假币、以假币换取货币罪的构成要件 -/

@[legal_model] structure FinancialStaffCurrencyFacts where
  /-- 银行或者其他金融机构的工作人员。 -/
  isFinancialInstitutionStaff : FactStatus
  /-- 购买伪造的货币，或者利用职务上的便利以伪造的货币换取货币。 -/
  buysOrExchangesForged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art171_2Elements :
    LegalModel (FinancialStaffCurrencyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "银行或者其他金融机构的工作人员购买伪造的货币或者利用职务上的便利，以伪造的货币换取货币的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产；情节较轻的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金。"
     methods := [.literal]
     conclusion := "银行或者其他金融机构的工作人员，购买伪造的货币或者利用职务上的便利以伪造的货币换取货币的，第171条第2款构成要件成立；主体不符或者行为不成立的不成立。"
     scopeNote := "只核第171条第2款的构成要件：银行或者其他金融机构的工作人员 ∧ （购买伪造的货币 ∨ 利用职务上的便利以伪造的货币换取货币）；“银行或者其他金融机构的工作人员”“利用职务上的便利”“伪造的货币”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于银行或者其他金融机构的工作人员，是否购买伪造的货币或者利用职务上的便利以伪造的货币换取货币。"] },
   fun f => f.isFinancialInstitutionStaff.and f.buysOrExchangesForged⟩

theorem art171_2_elements_iff (f : FinancialStaffCurrencyFacts) :
    art171_2Elements.expected f = .established ↔
      f.isFinancialInstitutionStaff = .established ∧
        f.buysOrExchangesForged = .established := by
  unfold art171_2Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art171_2_elements_negated_iff (f : FinancialStaffCurrencyFacts) :
    art171_2Elements.expected f = .negated ↔
      f.isFinancialInstitutionStaff = .negated ∨
        f.buysOrExchangesForged = .negated := by
  unfold art171_2Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art171_2_elements_edges :
    art171_2Elements.expected ⟨.established, .established⟩ = .established ∧
    art171_2Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art171_2Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art171_2Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 六、第171条第2款三档法定刑：基本档、情节较轻档与数额巨大或者有其他严重情节档 -/

@[legal_model] structure Art171Para2PenaltyFacts where
  /-- 第171条第2款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大或者有其他严重情节。 -/
  hugeOrSerious : FactStatus
  /-- 情节较轻。 -/
  minorCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第171条第2款三档法定刑分量：第一分量为“处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金”
基本档，第二分量为“情节较轻的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金”
情节较轻档，第三分量为“数额巨大或者有其他严重情节的，处十年以上有期徒刑或者无期徒刑，
并处二万元以上二十万元以下罚金或者没收财产”加重档。模型按数额巨大或者有其他严重情节优先（有该情节者
适用加重档，不再属于情节较轻）、情节较轻次之、其余为基本档划分，三档互斥。 -/
@[legal_model] def art171_2PenaltyTiers :
    LegalModel (Art171Para2PenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "银行或者其他金融机构的工作人员购买伪造的货币或者利用职务上的便利，以伪造的货币换取货币的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产；情节较轻的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金。"
     methods := [.literal, .systematic]
     conclusion := "第171条第2款构成要件成立、情节较轻与数额巨大或者有其他严重情节均为否定 → 基本档（三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金）；构成要件成立、情节较轻成立且数额巨大或者有其他严重情节否定 → 情节较轻档（三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金）；构成要件成立且数额巨大或者有其他严重情节成立 → 加重档（十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第171条第2款三档法定刑选择；法条未明文规定“情节较轻”与“数额巨大或者有其他严重情节”并存时的适用顺序，本模型按数额巨大或者有其他严重情节优先（有该情节者适用加重档，不再属于情节较轻）；“情节较轻”“数额巨大或者有其他严重情节”的认定、拘役、无期徒刑、没收财产、罚金适用与宣告刑裁量不在本模型。"
     externalFacts := ["第171条第2款构成要件是否成立，是否数额巨大或者有其他严重情节，是否情节较轻。"] },
   fun f =>
     (f.elementsEstablished.and (f.minorCircumstances.not.and f.hugeOrSerious.not),
      f.elementsEstablished.and (f.minorCircumstances.and f.hugeOrSerious.not),
      f.elementsEstablished.and f.hugeOrSerious)⟩

theorem art171_2_penalty_tiers_iff (f : Art171Para2PenaltyFacts) :
    ((art171_2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.minorCircumstances = .negated ∧
        f.hugeOrSerious = .negated) ∧
    ((art171_2PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.minorCircumstances = .established ∧
        f.hugeOrSerious = .negated) ∧
    ((art171_2PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.hugeOrSerious = .established) := by
  unfold art171_2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art171_2_penalty_tiers_negated_iff (f : Art171Para2PenaltyFacts) :
    ((art171_2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.minorCircumstances = .established ∨
        f.hugeOrSerious = .established) ∧
    ((art171_2PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.minorCircumstances = .negated ∨
        f.hugeOrSerious = .established) ∧
    ((art171_2PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.hugeOrSerious = .negated) := by
  unfold art171_2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art171_2_penalty_tiers_exclusive (f : Art171Para2PenaltyFacts) :
    ¬ ((art171_2PenaltyTiers.expected f).1 = .established ∧
        (art171_2PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art171_2PenaltyTiers.expected f).1 = .established ∧
        (art171_2PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art171_2PenaltyTiers.expected f).2.1 = .established ∧
        (art171_2PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s h => cases e <;> cases s <;> cases h <;> decide

theorem art171_2_penalty_tiers_edges :
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .established ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .established ∧
    (art171_2PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art171_2PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).2.1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).2.2 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art171_2PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .negated ∧
    (art171_2PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .undetermined ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).1 = .undetermined ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).2.1 = .undetermined ∧
    (art171_2PenaltyTiers.expected ⟨.established, .negated, .undetermined⟩).2.2 = .negated := by
  decide

/-! ## 七、第171条第2款三档有期徒刑幅度：基本档 36–120 月、情节较轻档 6–36 月、加重档有期徒刑部分 120–180 月 -/

@[legal_model] def art171_2BasicFixedTermBounds :
    LegalModel (CurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第171条第2款基本档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第171条第2款基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第171条第2款基本档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art171_2_basic_fixed_term_bounds_iff (f : CurrencyFixedTermFacts) :
    art171_2BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art171_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_2_basic_fixed_term_bounds_negated_iff (f : CurrencyFixedTermFacts) :
    art171_2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art171_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_2_basic_fixed_term_bounds_edges :
    art171_2BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art171_2BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art171_2BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art171_2BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art171_2LightFixedTermBounds :
    LegalModel (CurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "情节较轻的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第171条第2款情节较轻档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第171条第2款情节较轻档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第171条第2款情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art171_2_light_fixed_term_bounds_iff (f : CurrencyFixedTermFacts) :
    art171_2LightFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art171_2LightFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_2_light_fixed_term_bounds_negated_iff (f : CurrencyFixedTermFacts) :
    art171_2LightFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art171_2LightFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_2_light_fixed_term_bounds_edges :
    art171_2LightFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art171_2LightFixedTermBounds.expected ⟨6⟩ = .established ∧
    art171_2LightFixedTermBounds.expected ⟨36⟩ = .established ∧
    art171_2LightFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art171_2AggravatedFixedTermBounds :
    LegalModel (CurrencyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "数额巨大或者有其他严重情节的，处十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第171条第2款加重档有期徒刑部分上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑部分以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第171条第2款加重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第171条第2款加重档有期徒刑部分的闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数（无期徒刑不在本模型）。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art171_2_aggravated_fixed_term_bounds_iff (f : CurrencyFixedTermFacts) :
    art171_2AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art171_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_2_aggravated_fixed_term_bounds_negated_iff (f : CurrencyFixedTermFacts) :
    art171_2AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art171_2AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_2_aggravated_fixed_term_bounds_edges :
    art171_2AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art171_2AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art171_2AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art171_2AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 八、第171条第2款罚金：基本档与加重档二万元以上二十万元以下；情节较轻档并处或者单处一万元以上十万元以下 -/

@[legal_model] def art171_2BasicOrAggravatedFineRange :
    LegalModel (CurrencyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处十年以上有期徒刑或者无期徒刑，并处二万元以上二十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第171条第2款基本档与加重档罚金均为二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）；加重档的“没收财产”不在本模型。"
     scopeNote := "只核第171条第2款基本档与加重档“二万元以上二十万元以下”罚金幅度（两档数值区间相同）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art171_2_basic_or_aggravated_fine_range_iff (f : CurrencyFineFacts) :
    art171_2BasicOrAggravatedFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art171_2BasicOrAggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_2_basic_or_aggravated_fine_range_negated_iff (f : CurrencyFineFacts) :
    art171_2BasicOrAggravatedFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art171_2BasicOrAggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_2_basic_or_aggravated_fine_range_edges :
    art171_2BasicOrAggravatedFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art171_2BasicOrAggravatedFineRange.expected ⟨2_000_000⟩ = .established ∧
    art171_2BasicOrAggravatedFineRange.expected ⟨20_000_000⟩ = .established ∧
    art171_2BasicOrAggravatedFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

@[legal_model] def art171_2LightFineRange :
    LegalModel (CurrencyFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "2"
       "情节较轻的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金"
     methods := [.literal]
     conclusion := "第171条第2款情节较轻档罚金须在一万元以上十万元以下（1_000_000 ≤ 罚金 ≤ 10_000_000 分，含本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     scopeNote := "只核第171条第2款情节较轻档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处或者单处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，1万元=1_000_000分，10万元=10_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000))⟩

theorem art171_2_light_fine_range_iff (f : CurrencyFineFacts) :
    art171_2LightFineRange.expected f = .established ↔
      1_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 10_000_000 := by
  unfold art171_2LightFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art171_2_light_fine_range_negated_iff (f : CurrencyFineFacts) :
    art171_2LightFineRange.expected f = .negated ↔
      f.fineFen < 1_000_000 ∨ 10_000_000 < f.fineFen := by
  unfold art171_2LightFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art171_2_light_fine_range_edges :
    art171_2LightFineRange.expected ⟨999_999⟩ = .negated ∧
    art171_2LightFineRange.expected ⟨1_000_000⟩ = .established ∧
    art171_2LightFineRange.expected ⟨10_000_000⟩ = .established ∧
    art171_2LightFineRange.expected ⟨10_000_001⟩ = .negated := by
  decide

/-! ## 九、第171条第3款：伪造货币并出售或者运输伪造的货币的转致 -/

@[legal_model] structure Art171Para3Facts where
  /-- 伪造货币并出售或者运输伪造的货币。 -/
  forgesAndSellsOrTransports : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art171Para3Referral :
    LegalModel (Art171Para3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 171 "3"
       "伪造货币并出售或者运输伪造的货币的，依照本法第一百七十条的规定定罪从重处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 170 "1"
         "伪造货币的，处三年以上十年以下有期徒刑，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：",
         .relatedProvision,
         "第171条第3款明定伪造货币并出售或者运输伪造的货币的，依照第170条（伪造货币罪）的规定定罪从重处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "伪造货币并出售或者运输伪造的货币的，第171条第3款转致成立，依照第170条的规定定罪从重处罚。"
     scopeNote := "只核第171条第3款的转致条件：伪造货币并出售或者运输伪造的货币；“从重处罚”的具体幅度、第170条法定刑与宣告刑裁量不在本模型。"
     externalFacts := ["是否伪造货币并出售或者运输伪造的货币。"] },
   fun f => f.forgesAndSellsOrTransports⟩

theorem art171_para3_referral_iff (f : Art171Para3Facts) :
    art171Para3Referral.expected f = .established ↔
      f.forgesAndSellsOrTransports = .established := by
  unfold art171Para3Referral
  simp

theorem art171_para3_referral_negated_iff (f : Art171Para3Facts) :
    art171Para3Referral.expected f = .negated ↔
      f.forgesAndSellsOrTransports = .negated := by
  unfold art171Para3Referral
  simp

theorem art171_para3_referral_edges :
    art171Para3Referral.expected ⟨.established⟩ = .established ∧
    art171Para3Referral.expected ⟨.negated⟩ = .negated ∧
    art171Para3Referral.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art171Elements.reading.source.provision.article.base,
        art171Elements.reading.source.provision.paragraph),
      (art171PenaltyTiers.reading.source.provision.article.base,
        art171PenaltyTiers.reading.source.provision.paragraph),
      (art171BasicFixedTermBounds.reading.source.provision.article.base,
        art171BasicFixedTermBounds.reading.source.provision.paragraph),
      (art171HugeFixedTermBounds.reading.source.provision.article.base,
        art171HugeFixedTermBounds.reading.source.provision.paragraph),
      (art171EspeciallyHugeFixedTermBounds.reading.source.provision.article.base,
        art171EspeciallyHugeFixedTermBounds.reading.source.provision.paragraph),
      (art171BasicFineRange.reading.source.provision.article.base,
        art171BasicFineRange.reading.source.provision.paragraph),
      (art171AggravatedFineRange.reading.source.provision.article.base,
        art171AggravatedFineRange.reading.source.provision.paragraph),
      (art171_2Elements.reading.source.provision.article.base,
        art171_2Elements.reading.source.provision.paragraph),
      (art171_2PenaltyTiers.reading.source.provision.article.base,
        art171_2PenaltyTiers.reading.source.provision.paragraph),
      (art171_2BasicFixedTermBounds.reading.source.provision.article.base,
        art171_2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art171_2LightFixedTermBounds.reading.source.provision.article.base,
        art171_2LightFixedTermBounds.reading.source.provision.paragraph),
      (art171_2AggravatedFixedTermBounds.reading.source.provision.article.base,
        art171_2AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art171_2BasicOrAggravatedFineRange.reading.source.provision.article.base,
        art171_2BasicOrAggravatedFineRange.reading.source.provision.paragraph),
      (art171_2LightFineRange.reading.source.provision.article.base,
        art171_2LightFineRange.reading.source.provision.paragraph),
      (art171Para3Referral.reading.source.provision.article.base,
        art171Para3Referral.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(171, "1"), (171, "1"), (171, "1"), (171, "1"), (171, "1"), (171, "1"), (171, "1"),
       (171, "2"), (171, "2"), (171, "2"), (171, "2"), (171, "2"), (171, "2"), (171, "2"),
       (171, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条、第170条），防止辅助法源条文错位。
example :
    art171BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art171HugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art171EspeciallyHugeFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art171_2BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art171_2LightFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art171_2AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art171Para3Referral.supporting.map (fun s => s.provision.article.base) =
      [170] := rfl

end CnLaw.Semantics.CriminalCurrencyTradingTransport
