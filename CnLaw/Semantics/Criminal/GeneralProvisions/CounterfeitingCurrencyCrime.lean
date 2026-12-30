import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百七十条：伪造货币罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第四节
破坏金融管理秩序罪：
第一百七十条：伪造货币的，处三年以上十年以下有期徒刑，并处罚金；有下列情形之一的，
处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：
（一）伪造货币集团的首要分子；
（二）伪造货币数额特别巨大的；
（三）有其他特别严重情节的。

本模块按「第170条构成要件（伪造货币）→ 三项特别情形（首要分子、数额特别巨大、其他特别严重情节）
三值强 Kleene 析取 → 两档法定刑（基本档、加重档）→ 两档有期徒刑幅度」核验第170条：
构成要件成立且三项特别情形均否定时为基本档“三年以上十年以下有期徒刑，并处罚金”；
构成要件成立且三项特别情形之一成立时为加重档“十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产”；
两档互斥。基本档“三年以上十年以下”有期徒刑为 36–120 个月，加重档“十年以上有期徒刑或者无期徒刑”
的有期徒刑部分为 120–180 个月（第45条、第99条；无期徒刑不在本模型）。

本模块不认定立法缺陷。“伪造”“货币”“伪造货币集团的首要分子”“数额特别巨大”“其他特别严重情节”的认定
（含具体数额标准），无期徒刑、罚金、没收财产的具体适用、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。第170条“并处罚金”未规定罚金数额幅度，本模块不设罚金区间模型。
-/

namespace CnLaw.Semantics.CriminalCounterfeitingCurrency

open CnLaw CnLaw.Organization

/-! ## 一、第170条：伪造货币罪的构成要件 -/

@[legal_model] structure CounterfeitingCurrencyFacts where
  /-- 伪造货币。 -/
  counterfeitsCurrency : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art170Elements :
    LegalModel (CounterfeitingCurrencyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 170 "1"
       "伪造货币的，处三年以上十年以下有期徒刑，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     methods := [.literal]
     conclusion := "伪造货币的，第170条伪造货币罪构成要件成立；未伪造货币的不成立。"
     scopeNote := "只核第170条构成要件：伪造货币；“伪造”“货币”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否伪造货币。"] },
   fun f => f.counterfeitsCurrency⟩

theorem art170_elements_iff (f : CounterfeitingCurrencyFacts) :
    art170Elements.expected f = .established ↔ f.counterfeitsCurrency = .established := by
  unfold art170Elements
  simp

theorem art170_elements_negated_iff (f : CounterfeitingCurrencyFacts) :
    art170Elements.expected f = .negated ↔ f.counterfeitsCurrency = .negated := by
  unfold art170Elements
  simp

theorem art170_elements_edges :
    art170Elements.expected ⟨.established⟩ = .established ∧
    art170Elements.expected ⟨.negated⟩ = .negated ∧
    art170Elements.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第170条：三项特别情形（第（一）（二）（三）项） -/

@[legal_model] structure Art170AggravatingFacts where
  /-- 第（一）项：伪造货币集团的首要分子。 -/
  ringleaderOfCounterfeitingGroup : FactStatus
  /-- 第（二）项：伪造货币数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  /-- 第（三）项：有其他特别严重情节。 -/
  otherEspeciallySerious : FactStatus
  deriving DecidableEq, Repr

/-- 第170条三项特别情形的三值强 Kleene 析取：任一项成立即成立，
三项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第170条三项特别情形（首要分子、数额特别巨大、其他特别严重情节）的三值析取辅助函数"]
def art170AggravatingOr (ringleader amount other : FactStatus) : FactStatus :=
  (ringleader.or amount).or other

@[legal_auxiliary "第170条三项特别情形的三值析取（作用于 Art170AggravatingFacts）"]
def art170AnyAggravating (f : Art170AggravatingFacts) : FactStatus :=
  art170AggravatingOr f.ringleaderOfCounterfeitingGroup f.amountEspeciallyHuge
    f.otherEspeciallySerious

@[legal_model] def art170AggravatingCircumstances :
    LegalModel (Art170AggravatingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 170 "1"
       "（一）伪造货币集团的首要分子；（二）伪造货币数额特别巨大的；（三）有其他特别严重情节的。"
     methods := [.literal]
     conclusion := "第170条列明的三项特别情形（一）伪造货币集团的首要分子、（二）伪造货币数额特别巨大、（三）有其他特别严重情节，任一成立即特别情形成立（三值强 Kleene 析取）；三项均不成立的不成立；任一项未定且其余不成立时为未定。"
     scopeNote := "只核第170条列明的三项特别情形的三值强 Kleene 析取；“首要分子”“数额特别巨大”“其他特别严重情节”的认定（含具体标准）由外部事实或有权解释核定。"
     externalFacts := ["是否伪造货币集团的首要分子，是否伪造货币数额特别巨大，是否有其他特别严重情节。"] },
   fun f => art170AnyAggravating f⟩

theorem art170_aggravating_circumstances_iff (f : Art170AggravatingFacts) :
    art170AggravatingCircumstances.expected f = .established ↔
      f.ringleaderOfCounterfeitingGroup = .established ∨
        f.amountEspeciallyHuge = .established ∨
          f.otherEspeciallySerious = .established := by
  unfold art170AggravatingCircumstances art170AnyAggravating art170AggravatingOr
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art170_aggravating_circumstances_negated_iff (f : Art170AggravatingFacts) :
    art170AggravatingCircumstances.expected f = .negated ↔
      f.ringleaderOfCounterfeitingGroup = .negated ∧
        f.amountEspeciallyHuge = .negated ∧
          f.otherEspeciallySerious = .negated := by
  unfold art170AggravatingCircumstances art170AnyAggravating art170AggravatingOr
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art170_aggravating_circumstances_edges :
    art170AggravatingCircumstances.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art170AggravatingCircumstances.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art170AggravatingCircumstances.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art170AggravatingCircumstances.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art170AggravatingCircumstances.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art170AggravatingCircumstances.expected ⟨.negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第170条两档法定刑：基本档与加重档 -/

@[legal_model] structure Art170PenaltyFacts where
  /-- 第170条构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 第（一）项：伪造货币集团的首要分子。 -/
  ringleaderOfCounterfeitingGroup : FactStatus
  /-- 第（二）项：伪造货币数额特别巨大。 -/
  amountEspeciallyHuge : FactStatus
  /-- 第（三）项：有其他特别严重情节。 -/
  otherEspeciallySerious : FactStatus
  deriving DecidableEq, Repr

/-- 第170条两档法定刑分量：第一分量为“伪造货币的，处三年以上十年以下有期徒刑，并处罚金”
基本档，第二分量为“有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产”
加重档。三项特别情形之一成立即加重档，两档互斥。 -/
@[legal_model] def art170PenaltyTiers :
    LegalModel (Art170PenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 170 "1"
       "伪造货币的，处三年以上十年以下有期徒刑，并处罚金；有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     methods := [.literal, .systematic]
     conclusion := "第170条构成要件成立且三项特别情形（伪造货币集团的首要分子、伪造货币数额特别巨大、其他特别严重情节）均为否定 → 基本档（三年以上十年以下有期徒刑，并处罚金）；构成要件成立且三项特别情形之一成立 → 加重档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；两档互斥。"
     scopeNote := "只核第170条两档法定刑选择：三项特别情形按三值强 Kleene 析取，任一成立即加重档，三项均否定为基本档；无期徒刑、罚金、没收财产与宣告刑裁量不在本模型。"
     externalFacts := ["第170条构成要件是否成立，是否伪造货币集团的首要分子，是否伪造货币数额特别巨大，是否有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
        (art170AggravatingOr f.ringleaderOfCounterfeitingGroup f.amountEspeciallyHuge
          f.otherEspeciallySerious).not,
      f.elementsEstablished.and
        (art170AggravatingOr f.ringleaderOfCounterfeitingGroup f.amountEspeciallyHuge
          f.otherEspeciallySerious))⟩

theorem art170_penalty_tiers_iff (f : Art170PenaltyFacts) :
    ((art170PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.ringleaderOfCounterfeitingGroup = .negated ∧
          f.amountEspeciallyHuge = .negated ∧ f.otherEspeciallySerious = .negated) ∧
    ((art170PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        art170AggravatingOr f.ringleaderOfCounterfeitingGroup f.amountEspeciallyHuge
          f.otherEspeciallySerious = .established) := by
  unfold art170PenaltyTiers art170AggravatingOr
  cases f with
  | mk e r a o => cases e <;> cases r <;> cases a <;> cases o <;> decide

theorem art170_penalty_tiers_negated_iff (f : Art170PenaltyFacts) :
    ((art170PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.ringleaderOfCounterfeitingGroup = .established ∨
          f.amountEspeciallyHuge = .established ∨ f.otherEspeciallySerious = .established) ∧
    ((art170PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.ringleaderOfCounterfeitingGroup = .negated ∧
          f.amountEspeciallyHuge = .negated ∧
            f.otherEspeciallySerious = .negated) := by
  unfold art170PenaltyTiers art170AggravatingOr
  cases f with
  | mk e r a o => cases e <;> cases r <;> cases a <;> cases o <;> decide

theorem art170_penalty_tiers_exclusive (f : Art170PenaltyFacts) :
    ¬ ((art170PenaltyTiers.expected f).1 = .established ∧
        (art170PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e r a o => cases e <;> cases r <;> cases a <;> cases o <;> decide

theorem art170_penalty_tiers_edges :
    (art170PenaltyTiers.expected ⟨.established, .negated, .negated, .negated⟩).1 = .established ∧
    (art170PenaltyTiers.expected ⟨.established, .negated, .negated, .negated⟩).2 = .negated ∧
    (art170PenaltyTiers.expected ⟨.established, .established, .negated, .negated⟩).1 = .negated ∧
    (art170PenaltyTiers.expected ⟨.established, .established, .negated, .negated⟩).2 = .established ∧
    (art170PenaltyTiers.expected ⟨.established, .negated, .established, .negated⟩).2 = .established ∧
    (art170PenaltyTiers.expected ⟨.established, .negated, .negated, .established⟩).2 = .established ∧
    (art170PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).1 = .negated ∧
    (art170PenaltyTiers.expected ⟨.negated, .established, .established, .established⟩).2 = .negated ∧
    (art170PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).1 = .undetermined ∧
    (art170PenaltyTiers.expected ⟨.established, .undetermined, .negated, .negated⟩).2 = .undetermined := by
  decide

/-! ## 四、第170条两档有期徒刑幅度：基本档 36–120 月、加重档有期徒刑部分 120–180 月 -/

@[legal_model] structure Currency170FixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art170BasicFixedTermBounds :
    LegalModel (Currency170FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 170 "1"
       "伪造货币的，处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第170条基本档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第170条基本档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第170条基本档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art170_basic_fixed_term_bounds_iff (f : Currency170FixedTermFacts) :
    art170BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art170BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art170_basic_fixed_term_bounds_negated_iff (f : Currency170FixedTermFacts) :
    art170BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art170BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art170_basic_fixed_term_bounds_edges :
    art170BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art170BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art170BasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art170BasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art170AggravatedFixedTermBounds :
    LegalModel (Currency170FixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 170 "1"
       "有下列情形之一的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第170条加重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分上限为十五年（180个月）；无期徒刑不在本模型。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第170条加重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分宣告刑月数须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第170条加重档“十年以上有期徒刑”的有期徒刑部分闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art170_aggravated_fixed_term_bounds_iff (f : Currency170FixedTermFacts) :
    art170AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art170AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art170_aggravated_fixed_term_bounds_negated_iff (f : Currency170FixedTermFacts) :
    art170AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art170AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art170_aggravated_fixed_term_bounds_edges :
    art170AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art170AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art170AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art170AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art170Elements.reading.source.provision.article.base,
        art170Elements.reading.source.provision.paragraph),
      (art170AggravatingCircumstances.reading.source.provision.article.base,
        art170AggravatingCircumstances.reading.source.provision.paragraph),
      (art170PenaltyTiers.reading.source.provision.article.base,
        art170PenaltyTiers.reading.source.provision.paragraph),
      (art170BasicFixedTermBounds.reading.source.provision.article.base,
        art170BasicFixedTermBounds.reading.source.provision.paragraph),
      (art170AggravatedFixedTermBounds.reading.source.provision.article.base,
        art170AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(170, "1"), (170, "1"), (170, "1"), (170, "1"), (170, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art170BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art170AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalCounterfeitingCurrency
