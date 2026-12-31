import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十一条：损害商业信誉、商品声誉罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二百二十一条：

捏造并散布虚伪事实，损害他人的商业信誉、商品声誉，给他人造成重大损失或者有其他严重情节的，处二年以下有期徒刑或者拘役，并处或者单处罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第221条：
构成要件为“捏造并散布虚伪事实 ∧ 损害他人的商业信誉、商品声誉 ∧ 给他人造成重大损失或者有其他严重情节”；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月）；拘役、罚金不在本模型。

本模块不认定立法缺陷。“捏造并散布虚伪事实”“损害他人的商业信誉、商品声誉”“给他人造成重大损失或者有其他严重情节”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCommercialReputationHarm

open CnLaw CnLaw.Organization

/-! ## 一、第221条：损害商业信誉、商品声誉罪的构成要件 -/

@[legal_model] structure CommercialReputationHarmFacts where
  /-- 捏造并散布虚伪事实。 -/
  fabricatesAndSpreadsFalseFacts : FactStatus
  /-- 损害他人的商业信誉、商品声誉。 -/
  harmsCommercialReputation : FactStatus
  /-- 给他人造成重大损失或者有其他严重情节。 -/
  causesMajorLossOrOtherSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art221Elements :
    LegalModel (CommercialReputationHarmFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 221 "1"
       "捏造并散布虚伪事实，损害他人的商业信誉、商品声誉，给他人造成重大损失或者有其他严重情节的，处二年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "捏造并散布虚伪事实 ∧ 损害他人的商业信誉、商品声誉 ∧ 给他人造成重大损失或者有其他严重情节的，第221条损害商业信誉、商品声誉罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第221条的构成要件：“捏造并散布虚伪事实”“损害他人的商业信誉、商品声誉”“给他人造成重大损失或者有其他严重情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否捏造并散布虚伪事实，是否损害他人的商业信誉、商品声誉，是否给他人造成重大损失或者有其他严重情节。"] },
   fun f =>
     (f.fabricatesAndSpreadsFalseFacts.and f.harmsCommercialReputation).and
       f.causesMajorLossOrOtherSerious⟩

theorem art221_elements_iff (f : CommercialReputationHarmFacts) :
    art221Elements.expected f = .established ↔
      (f.fabricatesAndSpreadsFalseFacts = .established ∧
        f.harmsCommercialReputation = .established ∧
        f.causesMajorLossOrOtherSerious = .established) := by
  unfold art221Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art221_elements_negated_iff (f : CommercialReputationHarmFacts) :
    art221Elements.expected f = .negated ↔
      (f.fabricatesAndSpreadsFalseFacts = .negated ∨
        f.harmsCommercialReputation = .negated ∨
        f.causesMajorLossOrOtherSerious = .negated) := by
  unfold art221Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art221_elements_edges :
    art221Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art221Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art221Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art221Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art221Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art221Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第221条有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure CommercialReputationHarmFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art221FixedTermBounds :
    LegalModel (CommercialReputationHarmFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 221 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第221条二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月（2 × 12）为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第221条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第221条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12))⟩

theorem art221_fixed_term_bounds_iff (f : CommercialReputationHarmFixedTermFacts) :
    art221FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 2 * 12 := by
  unfold art221FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art221_fixed_term_bounds_negated_iff (f : CommercialReputationHarmFixedTermFacts) :
    art221FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 2 * 12 < f.sentencedMonths := by
  unfold art221FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art221_fixed_term_bounds_edges :
    art221FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art221FixedTermBounds.expected ⟨6⟩ = .established ∧
    art221FixedTermBounds.expected ⟨24⟩ = .established ∧
    art221FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art221Elements.reading.source.provision.article.base,
        art221Elements.reading.source.provision.paragraph),
      (art221FixedTermBounds.reading.source.provision.article.base,
        art221FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(221, "1"), (221, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art221FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalCommercialReputationHarm
