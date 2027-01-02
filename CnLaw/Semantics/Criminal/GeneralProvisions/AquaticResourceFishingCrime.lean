import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百四十条：非法捕捞水产品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百四十条：

违反保护水产资源法规，在禁渔区、禁渔期或者使用禁用的工具、方法捕捞水产品，情节严重的，处三年以下有期徒刑、拘役、管制或者罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第340条：
构成要件为“违反保护水产资源法规 ∧ （在禁渔区 ∨ 禁渔期 ∨ 使用禁用的工具、方法）捕捞水产品 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役、管制与罚金不在本模型。

本模块不认定立法缺陷。“保护水产资源法规”“禁渔区”“禁渔期”“禁用的工具、方法”“水产品”“情节严重”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAquaticResourceFishing

open CnLaw CnLaw.Organization

/-! ## 一、第340条：非法捕捞水产品罪的构成要件 -/

@[legal_model] structure AquaticResourceFishingFacts where
  /-- 违反保护水产资源法规。 -/
  violatesAquaticResourceProtectionRegulations : FactStatus
  /-- 在禁渔区捕捞水产品。 -/
  fishesInBannedArea : FactStatus
  /-- 在禁渔期捕捞水产品。 -/
  fishesInBannedPeriod : FactStatus
  /-- 使用禁用的工具、方法捕捞水产品。 -/
  usesBannedToolsOrMethods : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art340Elements :
    LegalModel (AquaticResourceFishingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 340 "1"
       "违反保护水产资源法规，在禁渔区、禁渔期或者使用禁用的工具、方法捕捞水产品，情节严重的，处三年以下有期徒刑、拘役、管制或者罚金。"
     methods := [.literal]
     conclusion := "违反保护水产资源法规 ∧ （在禁渔区 ∨ 禁渔期 ∨ 使用禁用的工具、方法捕捞水产品） ∧ 情节严重的，第340条非法捕捞水产品罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第340条的构成要件：“保护水产资源法规”“禁渔区”“禁渔期”“禁用的工具、方法”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反保护水产资源法规，是否在禁渔区、禁渔期或者使用禁用的工具、方法捕捞水产品，是否情节严重。"] },
   fun f =>
     (f.violatesAquaticResourceProtectionRegulations.and
       ((f.fishesInBannedArea.or f.fishesInBannedPeriod).or f.usesBannedToolsOrMethods)).and
       f.seriousCircumstances⟩

theorem art340_elements_iff (f : AquaticResourceFishingFacts) :
    art340Elements.expected f = .established ↔
      (f.violatesAquaticResourceProtectionRegulations = .established ∧
        (f.fishesInBannedArea = .established ∨ f.fishesInBannedPeriod = .established ∨
          f.usesBannedToolsOrMethods = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art340Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art340_elements_negated_iff (f : AquaticResourceFishingFacts) :
    art340Elements.expected f = .negated ↔
      (f.violatesAquaticResourceProtectionRegulations = .negated ∨
        (f.fishesInBannedArea = .negated ∧ f.fishesInBannedPeriod = .negated ∧
          f.usesBannedToolsOrMethods = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art340Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art340_elements_edges :
    art340Elements.expected ⟨.established, .established, .negated, .negated, .established⟩ =
        .established ∧
    art340Elements.expected ⟨.established, .negated, .established, .negated, .established⟩ =
        .established ∧
    art340Elements.expected ⟨.established, .negated, .negated, .established, .established⟩ =
        .established ∧
    art340Elements.expected ⟨.established, .negated, .negated, .negated, .established⟩ =
        .negated ∧
    art340Elements.expected ⟨.negated, .established, .negated, .negated, .established⟩ =
        .negated ∧
    art340Elements.expected ⟨.established, .established, .negated, .negated, .negated⟩ =
        .negated ∧
    art340Elements.expected ⟨.established, .undetermined, .negated, .negated, .established⟩ =
        .undetermined ∧
    art340Elements.expected ⟨.established, .undetermined, .negated, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第340条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure AquaticResourceFishingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art340FixedTermBounds :
    LegalModel (AquaticResourceFishingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 340 "1"
       "处三年以下有期徒刑、拘役、管制或者罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第340条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第340条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第340条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art340_fixed_term_bounds_iff (f : AquaticResourceFishingFixedTermFacts) :
    art340FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art340FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art340_fixed_term_bounds_negated_iff (f : AquaticResourceFishingFixedTermFacts) :
    art340FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art340FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art340_fixed_term_bounds_edges :
    art340FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art340FixedTermBounds.expected ⟨6⟩ = .established ∧
    art340FixedTermBounds.expected ⟨36⟩ = .established ∧
    art340FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art340Elements.reading.source.provision.article.base,
        art340Elements.reading.source.provision.paragraph),
      (art340FixedTermBounds.reading.source.provision.article.base,
        art340FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(340, "1"), (340, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art340FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAquaticResourceFishing
