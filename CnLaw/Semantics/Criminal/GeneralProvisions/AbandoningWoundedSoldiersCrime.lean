import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百四十四条：战时故意遗弃伤病军人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百四十四条：

在战场上故意遗弃伤病军人，情节恶劣的，对直接责任人员，处五年以下有期徒刑。

本模块按「构成要件 → 有期徒刑幅度」核验第444条：
构成要件为“（在战场上）故意遗弃伤病军人 ∧ 情节恶劣”；
处罚对象为直接责任人员；有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）。
本条法定刑仅设“五年以下有期徒刑”（无拘役）。

本模块不认定立法缺陷。“战场”“故意遗弃”“伤病军人”“情节恶劣”“直接责任人员”的认定、自首立功、数罪并罚
与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbandoningWoundedSoldiers

open CnLaw CnLaw.Organization

/-! ## 一、第444条：战时故意遗弃伤病军人罪的构成要件 -/

@[legal_model] structure AbandoningWoundedSoldiersFacts where
  /-- 在战场上。 -/
  onBattlefield : FactStatus
  /-- 故意遗弃伤病军人。 -/
  intentionallyAbandonsWoundedOrSickSoldiers : FactStatus
  /-- 情节恶劣。 -/
  vileCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art444Elements :
    LegalModel (AbandoningWoundedSoldiersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 444 "1"
       "在战场上故意遗弃伤病军人，情节恶劣的，对直接责任人员，处五年以下有期徒刑。"
     methods := [.literal]
     conclusion := "在战场上故意遗弃伤病军人 ∧ 情节恶劣的，第444条战时故意遗弃伤病军人罪的构成要件成立（处罚对象为直接责任人员）；不满足任一要件的不成立。"
     scopeNote := "只核第444条的构成要件（处罚对象为直接责任人员）：“战场”“故意遗弃”“伤病军人”“情节恶劣”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在战场上故意遗弃伤病军人，是否情节恶劣。"] },
   fun f =>
     (f.onBattlefield.and f.intentionallyAbandonsWoundedOrSickSoldiers).and
       f.vileCircumstances⟩

theorem art444_elements_iff (f : AbandoningWoundedSoldiersFacts) :
    art444Elements.expected f = .established ↔
      (f.onBattlefield = .established ∧
        f.intentionallyAbandonsWoundedOrSickSoldiers = .established ∧
          f.vileCircumstances = .established) := by
  unfold art444Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art444_elements_negated_iff (f : AbandoningWoundedSoldiersFacts) :
    art444Elements.expected f = .negated ↔
      (f.onBattlefield = .negated ∨
        f.intentionallyAbandonsWoundedOrSickSoldiers = .negated ∨
          f.vileCircumstances = .negated) := by
  unfold art444Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art444_elements_edges :
    art444Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art444Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art444Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art444Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art444Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art444Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第444条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure AbandoningWoundedSoldiersFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art444FixedTermBounds :
    LegalModel (AbandoningWoundedSoldiersFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 444 "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第444条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第444条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；本条法定刑未设拘役。"
     scopeNote := "只核第444条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条法定刑仅设“五年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art444_fixed_term_bounds_iff (f : AbandoningWoundedSoldiersFixedTermFacts) :
    art444FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art444FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art444_fixed_term_bounds_negated_iff (f : AbandoningWoundedSoldiersFixedTermFacts) :
    art444FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art444FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art444_fixed_term_bounds_edges :
    art444FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art444FixedTermBounds.expected ⟨6⟩ = .established ∧
    art444FixedTermBounds.expected ⟨60⟩ = .established ∧
    art444FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art444Elements.reading.source.provision.article.base,
        art444Elements.reading.source.provision.paragraph),
      (art444FixedTermBounds.reading.source.provision.article.base,
        art444FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(444, "1"), (444, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art444FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalAbandoningWoundedSoldiers
