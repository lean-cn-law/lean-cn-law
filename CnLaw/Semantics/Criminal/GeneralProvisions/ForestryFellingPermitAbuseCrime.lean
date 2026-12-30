import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百零七条：违法发放林木采伐许可证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百零七条：

林业主管部门的工作人员违反森林法的规定，超过批准的年采伐限额发放林木采伐许可证或者违反规定滥发林木采伐许可证，情节严重，致使森林遭受严重破坏的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第407条：
构成要件为“林业主管部门的工作人员违反森林法的规定 ∧ （超过批准的年采伐限额发放林木采伐许可证 ∨ 违反规定滥发林木采伐许可证） ∧ 情节严重 ∧ 致使森林遭受严重破坏”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役不在本模型。

本模块不认定立法缺陷。“林业主管部门的工作人员”“违反森林法的规定”“批准的年采伐限额”“滥发林木采伐许可证”
“情节严重”“森林遭受严重破坏”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalForestryFellingPermitAbuse

open CnLaw CnLaw.Organization

/-! ## 一、第407条：违法发放林木采伐许可证罪的构成要件 -/

@[legal_model] structure ForestryFellingPermitAbuseFacts where
  /-- 林业主管部门的工作人员违反森林法的规定。 -/
  forestryStaffViolatesForestryLaw : FactStatus
  /-- 超过批准的年采伐限额发放林木采伐许可证。 -/
  issuesPermitBeyondAnnualQuota : FactStatus
  /-- 违反规定滥发林木采伐许可证。 -/
  abusesPermitIssuance : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 致使森林遭受严重破坏。 -/
  causesSeriousDamageToForests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art407Elements :
    LegalModel (ForestryFellingPermitAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 407 "1"
       "林业主管部门的工作人员违反森林法的规定，超过批准的年采伐限额发放林木采伐许可证或者违反规定滥发林木采伐许可证，情节严重，致使森林遭受严重破坏的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "林业主管部门的工作人员违反森林法的规定 ∧ （超过批准的年采伐限额发放林木采伐许可证 ∨ 违反规定滥发林木采伐许可证） ∧ 情节严重 ∧ 致使森林遭受严重破坏的，第407条违法发放林木采伐许可证罪的构成要件成立；不满足任一要件的不成立。"
     scopeNote := "只核第407条的构成要件：“林业主管部门的工作人员”“森林法”“年采伐限额”“滥发林木采伐许可证”“情节严重”“严重破坏”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否林业主管部门工作人员违反森林法的规定，是否超过年采伐限额发放或者违反规定滥发林木采伐许可证，是否情节严重，是否致使森林遭受严重破坏。"] },
   fun f =>
     ((f.forestryStaffViolatesForestryLaw.and
       (f.issuesPermitBeyondAnnualQuota.or f.abusesPermitIssuance)).and
       f.seriousCircumstances).and f.causesSeriousDamageToForests⟩

theorem art407_elements_iff (f : ForestryFellingPermitAbuseFacts) :
    art407Elements.expected f = .established ↔
      (f.forestryStaffViolatesForestryLaw = .established ∧
        (f.issuesPermitBeyondAnnualQuota = .established ∨
          f.abusesPermitIssuance = .established) ∧
        f.seriousCircumstances = .established ∧
          f.causesSeriousDamageToForests = .established) := by
  unfold art407Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art407_elements_negated_iff (f : ForestryFellingPermitAbuseFacts) :
    art407Elements.expected f = .negated ↔
      (f.forestryStaffViolatesForestryLaw = .negated ∨
        (f.issuesPermitBeyondAnnualQuota = .negated ∧ f.abusesPermitIssuance = .negated) ∨
        f.seriousCircumstances = .negated ∨
          f.causesSeriousDamageToForests = .negated) := by
  unfold art407Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art407_elements_edges :
    art407Elements.expected
        ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art407Elements.expected
        ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art407Elements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art407Elements.expected
        ⟨.negated, .established, .negated, .established, .established⟩ = .negated ∧
    art407Elements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .negated ∧
    art407Elements.expected
        ⟨.established, .established, .negated, .established, .negated⟩ = .negated ∧
    art407Elements.expected
        ⟨.established, .undetermined, .negated, .established, .established⟩ = .undetermined ∧
    art407Elements.expected
        ⟨.established, .undetermined, .established, .established, .established⟩ = .established ∧
    art407Elements.expected
        ⟨.established, .established, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第407条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure ForestryFellingPermitAbuseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art407FixedTermBounds :
    LegalModel (ForestryFellingPermitAbuseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 407 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第407条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第407条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第407条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art407_fixed_term_bounds_iff (f : ForestryFellingPermitAbuseFixedTermFacts) :
    art407FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art407FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art407_fixed_term_bounds_negated_iff (f : ForestryFellingPermitAbuseFixedTermFacts) :
    art407FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art407FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art407_fixed_term_bounds_edges :
    art407FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art407FixedTermBounds.expected ⟨6⟩ = .established ∧
    art407FixedTermBounds.expected ⟨36⟩ = .established ∧
    art407FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art407Elements.reading.source.provision.article.base,
        art407Elements.reading.source.provision.paragraph),
      (art407FixedTermBounds.reading.source.provision.article.base,
        art407FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(407, "1"), (407, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art407FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalForestryFellingPermitAbuse
