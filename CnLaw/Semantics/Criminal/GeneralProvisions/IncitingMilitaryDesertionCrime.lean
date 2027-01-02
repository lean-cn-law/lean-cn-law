import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十三条：煽动军人逃离部队罪、雇用逃离部队军人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章（危害国防利益罪）第三百七十三条：

煽动军人逃离部队或者明知是逃离部队的军人而雇用，情节严重的，处三年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验第373条：
构成要件为“（煽动军人逃离部队 ∨ 明知是逃离部队的军人而雇用） ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役、管制不在本模型。

本模块不认定立法缺陷。“军人”“逃离部队”“煽动”“明知”“雇用”“情节严重”的认定、自首立功、数罪并罚
与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIncitingMilitaryDesertion

open CnLaw CnLaw.Organization

/-! ## 一、第373条：煽动军人逃离部队罪、雇用逃离部队军人罪的构成要件 -/

@[legal_model] structure IncitingMilitaryDesertionFacts where
  /-- 煽动军人逃离部队。 -/
  incitesMilitaryPersonnelToDesert : FactStatus
  /-- 明知是逃离部队的军人而雇用。 -/
  knowinglyEmploysDeserter : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art373Elements :
    LegalModel (IncitingMilitaryDesertionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 373 "1"
       "煽动军人逃离部队或者明知是逃离部队的军人而雇用，情节严重的，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "（煽动军人逃离部队 ∨ 明知是逃离部队的军人而雇用） ∧ 情节严重的，第373条煽动军人逃离部队罪或雇用逃离部队军人罪的构成要件成立；两种行为均不成立或者情节不严重的不成立。"
     scopeNote := "只核第373条的构成要件：“军人”“逃离部队”“煽动”“明知”“雇用”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否煽动军人逃离部队，是否明知是逃离部队的军人而雇用，是否情节严重。"] },
   fun f =>
     (f.incitesMilitaryPersonnelToDesert.or f.knowinglyEmploysDeserter).and
       f.seriousCircumstances⟩

theorem art373_elements_iff (f : IncitingMilitaryDesertionFacts) :
    art373Elements.expected f = .established ↔
      ((f.incitesMilitaryPersonnelToDesert = .established ∨
          f.knowinglyEmploysDeserter = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art373Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art373_elements_negated_iff (f : IncitingMilitaryDesertionFacts) :
    art373Elements.expected f = .negated ↔
      (f.incitesMilitaryPersonnelToDesert = .negated ∧
        f.knowinglyEmploysDeserter = .negated) ∨
      f.seriousCircumstances = .negated := by
  unfold art373Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art373_elements_edges :
    art373Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art373Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art373Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art373Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art373Elements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art373Elements.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art373Elements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第373条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure IncitingMilitaryDesertionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art373FixedTermBounds :
    LegalModel (IncitingMilitaryDesertionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 373 "1"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第373条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第373条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第373条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art373_fixed_term_bounds_iff (f : IncitingMilitaryDesertionFixedTermFacts) :
    art373FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art373FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art373_fixed_term_bounds_negated_iff (f : IncitingMilitaryDesertionFixedTermFacts) :
    art373FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art373FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art373_fixed_term_bounds_edges :
    art373FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art373FixedTermBounds.expected ⟨6⟩ = .established ∧
    art373FixedTermBounds.expected ⟨36⟩ = .established ∧
    art373FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art373Elements.reading.source.provision.article.base,
        art373Elements.reading.source.provision.paragraph),
      (art373FixedTermBounds.reading.source.provision.article.base,
        art373FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(373, "1"), (373, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art373FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalIncitingMilitaryDesertion
