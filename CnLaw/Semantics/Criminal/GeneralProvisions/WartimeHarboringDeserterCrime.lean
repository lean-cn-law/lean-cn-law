import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百七十九条：战时窝藏逃离部队军人罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第七章（危害国防利益罪）第三百七十九条：

战时明知是逃离部队的军人而为其提供隐蔽处所、财物，情节严重的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第379条：
构成要件为“明知是逃离部队的军人 ∧ 战时为其提供隐蔽处所 ∨ 财物 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役不在本模型。

本模块不认定立法缺陷。“战时”“明知”“逃离部队的军人”“隐蔽处所”“财物”“情节严重”的认定、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalWartimeHarboringDeserter

open CnLaw CnLaw.Organization

/-! ## 一、第379条：战时窝藏逃离部队军人罪的构成要件 -/

@[legal_model] structure WartimeHarboringDeserterFacts where
  /-- 明知是逃离部队的军人。 -/
  knowsIsMilitaryDeserter : FactStatus
  /-- 战时为其提供隐蔽处所。 -/
  providesConcealmentInWartime : FactStatus
  /-- 战时为其提供财物。 -/
  providesPropertyInWartime : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art379Elements :
    LegalModel (WartimeHarboringDeserterFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 379 "1"
       "战时明知是逃离部队的军人而为其提供隐蔽处所、财物，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "明知是逃离部队的军人 ∧ （战时为其提供隐蔽处所 ∨ 提供财物） ∧ 情节严重的，第379条战时窝藏逃离部队军人罪的构成要件成立；明知被否定、情节严重被否定，或者两种提供行为均被否定时不成立。"
     scopeNote := "只核第379条的构成要件：“战时”“明知”“逃离部队的军人”“隐蔽处所”“财物”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否明知是逃离部队的军人，是否战时为其提供隐蔽处所或者财物，是否情节严重。"] },
   fun f =>
     (f.knowsIsMilitaryDeserter.and
       (f.providesConcealmentInWartime.or f.providesPropertyInWartime)).and
       f.seriousCircumstances⟩

theorem art379_elements_iff (f : WartimeHarboringDeserterFacts) :
    art379Elements.expected f = .established ↔
      (f.knowsIsMilitaryDeserter = .established ∧
        (f.providesConcealmentInWartime = .established ∨
          f.providesPropertyInWartime = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art379Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art379_elements_negated_iff (f : WartimeHarboringDeserterFacts) :
    art379Elements.expected f = .negated ↔
      (f.knowsIsMilitaryDeserter = .negated ∨
        (f.providesConcealmentInWartime = .negated ∧
          f.providesPropertyInWartime = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art379Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art379_elements_edges :
    art379Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art379Elements.expected ⟨.established, .negated, .established, .established⟩ =
        .established ∧
    art379Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art379Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art379Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art379Elements.expected ⟨.established, .undetermined, .negated, .established⟩ =
        .undetermined ∧
    art379Elements.expected ⟨.established, .undetermined, .established, .established⟩ =
        .established ∧
    art379Elements.expected ⟨.established, .established, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第379条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure WartimeHarboringDeserterFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art379FixedTermBounds :
    LegalModel (WartimeHarboringDeserterFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 379 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第379条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第379条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第379条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art379_fixed_term_bounds_iff (f : WartimeHarboringDeserterFixedTermFacts) :
    art379FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art379FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art379_fixed_term_bounds_negated_iff (f : WartimeHarboringDeserterFixedTermFacts) :
    art379FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art379FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art379_fixed_term_bounds_edges :
    art379FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art379FixedTermBounds.expected ⟨6⟩ = .established ∧
    art379FixedTermBounds.expected ⟨36⟩ = .established ∧
    art379FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art379Elements.reading.source.provision.article.base,
        art379Elements.reading.source.provision.paragraph),
      (art379FixedTermBounds.reading.source.provision.article.base,
        art379FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(379, "1"), (379, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art379FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalWartimeHarboringDeserter
