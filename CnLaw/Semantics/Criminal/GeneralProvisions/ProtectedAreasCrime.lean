import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百四十二条之一：破坏自然保护地罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百四十二条之一：

违反自然保护地管理法规，在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物，造成严重后果或者有其他恶劣情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金。

有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

本模块按「构成要件 → 有期徒刑幅度 → 竞合从一重」核验第342条之一：
第一款构成要件：违反自然保护地管理法规 ∧ 在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物 ∧ 造成严重后果或者有其他恶劣情节；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6–60 个月）；拘役不在本模型；
第二款：有前款行为 ∧ 同时构成其他犯罪的，依照处罚较重的规定定罪处罚。

本模块不认定立法缺陷。“违反自然保护地管理法规”“国家公园、国家级自然保护区”“开垦、开发活动或者修建建筑物”“造成严重后果或者有其他恶劣情节”“处罚较重”的认定与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProtectedAreas

open CnLaw CnLaw.Organization

/-! ## 一、第342条之一第一款：构成要件 -/

@[legal_model] structure ProtectedAreasFacts where
  /-- 违反自然保护地管理法规。 -/
  violatesProtectedAreaRegulations : FactStatus
  /-- 在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物。 -/
  conductsProhibitedActivitiesInProtectedArea : FactStatus
  /-- 造成严重后果或者有其他恶劣情节。 -/
  seriousConsequencesOrOtherVileCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art342_1Elements :
    LegalModel (ProtectedAreasFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 342 1) "1"
       "违反自然保护地管理法规，在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物，造成严重后果或者有其他恶劣情节的，处五年以下有期徒刑或者拘役，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "违反自然保护地管理法规 ∧ 在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物 ∧ 造成严重后果或者有其他恶劣情节的，第342条之一破坏自然保护地罪构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第342条之一第一款的构成要件：“违反自然保护地管理法规”“国家公园、国家级自然保护区”“开垦、开发活动或者修建建筑物”“造成严重后果或者有其他恶劣情节”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反自然保护地管理法规，是否在国家公园、国家级自然保护区进行开垦、开发活动或者修建建筑物，是否造成严重后果或者有其他恶劣情节。"] },
   fun f =>
     (f.violatesProtectedAreaRegulations.and f.conductsProhibitedActivitiesInProtectedArea).and
       f.seriousConsequencesOrOtherVileCircumstances⟩

theorem art342_1_elements_iff (f : ProtectedAreasFacts) :
    art342_1Elements.expected f = .established ↔
      (f.violatesProtectedAreaRegulations = .established ∧
        f.conductsProhibitedActivitiesInProtectedArea = .established ∧
        f.seriousConsequencesOrOtherVileCircumstances = .established) := by
  unfold art342_1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art342_1_elements_negated_iff (f : ProtectedAreasFacts) :
    art342_1Elements.expected f = .negated ↔
      (f.violatesProtectedAreaRegulations = .negated ∨
        f.conductsProhibitedActivitiesInProtectedArea = .negated ∨
        f.seriousConsequencesOrOtherVileCircumstances = .negated) := by
  unfold art342_1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art342_1_elements_edges :
    art342_1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art342_1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art342_1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art342_1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art342_1Elements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art342_1Elements.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第342条之一第一款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure ProtectedAreasFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art342_1FixedTermBounds :
    LegalModel (ProtectedAreasFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 342 1) "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第342条之一五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月（5 × 12）为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第342条之一“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第342条之一有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12))⟩

theorem art342_1_fixed_term_bounds_iff (f : ProtectedAreasFixedTermFacts) :
    art342_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 5 * 12 := by
  unfold art342_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art342_1_fixed_term_bounds_negated_iff (f : ProtectedAreasFixedTermFacts) :
    art342_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 5 * 12 < f.sentencedMonths := by
  unfold art342_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art342_1_fixed_term_bounds_edges :
    art342_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art342_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art342_1FixedTermBounds.expected ⟨60⟩ = .established ∧
    art342_1FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第342条之一第二款：同时构成其他犯罪的从一重 -/

@[legal_model] structure ProtectedAreasConcurrenceFacts where
  /-- 有前款行为。 -/
  commitsParagraphOneAct : FactStatus
  /-- 同时构成其他犯罪。 -/
  simultaneouslyConstitutesOtherCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art342_1Concurrence :
    LegalModel (ProtectedAreasConcurrenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 342 1) "2"
       "有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。"
     methods := [.literal]
     conclusion := "有前款行为 ∧ 同时构成其他犯罪的，第342条之一第二款依照处罚较重的规定定罪处罚；二要件之一不成立的不适用。"
     scopeNote := "只核第342条之一第二款竞合从一重的适用：“同时构成其他犯罪”与“处罚较重”的比较由外部事实或有权解释核定。"
     externalFacts := ["是否有前款行为，是否同时构成其他犯罪。"] },
   fun f => f.commitsParagraphOneAct.and f.simultaneouslyConstitutesOtherCrime⟩

theorem art342_1_concurrence_iff (f : ProtectedAreasConcurrenceFacts) :
    art342_1Concurrence.expected f = .established ↔
      f.commitsParagraphOneAct = .established ∧
        f.simultaneouslyConstitutesOtherCrime = .established := by
  unfold art342_1Concurrence
  simp only [FactStatus.and_eq_established_iff]

theorem art342_1_concurrence_negated_iff (f : ProtectedAreasConcurrenceFacts) :
    art342_1Concurrence.expected f = .negated ↔
      f.commitsParagraphOneAct = .negated ∨
        f.simultaneouslyConstitutesOtherCrime = .negated := by
  unfold art342_1Concurrence
  simp only [FactStatus.and_eq_negated_iff]

theorem art342_1_concurrence_edges :
    art342_1Concurrence.expected ⟨.established, .established⟩ = .established ∧
    art342_1Concurrence.expected ⟨.negated, .established⟩ = .negated ∧
    art342_1Concurrence.expected ⟨.established, .negated⟩ = .negated ∧
    art342_1Concurrence.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art342_1Elements.reading.source.provision.article,
        art342_1Elements.reading.source.provision.paragraph),
      (art342_1FixedTermBounds.reading.source.provision.article,
        art342_1FixedTermBounds.reading.source.provision.paragraph),
      (art342_1Concurrence.reading.source.provision.article,
        art342_1Concurrence.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 342 1 : ArticleId), "1"), ((.inserted 342 1 : ArticleId), "1"),
       ((.inserted 342 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art342_1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalProtectedAreas
