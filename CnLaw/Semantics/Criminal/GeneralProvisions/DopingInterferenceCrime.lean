import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百五十五条之一：妨害兴奋剂管理罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三百五十五条之一：

引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛，或者明知运动员参加上述竞赛而向其提供兴奋剂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。

组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，依照前款的规定从重处罚。

本模块按「第一款构成要件 → 有期徒刑幅度 → 第二款从重」核验第355条之一：
第一款构成要件：（引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛 ∨ 明知运动员参加上述竞赛而向其提供兴奋剂） ∧ 情节严重；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6–36 个月）；拘役不在本模型；
第二款：组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，依照前款的规定从重处罚。

本模块不认定立法缺陷。“兴奋剂”“国内、国际重大体育竞赛”“引诱、教唆、欺骗”“明知”“情节严重”“组织、强迫”的认定与从重处罚的具体幅度，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDopingInterference

open CnLaw CnLaw.Organization

/-! ## 一、第355条之一第一款：构成要件 -/

@[legal_model] structure DopingInterferenceFacts where
  /-- 引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛。 -/
  inducesInstigatesOrDeceivesAthlete : FactStatus
  /-- 明知运动员参加上述竞赛而向其提供兴奋剂。 -/
  providesDopingKnowingCompetition : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art355_1Elements :
    LegalModel (DopingInterferenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 355 1) "1"
       "引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛，或者明知运动员参加上述竞赛而向其提供兴奋剂，情节严重的，处三年以下有期徒刑或者拘役，并处罚金。"
     methods := [.literal]
     conclusion := "（引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛 ∨ 明知运动员参加上述竞赛而向其提供兴奋剂） ∧ 情节严重的，第355条之一第一款妨害兴奋剂管理罪构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第355条之一第一款的构成要件：“兴奋剂”“国内、国际重大体育竞赛”“引诱、教唆、欺骗”“明知”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否引诱、教唆、欺骗运动员使用兴奋剂参加国内、国际重大体育竞赛，是否明知运动员参加上述竞赛而向其提供兴奋剂，是否情节严重。"] },
   fun f =>
     (f.inducesInstigatesOrDeceivesAthlete.or
        f.providesDopingKnowingCompetition).and f.seriousCircumstances⟩

theorem art355_1_elements_iff (f : DopingInterferenceFacts) :
    art355_1Elements.expected f = .established ↔
      ((f.inducesInstigatesOrDeceivesAthlete = .established ∨
        f.providesDopingKnowingCompetition = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art355_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art355_1_elements_negated_iff (f : DopingInterferenceFacts) :
    art355_1Elements.expected f = .negated ↔
      ((f.inducesInstigatesOrDeceivesAthlete = .negated ∧
        f.providesDopingKnowingCompetition = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art355_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art355_1_elements_edges :
    art355_1Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art355_1Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art355_1Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art355_1Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art355_1Elements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第355条之一第一款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure DopingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art355_1FixedTermBounds :
    LegalModel (DopingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 355 1) "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第355条之一三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第355条之一第一款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第355条之一第一款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12))⟩

theorem art355_1_fixed_term_bounds_iff (f : DopingFixedTermFacts) :
    art355_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 3 * 12 := by
  unfold art355_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art355_1_fixed_term_bounds_negated_iff (f : DopingFixedTermFacts) :
    art355_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 3 * 12 < f.sentencedMonths := by
  unfold art355_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art355_1_fixed_term_bounds_edges :
    art355_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art355_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art355_1FixedTermBounds.expected ⟨36⟩ = .established ∧
    art355_1FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第355条之一第二款：组织、强迫运动员使用兴奋剂的从重 -/

@[legal_model] structure OrganizingForcingDopingFacts where
  /-- 组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛。 -/
  organizesOrForcesAthleteToUseDoping : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art355_1AggravatedConduct :
    LegalModel (OrganizingForcingDopingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 355 1) "2"
       "组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，依照前款的规定从重处罚。"
     methods := [.literal]
     conclusion := "组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛的，第355条之一第二款依照前款的规定从重处罚；否则不适用。"
     scopeNote := "只核第355条之一第二款“组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛”的适用对象；“组织、强迫”的认定与从重处罚的具体幅度由外部事实或有权解释核定。"
     externalFacts := ["是否组织、强迫运动员使用兴奋剂参加国内、国际重大体育竞赛。"] },
   fun f => f.organizesOrForcesAthleteToUseDoping⟩

theorem art355_1_aggravated_conduct_iff (f : OrganizingForcingDopingFacts) :
    art355_1AggravatedConduct.expected f = .established ↔
      f.organizesOrForcesAthleteToUseDoping = .established := by
  unfold art355_1AggravatedConduct
  rfl

theorem art355_1_aggravated_conduct_negated_iff (f : OrganizingForcingDopingFacts) :
    art355_1AggravatedConduct.expected f = .negated ↔
      f.organizesOrForcesAthleteToUseDoping = .negated := by
  unfold art355_1AggravatedConduct
  rfl

theorem art355_1_aggravated_conduct_edges :
    art355_1AggravatedConduct.expected ⟨.established⟩ = .established ∧
    art355_1AggravatedConduct.expected ⟨.negated⟩ = .negated ∧
    art355_1AggravatedConduct.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art355_1Elements.reading.source.provision.article,
        art355_1Elements.reading.source.provision.paragraph),
      (art355_1FixedTermBounds.reading.source.provision.article,
        art355_1FixedTermBounds.reading.source.provision.paragraph),
      (art355_1AggravatedConduct.reading.source.provision.article,
        art355_1AggravatedConduct.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 355 1 : ArticleId), "1"), ((.inserted 355 1 : ArticleId), "1"),
       ((.inserted 355 1 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art355_1FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalDopingInterference
