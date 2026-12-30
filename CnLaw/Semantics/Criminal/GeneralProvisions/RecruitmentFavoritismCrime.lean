import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十八条：招收公务员、学生徇私舞弊罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章第四百一十八条：

国家机关工作人员在招收公务员、学生工作中徇私舞弊，情节严重的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第418条：
构成要件为“（在招收公务员工作中徇私舞弊 ∨ 在招收学生工作中徇私舞弊） ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）。拘役不在本模型。

本模块不认定立法缺陷。“国家机关工作人员”“招收公务员、学生工作”“徇私舞弊”“情节严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRecruitmentFavoritism

open CnLaw CnLaw.Organization

/-! ## 一、第418条：招收公务员、学生徇私舞弊罪的构成要件 -/

@[legal_model] structure RecruitmentFavoritismFacts where
  /-- 在招收公务员工作中徇私舞弊。 -/
  engagesInFavoritismInCivilServantRecruitment : FactStatus
  /-- 在招收学生工作中徇私舞弊。 -/
  engagesInFavoritismInStudentRecruitment : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art418Elements :
    LegalModel (RecruitmentFavoritismFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 418 "1"
       "国家机关工作人员在招收公务员、学生工作中徇私舞弊，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "（在招收公务员工作中徇私舞弊 ∨ 在招收学生工作中徇私舞弊） ∧ 情节严重的，第418条招收公务员、学生徇私舞弊罪的构成要件成立；两种行为均不成立或者情节不严重的不成立。"
     scopeNote := "只核第418条的构成要件：“国家机关工作人员”“招收公务员、学生工作”“徇私舞弊”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在招收公务员工作中徇私舞弊，是否在招收学生工作中徇私舞弊，是否情节严重。"] },
   fun f =>
     (f.engagesInFavoritismInCivilServantRecruitment.or
       f.engagesInFavoritismInStudentRecruitment).and f.seriousCircumstances⟩

theorem art418_elements_iff (f : RecruitmentFavoritismFacts) :
    art418Elements.expected f = .established ↔
      ((f.engagesInFavoritismInCivilServantRecruitment = .established ∨
          f.engagesInFavoritismInStudentRecruitment = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art418Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art418_elements_negated_iff (f : RecruitmentFavoritismFacts) :
    art418Elements.expected f = .negated ↔
      (f.engagesInFavoritismInCivilServantRecruitment = .negated ∧
        f.engagesInFavoritismInStudentRecruitment = .negated) ∨
      f.seriousCircumstances = .negated := by
  unfold art418Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art418_elements_edges :
    art418Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art418Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art418Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art418Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art418Elements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art418Elements.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art418Elements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第418条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure RecruitmentFavoritismFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art418FixedTermBounds :
    LegalModel (RecruitmentFavoritismFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 418 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第418条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第418条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第418条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art418_fixed_term_bounds_iff (f : RecruitmentFavoritismFixedTermFacts) :
    art418FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art418FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art418_fixed_term_bounds_negated_iff (f : RecruitmentFavoritismFixedTermFacts) :
    art418FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art418FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art418_fixed_term_bounds_edges :
    art418FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art418FixedTermBounds.expected ⟨6⟩ = .established ∧
    art418FixedTermBounds.expected ⟨36⟩ = .established ∧
    art418FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art418Elements.reading.source.provision.article.base,
        art418Elements.reading.source.provision.paragraph),
      (art418FixedTermBounds.reading.source.provision.article.base,
        art418FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(418, "1"), (418, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art418FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalRecruitmentFavoritism
