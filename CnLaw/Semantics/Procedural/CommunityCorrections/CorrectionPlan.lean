import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二十四条：针对性矫正方案与分类管理、个别化矫正

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第二十四条：

社区矫正机构应当根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况，制定有针对性的矫正方案，实现分类管理、个别化矫正。矫正方案应当根据社区矫正对象的表现等情况相应调整。

本模块核验第24条的两组要件：
方案制定：根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况 ∧ 制定有针对性的矫正方案 ∧ 实现分类管理、个别化矫正 → 第24条第一句要求成立；
方案调整：根据社区矫正对象的表现等情况 ∧ 相应调整矫正方案 → 第24条第二句要求成立。
“裁判内容和……等情况”“有针对性的矫正方案”“分类管理、个别化矫正”“社区矫正对象的表现等情况”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.CorrectionPlan

open CnLaw CnLaw.Organization

/-! ## 一、第24条第一句：制定针对性矫正方案 -/

@[legal_model] structure CorrectionPlanFacts where
  /-- 根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况。 -/
  basedOnJudgmentAndCircumstances : FactStatus
  /-- 制定有针对性的矫正方案。 -/
  formulatesTargetedPlan : FactStatus
  /-- 实现分类管理、个别化矫正。 -/
  realizesClassifiedAndIndividualizedCorrection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24CorrectionPlan :
    LegalModel (CorrectionPlanFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 24 "1"
       "社区矫正机构应当根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况，制定有针对性的矫正方案，实现分类管理、个别化矫正。"
     methods := [.literal]
     conclusion := "根据裁判内容和社区矫正对象等情况 ∧ 制定有针对性的矫正方案 ∧ 实现分类管理、个别化矫正的，第24条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第24条第一句“根据……等情况，制定有针对性的矫正方案，实现分类管理、个别化矫正”的三要件：“裁判内容和……等情况”“有针对性的矫正方案”“分类管理、个别化矫正”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据裁判内容和社区矫正对象的性别、年龄、心理特点、健康状况、犯罪原因、犯罪类型、犯罪情节、悔罪表现等情况，是否制定有针对性的矫正方案，是否实现分类管理、个别化矫正。"] },
   fun f =>
     (f.basedOnJudgmentAndCircumstances.and f.formulatesTargetedPlan).and
       f.realizesClassifiedAndIndividualizedCorrection⟩

theorem art24_correction_plan_iff (f : CorrectionPlanFacts) :
    art24CorrectionPlan.expected f = .established ↔
      (f.basedOnJudgmentAndCircumstances = .established ∧
        f.formulatesTargetedPlan = .established ∧
        f.realizesClassifiedAndIndividualizedCorrection = .established) := by
  unfold art24CorrectionPlan
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art24_correction_plan_negated_iff (f : CorrectionPlanFacts) :
    art24CorrectionPlan.expected f = .negated ↔
      (f.basedOnJudgmentAndCircumstances = .negated ∨
        f.formulatesTargetedPlan = .negated ∨
        f.realizesClassifiedAndIndividualizedCorrection = .negated) := by
  unfold art24CorrectionPlan
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art24_correction_plan_edges :
    art24CorrectionPlan.expected ⟨.established, .established, .established⟩ = .established ∧
    art24CorrectionPlan.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art24CorrectionPlan.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art24CorrectionPlan.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art24CorrectionPlan.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第24条第二句：根据表现等相应调整矫正方案 -/

@[legal_model] structure PlanAdjustmentFacts where
  /-- 根据社区矫正对象的表现等情况。 -/
  basedOnSubjectPerformanceAndCircumstances : FactStatus
  /-- 相应调整矫正方案。 -/
  adjustsCorrectionPlanAccordingly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art24PlanAdjustment :
    LegalModel (PlanAdjustmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 24 "1"
       "矫正方案应当根据社区矫正对象的表现等情况相应调整。"
     methods := [.literal]
     conclusion := "根据社区矫正对象的表现等情况 ∧ 相应调整矫正方案的，第24条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第24条第二句“根据社区矫正对象的表现等情况相应调整”的二要件：“社区矫正对象的表现等情况”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否根据社区矫正对象的表现等情况，是否相应调整矫正方案。"] },
   fun f =>
     f.basedOnSubjectPerformanceAndCircumstances.and
       f.adjustsCorrectionPlanAccordingly⟩

theorem art24_plan_adjustment_iff (f : PlanAdjustmentFacts) :
    art24PlanAdjustment.expected f = .established ↔
      (f.basedOnSubjectPerformanceAndCircumstances = .established ∧
        f.adjustsCorrectionPlanAccordingly = .established) := by
  unfold art24PlanAdjustment
  simp only [FactStatus.and_eq_established_iff]

theorem art24_plan_adjustment_negated_iff (f : PlanAdjustmentFacts) :
    art24PlanAdjustment.expected f = .negated ↔
      (f.basedOnSubjectPerformanceAndCircumstances = .negated ∨
        f.adjustsCorrectionPlanAccordingly = .negated) := by
  unfold art24PlanAdjustment
  simp only [FactStatus.and_eq_negated_iff]

theorem art24_plan_adjustment_edges :
    art24PlanAdjustment.expected ⟨.established, .established⟩ = .established ∧
    art24PlanAdjustment.expected ⟨.negated, .established⟩ = .negated ∧
    art24PlanAdjustment.expected ⟨.established, .negated⟩ = .negated ∧
    art24PlanAdjustment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art24CorrectionPlan.reading.source.provision.article.base,
        art24CorrectionPlan.reading.source.provision.paragraph),
      (art24PlanAdjustment.reading.source.provision.article.base,
        art24PlanAdjustment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(24, "1"), (24, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.CorrectionPlan
