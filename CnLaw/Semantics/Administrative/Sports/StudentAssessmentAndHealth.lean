import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 体育法第29、30条 体育科目考核与学生体质健康
2022-06-24 修订，2023-01-01 施行。2026-12-30 核对第26、29、30、122条及主席令第一一四号。
https://www.sport.gov.cn/n10503/c24405484/content.html
https://www.12371.cn/2022/06/24/ARTI1656076255262887.shtml

把学业水平考试制度、个别考核、学校检查制度和行政部门监测评估分开。第26条课堂活动另查。
-/

namespace CnLaw.Semantics.Administrative.Sports.StudentAssessmentAndHealth
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive HealthRule where
  | exam
  | individual
  | checkup
  | oversight
  deriving Repr, DecidableEq

@[legal_model] def examClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 29) "1"
       "国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制。"
     methods := [.literal]
     conclusion := "国家将体育科目纳入初中、高中学业水平考试范围，并建立符合学科特点的考核机制。"
     scopeNote := "两个学段和考核机制分别核实，不涉及某一地区的分值。" },
    [.exam]⟩

@[legal_model] def examMapping : LegalModel.EnumerationMapping examClause :=
  examClause.mapSingleExplicit
    "国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制" [.exam]

@[norm_projection] def examProjection :
    LegalModel.EnumerationProjection examClause :=
  examMapping.statement .duty "国家"
    (decode := examMapping.decodeExact
      "将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制"
      "国家将体育科目纳入初中、高中学业水平考试范围，建立符合学科特点的考核机制")
    (wrongActors := ["学生"])

@[legal_model] def individualClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 29) "2"
       "病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况。"
     methods := [.literal]
     conclusion := "病残等特殊体质学生的体育科目考核应当充分考虑其身体状况。"
     scopeNote := "病残为例示。按具体考核查验，不直接推定免考。" },
    [.individual]⟩

@[legal_model] def individualMapping : LegalModel.EnumerationMapping individualClause :=
  individualClause.mapSingleExplicit
    "病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况" [.individual]

@[norm_projection] def individualProjection :
    LegalModel.EnumerationProjection individualClause :=
  individualMapping.statement .duty "考核组织者"
    (decode := individualMapping.decodeExact
      "对病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况"
      "病残等特殊体质学生的体育科目考核，应当充分考虑其身体状况")
    (wrongActors := ["体检机构"])

@[legal_model] def checkupClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 30) "1"
       "学校应当建立学生体质健康检查制度。"
     methods := [.literal]
     conclusion := "学校应当建立学生体质健康检查制度。"
     scopeNote := "一次体检记录不能独立证成已建立制度。" },
    [.checkup]⟩

@[legal_model] def checkupMapping : LegalModel.EnumerationMapping checkupClause :=
  checkupClause.mapSingleExplicit
    "学校应当建立学生体质健康检查制度" [.checkup]

@[norm_projection] def checkupProjection :
    LegalModel.EnumerationProjection checkupClause :=
  checkupMapping.statement .duty "学校"
    (decode := checkupMapping.decodeExact
      "建立学生体质健康检查制度"
      "学校应当建立学生体质健康检查制度")
    (wrongActors := ["学生家长"])

@[legal_model] def oversightClause : LegalModel (List HealthRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ (ArticleId.ordinary 30) "1"
       "教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。"
     methods := [.literal]
     conclusion := "教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估。"
     scopeNote := "按有关部门各自职掌核实是否加强监测与评估，不据学校制度推定。" },
    [.oversight]⟩

@[legal_model] def oversightMapping : LegalModel.EnumerationMapping oversightClause :=
  oversightClause.mapSingleExplicit
    "教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估" [.oversight]

@[norm_projection] def oversightProjection :
    LegalModel.EnumerationProjection oversightClause :=
  oversightMapping.statement .duty "教育、体育和卫生健康行政部门"
    (decode := oversightMapping.decodeExact
      "加强对学生体质的监测和评估"
      "教育、体育和卫生健康行政部门应当加强对学生体质的监测和评估")
    (wrongActors := ["学校"])

example :
    [examClause.expected, individualClause.expected, checkupClause.expected,
     oversightClause.expected].flatten =
     [.exam, .individual, .checkup, .oversight] := rfl

/-! ## 第29条 学业水平考试制度和具体考核 -/

@[legal_model] structure ExaminationPlan where
  junior : FactStatus
  senior : FactStatus
  mechanism : FactStatus
  suitedToSubject : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def examGap : LegalModel (FactStatus → ExaminationPlan → FactStatus) :=
  ⟨{ source := examClause.reading.source
     methods := [.literal]
     conclusion := "国家将体育纳入两个学段学业水平考试及建立相应考核机制的工作有缺口。"
     scopeNote := "核实初中和高中两个学段。不据此确定分值、考试项目或录取规则。"
     externalFacts := ["是否国家层面，初中和高中学业水平考试是否分别纳入体育科目。",
       "是否建立考核机制，是否符合体育学科特点。"] },
    fun state p => state.and
      ((p.junior.and p.senior).and (p.mechanism.and p.suitedToSubject)).not⟩

theorem exam_gap_iff (s : FactStatus) (p : ExaminationPlan) :
    examGap.expected s p = .established ↔
      s = .established ∧ ((p.junior = .negated ∨ p.senior = .negated) ∨
        (p.mechanism = .negated ∨ p.suitedToSubject = .negated)) := by
  simp only [examGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem exam_gap_excluded (s : FactStatus) (p : ExaminationPlan) :
    examGap.expected s p = .negated ↔
      s = .negated ∨ ((p.junior = .established ∧ p.senior = .established) ∧
        (p.mechanism = .established ∧ p.suitedToSubject = .established)) := by
  simp only [examGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem both_stages_and_mechanism :
    let p : ExaminationPlan := ⟨.established, .established, .established, .established⟩
    examGap.expected .established p = .negated ∧
    examGap.expected .established { p with senior := .negated } = .established ∧
    examGap.expected .established { p with junior := .negated } = .established ∧
    examGap.expected .established { p with suitedToSubject := .undetermined } = .undetermined ∧
    examGap.expected .established { p with mechanism := .negated, suitedToSubject := .undetermined } =
      .established := by decide

/-- 各项均指属于本款的特殊体质，不能只按疾病名称或证件推定。 -/
@[legal_model] structure Constitution where
  dueToIllness : FactStatus
  dueToDisability : FactStatus
  otherQualifying : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def considerationGap :
    LegalModel (FactStatus → Constitution → FactStatus → FactStatus) :=
  ⟨{ source := individualClause.reading.source
     methods := [.literal]
     conclusion := "对病残等特殊体质学生进行体育科目考核时，未充分考虑其身体状况。"
     scopeNote := "不把特殊体质限定为病残，也不将考核限定为学业水平考试。本款没有直接给出特定免考结果。"
     externalFacts := ["是否学生的体育科目考核，基于疾病、残疾或其他情形是否属于特殊体质。",
       "考核安排是否充分考虑该生身体状况。"] },
    fun assessment c considered =>
      (assessment.and (c.dueToIllness.or (c.dueToDisability.or c.otherQualifying))).and
        considered.not⟩

theorem consideration_gap_iff (a : FactStatus) (c : Constitution) (f : FactStatus) :
    considerationGap.expected a c f = .established ↔
      (a = .established ∧ (c.dueToIllness = .established ∨
        c.dueToDisability = .established ∨ c.otherQualifying = .established)) ∧
      f = .negated := by
  simp only [considerationGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem consideration_gap_excluded (a : FactStatus) (c : Constitution) (f : FactStatus) :
    considerationGap.expected a c f = .negated ↔
      (a = .negated ∨ (c.dueToIllness = .negated ∧
        c.dueToDisability = .negated ∧ c.otherQualifying = .negated)) ∨ f = .established := by
  simp only [considerationGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem other_conditions_and_unknowns :
    let c : Constitution := ⟨.negated, .negated, .established⟩
    considerationGap.expected .established c .negated = .established ∧
    considerationGap.expected .established c .undetermined = .undetermined ∧
    considerationGap.expected .established c .established = .negated ∧
    considerationGap.expected .established { c with otherQualifying := .undetermined } .negated =
      .undetermined ∧
    considerationGap.expected .negated c .negated = .negated := by decide

theorem general_plan_does_not_settle_individual_assessment :
    examGap.expected .established ⟨.established, .established, .established, .established⟩ =
      .negated ∧
    considerationGap.expected .established ⟨.negated, .established, .negated⟩ .negated =
      .established ∧
    considerationGap.expected .established ⟨.established, .negated, .negated⟩ .established =
      .negated := by decide

/-! ## 第30条 学校检查制度和行政部门的工作 -/

@[legal_model] def checkupGap : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := checkupClause.reading.source
     methods := [.literal]
     conclusion := "学校未建立学生体质健康检查制度。"
     scopeNote := "核查制度建立，单次检查、体育成绩和行政监测分别取证。"
     externalFacts := ["是否学校，是否建立学生体质健康检查制度。"] },
    fun school system => school.and system.not⟩

theorem checkup_gap_iff (s x : FactStatus) :
    checkupGap.expected s x = .established ↔
      s = .established ∧ x = .negated := by
  simp only [checkupGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem checkup_gap_excluded (s x : FactStatus) :
    checkupGap.expected s x = .negated ↔
      s = .negated ∨ x = .established := by
  simp only [checkupGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 每次评价一个部门在其职掌范围内的工作。 -/
@[legal_model] structure Department where
  education : FactStatus
  sports : FactStatus
  health : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def oversightGap :
    LegalModel (Department → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := oversightClause.reading.source
     methods := [.literal]
     conclusion := "所核教育、体育或卫生健康行政部门在加强学生体质监测和评估方面有欠缺。"
     scopeNote := "按部门分别核实其职责落实情况。一个部门的结果不能概括其余部门，也不要求三部门为同一主体。"
     externalFacts := ["被核查者是否教育、体育、卫生健康行政部门。",
       "按照职责分工和可比证据，是否加强对学生体质的监测、是否加强评估。"] },
    fun d monitor evaluate =>
      (d.education.or (d.sports.or d.health)).and (monitor.and evaluate).not⟩

theorem oversight_gap_iff (d : Department) (m e : FactStatus) :
    oversightGap.expected d m e = .established ↔
      (d.education = .established ∨ d.sports = .established ∨ d.health = .established) ∧
      (m = .negated ∨ e = .negated) := by
  simp only [oversightGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem oversight_gap_excluded (d : Department) (m e : FactStatus) :
    oversightGap.expected d m e = .negated ↔
      (d.education = .negated ∧ d.sports = .negated ∧ d.health = .negated) ∨
      (m = .established ∧ e = .established) := by
  simp only [oversightGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem monitoring_and_evaluation_differ :
    let d : Department := ⟨.negated, .negated, .established⟩
    oversightGap.expected d .established .negated = .established ∧
    oversightGap.expected d .negated .established = .established ∧
    oversightGap.expected d .established .undetermined = .undetermined ∧
    oversightGap.expected { d with health := .negated } .negated .negated =
      .negated := by decide

theorem school_and_department_can_diverge :
    checkupGap.expected .established .established = .negated ∧
    oversightGap.expected ⟨.negated, .established, .negated⟩ .established .negated =
      .established ∧
    checkupGap.expected .established .negated = .established ∧
    oversightGap.expected ⟨.established, .negated, .negated⟩ .established .established =
      .negated ∧
    checkupGap.expected .established .undetermined = .undetermined := by decide

theorem assessment_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_025", "2022-06-24", ArticleId.ordinary n, p⟩
    [examClause.reading, individualClause.reading, checkupClause.reading,
     oversightClause.reading].map (·.source.provision) =
      [ref 29 "1", ref 29 "2", ref 30 "1", ref 30 "1"] := rfl

end CnLaw.Semantics.Administrative.Sports.StudentAssessmentAndHealth
