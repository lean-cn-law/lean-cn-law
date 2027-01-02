import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十五条：学校体育评价与体育行政部门支持

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十五条：

教育行政部门和学校应当将体育纳入学生综合素质评价范围，将达到国家学生体质健康标准要求作为教育教学考核的重要内容，培养学生体育锻炼习惯，提升学生体育素养。

体育行政部门应当在传授体育知识技能、组织体育训练、举办体育赛事活动、管理体育场地设施等方面为学校提供指导和帮助，并配合教育行政部门推进学校运动队和高水平运动队建设。

本模块核验第25条：将体育纳入学生综合素质评价范围 ∧ 将达到国家学生体质健康标准要求作为教育教学考核的重要内容 ∧ 培养学生体育锻炼习惯 ∧ 提升学生体育素养 ∧ 体育行政部门在传授体育知识技能、组织体育训练、举办体育赛事活动、管理体育场地设施等方面为学校提供指导和帮助 ∧ 配合教育行政部门推进学校运动队和高水平运动队建设 → 第25条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 25, "1"⟩
  quotation := "教育行政部门和学校应当将体育纳入学生综合素质评价范围，将达到国家学生体质健康标准要求作为教育教学考核的重要内容，培养学生体育锻炼习惯，提升学生体育素养。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 25, "2"⟩
  quotation := "体育行政部门应当在传授体育知识技能、组织体育训练、举办体育赛事活动、管理体育场地设施等方面为学校提供指导和帮助，并配合教育行政部门推进学校运动队和高水平运动队建设。"

@[legal_model] structure SchoolSportsEvaluationAndSupportFacts where
  /-- 将体育纳入学生综合素质评价范围。 -/
  includesSportsInStudentComprehensiveQualityEvaluation : FactStatus
  /-- 将达到国家学生体质健康标准要求作为教育教学考核的重要内容。 -/
  treatsPhysiqueStandardsAsKeyAssessmentContent : FactStatus
  /-- 培养学生体育锻炼习惯。 -/
  cultivatesStudentsExerciseHabits : FactStatus
  /-- 提升学生体育素养。 -/
  enhancesStudentsSportsLiteracy : FactStatus
  /-- 体育行政部门在传授知识技能、组织训练、举办赛事、管理场地设施等方面为学校提供指导和帮助。 -/
  providesGuidanceAndHelpToSchools : FactStatus
  /-- 配合教育行政部门推进学校运动队和高水平运动队建设。 -/
  cooperatesWithEducationDepartmentToPromoteTeams : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25SchoolSportsEvaluationAndSupport :
    LegalModel (SchoolSportsEvaluationAndSupportFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定体育行政部门为学校提供指导和帮助并配合教育行政部门推进运动队建设。"⟩]
     conclusion := "将体育纳入综合素质评价 ∧ 将达到体质健康标准要求作为考核重要内容 ∧ 培养锻炼习惯 ∧ 提升体育素养 ∧ 体育行政部门提供指导帮助 ∧ 配合推进运动队建设的，第25条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第25条六要件：综合素质评价、体质健康标准、指导帮助与运动队建设的认定由外部事实或有权解释核定；“等”为开放式列举。"
     externalFacts := ["是否将体育纳入学生综合素质评价范围，是否将达到国家学生体质健康标准要求作为考核重要内容，是否培养学生体育锻炼习惯，是否提升学生体育素养，是否体育行政部门为学校提供指导和帮助，是否配合教育行政部门推进学校运动队和高水平运动队建设。"] },
   fun f =>
     (((((f.includesSportsInStudentComprehensiveQualityEvaluation.and
        f.treatsPhysiqueStandardsAsKeyAssessmentContent).and
        f.cultivatesStudentsExerciseHabits).and
        f.enhancesStudentsSportsLiteracy).and
        f.providesGuidanceAndHelpToSchools).and
        f.cooperatesWithEducationDepartmentToPromoteTeams)⟩

theorem art25_school_sports_evaluation_support_iff (f : SchoolSportsEvaluationAndSupportFacts) :
    art25SchoolSportsEvaluationAndSupport.expected f = .established ↔
      (f.includesSportsInStudentComprehensiveQualityEvaluation = .established ∧
        f.treatsPhysiqueStandardsAsKeyAssessmentContent = .established ∧
        f.cultivatesStudentsExerciseHabits = .established ∧
        f.enhancesStudentsSportsLiteracy = .established ∧
        f.providesGuidanceAndHelpToSchools = .established ∧
        f.cooperatesWithEducationDepartmentToPromoteTeams = .established) := by
  unfold art25SchoolSportsEvaluationAndSupport
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art25_school_sports_evaluation_support_negated_iff (f : SchoolSportsEvaluationAndSupportFacts) :
    art25SchoolSportsEvaluationAndSupport.expected f = .negated ↔
      (f.includesSportsInStudentComprehensiveQualityEvaluation = .negated ∨
        f.treatsPhysiqueStandardsAsKeyAssessmentContent = .negated ∨
        f.cultivatesStudentsExerciseHabits = .negated ∨
        f.enhancesStudentsSportsLiteracy = .negated ∨
        f.providesGuidanceAndHelpToSchools = .negated ∨
        f.cooperatesWithEducationDepartmentToPromoteTeams = .negated) := by
  unfold art25SchoolSportsEvaluationAndSupport
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art25_school_sports_evaluation_support_edges :
    art25SchoolSportsEvaluationAndSupport.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art25SchoolSportsEvaluationAndSupport.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art25_supporting_provision :
    paragraph2Text.provision.article.base = 25 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25SchoolSportsEvaluationAndSupport.reading.source.provision.article.base,
        art25SchoolSportsEvaluationAndSupport.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SchoolSportsEvaluationAndSupport
