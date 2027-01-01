import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国乡村振兴促进法》第六十八条：目标责任制与考核评价制度

现行《中华人民共和国乡村振兴促进法》（`cn_05_060`，2021-04-29 通过，2021-06-01 施行）第六十八条：

国家实行乡村振兴战略实施目标责任制和考核评价制度。上级人民政府应当对下级人民政府实施乡村振兴战略的目标完成情况等进行考核，考核结果作为地方人民政府及其负责人综合考核评价的重要内容。

本模块分两个模型核验第68条：
- `art68System`：目标责任制与考核评价制度两项合取；
- `art68Assessment`：上级政府对下级政府目标完成情况等考核，以及考核结果作为综合考核评价重要内容两项合取。

本模块不认定立法缺陷；各项制度是否实行及考核内容，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.RuralRevitalization.TargetAssessment

open CnLaw CnLaw.Organization

@[legal_model] structure SystemFacts where
  /-- 实行乡村振兴战略实施目标责任制。 -/
  implementsTargetResponsibilitySystemForRuralRevitalizationStrategy : FactStatus
  /-- 实行乡村振兴战略实施考核评价制度。 -/
  implementsAssessmentAndEvaluationSystemForRuralRevitalizationStrategy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68System :
    LegalModel (SystemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 68 "1"
       "国家实行乡村振兴战略实施目标责任制和考核评价制度。上级人民政府应当对下级人民政府实施乡村振兴战略的目标完成情况等进行考核，考核结果作为地方人民政府及其负责人综合考核评价的重要内容。"
     methods := [.literal]
     conclusion := "目标责任制 ∧ 考核评价制度 均实行的，第68条制度要求成立；任一项不实行的不成立。"
     scopeNote := "只核第68条目标责任制和考核评价制度两项制度：目标责任内容及考核评价制度的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实行乡村振兴战略实施目标责任制", "是否实行乡村振兴战略实施考核评价制度"] },
   fun f =>
     f.implementsTargetResponsibilitySystemForRuralRevitalizationStrategy.and
       f.implementsAssessmentAndEvaluationSystemForRuralRevitalizationStrategy⟩

theorem art68_system_iff (f : SystemFacts) :
    art68System.expected f = .established ↔
      (f.implementsTargetResponsibilitySystemForRuralRevitalizationStrategy = .established ∧
        f.implementsAssessmentAndEvaluationSystemForRuralRevitalizationStrategy = .established) := by
  unfold art68System
  simp only [FactStatus.and_eq_established_iff]

theorem art68_system_negated_iff (f : SystemFacts) :
    art68System.expected f = .negated ↔
      (f.implementsTargetResponsibilitySystemForRuralRevitalizationStrategy = .negated ∨
        f.implementsAssessmentAndEvaluationSystemForRuralRevitalizationStrategy = .negated) := by
  unfold art68System
  simp only [FactStatus.and_eq_negated_iff]

theorem art68_system_edges :
    art68System.expected ⟨.established, .established⟩ = .established ∧
    art68System.expected ⟨.negated, .established⟩ = .negated ∧
    art68System.expected ⟨.established, .negated⟩ = .negated ∧
    art68System.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure AssessmentFacts where
  /-- 上级人民政府对下级人民政府实施乡村振兴战略的目标完成情况等进行考核。 -/
  higherGovernmentsAssessLowerGovernmentsOnObjectiveCompletionAndOtherMatters : FactStatus
  /-- 考核结果作为地方人民政府及其负责人综合考核评价的重要内容。 -/
  assessmentResultsAreImportantContentOfComprehensiveAssessmentOfLocalGovernmentsAndResponsiblePersons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art68Assessment :
    LegalModel (AssessmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_060", "2021-04-29"⟩ 68 "1"
       "国家实行乡村振兴战略实施目标责任制和考核评价制度。上级人民政府应当对下级人民政府实施乡村振兴战略的目标完成情况等进行考核，考核结果作为地方人民政府及其负责人综合考核评价的重要内容。"
     methods := [.literal]
     conclusion := "上级政府对下级政府目标完成情况等考核 ∧ 考核结果作为综合考核评价重要内容 均成立的，第68条考核要求成立。"
     scopeNote := "只核第68条上级政府考核及考核结果运用两项要求：考核范围“等”为不穷尽列举，“重要内容”及综合考核评价的认定由外部事实或有权解释核定。"
     externalFacts := ["上级人民政府是否对下级人民政府实施乡村振兴战略的目标完成情况等进行考核", "考核结果是否作为地方人民政府及其负责人综合考核评价的重要内容"] },
   fun f =>
     f.higherGovernmentsAssessLowerGovernmentsOnObjectiveCompletionAndOtherMatters.and
       f.assessmentResultsAreImportantContentOfComprehensiveAssessmentOfLocalGovernmentsAndResponsiblePersons⟩

theorem art68_assessment_iff (f : AssessmentFacts) :
    art68Assessment.expected f = .established ↔
      (f.higherGovernmentsAssessLowerGovernmentsOnObjectiveCompletionAndOtherMatters = .established ∧
        f.assessmentResultsAreImportantContentOfComprehensiveAssessmentOfLocalGovernmentsAndResponsiblePersons = .established) := by
  unfold art68Assessment
  simp only [FactStatus.and_eq_established_iff]

theorem art68_assessment_negated_iff (f : AssessmentFacts) :
    art68Assessment.expected f = .negated ↔
      (f.higherGovernmentsAssessLowerGovernmentsOnObjectiveCompletionAndOtherMatters = .negated ∨
        f.assessmentResultsAreImportantContentOfComprehensiveAssessmentOfLocalGovernmentsAndResponsiblePersons = .negated) := by
  unfold art68Assessment
  simp only [FactStatus.and_eq_negated_iff]

theorem art68_assessment_edges :
    art68Assessment.expected ⟨.established, .established⟩ = .established ∧
    art68Assessment.expected ⟨.negated, .established⟩ = .negated ∧
    art68Assessment.expected ⟨.established, .negated⟩ = .negated ∧
    art68Assessment.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art68System.reading.source.provision.article.base,
        art68System.reading.source.provision.paragraph),
     (art68Assessment.reading.source.provision.article.base,
        art68Assessment.reading.source.provision.paragraph)] =
      [(68, "1"), (68, "1")] := rfl

end CnLaw.Semantics.Economic.RuralRevitalization.TargetAssessment
