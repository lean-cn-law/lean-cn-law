import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十九条：决定的条件、程序与教育告知义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十九条：

社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行，应当按照刑法、刑事诉讼法等法律规定的条件和程序进行。

社区矫正决定机关应当对社区矫正对象进行教育，告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果，责令其按时报到。

本模块核验第19条的两款：
第一款：判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行 ∧ 按照刑法、刑事诉讼法等法律规定的条件和程序进行 → 第19条第一款要求成立；
第二款：对社区矫正对象进行教育 ∧ 告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果 ∧ 责令其按时报到 → 第19条第二款要求成立。
“按照刑法、刑事诉讼法等法律规定的条件和程序”“社区矫正期间应当遵守的规定”“违反规定的法律后果”“按时报到”的认定，不在本模型。

本模块不认定立法缺陷。“按照刑法、刑事诉讼法等法律规定的条件和程序”“社区矫正期间应当遵守的规定”“违反规定的法律后果”“按时报到”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.DecisionProcedure

open CnLaw CnLaw.Organization

/-! ## 一、第19条第一款：决定的条件与程序 -/

@[legal_model] structure DecisionProcedureFacts where
  /-- 判处管制。 -/
  sentencesPublicSurveillance : FactStatus
  /-- 宣告缓刑。 -/
  pronouncesSuspendedSentence : FactStatus
  /-- 裁定假释。 -/
  ordersParole : FactStatus
  /-- 决定或者批准暂予监外执行。 -/
  decidesOrApprovesTemporaryExecutionOutsidePrison : FactStatus
  /-- 按照刑法、刑事诉讼法等法律规定的条件和程序进行。 -/
  followsConditionsAndProcedure : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19DecisionProcedure :
    LegalModel (DecisionProcedureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 19 "1"
       "社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行，应当按照刑法、刑事诉讼法等法律规定的条件和程序进行。"
     methods := [.literal]
     conclusion := "（判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行）∧ 按照刑法、刑事诉讼法等法律规定的条件和程序进行的，第19条第一款要求成立；否则不成立。"
     scopeNote := "只核第19条第一款四类决定与“按照刑法、刑事诉讼法等法律规定的条件和程序进行”的组合：“按照刑法、刑事诉讼法等法律规定的条件和程序”的具体内容由外部事实或有权解释核定。"
     externalFacts := ["是否判处管制，是否宣告缓刑，是否裁定假释，是否决定或者批准暂予监外执行，是否按照刑法、刑事诉讼法等法律规定的条件和程序进行。"] },
   fun f =>
     ((((f.sentencesPublicSurveillance.or f.pronouncesSuspendedSentence).or
        f.ordersParole).or f.decidesOrApprovesTemporaryExecutionOutsidePrison)).and
       f.followsConditionsAndProcedure⟩

theorem art19_decision_procedure_iff (f : DecisionProcedureFacts) :
    art19DecisionProcedure.expected f = .established ↔
      ((f.sentencesPublicSurveillance = .established ∨
          f.pronouncesSuspendedSentence = .established ∨
          f.ordersParole = .established ∨
          f.decidesOrApprovesTemporaryExecutionOutsidePrison = .established) ∧
        f.followsConditionsAndProcedure = .established) := by
  unfold art19DecisionProcedure
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]
  grind

theorem art19_decision_procedure_negated_iff (f : DecisionProcedureFacts) :
    art19DecisionProcedure.expected f = .negated ↔
      (((f.sentencesPublicSurveillance = .negated ∧
          f.pronouncesSuspendedSentence = .negated ∧
          f.ordersParole = .negated ∧
          f.decidesOrApprovesTemporaryExecutionOutsidePrison = .negated) ∨
        f.followsConditionsAndProcedure = .negated)) := by
  unfold art19DecisionProcedure
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]
  grind

theorem art19_decision_procedure_edges :
    art19DecisionProcedure.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art19DecisionProcedure.expected ⟨.negated, .established, .negated, .negated, .established⟩ = .established ∧
    art19DecisionProcedure.expected ⟨.negated, .negated, .established, .negated, .established⟩ = .established ∧
    art19DecisionProcedure.expected ⟨.negated, .negated, .negated, .established, .established⟩ = .established ∧
    art19DecisionProcedure.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art19DecisionProcedure.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art19DecisionProcedure.expected ⟨.undetermined, .negated, .negated, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第19条第二款：教育、告知与责令报到义务 -/

@[legal_model] structure EducationNotificationFacts where
  /-- 对社区矫正对象进行教育。 -/
  educatesSubject : FactStatus
  /-- 告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果。 -/
  informsRulesAndViolationConsequences : FactStatus
  /-- 责令其按时报到。 -/
  ordersTimelyReporting : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19EducationNotification :
    LegalModel (EducationNotificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 19 "2"
       "社区矫正决定机关应当对社区矫正对象进行教育，告知其在社区矫正期间应当遵守的规定以及违反规定的法律后果，责令其按时报到。"
     methods := [.literal]
     conclusion := "对社区矫正对象进行教育 ∧ 告知其应当遵守的规定以及违反规定的法律后果 ∧ 责令其按时报到的，第19条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第19条第二款教育、告知、责令报到的三要件：“应当遵守的规定”“违反规定的法律后果”“按时报到”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否对社区矫正对象进行教育，是否告知其应当遵守的规定以及违反规定的法律后果，是否责令其按时报到。"] },
   fun f =>
     (f.educatesSubject.and f.informsRulesAndViolationConsequences).and
       f.ordersTimelyReporting⟩

theorem art19_education_notification_iff (f : EducationNotificationFacts) :
    art19EducationNotification.expected f = .established ↔
      (f.educatesSubject = .established ∧
        f.informsRulesAndViolationConsequences = .established ∧
        f.ordersTimelyReporting = .established) := by
  unfold art19EducationNotification
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art19_education_notification_negated_iff (f : EducationNotificationFacts) :
    art19EducationNotification.expected f = .negated ↔
      (f.educatesSubject = .negated ∨
        f.informsRulesAndViolationConsequences = .negated ∨
        f.ordersTimelyReporting = .negated) := by
  unfold art19EducationNotification
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art19_education_notification_edges :
    art19EducationNotification.expected ⟨.established, .established, .established⟩ = .established ∧
    art19EducationNotification.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art19EducationNotification.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art19EducationNotification.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art19EducationNotification.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19DecisionProcedure.reading.source.provision.article.base,
        art19DecisionProcedure.reading.source.provision.paragraph),
      (art19EducationNotification.reading.source.provision.article.base,
        art19EducationNotification.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(19, "1"), (19, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.DecisionProcedure
