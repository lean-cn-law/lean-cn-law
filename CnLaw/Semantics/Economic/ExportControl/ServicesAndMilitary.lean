import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《出口管制法》服务提供禁止、两用物项申请与军品出口管理

本文件逐条核对 2020-10-17 通过、自 2020-12-01 施行的《中华人民共和国出口管制法》（`cn_05_059`）第20条至第27条：

- 第20条：任何组织和个人不得为出口经营者从事出口管制违法行为提供代理、货运、寄递、报关、第三方电子商务交易平台和金融等服务；
- 第21条：出口经营者申请出口两用物项时，应当依法如实提交相关材料；
- 第22条：两用物项出口申请的受理、审查与许可决定，以及准予许可后由发证机关统一颁发出口许可证；
- 第23条：军品出口专营制度，经营者应当获得军品出口专营资格并在核定的经营范围内经营；
- 第24条：军品出口立项、项目、合同的审查批准手续，重大事项报国务院、中央军事委员会批准；
- 第25条：军品出口前申请领取许可证，出口时向海关交验许可证件并办理报关手续；
- 第26条：委托经批准的军品出口运输企业办理军品出口运输及相关业务；
- 第27条：参加国际性军品展览应当按照程序办理审批手续。

本文件只模型化条文禁止行为要件与义务的三态分派；要件事实由外部提供，
不判断主体身份、物项是否属于管制物项或军品、“重大”等评价性概念。
行政与刑事责任（第33条至第38条等）不在本专题范围。
-/

open CnLaw CnLaw.Organization

namespace CnLaw.Semantics.ExportControl.ServicesAndMilitary

/-! ## 第20条：为出口管制违法行为提供服务 -/

/-- 第20条：出口经营者从事出口管制违法行为成立且为其提供所列服务之一的，违反第20条。 -/
@[legal_model] def art20ServiceProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 20, "1"⟩,
       "任何组织和个人不得为出口经营者从事出口管制违法行为提供代理、货运、寄递、报关、第三方电子商务交易平台和金融等服务。"⟩
     methods := [.literal]
     conclusion := "出口经营者从事出口管制违法行为成立，且任何组织或个人为其提供代理、货运、寄递、报关、第三方电子商务交易平台和金融等服务之一的，违反第20条。"
     scopeNote := "只核第20条禁止的服务提供：以出口经营者从事出口管制违法行为成立为前提，服务种类以“代理、货运、寄递、报关、第三方电子商务交易平台和金融等服务”之一为外部事实（单项或多项均可）；服务提供者是否明知不在本模型判断（第36条处罚的明知要件不在本专题范围），主体是否为组织或个人、服务是否实际完成亦作为外部事实提供。"
     externalFacts := [
       "出口经营者从事出口管制违法行为的事实",
       "任何组织或者个人为出口经营者提供代理、货运、寄递、报关、第三方电子商务交易平台或者金融等服务之一的事实"
     ] },
   fun operatorViolation providesService => operatorViolation.and providesService⟩

theorem art20_service_iff (operatorViolation providesService : FactStatus) :
    (art20ServiceProhibition.expected operatorViolation providesService) = .established ↔
      operatorViolation = .established ∧ providesService = .established := by
  cases operatorViolation <;> cases providesService <;> decide

theorem art20_service_negated_iff (operatorViolation providesService : FactStatus) :
    (art20ServiceProhibition.expected operatorViolation providesService) = .negated ↔
      operatorViolation = .negated ∨ providesService = .negated := by
  cases operatorViolation <;> cases providesService <;> decide

theorem art20_service_undetermined_iff (operatorViolation providesService : FactStatus) :
    (art20ServiceProhibition.expected operatorViolation providesService) = .undetermined ↔
      operatorViolation ≠ .negated ∧ providesService ≠ .negated ∧
        (operatorViolation = .undetermined ∨ providesService = .undetermined) := by
  cases operatorViolation <;> cases providesService <;> decide

theorem art20_service_boundaries :
    (art20ServiceProhibition.expected .established .established) = .established ∧
    (art20ServiceProhibition.expected .established .negated) = .negated ∧
    (art20ServiceProhibition.expected .negated .established) = .negated ∧
    (art20ServiceProhibition.expected .undetermined .established) = .undetermined := by
  decide

theorem art20_service_unknown_boundaries :
    (art20ServiceProhibition.expected .established .undetermined) = .undetermined ∧
    (art20ServiceProhibition.expected .undetermined .negated) = .negated ∧
    (art20ServiceProhibition.expected .negated .undetermined) = .negated := by
  decide

/-! ## 第21条：两用物项出口申请的如实提交义务 -/

/-- 第21条的两项结论：如实提交义务成立、未如实提交的违反成立。 -/
@[legal_model] structure Art21SubmissionOutcome where
  /-- 如实提交相关材料的义务成立。 -/
  dutyApplies : FactStatus
  /-- 未依照法律、行政法规的规定如实提交相关材料。 -/
  violated : FactStatus

/-- 第21条：申请出口两用物项时，应当依照法律、行政法规的规定如实提交相关材料。 -/
@[legal_model] def art21Submission :
    LegalModel (FactStatus → FactStatus → Art21SubmissionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 21, "1"⟩,
       "出口经营者向国家两用物项出口管制管理部门申请出口两用物项时，应当依照法律、行政法规的规定如实提交相关材料。"⟩
     methods := [.literal]
     conclusion := "出口经营者申请出口两用物项时，如实提交相关材料义务成立；未如实提交的，违反第21条。"
     scopeNote := "只核第21条的如实提交义务：申请出口两用物项（`applies`）成立时义务成立；申请成立且未如实提交（`truthful` 明确否定）时违反成立；申请成立而未如实提交未定（`truthful` 未定）时违反未定，不推定为已如实提交。申请主体是否为出口经营者、材料范围和“如实”的判断作为外部事实提供；行政责任不在本专题范围。"
     externalFacts := [
       "出口经营者向国家两用物项出口管制管理部门申请出口两用物项的事实",
       "出口经营者依照法律、行政法规的规定如实提交相关材料的事实"
     ] },
   fun applies truthful =>
     { dutyApplies := applies
       violated := applies.and truthful.not }⟩

theorem art21_duty_iff (applies truthful : FactStatus) :
    (art21Submission.expected applies truthful).dutyApplies = .established ↔
      applies = .established := by
  cases applies <;> cases truthful <;> decide

theorem art21_duty_negated_iff (applies truthful : FactStatus) :
    (art21Submission.expected applies truthful).dutyApplies = .negated ↔
      applies = .negated := by
  cases applies <;> cases truthful <;> decide

theorem art21_duty_undetermined_iff (applies truthful : FactStatus) :
    (art21Submission.expected applies truthful).dutyApplies = .undetermined ↔
      applies = .undetermined := by
  cases applies <;> cases truthful <;> decide

theorem art21_violation_iff (applies truthful : FactStatus) :
    (art21Submission.expected applies truthful).violated = .established ↔
      applies = .established ∧ truthful = .negated := by
  cases applies <;> cases truthful <;> decide

theorem art21_violation_negated_iff (applies truthful : FactStatus) :
    (art21Submission.expected applies truthful).violated = .negated ↔
      applies = .negated ∨ truthful = .established := by
  cases applies <;> cases truthful <;> decide

theorem art21_violation_undetermined_iff (applies truthful : FactStatus) :
    (art21Submission.expected applies truthful).violated = .undetermined ↔
      applies ≠ .negated ∧ truthful ≠ .established ∧
        (applies = .undetermined ∨ truthful = .undetermined) := by
  cases applies <;> cases truthful <;> decide

theorem art21_boundaries :
    (art21Submission.expected .established .negated).violated = .established ∧
    (art21Submission.expected .established .established).violated = .negated ∧
    (art21Submission.expected .negated .negated).violated = .negated ∧
    (art21Submission.expected .established .negated).dutyApplies = .established := by
  decide

theorem art21_unknown_boundaries :
    (art21Submission.expected .established .undetermined).violated = .undetermined ∧
    (art21Submission.expected .undetermined .negated).violated = .undetermined ∧
    (art21Submission.expected .undetermined .established).violated = .negated ∧
    (art21Submission.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-! ## 第22条：两用物项出口申请的审查与许可证颁发 -/

/-- 第22条的两项结论：审查并作出决定的义务成立、出口许可证颁发。 -/
@[legal_model] structure Art22ReviewOutcome where
  /-- 受理申请后的审查并在法定期限内作出决定的义务成立。 -/
  reviewObligation : FactStatus
  /-- 由发证机关统一颁发出口许可证。 -/
  licenceIssued : FactStatus

/-- 第22条：受理两用物项出口申请后审查并作决定；作出准予许可决定的，由发证机关统一颁发出口许可证。 -/
@[legal_model] def art22Review :
    LegalModel (FactStatus → FactStatus → Art22ReviewOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 22, "1"⟩,
       "国家两用物项出口管制管理部门受理两用物项出口申请，单独或者会同有关部门依照本法和有关法律、行政法规的规定对两用物项出口申请进行审查，并在法定期限内作出准予或者不予许可的决定。作出准予许可决定的，由发证机关统一颁发出口许可证。"⟩
     methods := [.literal]
     conclusion := "受理两用物项出口申请后，审查并作出决定的义务成立；受理申请且作出准予许可决定的，由发证机关统一颁发出口许可证。"
     scopeNote := "只核第22条的审查义务与许可证颁发：受理申请（`accepted`）成立时审查义务成立；受理与准予许可决定（`approved`）均成立时许可证颁发成立；准予许可决定被否定即否定，受理或准予许可未核时未定。管理部门单独审查还是会同有关部门、法定期限内是否作出决定、不予许可决定的后果作为程序或外部事实，不在本模型展开；行政责任不在本专题范围。"
     externalFacts := [
       "国家两用物项出口管制管理部门受理两用物项出口申请的事实",
       "国家两用物项出口管制管理部门作出准予许可决定的事实"
     ] },
   fun accepted approved =>
     { reviewObligation := accepted
       licenceIssued := accepted.and approved }⟩

theorem art22_review_iff (accepted approved : FactStatus) :
    (art22Review.expected accepted approved).reviewObligation = .established ↔
      accepted = .established := by
  cases accepted <;> cases approved <;> decide

theorem art22_review_negated_iff (accepted approved : FactStatus) :
    (art22Review.expected accepted approved).reviewObligation = .negated ↔
      accepted = .negated := by
  cases accepted <;> cases approved <;> decide

theorem art22_review_undetermined_iff (accepted approved : FactStatus) :
    (art22Review.expected accepted approved).reviewObligation = .undetermined ↔
      accepted = .undetermined := by
  cases accepted <;> cases approved <;> decide

theorem art22_licence_iff (accepted approved : FactStatus) :
    (art22Review.expected accepted approved).licenceIssued = .established ↔
      accepted = .established ∧ approved = .established := by
  cases accepted <;> cases approved <;> decide

theorem art22_licence_negated_iff (accepted approved : FactStatus) :
    (art22Review.expected accepted approved).licenceIssued = .negated ↔
      accepted = .negated ∨ approved = .negated := by
  cases accepted <;> cases approved <;> decide

theorem art22_licence_undetermined_iff (accepted approved : FactStatus) :
    (art22Review.expected accepted approved).licenceIssued = .undetermined ↔
      accepted ≠ .negated ∧ approved ≠ .negated ∧
        (accepted = .undetermined ∨ approved = .undetermined) := by
  cases accepted <;> cases approved <;> decide

theorem art22_boundaries :
    (art22Review.expected .established .established).licenceIssued = .established ∧
    (art22Review.expected .established .negated).licenceIssued = .negated ∧
    (art22Review.expected .negated .established).licenceIssued = .negated ∧
    (art22Review.expected .established .established).reviewObligation = .established := by
  decide

theorem art22_unknown_boundaries :
    (art22Review.expected .established .undetermined).licenceIssued = .undetermined ∧
    (art22Review.expected .undetermined .established).licenceIssued = .undetermined ∧
    (art22Review.expected .undetermined .negated).licenceIssued = .negated ∧
    (art22Review.expected .undetermined .undetermined).reviewObligation = .undetermined := by
  decide

/-! ## 第23条：军品出口专营 -/

/-- 第23条第1款的两项结论：依法从事军品出口经营活动、违反专营制度。 -/
@[legal_model] structure Art23MilitaryExportOutcome where
  /-- 依法从事军品出口经营活动（有专营资格且在核定经营范围内）。 -/
  lawfulEngagement : FactStatus
  /-- 违反第23条第1款军品出口专营制度。 -/
  violation : FactStatus

/-- 第23条第1款：从事军品出口的经营者应当获得军品出口专营资格并在核定的经营范围内经营。 -/
@[legal_model] def art23MilitaryExclusive :
    LegalModel (FactStatus → FactStatus → FactStatus → Art23MilitaryExportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 23, "1"⟩,
       "国家实行军品出口专营制度。从事军品出口的经营者，应当获得军品出口专营资格并在核定的经营范围内从事军品出口经营活动。"⟩
     methods := [.literal]
     conclusion := "从事军品出口经营活动且获得军品出口专营资格并在核定的经营范围内经营的，依法从事军品出口经营活动；从事军品出口经营活动但未取得专营资格或超出核定经营范围的，违反第23条第1款。"
     scopeNote := "只核第23条第1款的专营资格与经营范围：从事军品出口经营活动（`engaged`）且享有专营资格（`qualified`）并在核定经营范围内（`withinScope`）时依法经营成立；从事经营活动而资格或经营范围任一被否定时违反成立；资格或经营范围未定时违反未定，不推定为已取得资格或已在范围内。第23条第2款规定专营资格由国家军品出口管制管理部门审查批准，属资格取得程序，作为外部事实（`qualified`）提供；行政责任不在本专题范围。"
     externalFacts := [
       "从事军品出口经营活动的事实",
       "获得军品出口专营资格的事实",
       "在核定的经营范围内从事军品出口经营活动的事实"
     ] },
   fun engaged qualified withinScope =>
     { lawfulEngagement := engaged.and (qualified.and withinScope)
       violation := engaged.and (qualified.and withinScope).not }⟩

theorem art23_lawful_iff (engaged qualified withinScope : FactStatus) :
    (art23MilitaryExclusive.expected engaged qualified withinScope).lawfulEngagement = .established ↔
      engaged = .established ∧ qualified = .established ∧ withinScope = .established := by
  cases engaged <;> cases qualified <;> cases withinScope <;> decide

theorem art23_lawful_negated_iff (engaged qualified withinScope : FactStatus) :
    (art23MilitaryExclusive.expected engaged qualified withinScope).lawfulEngagement = .negated ↔
      engaged = .negated ∨ qualified = .negated ∨ withinScope = .negated := by
  cases engaged <;> cases qualified <;> cases withinScope <;> decide

theorem art23_lawful_undetermined_iff (engaged qualified withinScope : FactStatus) :
    (art23MilitaryExclusive.expected engaged qualified withinScope).lawfulEngagement = .undetermined ↔
      engaged ≠ .negated ∧ qualified ≠ .negated ∧ withinScope ≠ .negated ∧
        (engaged = .undetermined ∨ qualified = .undetermined ∨ withinScope = .undetermined) := by
  cases engaged <;> cases qualified <;> cases withinScope <;> decide

theorem art23_violation_iff (engaged qualified withinScope : FactStatus) :
    (art23MilitaryExclusive.expected engaged qualified withinScope).violation = .established ↔
      engaged = .established ∧ (qualified = .negated ∨ withinScope = .negated) := by
  cases engaged <;> cases qualified <;> cases withinScope <;> decide

theorem art23_violation_negated_iff (engaged qualified withinScope : FactStatus) :
    (art23MilitaryExclusive.expected engaged qualified withinScope).violation = .negated ↔
      engaged = .negated ∨ (qualified = .established ∧ withinScope = .established) := by
  cases engaged <;> cases qualified <;> cases withinScope <;> decide

theorem art23_violation_undetermined_iff (engaged qualified withinScope : FactStatus) :
    (art23MilitaryExclusive.expected engaged qualified withinScope).violation = .undetermined ↔
      engaged ≠ .negated ∧ ¬(qualified = .established ∧ withinScope = .established) ∧
        (engaged = .undetermined ∨
          (qualified ≠ .negated ∧ withinScope ≠ .negated ∧
            (qualified = .undetermined ∨ withinScope = .undetermined))) := by
  cases engaged <;> cases qualified <;> cases withinScope <;> decide

theorem art23_boundaries :
    (art23MilitaryExclusive.expected .established .established .established).lawfulEngagement = .established ∧
    (art23MilitaryExclusive.expected .established .established .negated).lawfulEngagement = .negated ∧
    (art23MilitaryExclusive.expected .established .established .negated).violation = .established ∧
    (art23MilitaryExclusive.expected .established .negated .established).violation = .established ∧
    (art23MilitaryExclusive.expected .negated .negated .negated).violation = .negated := by
  decide

theorem art23_unknown_boundaries :
    (art23MilitaryExclusive.expected .established .undetermined .established).violation = .undetermined ∧
    (art23MilitaryExclusive.expected .established .established .undetermined).lawfulEngagement = .undetermined ∧
    (art23MilitaryExclusive.expected .established .undetermined .established).lawfulEngagement = .undetermined ∧
    (art23MilitaryExclusive.expected .negated .established .negated).violation = .negated := by
  decide

/-! ## 第24条：军品出口立项、项目、合同审查批准 -/

/-- 第24条第1款的两项结论：办理审查批准手续的义务成立、未办理的违反成立。 -/
@[legal_model] structure Art24ApprovalOutcome where
  /-- 应当向国家军品出口管制管理部门申请办理审查批准手续。 -/
  dutyApplies : FactStatus
  /-- 未办理审查批准手续的违反。 -/
  violated : FactStatus

/-- 第24条第1款：军品出口经营者应当申请办理军品出口立项、项目、合同审查批准手续。 -/
@[legal_model] def art24Approval :
    LegalModel (FactStatus → FactStatus → Art24ApprovalOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 24, "1"⟩,
       "军品出口经营者应当根据管制政策和产品属性，向国家军品出口管制管理部门申请办理军品出口立项、军品出口项目、军品出口合同审查批准手续。"⟩
     methods := [.literal]
     conclusion := "军品出口经营者就军品出口立项、军品出口项目、军品出口合同应当申请办理审查批准手续；应当办理而未办理的，违反第24条第1款。"
     scopeNote := "只核第24条第1款的审查批准手续义务：属于应当办理立项、项目或合同审查批准手续的事项（`subjectItem`）成立时义务成立；事项成立且未办理审查批准手续（`approvalCompleted` 明确否定）时违反成立；事项成立而未办理与否未定时违反未定。是否属于军品出口事项、是否符合管制政策和产品属性作为外部事实提供；重大事项的国务院、中央军事委员会批准见 art24MajorApproval；行政责任不在本专题范围。"
     externalFacts := [
       "军品出口立项、军品出口项目、军品出口合同属于依法应当办理审查批准手续事项的事实",
       "已向国家军品出口管制管理部门办理审查批准手续的事实"
     ] },
   fun subjectItem approvalCompleted =>
     { dutyApplies := subjectItem
       violated := subjectItem.and approvalCompleted.not }⟩

theorem art24_duty_iff (subjectItem approvalCompleted : FactStatus) :
    (art24Approval.expected subjectItem approvalCompleted).dutyApplies = .established ↔
      subjectItem = .established := by
  cases subjectItem <;> cases approvalCompleted <;> decide

theorem art24_duty_negated_iff (subjectItem approvalCompleted : FactStatus) :
    (art24Approval.expected subjectItem approvalCompleted).dutyApplies = .negated ↔
      subjectItem = .negated := by
  cases subjectItem <;> cases approvalCompleted <;> decide

theorem art24_duty_undetermined_iff (subjectItem approvalCompleted : FactStatus) :
    (art24Approval.expected subjectItem approvalCompleted).dutyApplies = .undetermined ↔
      subjectItem = .undetermined := by
  cases subjectItem <;> cases approvalCompleted <;> decide

theorem art24_violation_iff (subjectItem approvalCompleted : FactStatus) :
    (art24Approval.expected subjectItem approvalCompleted).violated = .established ↔
      subjectItem = .established ∧ approvalCompleted = .negated := by
  cases subjectItem <;> cases approvalCompleted <;> decide

theorem art24_violation_negated_iff (subjectItem approvalCompleted : FactStatus) :
    (art24Approval.expected subjectItem approvalCompleted).violated = .negated ↔
      subjectItem = .negated ∨ approvalCompleted = .established := by
  cases subjectItem <;> cases approvalCompleted <;> decide

theorem art24_violation_undetermined_iff (subjectItem approvalCompleted : FactStatus) :
    (art24Approval.expected subjectItem approvalCompleted).violated = .undetermined ↔
      subjectItem ≠ .negated ∧ approvalCompleted ≠ .established ∧
        (subjectItem = .undetermined ∨ approvalCompleted = .undetermined) := by
  cases subjectItem <;> cases approvalCompleted <;> decide

theorem art24_boundaries :
    (art24Approval.expected .established .negated).violated = .established ∧
    (art24Approval.expected .established .established).violated = .negated ∧
    (art24Approval.expected .negated .negated).violated = .negated ∧
    (art24Approval.expected .established .negated).dutyApplies = .established := by
  decide

theorem art24_unknown_boundaries :
    (art24Approval.expected .established .undetermined).violated = .undetermined ∧
    (art24Approval.expected .undetermined .negated).violated = .undetermined ∧
    (art24Approval.expected .undetermined .established).violated = .negated ∧
    (art24Approval.expected .undetermined .undetermined).dutyApplies = .undetermined := by
  decide

/-- 第24条第2款：重大军品出口立项、项目、合同须经部门审查并报国务院、中央军事委员会批准。 -/
@[legal_model] def art24MajorApproval :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 24, "2"⟩,
       "重大军品出口立项、重大军品出口项目、重大军品出口合同，应当经国家军品出口管制管理部门会同有关部门审查，报国务院、中央军事委员会批准。"⟩
     methods := [.literal]
     conclusion := "重大军品出口立项、重大军品出口项目、重大军品出口合同，经国家军品出口管制管理部门审查并报国务院、中央军事委员会批准的，第24条第2款的批准成立。"
     scopeNote := "只核第24条第2款重大事项的双层批准：属于重大军品出口立项、项目或合同（`majorItem`）成立，且部门审查（`deptReviewed`）与国务院、中央军事委员会批准（`centralApproved`）均成立时才成立；任一明确否定即否定；无明确否定而仍有未核实项时未定。是否“重大”、部门是否会同有关部门审查作为外部事实提供；行政责任不在本专题范围。"
     externalFacts := [
       "属于重大军品出口立项、重大军品出口项目或者重大军品出口合同的事实",
       "经国家军品出口管制管理部门会同有关部门审查的事实",
       "报国务院、中央军事委员会批准的事实"
     ] },
   fun majorItem deptReviewed centralApproved =>
     majorItem.and (deptReviewed.and centralApproved)⟩

theorem art24_major_iff (majorItem deptReviewed centralApproved : FactStatus) :
    (art24MajorApproval.expected majorItem deptReviewed centralApproved) = .established ↔
      majorItem = .established ∧ deptReviewed = .established ∧
        centralApproved = .established := by
  cases majorItem <;> cases deptReviewed <;> cases centralApproved <;> decide

theorem art24_major_negated_iff (majorItem deptReviewed centralApproved : FactStatus) :
    (art24MajorApproval.expected majorItem deptReviewed centralApproved) = .negated ↔
      majorItem = .negated ∨ deptReviewed = .negated ∨ centralApproved = .negated := by
  cases majorItem <;> cases deptReviewed <;> cases centralApproved <;> decide

theorem art24_major_undetermined_iff (majorItem deptReviewed centralApproved : FactStatus) :
    (art24MajorApproval.expected majorItem deptReviewed centralApproved) = .undetermined ↔
      majorItem ≠ .negated ∧ deptReviewed ≠ .negated ∧ centralApproved ≠ .negated ∧
        (majorItem = .undetermined ∨ deptReviewed = .undetermined ∨
          centralApproved = .undetermined) := by
  cases majorItem <;> cases deptReviewed <;> cases centralApproved <;> decide

theorem art24_major_boundaries :
    (art24MajorApproval.expected .established .established .established) = .established ∧
    (art24MajorApproval.expected .established .established .negated) = .negated ∧
    (art24MajorApproval.expected .established .negated .established) = .negated ∧
    (art24MajorApproval.expected .negated .established .established) = .negated := by
  decide

theorem art24_major_unknown_boundaries :
    (art24MajorApproval.expected .established .established .undetermined) = .undetermined ∧
    (art24MajorApproval.expected .undetermined .established .established) = .undetermined ∧
    (art24MajorApproval.expected .established .undetermined .established) = .undetermined ∧
    (art24MajorApproval.expected .negated .negated .negated) = .negated := by
  decide

/-! ## 第25条：军品出口许可证与海关交验 -/

/-- 第25条第1款的两项结论：出口前申请领取许可证的义务成立、未领取的违反成立。 -/
@[legal_model] structure Art25LicenceOutcome where
  /-- 出口军品前应当申请领取军品出口许可证的义务成立。 -/
  licenceDuty : FactStatus
  /-- 未领取许可证出口军品的违反。 -/
  violated : FactStatus

/-- 第25条第1款：军品出口经营者在出口军品前应当申请领取军品出口许可证。 -/
@[legal_model] def art25Licence :
    LegalModel (FactStatus → FactStatus → Art25LicenceOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 25, "1"⟩,
       "军品出口经营者在出口军品前，应当向国家军品出口管制管理部门申请领取军品出口许可证。"⟩
     methods := [.literal]
     conclusion := "军品出口经营者出口军品前应当申请领取军品出口许可证；未领取许可证出口军品的，违反第25条第1款。"
     scopeNote := "只核第25条第1款出口前领取许可证的义务：出口军品（`exporting`）成立时义务成立；出口成立而出口前未领取许可证（`licence` 明确否定）时违反成立；出口成立而未领取与否未定时违反未定。出口标的是否属于军品、是否已实际出口作为外部事实提供；行政责任不在本专题范围。"
     externalFacts := [
       "军品出口经营者出口军品的事实",
       "军品出口经营者在出口军品前已申请领取军品出口许可证的事实"
     ] },
   fun exporting licence =>
     { licenceDuty := exporting
       violated := exporting.and licence.not }⟩

theorem art25_licence_duty_iff (exporting licence : FactStatus) :
    (art25Licence.expected exporting licence).licenceDuty = .established ↔
      exporting = .established := by
  cases exporting <;> cases licence <;> decide

theorem art25_licence_duty_negated_iff (exporting licence : FactStatus) :
    (art25Licence.expected exporting licence).licenceDuty = .negated ↔
      exporting = .negated := by
  cases exporting <;> cases licence <;> decide

theorem art25_licence_duty_undetermined_iff (exporting licence : FactStatus) :
    (art25Licence.expected exporting licence).licenceDuty = .undetermined ↔
      exporting = .undetermined := by
  cases exporting <;> cases licence <;> decide

theorem art25_licence_violation_iff (exporting licence : FactStatus) :
    (art25Licence.expected exporting licence).violated = .established ↔
      exporting = .established ∧ licence = .negated := by
  cases exporting <;> cases licence <;> decide

theorem art25_licence_violation_negated_iff (exporting licence : FactStatus) :
    (art25Licence.expected exporting licence).violated = .negated ↔
      exporting = .negated ∨ licence = .established := by
  cases exporting <;> cases licence <;> decide

theorem art25_licence_violation_undetermined_iff (exporting licence : FactStatus) :
    (art25Licence.expected exporting licence).violated = .undetermined ↔
      exporting ≠ .negated ∧ licence ≠ .established ∧
        (exporting = .undetermined ∨ licence = .undetermined) := by
  cases exporting <;> cases licence <;> decide

theorem art25_licence_boundaries :
    (art25Licence.expected .established .negated).violated = .established ∧
    (art25Licence.expected .established .established).violated = .negated ∧
    (art25Licence.expected .negated .negated).violated = .negated ∧
    (art25Licence.expected .established .negated).licenceDuty = .established := by
  decide

theorem art25_licence_unknown_boundaries :
    (art25Licence.expected .established .undetermined).violated = .undetermined ∧
    (art25Licence.expected .undetermined .negated).violated = .undetermined ∧
    (art25Licence.expected .undetermined .established).violated = .negated ∧
    (art25Licence.expected .undetermined .undetermined).licenceDuty = .undetermined := by
  decide

/-- 第25条第2款的两项结论：交验许可证件并办理报关手续的义务成立、未交验报关的违反成立。 -/
@[legal_model] structure Art25CustomsOutcome where
  /-- 出口军品时向海关交验许可证件并办理报关手续的义务成立。 -/
  customsDuty : FactStatus
  /-- 未向海关交验许可证件或者未办理报关手续的违反。 -/
  violated : FactStatus

/-- 第25条第2款：军品出口经营者出口军品时，应当向海关交验许可证件并办理报关手续。 -/
@[legal_model] def art25Customs :
    LegalModel (FactStatus → FactStatus → Art25CustomsOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 25, "2"⟩,
       "军品出口经营者出口军品时，应当向海关交验由国家军品出口管制管理部门颁发的许可证件，并按照国家有关规定办理报关手续。"⟩
     methods := [.literal]
     conclusion := "军品出口经营者出口军品时应当向海关交验许可证件并按规定办理报关手续；未交验许可证件或者未办理报关手续的，违反第25条第2款。"
     scopeNote := "只核第25条第2款出口时向海关交验许可证件并办理报关手续的义务：出口军品（`exporting`）成立时义务成立；出口成立而未交验许可证件或未办理报关手续（`customsCompliance` 明确否定）时违反成立；出口成立而是否交验报关未定时违反未定。许可证件是否由主管部门颁发、报关手续是否符合国家有关规定作为外部事实提供；行政责任不在本专题范围。"
     externalFacts := [
       "军品出口经营者出口军品的事实",
       "军品出口经营者出口军品时向海关交验许可证件并按照国家有关规定办理报关手续的事实"
     ] },
   fun exporting customsCompliance =>
     { customsDuty := exporting
       violated := exporting.and customsCompliance.not }⟩

theorem art25_customs_duty_iff (exporting customsCompliance : FactStatus) :
    (art25Customs.expected exporting customsCompliance).customsDuty = .established ↔
      exporting = .established := by
  cases exporting <;> cases customsCompliance <;> decide

theorem art25_customs_duty_negated_iff (exporting customsCompliance : FactStatus) :
    (art25Customs.expected exporting customsCompliance).customsDuty = .negated ↔
      exporting = .negated := by
  cases exporting <;> cases customsCompliance <;> decide

theorem art25_customs_duty_undetermined_iff (exporting customsCompliance : FactStatus) :
    (art25Customs.expected exporting customsCompliance).customsDuty = .undetermined ↔
      exporting = .undetermined := by
  cases exporting <;> cases customsCompliance <;> decide

theorem art25_customs_violation_iff (exporting customsCompliance : FactStatus) :
    (art25Customs.expected exporting customsCompliance).violated = .established ↔
      exporting = .established ∧ customsCompliance = .negated := by
  cases exporting <;> cases customsCompliance <;> decide

theorem art25_customs_violation_negated_iff (exporting customsCompliance : FactStatus) :
    (art25Customs.expected exporting customsCompliance).violated = .negated ↔
      exporting = .negated ∨ customsCompliance = .established := by
  cases exporting <;> cases customsCompliance <;> decide

theorem art25_customs_violation_undetermined_iff (exporting customsCompliance : FactStatus) :
    (art25Customs.expected exporting customsCompliance).violated = .undetermined ↔
      exporting ≠ .negated ∧ customsCompliance ≠ .established ∧
        (exporting = .undetermined ∨ customsCompliance = .undetermined) := by
  cases exporting <;> cases customsCompliance <;> decide

theorem art25_customs_boundaries :
    (art25Customs.expected .established .negated).violated = .established ∧
    (art25Customs.expected .established .established).violated = .negated ∧
    (art25Customs.expected .negated .negated).violated = .negated ∧
    (art25Customs.expected .established .negated).customsDuty = .established := by
  decide

theorem art25_customs_unknown_boundaries :
    (art25Customs.expected .established .undetermined).violated = .undetermined ∧
    (art25Customs.expected .undetermined .negated).violated = .undetermined ∧
    (art25Customs.expected .undetermined .established).violated = .negated ∧
    (art25Customs.expected .undetermined .undetermined).customsDuty = .undetermined := by
  decide

/-! ## 第26条：军品出口运输委托 -/

/-- 第26条的两项结论：依法委托经批准运输企业办理运输、违反委托要求。 -/
@[legal_model] structure Art26TransportOutcome where
  /-- 委托经批准的军品出口运输企业办理运输及相关业务。 -/
  lawfulTransport : FactStatus
  /-- 违反第26条委托要求。 -/
  violated : FactStatus

/-- 第26条：军品出口经营者应当委托经批准的军品出口运输企业办理军品出口运输及相关业务。 -/
@[legal_model] def art26Transport :
    LegalModel (FactStatus → FactStatus → Art26TransportOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 26, "1"⟩,
       "军品出口经营者应当委托经批准的军品出口运输企业办理军品出口运输及相关业务。具体办法由国家军品出口管制管理部门会同有关部门规定。"⟩
     methods := [.literal]
     conclusion := "军品出口经营者办理军品出口运输及相关业务时，委托经批准的军品出口运输企业的，符合第26条；未委托经批准的运输企业的，违反第26条。"
     scopeNote := "只核第26条的委托要求：办理军品出口运输及相关业务（`militaryTransport`）成立且委托经批准的军品出口运输企业（`entrustsApproved`）成立时符合成立；办理运输业务而未经批准的企业被委托（`entrustsApproved` 明确否定）时违反成立；是否委托未定时未定。运输企业是否“经批准”、具体办法如何规定作为外部事实提供；行政责任不在本专题范围。"
     externalFacts := [
       "办理军品出口运输及相关业务的事实",
       "委托经批准的军品出口运输企业办理军品出口运输及相关业务的事实"
     ] },
   fun militaryTransport entrustsApproved =>
     { lawfulTransport := militaryTransport.and entrustsApproved
       violated := militaryTransport.and entrustsApproved.not }⟩

theorem art26_lawful_iff (militaryTransport entrustsApproved : FactStatus) :
    (art26Transport.expected militaryTransport entrustsApproved).lawfulTransport = .established ↔
      militaryTransport = .established ∧ entrustsApproved = .established := by
  cases militaryTransport <;> cases entrustsApproved <;> decide

theorem art26_lawful_negated_iff (militaryTransport entrustsApproved : FactStatus) :
    (art26Transport.expected militaryTransport entrustsApproved).lawfulTransport = .negated ↔
      militaryTransport = .negated ∨ entrustsApproved = .negated := by
  cases militaryTransport <;> cases entrustsApproved <;> decide

theorem art26_lawful_undetermined_iff (militaryTransport entrustsApproved : FactStatus) :
    (art26Transport.expected militaryTransport entrustsApproved).lawfulTransport = .undetermined ↔
      militaryTransport ≠ .negated ∧ entrustsApproved ≠ .negated ∧
        (militaryTransport = .undetermined ∨ entrustsApproved = .undetermined) := by
  cases militaryTransport <;> cases entrustsApproved <;> decide

theorem art26_violation_iff (militaryTransport entrustsApproved : FactStatus) :
    (art26Transport.expected militaryTransport entrustsApproved).violated = .established ↔
      militaryTransport = .established ∧ entrustsApproved = .negated := by
  cases militaryTransport <;> cases entrustsApproved <;> decide

theorem art26_violation_negated_iff (militaryTransport entrustsApproved : FactStatus) :
    (art26Transport.expected militaryTransport entrustsApproved).violated = .negated ↔
      militaryTransport = .negated ∨ entrustsApproved = .established := by
  cases militaryTransport <;> cases entrustsApproved <;> decide

theorem art26_violation_undetermined_iff (militaryTransport entrustsApproved : FactStatus) :
    (art26Transport.expected militaryTransport entrustsApproved).violated = .undetermined ↔
      militaryTransport ≠ .negated ∧ entrustsApproved ≠ .established ∧
        (militaryTransport = .undetermined ∨ entrustsApproved = .undetermined) := by
  cases militaryTransport <;> cases entrustsApproved <;> decide

theorem art26_boundaries :
    (art26Transport.expected .established .established).lawfulTransport = .established ∧
    (art26Transport.expected .established .negated).violated = .established ∧
    (art26Transport.expected .established .established).violated = .negated ∧
    (art26Transport.expected .negated .negated).violated = .negated := by
  decide

theorem art26_unknown_boundaries :
    (art26Transport.expected .established .undetermined).violated = .undetermined ∧
    (art26Transport.expected .undetermined .negated).violated = .undetermined ∧
    (art26Transport.expected .undetermined .established).violated = .negated ∧
    (art26Transport.expected .established .undetermined).lawfulTransport = .undetermined := by
  decide

/-! ## 第27条：参加国际性军品展览的审批 -/

/-- 第27条的两项结论：办理审批手续的义务成立、未办理的违反成立。 -/
@[legal_model] structure Art27ExhibitionOutcome where
  /-- 按照程序向国家军品出口管制管理部门办理审批手续的义务成立。 -/
  approvalRequired : FactStatus
  /-- 未办理审批手续的违反。 -/
  violated : FactStatus

/-- 第27条：军品出口经营者或者科研生产单位参加国际性军品展览，应当按照程序办理审批手续。 -/
@[legal_model] def art27Exhibition :
    LegalModel (FactStatus → FactStatus → Art27ExhibitionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", 27, "1"⟩,
       "军品出口经营者或者科研生产单位参加国际性军品展览，应当按照程序向国家军品出口管制管理部门办理审批手续。"⟩
     methods := [.literal]
     conclusion := "军品出口经营者或者科研生产单位参加国际性军品展览时应当办理审批手续；未办理审批手续的，违反第27条。"
     scopeNote := "只核第27条参加国际性军品展览的审批手续：参加国际性军品展览（`participating`）成立时义务成立；参加成立而未办理审批手续（`approved` 明确否定）时违反成立；参加成立而是否办理未定时违反未定。主体是否为军品出口经营者或科研生产单位、展览是否“国际性”作为外部事实提供；行政责任不在本专题范围。"
     externalFacts := [
       "军品出口经营者或者科研生产单位参加国际性军品展览的事实",
       "按照程序向国家军品出口管制管理部门办理审批手续的事实"
     ] },
   fun participating approved =>
     { approvalRequired := participating
       violated := participating.and approved.not }⟩

theorem art27_required_iff (participating approved : FactStatus) :
    (art27Exhibition.expected participating approved).approvalRequired = .established ↔
      participating = .established := by
  cases participating <;> cases approved <;> decide

theorem art27_required_negated_iff (participating approved : FactStatus) :
    (art27Exhibition.expected participating approved).approvalRequired = .negated ↔
      participating = .negated := by
  cases participating <;> cases approved <;> decide

theorem art27_required_undetermined_iff (participating approved : FactStatus) :
    (art27Exhibition.expected participating approved).approvalRequired = .undetermined ↔
      participating = .undetermined := by
  cases participating <;> cases approved <;> decide

theorem art27_violation_iff (participating approved : FactStatus) :
    (art27Exhibition.expected participating approved).violated = .established ↔
      participating = .established ∧ approved = .negated := by
  cases participating <;> cases approved <;> decide

theorem art27_violation_negated_iff (participating approved : FactStatus) :
    (art27Exhibition.expected participating approved).violated = .negated ↔
      participating = .negated ∨ approved = .established := by
  cases participating <;> cases approved <;> decide

theorem art27_violation_undetermined_iff (participating approved : FactStatus) :
    (art27Exhibition.expected participating approved).violated = .undetermined ↔
      participating ≠ .negated ∧ approved ≠ .established ∧
        (participating = .undetermined ∨ approved = .undetermined) := by
  cases participating <;> cases approved <;> decide

theorem art27_boundaries :
    (art27Exhibition.expected .established .negated).violated = .established ∧
    (art27Exhibition.expected .established .established).violated = .negated ∧
    (art27Exhibition.expected .negated .negated).violated = .negated ∧
    (art27Exhibition.expected .established .negated).approvalRequired = .established := by
  decide

theorem art27_unknown_boundaries :
    (art27Exhibition.expected .established .undetermined).violated = .undetermined ∧
    (art27Exhibition.expected .undetermined .negated).violated = .undetermined ∧
    (art27Exhibition.expected .undetermined .established).violated = .negated ∧
    (art27Exhibition.expected .undetermined .undetermined).approvalRequired = .undetermined := by
  decide

end CnLaw.Semantics.ExportControl.ServicesAndMilitary
