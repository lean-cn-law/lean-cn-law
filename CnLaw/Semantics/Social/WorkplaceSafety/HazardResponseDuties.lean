import CnLaw.Semantics.Social.WorkplaceSafety.HazardResponse
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国安全生产法》第55、59条，遇险权利与隐患报告的两端

应急管理部全文 https://www.mem.gov.cn/fw/flfgbz/fg/202107/t20210716_416558.shtml
2021-06-10 修正，2021-09-01 施行 https://yjglj.beijing.gov.cn/art/2021/6/10/art_9858_27590.html
2026-11-06 修改决定第二部分仅改本法第8条第1款
https://legalinfo.moj.gov.cn/pub/sfbzhfx/zhfxfzzx/fzzxyw/202611/t20261108_541570.html

投影使用固定全文的修正日键。原规则以施行日标记本次修正，沿用其事实判断。
依第2、61条先核适用范围与用工身份。同一事件中，发现不安全因素与发现直接
危及人身安全的紧急情况分别核实。未核实或证据冲突的事实留待核定。
-/

namespace CnLaw.Semantics.Social.WorkplaceSafety.HazardResponseDuties
open CnLaw CnLaw.Organization
open CnLaw.Semantics.WorkplaceSafety.HazardResponse

/-- 原文中的主体、条件、权利、禁止后果和义务范围。各项表示规范要件，
不表示已经实施相应行为。条件之间的选择、先后与因果关系由下列规则核对。 -/
@[legal_model, legal_non_action] inductive Element where
  | worker | emergency | stopRight | conditionalExitRight
  | unitProhibition | emergencyStopCause | emergencyExitCause | benefitLoss | lossOfContract
  | hazard | otherRisk | immediateDuty | siteRecipient | unitRecipient
  | actualRecipient | timelyDuty
  deriving DecidableEq, Repr

/-- 第55条第1款。只有撤离权附带事先采取可能的应急措施这一条件。 -/
@[legal_model] def rights : LegalModel (List Element) :=
  escape.atSource (.inEdition ⟨"cn_06_016", "2021-06-10"⟩ 55 "1" escape.reading.source.quotation)
    [.worker, .emergency, .stopRight, .conditionalExitRight]

@[legal_model] def rightsMap := rights.mapAtoms
  [("从业人员", .worker), ("发现直接危及人身安全的紧急情况时", .emergency),
   ("有权停止作业", .stopRight), ("或者在采取可能的应急措施后撤离作业场所", .conditionalExitRight)]

-- 适配器另逐项核对主体、规范种类与前提。补回这些固定词后逐段解码实际事项。
@[norm_projection] def rightsProjection :=
  rightsMap.statement .right "从业人员"
    (prerequisites := ["发现直接危及人身安全的紧急情况"])
    (decode := fun text => rightsMap.decodeChain
      ["从业人员", "发现直接危及人身安全的紧急情况时", "有权停止作业"]
      ("从业人员发现直接危及人身安全的紧急情况时有权" ++ text))
    (variants := [(fun _ => "停止作业或者撤离作业场所", none)])

/-- 第55条第2款。第二款的紧急撤离措施单独取证，不能以第一款权利代替实际行为。 -/
@[legal_model] def prohibitions : LegalModel (List Element) :=
  protection.atSource (.inEdition ⟨"cn_06_016", "2021-06-10"⟩ 55 "2" protection.reading.source.quotation)
    [.unitProhibition, .emergencyStopCause, .emergencyExitCause, .benefitLoss, .lossOfContract]
    (supporting := [⟨rights.reading.source, .relatedProvision, "前款限定两种行为所处的紧急情况。"⟩])

@[legal_model] def prohibitionsMap := prohibitions.mapAtoms
  [("生产经营单位不得", .unitProhibition), ("因从业人员在前款紧急情况下停止作业", .emergencyStopCause),
   ("或者采取紧急撤离措施而", .emergencyExitCause), ("降低其工资、福利等待遇", .benefitLoss),
   ("或者解除与其订立的劳动合同", .lossOfContract)]

@[norm_projection] def prohibitionsProjection :=
  prohibitionsMap.statement .prohibition "生产经营单位"
    (decode := fun text => prohibitionsMap.decodeChain
      ["生产经营单位不得", "因从业人员在前款紧急情况下停止作业", "或者采取紧急撤离措施而",
       "降低其工资、福利等待遇"] ("生产经营单位不得" ++ text))
    (variants := [(fun _ => "降低其工资、福利等待遇或者解除与其订立的劳动合同", none)])

/-- 第59条前段。立即性适用于两个去向，向其中任一方立即报告即可。 -/
@[legal_model] def reporting : LegalModel (List Element) :=
  workerReport.atSource (.inEdition ⟨"cn_06_016", "2021-06-10"⟩ 59 "1"
    "从业人员发现事故隐患或者其他不安全因素，应当立即向现场安全生产管理人员或者本单位负责人报告")
    [.worker, .hazard, .otherRisk, .immediateDuty, .siteRecipient, .unitRecipient]

@[legal_model] def reportingMap := reporting.mapAtoms
  [("从业人员", .worker), ("发现事故隐患", .hazard), ("或者其他不安全因素", .otherRisk),
   ("应当立即向", .immediateDuty), ("现场安全生产管理人员", .siteRecipient),
   ("或者本单位负责人报告", .unitRecipient)]

@[norm_projection] def reportingProjection :=
  reportingMap.statement .duty "从业人员"
    (prerequisites := ["发现事故隐患或者其他不安全因素"]) (proceduralTiming := some "立即")
    (decode := fun text => reportingMap.decodeChain
      ["从业人员", "发现事故隐患", "或者其他不安全因素", "应当立即向", "现场安全生产管理人员"]
      ("从业人员发现事故隐患或者其他不安全因素应当" ++ text))
    (variants := [(fun _ => "立即向现场安全生产管理人员报告", none),
                  (fun _ => "向现场安全生产管理人员或者本单位负责人报告", none)])

/-- 按同一事项和同一接报人取证。报告性质取决于报告人身份和报告事项，
不包含是否立即报告。处理行动和及时性均指此人接报后对该事项的处理。 -/
@[legal_model] structure ReceiptFacts where
  coveredReport : FactStatus
  received : FactStatus
  acted : FactStatus
  timely : FactStatus

/-- 第59条后段。逐人核对同一报告。输出为义务触发、触发且及时处理。
第二项为否只排除合取。不得单凭此项认定失职。 -/
@[legal_model] def handling :
    LegalModel (ReceiptFacts → FactStatus × FactStatus) :=
  LegalModel.literal (.inEdition ⟨"cn_06_016", "2021-06-10"⟩ 59 "1" "接到报告的人员应当及时予以处理。")
    "接到本条报告的人应及时处理。报告人是否立即报告不决定接报人义务。"
    "发出不推定收到。按人核实接报后对所报事项的处理，不另设固定时限。"
    (fun facts =>
      let duty := facts.coveredReport.and facts.received
      (duty, duty.and (facts.acted.and facts.timely)))
    (supporting := [⟨reporting.reading.source, .relatedProvision, "同一条前段所指的隐患或其他不安全因素报告。"⟩])
    (externalFacts := ["是否属于本条报告、该人实际收到、就该事项采取处理行动、处理是否及时。"])

@[legal_model] def receipt : LegalModel (List Element) :=
  handling.withExpected [.actualRecipient, .timelyDuty]

@[legal_model] def receiptMap := receipt.mapAtoms
  [("接到报告的人员", .actualRecipient), ("应当及时予以处理", .timelyDuty)]

@[norm_projection] def receiptProjection :=
  receiptMap.statement .duty "接到报告的人员" (proceduralTiming := some "及时")
    (decode := fun text => receiptMap.decodeChain ["接到报告的人员"] ("接到报告的人员应当" ++ text))
    (variants := [(fun _ => "予以处理", none)])

/-- 两项权利的顺序和所有事实状态。无可行措施时是否满足要求仍需外部认定。 -/
theorem rights_status (w d p : FactStatus) :
    (rights.expected.drop 2).zip
        [(escape.expected w d p).1, (escape.expected w d p).2] =
      [(.stopRight, if w = .established then d else .undetermined),
       (.conditionalExitRight, if w = .established then d.and p else .undetermined)] := by
  rw [escape_status]
  cases w <;> cases d <;> cases p <;> decide

/-- 两个受保护事由择一。关系或实际行为未确认时，不能从两项不利后果推定其原因。 -/
theorem reprisal_status (relation danger : FactStatus) (r : Reprisal) :
    prohibitions.expected =
      [.unitProhibition, .emergencyStopCause, .emergencyExitCause, .benefitLoss, .lossOfContract] ∧
    protection.expected relation danger r =
      if relation = .established ∧ (r.stopped = .established ∨ r.evacuated = .established) then
        (danger.and r.cutBecause, danger.and r.dismissedBecause)
      else (.undetermined, .undetermined) := by
  refine ⟨rfl, ?_⟩
  simp [protection, FactStatus.or_eq_established_iff]

/-- 两类发现事实和两个报告去向各自择一，保留另一途径待核时的三态。 -/
theorem reporting_status (w h o s b : FactStatus) :
    let discovery := FactStatus.any (reporting.expected.filterMap fun
      | .hazard => some h
      | .otherRisk => some o
      | _ => none)
    let prompt := FactStatus.any (reporting.expected.filterMap fun
      | .siteRecipient => some s
      | .unitRecipient => some b
      | _ => none)
    workerReport.expected w h o s b =
      match w with
      | .established => (discovery, .all [discovery, prompt])
      | _ => (.undetermined, .undetermined) :=
  worker_report_status w h o s b

/-- 报告性质和实际收到共同决定义务。即使触发待核，明确未处理仍能排除触发且履行。 -/
theorem handling_status (f : ReceiptFacts) :
    receipt.expected = [.actualRecipient, .timelyDuty] ∧
    handling.expected f =
      (.all [f.coveredReport, f.received], .all [f.coveredReport, f.received, f.acted, f.timely]) := by
  refine ⟨rfl, ?_⟩
  have assoc (x y z : FactStatus) : (x.and y).and z = x.and (y.and z) := by
    cases x <;> cases y <;> cases z <;> decide
  simp [handling, LegalModel.literal, FactStatus.all, FactStatus.and_established, assoc]

/-- 只向现场安全生产管理人员报告。即使迟报，实际接报者仍须及时处理。
反之，立即报告已证实而该人是否接报不明时，处理义务仍待核。 -/
theorem report_and_receipt (immediate received acted timely : FactStatus) :
    workerReport.expected .established .undetermined .established immediate .negated =
      (.established, immediate) ∧
    handling.expected ⟨.established, received, acted, timely⟩ = (received, .all [received, acted, timely]) := by
  constructor
  · cases immediate <;> decide
  · cases received <;> cases acted <;> cases timely <;> decide

end CnLaw.Semantics.Social.WorkplaceSafety.HazardResponseDuties
