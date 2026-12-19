import CnLaw.Semantics.Economic.Tourism.ScenicEntry

/-!
# 《中华人民共和国旅游法》住宿中断、事前防护与应急救助
2018-10-26 第二次修正并施行。第75、78–82条选段。
https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202105/t20210526_924763.html

每次核同一事件、主体和服务关系。各函数按条文所指主体分别使用，主体资格由调用方核定，
无法核定主体时不作判断。否定只排除所查条件，不推定免责。
-/
namespace CnLaw.Semantics.Tourism.SafetyResponse
open CnLaw CnLaw.Organization

/-- 两项均指致使不能提供服务的原因，不能只看是否发生过相应事件。 -/
@[legal_model, legal_non_action] inductive Cause where
  | forceMajeure | publicInterestMeasure
  deriving DecidableEq

@[legal_model] def exceptions :
    LegalModel (List Cause) :=
  ⟨{ source := ScenicEntry.family.source .v2018 75 "1"
       "但由于不可抗力、政府因公共利益需要采取措施造成不能提供服务的，住宿经营者应当协助安排旅游者住宿。"
     methods := [.literal]
     conclusion := "两种原因分别核定，任一足以进入协助分支。"
     scopeNote := "限住宿服务不能提供。"
     externalFacts := ["因果关系另查。"] },
   [.forceMajeure, .publicInterestMeasure]⟩

@[legal_model] def causeMap : LegalModel.EnumerationMapping exceptions where
  entries := [("不可抗力", [.forceMajeure]), ("政府因公共利益需要采取措施", [.publicInterestMeasure])]

/-- 已发生未按约供宿。依次输出不低于原标准的替代住宿及承担因此增加费用的一般规则、
协助安排住宿的但书是否适用。 -/
@[legal_model] def lodging :
    LegalModel ((Cause → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 75 "1"
       "住宿经营者未能按照旅游服务合同提供服务的，应当为旅游者提供不低于原定标准的住宿服务，因此增加的费用由住宿经营者承担；但由于不可抗力、政府因公共利益需要采取措施造成不能提供服务的，住宿经营者应当协助安排旅游者住宿。"
     methods := [.literal]
     conclusion := "但书改按协助安排处理。两因均排除才适用一般规则。"
     scopeNote := "限团队旅游者与住宿经营者已核实的合同履行失败，不外推散客或其他责任。"
     externalFacts := ["分别核定两因是否导致不能提供服务。"] },
   fun cause =>
     let special := (cause .forceMajeure).or (cause .publicInterestMeasure)
     (special.not, special)⟩

theorem tourism_lodging_routes (c : Cause → FactStatus) :
    lodging.expected c =
      if c .forceMajeure = .established ∨ c .publicInterestMeasure = .established then
        (.negated, .established)
      else if c .forceMajeure = .negated ∧ c .publicInterestMeasure = .negated then
        (.established, .negated)
      else (.undetermined, .undetermined) := by
  change ((c .forceMajeure |>.or (c .publicInterestMeasure)).not,
    (c .forceMajeure).or (c .publicInterestMeasure)) = _
  cases c .forceMajeure <;> cases c .publicInterestMeasure <;> decide

@[legal_model] def interruption :
    LegalModel (FactStatus → (Cause → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := lodging.reading.source
     methods := [.literal]
     conclusion := "先核未按约供宿。明确按约供宿却又确认例外原因致不能供宿时，两项结论均待核。"
     scopeNote := "仅核团队旅游者与住宿经营者。未查明履行状态时先核实，不由原因代填。"
     externalFacts := ["未按约供宿及两项原因。"] },
   fun failed cause =>
     let duties := lodging.expected cause
     if failed = .established then duties
     else if failed = .negated ∧ duties.2 ≠ .established then (.negated, .negated)
     else (.undetermined, .undetermined)⟩

theorem tourism_interruption_evidence (c : Cause → FactStatus) :
    interruption.expected .established c = lodging.expected c ∧
    interruption.expected .undetermined c = (.undetermined, .undetermined) ∧
    interruption.expected .negated c =
      (if c .forceMajeure = .established ∨ c .publicInterestMeasure = .established
       then (.undetermined, .undetermined) else (.negated, .negated)) := by
  simp only [interruption, tourism_lodging_routes]
  cases c .forceMajeure <;> cases c .publicInterestMeasure <;> decide

@[legal_model] def returnPoint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 78 "2"
       "突发事件发生后，当地人民政府及其有关部门和机构应当采取措施开展救援，并协助旅游者返回出发地或者旅游者指定的合理地点。"
     methods := [.literal]
     conclusion := "出发地独立满足地点条件。其他地点须兼具旅游者指定和合理性。"
     scopeNote := "只查当地法定救援主体协助返回的候选地点，事件触发另核。"
     externalFacts := ["是否出发地、旅游者是否指定、地点是否合理。"] },
   fun origin chosen reasonable => origin.or (chosen.and reasonable)⟩

theorem tourism_return_point_states (o c r : FactStatus) :
    (returnPoint.expected o c r = .established ↔
      o = .established ∨ c = .established ∧ r = .established) ∧
    (returnPoint.expected o c r = .negated ↔
      o = .negated ∧ (c = .negated ∨ r = .negated)) := by
  cases o <;> cases c <;> cases r <;> decide

@[legal_model] def localResponse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := returnPoint.reading.source
     methods := [.literal]
     conclusion := "突发事件发生即须开展救援，协助返回的具体地点再查地点条件。"
     scopeNote := "限当地人民政府及其有关部门和机构，不据此决定多个地点的优先次序。"
     externalFacts := ["突发事件是否已发生及候选地点三项事实。"] },
   fun event origin chosen reasonable =>
     (event, event.and (returnPoint.expected origin chosen reasonable))⟩

theorem tourism_local_response (e o c r : FactStatus) :
    localResponse.expected e o c r =
      (e, if e = .negated ∨ (o = .negated ∧ (c = .negated ∨ r = .negated)) then .negated
          else if e = .established ∧ (o = .established ∨ c = .established ∧ r = .established)
          then .established else .undetermined) := by
  cases e <;> cases o <;> cases c <;> cases r <;> decide

@[legal_model] def training :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 79 "2"
       "旅游经营者应当对直接为旅游者提供服务的从业人员开展经常性应急救助技能培训"
     methods := [.literal]
     conclusion := "核查直接服务人员中尚未得到经常性应急救助技能培训者。"
     scopeNote := "仅核旅游经营者的这项培训缺口，不以单次培训推定经常性。"
     externalFacts := ["是否直接服务旅游者、是否已开展所要求的经常性培训。"] },
   fun direct trained => direct.and trained.not⟩

theorem tourism_training_states (d t : FactStatus) :
    (training.expected d t = .established ↔
      d = .established ∧ t = .negated) ∧
    (training.expected d t = .negated ↔
      d = .negated ∨ t = .established) := by
  cases d <;> cases t <;> decide

/-- 每项对应一个完整法定事项类别，第五项内仍需核定其他危险。 -/
@[legal_model, legal_non_action] inductive Matter where
  | use | precautions | closed | unsuitable | otherRisk
  deriving DecidableEq

@[legal_model] def matters :
    LegalModel (List Matter) :=
  ⟨{ source := ScenicEntry.family.source .v2018 80 "1"
       "旅游经营者应当就旅游活动中的下列事项，以明示的方式事先向旅游者作出说明或者警示："
     supporting := [
       ⟨ScenicEntry.family.source .v2018 80 "1.1" "（一）正确使用相关设施、设备的方法；", .relatedProvision, "第1项。"⟩,
       ⟨ScenicEntry.family.source .v2018 80 "1.2" "（二）必要的安全防范和应急措施；", .relatedProvision, "第2项。"⟩,
       ⟨ScenicEntry.family.source .v2018 80 "1.3" "（三）未向旅游者开放的经营、服务场所和设施、设备；", .relatedProvision, "第3项。"⟩,
       ⟨ScenicEntry.family.source .v2018 80 "1.4" "（四）不适宜参加相关活动的群体；", .relatedProvision, "第4项。"⟩,
       ⟨ScenicEntry.family.source .v2018 80 "1.5" "（五）可能危及旅游者人身、财产安全的其他情形。", .relatedProvision, "第5项。"⟩]
     methods := [.literal]
     conclusion := "逐项确定说明或警示的对象，保留第五项兜底。"
     scopeNote := "按事项分类，不断言每次活动都存在全部风险。"
     externalFacts := ["活动中具体事项及可能危险。"] },
   [.use, .precautions, .closed, .unsuitable, .otherRisk]⟩

@[legal_model] def matterMap : LegalModel.EnumerationMapping matters where
  entries := [
    ("正确使用相关设施、设备的方法", [.use]),
    ("必要的安全防范和应急措施", [.precautions]),
    ("未向旅游者开放的经营、服务场所和设施、设备", [.closed]),
    ("不适宜参加相关活动的群体", [.unsuitable]),
    ("可能危及旅游者人身、财产安全的其他情形", [.otherRisk])]

@[legal_model] def notice :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := matters.reading.source
     supporting := matters.reading.supporting
     methods := [.literal]
     conclusion := "说明、警示任一路径做到事先且明示即可，不能跨两次行为拼接条件。"
     scopeNote := "逐项核经营者向旅游者所作说明和警示。每路各查一次候选行为。"
     externalFacts := ["说明是否事先、是否明示，警示是否事先、是否明示。未作该行为时该路两项均否。"] },
   fun early clear prior explicit => (early.and clear).or (prior.and explicit)⟩

theorem tourism_notice_states (e c p x : FactStatus) :
    (notice.expected e c p x = .established ↔
      (e = .established ∧ c = .established) ∨ (p = .established ∧ x = .established)) ∧
    (notice.expected e c p x = .negated ↔
      (e = .negated ∨ c = .negated) ∧ (p = .negated ∨ x = .negated)) := by
  cases e <;> cases c <;> cases p <;> cases x <;> decide

/-- 对每个类别，输入是否存在适用事项及该类所有适用事项的通知是否合格。 -/
@[legal_model] def omissions :
    LegalModel ((Matter → FactStatus) → (Matter → FactStatus) → List (Matter × FactStatus)) :=
  ⟨{ source := matters.reading.source
     supporting := matters.reading.supporting
     methods := [.literal]
     conclusion := "只有存在事项且通知不合格才确定有缺漏。"
     scopeNote := "按类别输出缺漏，通知合格性可逐事项按说明与警示两路核定。"
     externalFacts := ["各类适用性及通知核查结果。"] },
   fun applies adequate =>
     matters.expected.map fun m => (m, (applies m).and (adequate m).not)⟩

theorem tourism_notice_categories (a q : Matter → FactStatus) (m : Matter) :
    (m, (a m).and (q m).not) ∈ omissions.expected a q ∧
    (∀ v, (m, v) ∈ omissions.expected a q →
      (v = .established ↔ a m = .established ∧ q m = .negated) ∧
      (v = .negated ↔ a m = .negated ∨ q m = .established)) := by
  have h : ∀ x y : FactStatus,
      (x.and y.not = .established ↔ x = .established ∧ y = .negated) ∧
      (x.and y.not = .negated ↔ x = .negated ∨ y = .established) := by
    intro x y
    cases x <;> cases y <;> decide
  cases m <;> simp [omissions, matters, h]

@[legal_model] def response :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 81 "1"
       "突发事件或者旅游安全事故发生后，旅游经营者应当立即采取必要的救助和处置措施，依法履行报告义务，并对旅游者作出妥善安排。"
     methods := [.literal]
     conclusion := "任一事件发生即触发立即采取必要救助和处置措施、依法报告并妥善安排的义务。"
     scopeNote := "核旅游经营者的共同触发条件，报告依其他规定办理，不将立即扩及全部后果。"
     externalFacts := ["突发事件、旅游安全事故是否已发生。"] },
   fun event accident => event.or accident⟩

theorem tourism_response_states (e a : FactStatus) :
    (response.expected e a = .established ↔
      e = .established ∨ a = .established) ∧
    (response.expected e a = .negated ↔
      e = .negated ∧ a = .negated) := by
  cases e <;> cases a <;> decide

/-- 单有旅游安全事故的证据不替代当地救援条款中的突发事件核定。 -/
theorem tourism_accident_without_classification (o c r : FactStatus) :
    response.expected .undetermined .established = .established ∧
    (localResponse.expected .undetermined o c r).1 = .undetermined := by
  exact ⟨rfl, rfl⟩

@[legal_model] def overseas :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 82 "2"
       "中国出境旅游者在境外陷于困境时，有权请求我国驻当地机构在其职责范围内给予协助和保护。"
     methods := [.literal]
     conclusion := "中国出境旅游者在境外陷困即可请求，具体协助保护事项还须在职责内。"
     scopeNote := "限我国驻当地机构，不断言已实际获得救助。"
     externalFacts := ["中国出境旅游者身份、境外陷困、所请事项是否属职责范围。"] },
   fun outbound distress withinDuty =>
     let standing := outbound.and distress
     (standing, standing.and withinDuty)⟩

theorem tourism_overseas_scope (o d w : FactStatus) :
    overseas.expected o d w =
      (if o = .negated ∨ d = .negated then .negated
       else if o = .established ∧ d = .established then .established else .undetermined,
       if o = .negated ∨ d = .negated ∨ w = .negated then .negated
       else if o = .established ∧ d = .established ∧ w = .established then .established
       else .undetermined) := by
  cases o <;> cases d <;> cases w <;> decide

@[legal_model] def personalCost :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ScenicEntry.family.source .v2018 82 "3"
       "旅游者接受相关组织或者机构的救助后，应当支付应由个人承担的费用。"
     methods := [.literal]
     conclusion := "按费用项目核验，实际接受救助和应由个人承担缺一不可。"
     scopeNote := "限旅游者接受相关组织或者机构救助的费用，不推定承担全部费用。"
     externalFacts := ["是否已接受救助、该项费用是否归个人负担。"] },
   fun received personal => received.and personal⟩

theorem tourism_personal_cost_states (r p : FactStatus) :
    (personalCost.expected r p = .established ↔
      r = .established ∧ p = .established) ∧
    (personalCost.expected r p = .negated ↔
      r = .negated ∨ p = .negated) := by
  cases r <;> cases p <;> decide

theorem tourism_request_before_rescue (w p : FactStatus) :
    (overseas.expected .established .established w).1 = .established ∧
    personalCost.expected .negated p = .negated := by
  exact ⟨rfl, rfl⟩

/-- 依原文顺序锁定主引及各自的全部辅引。 -/
example :
    let key := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    let readings := [exceptions.reading,
      lodging.reading,
      interruption.reading,
      returnPoint.reading,
      localResponse.reading,
      training.reading,
      matters.reading,
      notice.reading,
      omissions.reading,
      response.reading,
      overseas.reading,
      personalCost.reading]
    readings.map (fun r => (key r.source, r.supporting.map (fun e => key e.source))) =
      [((75,"1"), []),
       ((75,"1"), []),
       ((75,"1"), []),
       ((78,"2"), []),
       ((78,"2"), []),
       ((79,"2"), []),
       ((80,"1"), [(80,"1.1"), (80,"1.2"), (80,"1.3"), (80,"1.4"), (80,"1.5")]),
       ((80,"1"), [(80,"1.1"), (80,"1.2"), (80,"1.3"), (80,"1.4"), (80,"1.5")]),
       ((80,"1"), [(80,"1.1"), (80,"1.2"), (80,"1.3"), (80,"1.4"), (80,"1.5")]),
       ((81,"1"), []),
       ((82,"2"), []),
       ((82,"3"), [])] := by
  rfl

end CnLaw.Semantics.Tourism.SafetyResponse
