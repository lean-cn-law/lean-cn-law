import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 军人保险监督检查与举报、投诉
《中华人民共和国军人保险法》第42、44条。2012-04-27 通过，2012-07-01 施行。2026-12-31 核对。
https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html
https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/201204/t20120401_444444.html

同一次检查、同一件可分清职责的举报或投诉逐一评估。对同一机关可以同时检查职责内依法处理和及时处理、不得推诿。主体资格、职权范围与时间评价由外部核实。
-/

namespace CnLaw.Semantics.Social.MilitaryInsurance.InspectionAndComplaints
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive SupervisionRule where
  | oversight
  | inspectionTrigger
  | cooperation
  | obstruction
  | report
  | within
  | outside
  | prompt
  | noEvasion
  deriving Repr, DecidableEq

@[legal_model] def oversightClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 42) "1"
       "军队后勤（联勤）机关、地方社会保险行政部门，应当对单位和个人遵守本法的情况进行监督检查。"
     methods := [.literal]
     conclusion := "军队后勤（联勤）机关和地方社会保险行政部门监督检查单位、个人守法情况。"
     scopeNote := "区分监督检查与前一条所列的基金收支和管理监督。" },
    [.oversight]⟩

@[legal_model] def oversightMapping : LegalModel.EnumerationMapping oversightClause :=
  oversightClause.mapSingleExplicit
    "军队后勤（联勤）机关、地方社会保险行政部门，应当对单位和个人遵守本法的情况进行监督检查" [.oversight]

@[norm_projection] def oversightProjection :
    LegalModel.EnumerationProjection oversightClause :=
  oversightMapping.statement .authority "军队后勤（联勤）机关、地方社会保险行政部门"
    (decode := oversightMapping.decodeExact
      "对单位和个人遵守本法的情况进行监督检查"
      "军队后勤（联勤）机关、地方社会保险行政部门，应当对单位和个人遵守本法的情况进行监督检查")
    (wrongActors := ["保险咨询服务商"])

@[legal_model] def inspectionTriggerClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 42) "2"
       "军队后勤（联勤）机关、地方社会保险行政部门实施监督检查时"
     methods := [.literal]
     conclusion := "只有在本条所列机关实施监督检查时，才适用本款对受检者的要求。"
     scopeNote := "本段作为两条检查记录共有的条件核实，不另拟独立的检查行为。" },
    [.inspectionTrigger]⟩

@[legal_model] def inspectionTriggerMapping : LegalModel.EnumerationMapping inspectionTriggerClause :=
  inspectionTriggerClause.mapSingleExplicit
    "军队后勤（联勤）机关、地方社会保险行政部门实施监督检查时" [.inspectionTrigger]

@[legal_model] def cooperationClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 42) "2"
       "被检查单位和个人应当如实提供与军人保险有关的资料"
     methods := [.literal]
     conclusion := "受检对象应如实提供军人保险相关资料。"
     scopeNote := "资料范围以本次依法检查所及为限，不扩大到无关资料。" },
    [.cooperation]⟩

@[legal_model] def cooperationMapping : LegalModel.EnumerationMapping cooperationClause :=
  cooperationClause.mapSingleExplicit
    "被检查单位和个人应当如实提供与军人保险有关的资料" [.cooperation]

@[norm_projection] def cooperationProjection :
    LegalModel.EnumerationProjection cooperationClause :=
  cooperationMapping.statement .duty "被检查单位和个人"
    (decode := cooperationMapping.decodeExact
      "如实提供与军人保险有关的资料"
      "被检查单位和个人应当如实提供与军人保险有关的资料")
    (prerequisites := ["军队后勤（联勤）机关、地方社会保险行政部门实施监督检查时"])
    (wrongActors := ["未被检查的旁观者"])

@[legal_model] def obstructionClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 42) "2"
       "不得拒绝检查或者谎报、瞒报。"
     methods := [.literal]
     conclusion := "拒绝检查、谎报和瞒报各自受禁止。"
     scopeNote := "未能如实提供资料不自动认定为故意谎报或瞒报。" },
    [.obstruction]⟩

@[legal_model] def obstructionMapping : LegalModel.EnumerationMapping obstructionClause :=
  obstructionClause.mapSingleExplicit
    "不得拒绝检查或者谎报、瞒报" [.obstruction]

@[norm_projection] def obstructionProjection :
    LegalModel.EnumerationProjection obstructionClause :=
  obstructionMapping.statement .prohibition "被检查单位和个人"
    (decode := obstructionMapping.decodeExact
      "拒绝检查或者谎报、瞒报"
      "不得拒绝检查或者谎报、瞒报")
    (prerequisites := ["军队后勤（联勤）机关、地方社会保险行政部门实施监督检查时"])
    (wrongActors := ["未被检查的旁观者"])

@[legal_model] def reportClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "1"
       "任何单位或者个人有权对违反本法规定的行为进行举报、投诉。"
     methods := [.literal]
     conclusion := "单位或者个人均可就违反本法的行为举报、投诉。"
     scopeNote := "只说明法定权利范围，不能以举报人未先证明违法为由推导拒收。" },
    [.report]⟩

@[legal_model] def reportMapping : LegalModel.EnumerationMapping reportClause :=
  reportClause.mapSingleExplicit
    "任何单位或者个人有权对违反本法规定的行为进行举报、投诉" [.report]

@[norm_projection] def reportProjection :
    LegalModel.EnumerationProjection reportClause :=
  reportMapping.statement .right "任何单位或者个人"
    (decode := reportMapping.decodeExact
      "对违反本法规定的行为进行举报、投诉"
      "任何单位或者个人有权对违反本法规定的行为进行举报、投诉")
    (wrongActors := ["自动分发系统"])

@[legal_model] def withinClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "2"
       "军队和地方有关部门、机构对属于职责范围内的举报、投诉，应当依法处理"
     methods := [.literal]
     conclusion := "军队和地方有关部门、机构依法处理职责内的举报、投诉。"
     scopeNote := "由本件事项是否属其职责决定，不能据收到材料本身推定。" },
    [.within]⟩

@[legal_model] def withinMapping : LegalModel.EnumerationMapping withinClause :=
  withinClause.mapSingleExplicit
    "军队和地方有关部门、机构对属于职责范围内的举报、投诉，应当依法处理" [.within]

@[norm_projection] def withinProjection :
    LegalModel.EnumerationProjection withinClause :=
  withinMapping.statement .duty "军队和地方有关部门、机构"
    (decode := withinMapping.decodeExact
      "对属于职责范围内的举报、投诉依法处理"
      "军队和地方有关部门、机构对属于职责范围内的举报、投诉，应当依法处理")
    (prerequisites := ["举报、投诉属于本部门、本机构职责范围"])
    (wrongActors := ["举报人"])

@[legal_model] def outsideClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "2"
       "对不属于本部门、本机构职责范围的，应当书面通知并移交有权处理的部门、机构处理。"
     methods := [.literal]
     conclusion := "职责外事项应书面通知，并移交有权处理的部门、机构。"
     scopeNote := "通知和移交均需核实，条文没有列明书面通知的对象。" },
    [.outside]⟩

@[legal_model] def outsideMapping : LegalModel.EnumerationMapping outsideClause :=
  outsideClause.mapSingleExplicit
    "对不属于本部门、本机构职责范围的，应当书面通知并移交有权处理的部门、机构处理" [.outside]

@[norm_projection] def outsideProjection :
    LegalModel.EnumerationProjection outsideClause :=
  outsideMapping.statement .procedure "军队和地方有关部门、机构"
    (decode := outsideMapping.decodeExact
      "书面通知并移交有权处理的部门、机构处理"
      "对不属于本部门、本机构职责范围的，应当书面通知并移交有权处理的部门、机构处理")
    (prerequisites := ["举报、投诉不属于本部门、本机构职责范围"])
    (wrongActors := ["举报人"])

@[legal_model] def promptClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "2"
       "有权处理的部门、机构应当及时处理"
     methods := [.literal]
     conclusion := "有权处理者应当及时处理。"
     scopeNote := "及时性结合实际情况查明，条文没有规定固定天数。" },
    [.prompt]⟩

@[legal_model] def promptMapping : LegalModel.EnumerationMapping promptClause :=
  promptClause.mapSingleExplicit
    "有权处理的部门、机构应当及时处理" [.prompt]

@[norm_projection] def promptProjection :
    LegalModel.EnumerationProjection promptClause :=
  promptMapping.statement .duty "有权处理的部门、机构"
    (decode := promptMapping.decodeExact
      "及时处理举报、投诉"
      "有权处理的部门、机构应当及时处理")
    (proceduralTiming := some "及时")
    (wrongActors := ["材料递送人"])

@[legal_model] def noEvasionClause : LegalModel (List SupervisionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "2"
       "不得推诿。"
     methods := [.literal]
     conclusion := "有权处理的部门、机构不得推诿。"
     scopeNote := "本项为及时处理以外的独立约束。全国库本款没有单列这一禁止记录，按原文核实。" },
    [.noEvasion]⟩

@[legal_model] def noEvasionMapping : LegalModel.EnumerationMapping noEvasionClause :=
  noEvasionClause.mapSingleExplicit
    "不得推诿" [.noEvasion]

example :
    [oversightClause.expected, inspectionTriggerClause.expected, cooperationClause.expected,
     obstructionClause.expected, reportClause.expected, withinClause.expected,
     outsideClause.expected, promptClause.expected, noEvasionClause.expected].flatten =
    [.oversight, .inspectionTrigger, .cooperation, .obstruction, .report,
     .within, .outside, .prompt, .noEvasion] := rfl

/-! ## 对守法情况的监督与受检一方的行为分开核查 -/

@[legal_model] structure Supervision where
  militaryLogistics : FactStatus
  localAdministration : FactStatus
  taskDue : FactStatus
  examinedCompliance : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supervisionGap : LegalModel (Supervision → FactStatus) :=
  ⟨{ source := oversightClause.reading.source
     methods := [.literal]
     conclusion := "对确定应开展的守法检查，所查监督主体未履行检查职责。"
     scopeNote := "两类主体分别核对。核验当次任务是否应开展，不推定必须联合检查或固定检查频率。"
     externalFacts := ["军队后勤（联勤）机关或地方社会保险行政部门的身份，所查任务是否属于该主体当期职责。",
       "是否已经对单位或者个人遵守本法的情况开展监督检查。"] },
    fun s => ((s.militaryLogistics.or s.localAdministration).and s.taskDue).and
      s.examinedCompliance.not⟩

theorem supervision_gap_iff (s : Supervision) :
    supervisionGap.expected s = .established ↔
      ((s.militaryLogistics = .established ∨ s.localAdministration = .established) ∧ s.taskDue = .established) ∧
      s.examinedCompliance = .negated := by
  simp only [supervisionGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem supervision_gap_excluded (s : Supervision) :
    supervisionGap.expected s = .negated ↔
      ((s.militaryLogistics = .negated ∧ s.localAdministration = .negated) ∨ s.taskDue = .negated) ∨
      s.examinedCompliance = .established := by
  simp only [supervisionGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

@[legal_model] structure Inspection where
  statutoryInspection : FactStatus
  inspectedParty : FactStatus
  materialDue : FactStatus
  providedTruthfully : FactStatus
  refusal : FactStatus
  falseReport : FactStatus
  concealment : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def cooperationGap : LegalModel (Inspection → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 42) "2"
       "军队后勤（联勤）机关、地方社会保险行政部门实施监督检查时，被检查单位和个人应当如实提供与军人保险有关的资料，不得拒绝检查或者谎报、瞒报。"
     methods := [.literal]
     conclusion := "受检者未如实提供应提供的资料，或有拒检、谎报、瞒报行为。"
     scopeNote := "相关资料的提供义务单独核查。禁止拒检、谎报、瞒报不以已有资料请求为额外条件。"
     externalFacts := ["法定机关依本条实施检查，本次被查的单位或个人。",
       "本次检查中是否有应提供的军人保险相关资料，有无如实提供。",
       "分别查证拒绝检查、谎报、瞒报。"] },
    fun i => (i.statutoryInspection.and i.inspectedParty).and
      ((i.materialDue.and i.providedTruthfully.not).or
        (i.refusal.or (i.falseReport.or i.concealment)))⟩

theorem cooperation_gap_iff (i : Inspection) :
    cooperationGap.expected i = .established ↔
      (i.statutoryInspection = .established ∧ i.inspectedParty = .established) ∧
      ((i.materialDue = .established ∧ i.providedTruthfully = .negated) ∨
        (i.refusal = .established ∨ (i.falseReport = .established ∨ i.concealment = .established))) := by
  simp only [cooperationGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem cooperation_gap_excluded (i : Inspection) :
    cooperationGap.expected i = .negated ↔
      (i.statutoryInspection = .negated ∨ i.inspectedParty = .negated) ∨
      ((i.materialDue = .negated ∨ i.providedTruthfully = .established) ∧
        (i.refusal = .negated ∧ (i.falseReport = .negated ∧ i.concealment = .negated))) := by
  simp only [cooperationGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem no_material_does_not_excuse_refusal :
    let i : Inspection :=
      ⟨.established, .established, .negated, .undetermined, .negated, .negated, .negated⟩
    cooperationGap.expected i = .negated ∧
    cooperationGap.expected { i with refusal := .established } = .established ∧
    cooperationGap.expected { i with concealment := .established } = .established ∧
    cooperationGap.expected { i with materialDue := .established } = .undetermined ∧
    cooperationGap.expected
      { i with materialDue := .established, providedTruthfully := .negated } = .established ∧
    cooperationGap.expected
      { i with inspectedParty := .negated, falseReport := .established } = .negated := by decide

theorem inspection_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_021", "2012-04-27", ArticleId.ordinary 42, p⟩
    [oversightClause.reading, inspectionTriggerClause.reading, cooperationClause.reading,
      obstructionClause.reading, cooperationGap.reading].map (·.source.provision) =
      [ref "1", ref "2", ref "2", ref "2", ref "2"] ∧
    cooperationProjection.prerequisites = [inspectionTriggerClause.quotation] ∧
    obstructionProjection.prerequisites = [inspectionTriggerClause.quotation] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 举报投诉权、收件方分流、有权处理机关的独立要求 -/

@[legal_model] structure Complainant where
  unit : FactStatus
  individual : FactStatus
  breachOfAct : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def reportingRight : LegalModel (Complainant → FactStatus) :=
  ⟨{ source := reportClause.reading.source
     methods := [.literal]
     conclusion := "单位或个人就违反本法规定的行为享有举报、投诉权。"
     scopeNote := "只界定本款明示的权利范围。未查清违法不表示可以拒收，也不要求举报人先证明自身权益受损。"
     externalFacts := ["提出者是单位还是个人，所指行为是否违反本法规定。"] },
    fun c => (c.unit.or c.individual).and c.breachOfAct⟩

theorem reporting_right_iff (c : Complainant) :
    reportingRight.expected c = .established ↔
      (c.unit = .established ∨ c.individual = .established) ∧ c.breachOfAct = .established := by
  simp only [reportingRight, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem reporting_right_excluded (c : Complainant) :
    reportingRight.expected c = .negated ↔
      (c.unit = .negated ∧ c.individual = .negated) ∨ c.breachOfAct = .negated := by
  simp only [reportingRight, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Receipt where
  relevantOffice : FactStatus
  receivedMatter : FactStatus
  withinRemit : FactStatus
  lawfulHandling : FactStatus
  writtenNotice : FactStatus
  sentToCompetent : FactStatus
  deriving Repr, DecidableEq

/-- 第三个分支覆盖职责归属待核而两条路径都未完成的情况。 -/
@[legal_model] def routingGap : LegalModel (Receipt → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "2"
       "军队和地方有关部门、机构对属于职责范围内的举报、投诉，应当依法处理；对不属于本部门、本机构职责范围的，应当书面通知并移交有权处理的部门、机构处理。"
     methods := [.literal]
     conclusion := "收件方未按职责依法处理，或者未完成职责外事项的书面通知和移交。"
     scopeNote := "同一可分事项只取一种职权归属。两条路径均有缺口时可以确定总缺口，仍不能断定缺的是哪项法定义务。"
     externalFacts := ["所查主体为军队或地方有关部门、机构，已收到本法所涉举报或投诉。",
       "本件按职责可分的事项是否在其职责范围内，是否已经依法处理。",
       "是否书面通知，是否实际移交有权处理的部门、机构。"] },
    fun r => (r.relevantOffice.and r.receivedMatter).and
      (((r.withinRemit.and r.lawfulHandling.not).or
        (r.withinRemit.not.and (r.writtenNotice.and r.sentToCompetent).not)).or
        (r.lawfulHandling.not.and (r.writtenNotice.and r.sentToCompetent).not))⟩

theorem routing_gap_iff (r : Receipt) :
    routingGap.expected r = .established ↔
      (r.relevantOffice = .established ∧ r.receivedMatter = .established) ∧
      (((r.withinRemit = .established ∧ r.lawfulHandling = .negated) ∨
        (r.withinRemit = .negated ∧ (r.writtenNotice = .negated ∨ r.sentToCompetent = .negated))) ∨
        (r.lawfulHandling = .negated ∧ (r.writtenNotice = .negated ∨ r.sentToCompetent = .negated))) := by
  simp only [routingGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem routing_gap_excluded (r : Receipt) :
    routingGap.expected r = .negated ↔
      (r.relevantOffice = .negated ∨ r.receivedMatter = .negated) ∨
      (((r.withinRemit = .negated ∨ r.lawfulHandling = .established) ∧
        (r.withinRemit = .established ∨ (r.writtenNotice = .established ∧ r.sentToCompetent = .established))) ∧
        (r.lawfulHandling = .established ∨ (r.writtenNotice = .established ∧ r.sentToCompetent = .established))) := by
  simp only [routingGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem outside_needs_both_steps (r : Receipt)
    (office : r.relevantOffice = .established) (receipt : r.receivedMatter = .established)
    (outside : r.withinRemit = .negated) :
    routingGap.expected r = .negated ↔
      r.writtenNotice = .established ∧ r.sentToCompetent = .established := by
  rw [routing_gap_excluded]
  simp [office, receipt, outside]
  exact fun notice transfer => Or.inr ⟨notice, transfer⟩

theorem uncertain_remit :
    let r : Receipt := ⟨.established, .established, .undetermined,
      .negated, .established, .negated⟩
    routingGap.expected r = .established ∧
    routingGap.expected { r with sentToCompetent := .established } = .undetermined ∧
    routingGap.expected { r with lawfulHandling := .established } = .undetermined ∧
    routingGap.expected
      { r with lawfulHandling := .established, sentToCompetent := .established } =
      .negated ∧
    routingGap.expected { r with receivedMatter := .undetermined } = .undetermined := by decide

@[legal_model] structure Handling where
  competent : FactStatus
  matterBeforeBody : FactStatus
  timelyHandling : FactStatus
  deflected : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def handlingGap : LegalModel (Handling → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 44) "2"
       "有权处理的部门、机构应当及时处理，不得推诿。"
     methods := [.literal]
     conclusion := "有权处理者未及时处理或有推诿行为。"
     scopeNote := "直接收到和经移交取得的事项都可核查。及时性与推诿分别认定，不设固定天数。"
     externalFacts := ["本部门、机构是否有权处理，相关举报或投诉是否已交到该主体处理。",
       "是否及时处理，是否有推诿行为。"] },
    fun h => (h.competent.and h.matterBeforeBody).and (h.timelyHandling.not.or h.deflected)⟩

theorem handling_gap_iff (h : Handling) :
    handlingGap.expected h = .established ↔
      (h.competent = .established ∧ h.matterBeforeBody = .established) ∧
      (h.timelyHandling = .negated ∨ h.deflected = .established) := by
  simp only [handlingGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem handling_gap_excluded (h : Handling) :
    handlingGap.expected h = .negated ↔
      (h.competent = .negated ∨ h.matterBeforeBody = .negated) ∨
      (h.timelyHandling = .established ∧ h.deflected = .negated) := by
  simp only [handlingGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem transfer_does_not_settle_handling :
    let r : Receipt :=
      ⟨.established, .established, .negated, .negated, .established, .established⟩
    let h : Handling := ⟨.established, .established, .established, .established⟩
    routingGap.expected r = .negated ∧
    routingGap.expected { r with writtenNotice := .negated } = .established ∧
    routingGap.expected { r with sentToCompetent := .negated } = .established ∧
    routingGap.expected { r with withinRemit := .established } = .established ∧
    routingGap.expected
      { r with withinRemit := .established, lawfulHandling := .established,
               writtenNotice := .negated, sentToCompetent := .negated } = .negated ∧
    handlingGap.expected h = .established ∧
    handlingGap.expected { h with deflected := .negated } = .negated ∧
    handlingGap.expected
      { h with timelyHandling := .negated, deflected := .negated } = .established := by decide

theorem complaint_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_021", "2012-04-27", ArticleId.ordinary 44, p⟩
    [reportClause.reading, withinClause.reading, outsideClause.reading, promptClause.reading,
      noEvasionClause.reading, routingGap.reading, handlingGap.reading].map (·.source.provision) =
      [ref "1", ref "2", ref "2", ref "2", ref "2", ref "2", ref "2"] ∧
    handlingGap.quotation = promptClause.quotation ++ "，" ++ noEvasionClause.quotation := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Social.MilitaryInsurance.InspectionAndComplaints
