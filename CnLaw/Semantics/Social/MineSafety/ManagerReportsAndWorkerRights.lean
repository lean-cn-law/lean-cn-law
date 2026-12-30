import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 矿山安全生产责任、定期报告与职工监督权
《中华人民共和国矿山安全法》第20至22条。2009-08-27 修正并施行。2026-12-31 核对。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_a0a7d16765044801bd54f837b5303aa5.html
https://www.lanshan.gov.cn/lanshan/yjgl/200910/090128f415884cd2be447c3df83b4e83.shtml

以本法适用为前提，同一企业、同一报告期间内逐一核实主体和具体事项。缺口被排除可能只是该项不适用。
实施条例第29、31至33条用于识别职责和证据范围。这里不推出行政处罚、事故归责或刑事责任。
-/

namespace CnLaw.Semantics.Social.MineSafety.ManagerReportsAndWorkerRights
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive ParticipationRule where
  | systemDuty
  | managerDuty
  | reportDuty
  | observeDuty
  | workerRight
  deriving Repr, DecidableEq

@[legal_model] def systemDutyClause : LegalModel (List ParticipationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ (ArticleId.ordinary 20) "1"
       "矿山企业必须建立、健全安全生产责任制。"
     methods := [.literal]
     conclusion := "矿山企业应当建立、健全安全生产责任制。"
     scopeNote := "逐个企业核对制度有无和健全情况，不能由矿长作过报告直接推定。" },
    [.systemDuty]⟩

@[legal_model] def systemDutyMapping : LegalModel.EnumerationMapping systemDutyClause :=
  systemDutyClause.mapSingleExplicit
    "矿山企业必须建立、健全安全生产责任制" [.systemDuty]

@[norm_projection] def systemDutyProjection :
    LegalModel.EnumerationProjection systemDutyClause :=
  systemDutyMapping.statement .duty "矿山企业"
    (decode := systemDutyMapping.decodeExact
      "建立、健全安全生产责任制"
      "矿山企业必须建立、健全安全生产责任制")
    (wrongActors := ["职工代表大会"])

@[legal_model] def managerDutyClause : LegalModel (List ParticipationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ (ArticleId.ordinary 20) "2"
       "矿长对本企业的安全生产工作负责。"
     methods := [.literal]
     conclusion := "矿长负责本企业的安全生产工作。"
     scopeNote := "核对责任范围，具体履责情况和事故责任另查。" },
    [.managerDuty]⟩

@[legal_model] def managerDutyMapping : LegalModel.EnumerationMapping managerDutyClause :=
  managerDutyClause.mapSingleExplicit
    "矿长对本企业的安全生产工作负责" [.managerDuty]

@[norm_projection] def managerDutyProjection :
    LegalModel.EnumerationProjection managerDutyClause :=
  managerDutyMapping.statement .duty "矿长"
    (decode := managerDutyMapping.decodeExact
      "对本企业的安全生产工作负责"
      "矿长对本企业的安全生产工作负责")
    (wrongActors := ["矿山企业普通职工"])

@[legal_model] def reportDutyClause : LegalModel (List ParticipationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ (ArticleId.ordinary 21) "1"
       "矿长应当定期向职工代表大会或者职工大会报告安全生产工作，发挥职工代表大会的监督作用。"
     methods := [.literal]
     conclusion := "矿长应定期向两类会议之一报告安全生产工作，发挥职工代表大会的监督作用。"
     scopeNote := "报告和监督作用分别核对，本条没有给出固定间隔天数。" },
    [.reportDuty]⟩

@[legal_model] def reportDutyMapping : LegalModel.EnumerationMapping reportDutyClause :=
  reportDutyClause.mapSingleExplicit
    "矿长应当定期向职工代表大会或者职工大会报告安全生产工作，发挥职工代表大会的监督作用" [.reportDuty]

@[norm_projection] def reportDutyProjection :
    LegalModel.EnumerationProjection reportDutyClause :=
  reportDutyMapping.statement .duty "矿长"
    (decode := reportDutyMapping.decodeExact
      "定期向职工代表大会或者职工大会报告安全生产工作，发挥职工代表大会的监督作用"
      "矿长应当定期向职工代表大会或者职工大会报告安全生产工作，发挥职工代表大会的监督作用")
    (proceduralTiming := some "定期")
    (wrongActors := ["一般职工"])

@[legal_model] def observeDutyClause : LegalModel (List ParticipationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ (ArticleId.ordinary 22) "1"
       "矿山企业职工必须遵守有关矿山安全的法律、法规和企业规章制度。"
     methods := [.literal]
     conclusion := "矿山企业职工应遵守有关矿山安全的法律、法规和企业规章制度。"
     scopeNote := "适用性和各层规范的效力外部核实，仅问所查范围。" },
    [.observeDuty]⟩

@[legal_model] def observeDutyMapping : LegalModel.EnumerationMapping observeDutyClause :=
  observeDutyClause.mapSingleExplicit
    "矿山企业职工必须遵守有关矿山安全的法律、法规和企业规章制度" [.observeDuty]

@[norm_projection] def observeDutyProjection :
    LegalModel.EnumerationProjection observeDutyClause :=
  observeDutyMapping.statement .duty "矿山企业职工"
    (decode := observeDutyMapping.decodeExact
      "遵守有关矿山安全的法律、法规和企业规章制度"
      "矿山企业职工必须遵守有关矿山安全的法律、法规和企业规章制度")
    (wrongActors := ["外部来访者"])

@[legal_model] def workerRightClause : LegalModel (List ParticipationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_008", "2009-08-27"⟩ (ArticleId.ordinary 22) "2"
       "矿山企业职工有权对危害安全的行为，提出批评、检举和控告。"
     methods := [.literal]
     conclusion := "职工可就危害安全的行为提出批评、检举和控告。"
     scopeNote := "按所查行权方式判断，不预设职工先证明自己已完全守规。" },
    [.workerRight]⟩

@[legal_model] def workerRightMapping : LegalModel.EnumerationMapping workerRightClause :=
  workerRightClause.mapSingleExplicit
    "矿山企业职工有权对危害安全的行为，提出批评、检举和控告" [.workerRight]

@[norm_projection] def workerRightProjection :
    LegalModel.EnumerationProjection workerRightClause :=
  workerRightMapping.statement .right "矿山企业职工"
    (decode := workerRightMapping.decodeExact
      "对危害安全的行为提出批评、检举和控告"
      "矿山企业职工有权对危害安全的行为，提出批评、检举和控告")
    (prerequisites := ["存在危害安全的行为"])
    (wrongActors := ["外部来访者"])

example :
    [systemDutyClause.expected, managerDutyClause.expected, reportDutyClause.expected,
     observeDutyClause.expected, workerRightClause.expected].flatten =
     [.systemDuty, .managerDuty, .reportDuty, .observeDuty, .workerRight] := rfl

/-! ## 第20条 同一企业的制度和矿长的责任范围 -/

@[legal_model] def systemGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := systemDutyClause.reading.source
     methods := [.literal]
     conclusion := "矿山企业尚未建立安全生产责任制，或已建制度不健全。"
     scopeNote := "仅有一份制度文件不能直接证明责任制健全。"
     externalFacts := ["所查企业是否为矿山企业，安全生产责任制是否已建立、是否健全。"] },
    fun enterprise instituted sound => enterprise.and (instituted.and sound).not⟩

theorem system_gap_iff (e i s : FactStatus) :
    systemGap.expected e i s = .established ↔
      e = .established ∧ (i = .negated ∨ s = .negated) := by
  simp only [systemGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem system_gap_excluded (e i s : FactStatus) :
    systemGap.expected e i s = .negated ↔
      e = .negated ∨ (i = .established ∧ s = .established) := by
  simp only [systemGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

@[legal_model] def managerResponsible :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := managerDutyClause.reading.source
     methods := [.literal]
     conclusion := "本企业的安全生产事项落入所查矿长的负责范围。"
     scopeNote := "本企业的对应关系须单独核实。负责范围不等同于已失职。"
     externalFacts := ["是否为矿长，事项是否属于其所在企业，是否属于安全生产工作。"] },
    fun manager sameEnterprise safety => (manager.and sameEnterprise).and safety⟩

theorem manager_responsible_iff (m e s : FactStatus) :
    managerResponsible.expected m e s = .established ↔
      (m = .established ∧ e = .established) ∧ s = .established := by
  simp only [managerResponsible, FactStatus.and_eq_established_iff]

theorem manager_responsible_excluded (m e s : FactStatus) :
    managerResponsible.expected m e s = .negated ↔
      (m = .negated ∨ e = .negated) ∨ s = .negated := by
  simp only [managerResponsible, FactStatus.and_eq_negated_iff]

theorem system_and_scope :
    systemGap.expected .established .established .undetermined = .undetermined ∧
    systemGap.expected .established .established .established = .negated ∧
    managerResponsible.expected .established .established .established = .established ∧
    managerResponsible.expected .established .negated .established = .negated := by decide

theorem responsibility_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_008", "2009-08-27", ArticleId.ordinary 20, p⟩
    [systemDutyClause.reading, managerDutyClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

/-! ## 第21条 报告对象、内容和周期 -/

@[legal_model] structure Report where
  managerOfMine : FactStatus
  due : FactStatus
  toRepresentatives : FactStatus
  toStaff : FactStatus
  safetyContent : FactStatus
  onSchedule : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def reportGap : LegalModel (Report → FactStatus) :=
  ⟨{ source := reportDutyClause.reading.source
     methods := [.literal]
     conclusion := "本期应报告的矿长在报告对象、内容或定期要求上存在缺口。"
     scopeNote := "针对本期同一次应作报告，不能拼接不同报告的内容、对象和日期。监督作用另核。"
     externalFacts := ["矿长与本企业是否对应，所查报告义务在本期是否已经到期。",
       "是否向职工代表大会报告，是否向职工大会报告，安全生产内容是否符合要求，是否按期。"] },
    fun r => (r.managerOfMine.and r.due).and
      ((r.toRepresentatives.or r.toStaff).and (r.safetyContent.and r.onSchedule)).not⟩

theorem report_gap_iff (r : Report) :
    reportGap.expected r = .established ↔
      (r.managerOfMine = .established ∧ r.due = .established) ∧
      ((r.toRepresentatives = .negated ∧ r.toStaff = .negated) ∨
        (r.safetyContent = .negated ∨ r.onSchedule = .negated)) := by
  simp only [reportGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem report_gap_excluded (r : Report) :
    reportGap.expected r = .negated ↔
      (r.managerOfMine = .negated ∨ r.due = .negated) ∨
      ((r.toRepresentatives = .established ∨ r.toStaff = .established) ∧
        (r.safetyContent = .established ∧ r.onSchedule = .established)) := by
  simp only [reportGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem either_assembly (r : Report) (h : r.toRepresentatives = .established ∨
    r.toStaff = .established) (content : r.safetyContent = .established)
    (timing : r.onSchedule = .established) : reportGap.expected r = .negated :=
  (report_gap_excluded r).2 (.inr ⟨h, content, timing⟩)

@[legal_model] def oversightShown :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reportDutyClause.reading.source
     methods := [.literal]
     conclusion := "本次安全生产工作报告与职工代表大会实际发挥监督作用两项事实均已证实。"
     scopeNote := "检查监督目的是否有事实支持，不把职代会另行开会设为向职工大会报告的生效条件。"
     externalFacts := ["是否有矿长向本企业职工代表大会或职工大会所作的安全生产工作报告。",
       "所核监督是否针对同一事项，职工代表大会是否实际发挥监督作用。"] },
    fun reported sameMatter oversight => reported.and (sameMatter.and oversight)⟩

theorem oversight_shown_iff (r s o : FactStatus) :
    oversightShown.expected r s o = .established ↔
      r = .established ∧ (s = .established ∧ o = .established) := by
  simp only [oversightShown, FactStatus.and_eq_established_iff]

theorem oversight_shown_excluded (r s o : FactStatus) :
    oversightShown.expected r s o = .negated ↔
      r = .negated ∨ (s = .negated ∨ o = .negated) := by
  simp only [oversightShown, FactStatus.and_eq_negated_iff]

theorem system_cannot_replace_report :
    let r : Report := ⟨.established, .established, .negated, .established,
      .established, .established⟩
    systemGap.expected .established .established .established = .negated ∧
    reportGap.expected { r with toStaff := .negated } = .established ∧
    reportGap.expected r = .negated ∧
    reportGap.expected { r with onSchedule := .undetermined } = .undetermined ∧
    reportGap.expected { r with safetyContent := .negated } = .established ∧
    oversightShown.expected .established .established .undetermined = .undetermined := by decide

theorem reporting_source :
    reportDutyClause.reading.source.provision =
      ⟨.registered "cn_06_008", "2009-08-27", ArticleId.ordinary 21, "1"⟩ := rfl

/-! ## 第22条 职工守规与行使监督权 -/

@[legal_model] structure Worker where
  mineEmployee : FactStatus
  followsLaws : FactStatus
  followsRegulations : FactStatus
  followsEnterpriseRules : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def complianceGap : LegalModel (Worker → FactStatus) :=
  ⟨{ source := observeDutyClause.reading.source
     methods := [.literal]
     conclusion := "职工在所核矿山安全法律、法规或企业规章制度方面存在不遵守的情形。"
     scopeNote := "逐类查遵守情况，规范适用及效力均由外部查证。不能由提出批评本身推出违规。"
     externalFacts := ["是否为矿山企业职工，是否分别遵守所适用的矿山安全法律、法规、企业规章制度。"] },
    fun w => w.mineEmployee.and
      (w.followsLaws.and (w.followsRegulations.and w.followsEnterpriseRules)).not⟩

theorem compliance_gap_iff (w : Worker) :
    complianceGap.expected w = .established ↔
      w.mineEmployee = .established ∧
      (w.followsLaws = .negated ∨
        (w.followsRegulations = .negated ∨ w.followsEnterpriseRules = .negated)) := by
  simp only [complianceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem compliance_gap_excluded (w : Worker) :
    complianceGap.expected w = .negated ↔
      w.mineEmployee = .negated ∨
      (w.followsLaws = .established ∧
        (w.followsRegulations = .established ∧ w.followsEnterpriseRules = .established)) := by
  simp only [complianceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure Response where
  endangersSafety : FactStatus
  criticism : FactStatus
  reporting : FactStatus
  accusation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def protectedResponse : LegalModel (Worker → Response → FactStatus) :=
  ⟨{ source := workerRightClause.reading.source
     methods := [.literal]
     conclusion := "职工对危害安全行为拟采取的方式属于本款列举的批评、检举、控告之一。"
     scopeNote := "判断本款权利范围，不以已实际行使为条件，不推出所有表达均受保护或其他权利不存在。"
     externalFacts := ["是否为矿山企业职工，所针对行为是否危害安全。",
       "拟采取的方式是否属于批评、检举、控告，分别核对。"] },
    fun w r => (w.mineEmployee.and r.endangersSafety).and
      ((r.criticism.or r.reporting).or r.accusation)⟩

theorem protected_response_iff (w : Worker) (r : Response) :
    protectedResponse.expected w r = .established ↔
      (w.mineEmployee = .established ∧ r.endangersSafety = .established) ∧
      ((r.criticism = .established ∨ r.reporting = .established) ∨
        r.accusation = .established) := by
  simp only [protectedResponse, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem protected_response_excluded (w : Worker) (r : Response) :
    protectedResponse.expected w r = .negated ↔
      (w.mineEmployee = .negated ∨ r.endangersSafety = .negated) ∨
      ((r.criticism = .negated ∧ r.reporting = .negated) ∧ r.accusation = .negated) := by
  simp only [protectedResponse, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem right_independent_of_compliance (w : Worker) (r : Response) (l g e : FactStatus) :
    protectedResponse.expected
      { w with followsLaws := l, followsRegulations := g, followsEnterpriseRules := e } r =
      protectedResponse.expected w r := rfl

theorem criticism_despite_rule_breach :
    let w : Worker := ⟨.established, .established, .established, .negated⟩
    let r : Response := ⟨.established, .established, .negated, .negated⟩
    complianceGap.expected w = .established ∧
    protectedResponse.expected w r = .established ∧
    protectedResponse.expected w { r with endangersSafety := .undetermined } = .undetermined ∧
    protectedResponse.expected w { r with criticism := .negated } = .negated := by decide

theorem worker_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_008", "2009-08-27", ArticleId.ordinary 22, p⟩
    [observeDutyClause.reading, workerRightClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

end CnLaw.Semantics.Social.MineSafety.ManagerReportsAndWorkerRights
