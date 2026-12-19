import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第91、92、94、97至105条 · 离职退休、申诉控告与职位聘任

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34、38、39、62条、第63条
第2至3款、第64条第1至2款、第65条及本法第57至61、
66至84、106至110条专题不触碰；本专题接续其未覆盖
的第91、92、94、97至105条。

本专题只核上述十二条：第91条离职交接审计；
第92条应当退休；第94条退休待遇与国家支持；
第97条申诉纠正；第98条控告与处理；第99条申诉
控告行为要求与法律责任；第100条聘任制许可与
国家秘密排除；第101条聘任方式与限额；第102条
聘任合同签订变更解除与备案；第103条合同条款、
期限、试用期与协议工资制；第104条聘任管理依据；
第105条人事争议仲裁与诉讼执行。第94条前句引文
无句末句号、第99条尊重事实引文无句末标点，均系
镜像原文分句。合同期限以月计数（十二
至六十个月对应一年至五年）、试用期以月计数，
仲裁与起诉期限以日计数，起算与折算待法学复核。
并列主体、对象与处置逐项独立入参；合取与析取为
强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然。结论字段依次为
第一至第四项义务、权利、许可、禁止或者触发状态，
未设该项者记为否定；否定只表示本条该项未触发，
不表示其他条文无相应义务或者权利，见各模型
范围说明。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.ExitAppealAppointment
open CnLaw CnLaw.Organization

/-- 离职退休、申诉控告与职位聘任结论：第一至第四项义务、权利、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure ExitAppealAppointmentOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article91 :
    LegalModel (FactStatus → FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 91, "1"⟩, "公务员辞职或者被辞退，离职前应当办理公务交接手续，必要时按照规定接受审计。"⟩
     methods := [.literal]
     conclusion := "公务员辞职或者被辞退，离职前应当办理公务交接手续，必要时按照规定接受审计。"
     scopeNote := "只核第91条离职交接与审计：辞职与被辞退并列独立入参，任一确立时第一项为离职前应当办理公务交接手续触发；必要时按照规定接受审计为第二项，须离职事由与审计必要性同时确立，审计必要性未定不污染交接义务。"
     externalFacts := ["公务员是否辞职", "公务员是否被辞退", "是否必要时按照规定接受审计"] },
   fun resigned dismissed auditNecessaryPerRegulations => ⟨(resigned.or dismissed), ((resigned.or dismissed).and auditNecessaryPerRegulations), .negated, .negated⟩⟩

theorem article91_established :
    article91.expected .undetermined .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article91.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article91.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article91_gates :
    (article91.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article91.expected .negated .negated .negated).first = .negated := by
  decide

theorem article91_characterization (resigned : FactStatus) (dismissed : FactStatus) (auditNecessaryPerRegulations : FactStatus) :
    (article91.expected resigned dismissed auditNecessaryPerRegulations).first = (resigned.or dismissed) :=
  rfl


@[legal_model] def article92 :
    LegalModel (FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 92, "1"⟩, "公务员达到国家规定的退休年龄或者完全丧失工作能力的，应当退休。"⟩
     methods := [.literal]
     conclusion := "公务员达到国家规定的退休年龄或者完全丧失工作能力的，应当退休。"
     scopeNote := "只核第92条应当退休：达到国家规定的退休年龄与完全丧失工作能力并列独立入参，任一确立时第一项为应当退休触发；退休年龄数值由国家规定确定、不在本条结论内。"
     externalFacts := ["是否达到国家规定的退休年龄", "是否完全丧失工作能力"] },
   fun reachedStateRetirementAge completelyLostWorkCapacity => ⟨(reachedStateRetirementAge.or completelyLostWorkCapacity), .negated, .negated, .negated⟩⟩

theorem article92_established :
    article92.expected .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article92.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article92.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article92_gates :
    (article92.expected .undetermined .undetermined).first = .undetermined ∧
    (article92.expected .negated .negated).first = .negated := by
  decide

theorem article92_characterization (reachedStateRetirementAge : FactStatus) (completelyLostWorkCapacity : FactStatus) :
    (article92.expected reachedStateRetirementAge completelyLostWorkCapacity).first = (reachedStateRetirementAge.or completelyLostWorkCapacity) :=
  rfl


@[legal_model] def article94Pension :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 94, "1"⟩, "公务员退休后，享受国家规定的养老金和其他待遇"⟩
     methods := [.literal]
     conclusion := "公务员退休后，享受国家规定的养老金和其他待遇"
     scopeNote := "只核第94条前句退休待遇：退休后第一项为享受国家规定的养老金、第二项为享受其他待遇，两项分列；引文无句末句号系镜像原文，待遇数额不在本条结论内。"
     externalFacts := ["公务员是否已退休"] },
   fun retired => ⟨retired, retired, .negated, .negated⟩⟩

theorem article94Pension_established :
    article94Pension.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article94Pension.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article94Pension.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article94Pension_gates :
    (article94Pension.expected .undetermined).first = .undetermined ∧
    (article94Pension.expected .negated).first = .negated := by
  decide

theorem article94Pension_characterization (retired : FactStatus) :
    (article94Pension.expected retired).first = retired :=
  rfl


@[legal_model] def article94StateSupport :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 94, "1"⟩, "国家为其生活和健康提供必要的服务和帮助，鼓励发挥个人专长，参与社会发展。"⟩
     methods := [.literal]
     conclusion := "国家为其生活和健康提供必要的服务和帮助，鼓励发挥个人专长，参与社会发展。"
     scopeNote := "只核第94条后句国家支持：公务员退休后第一项为国家为其生活和健康提供必要的服务和帮助、第二项为鼓励发挥个人专长参与社会发展；鼓励系倡导不建模为强制参与。"
     externalFacts := ["公务员是否已退休（第94条后句）"] },
   fun retiredForStateSupport => ⟨retiredForStateSupport, retiredForStateSupport, .negated, .negated⟩⟩

theorem article94StateSupport_established :
    article94StateSupport.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article94StateSupport.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article94StateSupport.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article94StateSupport_gates :
    (article94StateSupport.expected .undetermined).first = .undetermined ∧
    (article94StateSupport.expected .negated).first = .negated := by
  decide

theorem article94StateSupport_characterization (retiredForStateSupport : FactStatus) :
    (article94StateSupport.expected retiredForStateSupport).first = retiredForStateSupport :=
  rfl


@[legal_model] def article97 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 97, "1"⟩, "公务员申诉的受理机关审查认定人事处理有错误的，原处理机关应当及时予以纠正。"⟩
     methods := [.literal]
     conclusion := "公务员申诉的受理机关审查认定人事处理有错误的，原处理机关应当及时予以纠正。"
     scopeNote := "只核第97条申诉纠正：申诉受理机关审查认定人事处理有错误时第一项为原处理机关应当及时予以纠正触发；及时的具体期限不在本条结论内。"
     externalFacts := ["公务员申诉的受理机关是否审查认定人事处理有错误"] },
   fun appealOrganFoundPersonnelActionErroneous => ⟨appealOrganFoundPersonnelActionErroneous, .negated, .negated, .negated⟩⟩

theorem article97_established :
    article97.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article97.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article97.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article97_gates :
    (article97.expected .undetermined).first = .undetermined ∧
    (article97.expected .negated).first = .negated := by
  decide

theorem article97_characterization (appealOrganFoundPersonnelActionErroneous : FactStatus) :
    (article97.expected appealOrganFoundPersonnelActionErroneous).first = appealOrganFoundPersonnelActionErroneous :=
  rfl


@[legal_model] def article98Accusation :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 98, "1"⟩, "公务员认为机关及其领导人员侵犯其合法权益的，可以依法向上级机关或者监察机关提出控告。"⟩
     methods := [.literal]
     conclusion := "公务员认为机关及其领导人员侵犯其合法权益的，可以依法向上级机关或者监察机关提出控告。"
     scopeNote := "只核第98条前句控告许可：认为机关及其领导人员侵犯其合法权益时，第一项为可以依法向上级机关提出控告、第二项为可以依法向监察机关提出控告，两条路径分列，可以系许可不建模为必然提出、也不建模为同时提出。"
     externalFacts := ["公务员是否认为机关及其领导人员侵犯其合法权益"] },
   fun believesOrganOrLeadersInfringedRights => ⟨believesOrganOrLeadersInfringedRights, believesOrganOrLeadersInfringedRights, .negated, .negated⟩⟩

theorem article98Accusation_established :
    article98Accusation.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article98Accusation.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article98Accusation.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article98Accusation_gates :
    (article98Accusation.expected .undetermined).first = .undetermined ∧
    (article98Accusation.expected .negated).first = .negated := by
  decide

theorem article98Accusation_characterization (believesOrganOrLeadersInfringedRights : FactStatus) :
    (article98Accusation.expected believesOrganOrLeadersInfringedRights).first = believesOrganOrLeadersInfringedRights :=
  rfl


@[legal_model] def article98Handling :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 98, "1"⟩, "受理控告的机关应当按照规定及时处理。"⟩
     methods := [.literal]
     conclusion := "受理控告的机关应当按照规定及时处理。"
     scopeNote := "只核第98条后句控告处理：主体为受理控告的机关时第一项为应当按照规定及时处理触发；及时的具体期限不在本条结论内。"
     externalFacts := ["主体是否为受理控告的机关"] },
   fun subjectIsAccusationAcceptingOrgan => ⟨subjectIsAccusationAcceptingOrgan, .negated, .negated, .negated⟩⟩

theorem article98Handling_established :
    article98Handling.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article98Handling.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article98Handling.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article98Handling_gates :
    (article98Handling.expected .undetermined).first = .undetermined ∧
    (article98Handling.expected .negated).first = .negated := by
  decide

theorem article98Handling_characterization (subjectIsAccusationAcceptingOrgan : FactStatus) :
    (article98Handling.expected subjectIsAccusationAcceptingOrgan).first = subjectIsAccusationAcceptingOrgan :=
  rfl


@[legal_model] def article99Conduct :
    LegalModel (FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 99, "1"⟩, "公务员提出申诉、控告，应当尊重事实"⟩
     methods := [.literal]
     conclusion := "公务员提出申诉、控告，应当尊重事实"
     scopeNote := "只核第99条前句前半尊重事实：提出申诉或者控告并列独立入参，任一确立时第一项为应当尊重事实触发；引文无句末标点系镜像原文分句。"
     externalFacts := ["公务员是否提出申诉（第99条）", "公务员是否提出控告（第99条）"] },
   fun filedAppealArticle99 filedAccusationArticle99 => ⟨(filedAppealArticle99.or filedAccusationArticle99), .negated, .negated, .negated⟩⟩

theorem article99Conduct_established :
    article99Conduct.expected .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article99Conduct.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article99Conduct.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article99Conduct_gates :
    (article99Conduct.expected .undetermined .undetermined).first = .undetermined ∧
    (article99Conduct.expected .negated .negated).first = .negated := by
  decide

theorem article99Conduct_characterization (filedAppealArticle99 : FactStatus) (filedAccusationArticle99 : FactStatus) :
    (article99Conduct.expected filedAppealArticle99 filedAccusationArticle99).first = (filedAppealArticle99.or filedAccusationArticle99) :=
  rfl


@[legal_model] def article99Prohibition :
    LegalModel (FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 99, "1"⟩, "不得捏造事实，诬告、陷害他人。"⟩
     methods := [.literal]
     conclusion := "不得捏造事实，诬告、陷害他人。"
     scopeNote := "只核第99条前句后半禁止：提出申诉或者控告并列独立入参，任一确立时第一项为不得捏造事实诬告陷害他人之禁止触发。"
     externalFacts := ["公务员是否提出申诉（第99条禁止）", "公务员是否提出控告（第99条禁止）"] },
   fun filedAppealArticle99Prohibition filedAccusationArticle99Prohibition => ⟨(filedAppealArticle99Prohibition.or filedAccusationArticle99Prohibition), .negated, .negated, .negated⟩⟩

theorem article99Prohibition_established :
    article99Prohibition.expected .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article99Prohibition.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article99Prohibition.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article99Prohibition_gates :
    (article99Prohibition.expected .undetermined .undetermined).first = .undetermined ∧
    (article99Prohibition.expected .negated .negated).first = .negated := by
  decide

theorem article99Prohibition_characterization (filedAppealArticle99Prohibition : FactStatus) (filedAccusationArticle99Prohibition : FactStatus) :
    (article99Prohibition.expected filedAppealArticle99Prohibition filedAccusationArticle99Prohibition).first = (filedAppealArticle99Prohibition.or filedAccusationArticle99Prohibition) :=
  rfl


@[legal_model] def article99Liability :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 99, "1"⟩, "对捏造事实，诬告、陷害他人的，依法追究法律责任。"⟩
     methods := [.literal]
     conclusion := "对捏造事实，诬告、陷害他人的，依法追究法律责任。"
     scopeNote := "只核第99条后句法律责任：捏造事实、诬告陷害他人时第一项为依法追究法律责任触发；责任形式与程度不在本条结论内。"
     externalFacts := ["是否捏造事实，诬告、陷害他人"] },
   fun fabricatedFactsFalseAccusationOrFraming => ⟨fabricatedFactsFalseAccusationOrFraming, .negated, .negated, .negated⟩⟩

theorem article99Liability_established :
    article99Liability.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article99Liability.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article99Liability.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article99Liability_gates :
    (article99Liability.expected .undetermined).first = .undetermined ∧
    (article99Liability.expected .negated).first = .negated := by
  decide

theorem article99Liability_characterization (fabricatedFactsFalseAccusationOrFraming : FactStatus) :
    (article99Liability.expected fabricatedFactsFalseAccusationOrFraming).first = fabricatedFactsFalseAccusationOrFraming :=
  rfl


@[legal_model] def article100Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 100, "1"⟩, "机关根据工作需要，经省级以上公务员主管部门批准，可以对专业性较强的职位和辅助性职位实行聘任制。"⟩
     methods := [.literal]
     conclusion := "机关根据工作需要，经省级以上公务员主管部门批准，可以对专业性较强的职位和辅助性职位实行聘任制。"
     scopeNote := "只核第100条第1款聘任制许可：根据工作需要、经省级以上公务员主管部门批准、且职位为专业性较强的职位或者辅助性职位时第一项为可以实行聘任制之许可触发；两类职位并列独立入参，可以系许可不建模为必然实行。"
     externalFacts := ["是否根据工作需要", "是否经省级以上公务员主管部门批准", "职位是否为专业性较强的职位", "职位是否为辅助性职位"] },
   fun workNeed provincialOrAboveDepartmentApproved highlyProfessionalPosition auxiliaryPosition => ⟨((workNeed.and provincialOrAboveDepartmentApproved).and (highlyProfessionalPosition.or auxiliaryPosition)), .negated, .negated, .negated⟩⟩

theorem article100Paragraph1_established :
    article100Paragraph1.expected .established .established .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article100Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article100Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article100Paragraph1_gates :
    (article100Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article100Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article100Paragraph1_characterization (workNeed : FactStatus) (provincialOrAboveDepartmentApproved : FactStatus) (highlyProfessionalPosition : FactStatus) (auxiliaryPosition : FactStatus) :
    (article100Paragraph1.expected workNeed provincialOrAboveDepartmentApproved highlyProfessionalPosition auxiliaryPosition).first = ((workNeed.and provincialOrAboveDepartmentApproved).and (highlyProfessionalPosition.or auxiliaryPosition)) :=
  rfl


@[legal_model] def article100Paragraph2 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 100, "2"⟩, "前款所列职位涉及国家秘密的，不实行聘任制。"⟩
     methods := [.literal]
     conclusion := "前款所列职位涉及国家秘密的，不实行聘任制。"
     scopeNote := "只核第100条第2款国家秘密排除：第100条第1款所列职位涉及国家秘密时第一项为不实行聘任制触发；与第1款许可独立，本条不把许可与排除合并为净结论。"
     externalFacts := ["第100条第1款所列职位是否涉及国家秘密"] },
   fun article100PositionInvolvesStateSecrets => ⟨article100PositionInvolvesStateSecrets, .negated, .negated, .negated⟩⟩

theorem article100Paragraph2_established :
    article100Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article100Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article100Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article100Paragraph2_gates :
    (article100Paragraph2.expected .undetermined).first = .undetermined ∧
    (article100Paragraph2.expected .negated).first = .negated := by
  decide

theorem article100Paragraph2_characterization (article100PositionInvolvesStateSecrets : FactStatus) :
    (article100Paragraph2.expected article100PositionInvolvesStateSecrets).first = article100PositionInvolvesStateSecrets :=
  rfl


@[legal_model] def article101Paragraph1 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 101, "1"⟩, "机关聘任公务员可以参照公务员考试录用的程序进行公开招聘，也可以从符合条件的人员中直接选聘。"⟩
     methods := [.literal]
     conclusion := "机关聘任公务员可以参照公务员考试录用的程序进行公开招聘，也可以从符合条件的人员中直接选聘。"
     scopeNote := "只核第101条第1款聘任方式许可：机关聘任公务员时第一项为可以参照公务员考试录用的程序进行公开招聘、第二项为可以从符合条件的人员中直接选聘，两条路径分列，可以系许可不建模为必然采用、也不建模为同时采用。"
     externalFacts := ["机关是否聘任公务员（第101条第1款）"] },
   fun organAppointingCivilServant => ⟨organAppointingCivilServant, organAppointingCivilServant, .negated, .negated⟩⟩

theorem article101Paragraph1_established :
    article101Paragraph1.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article101Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article101Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article101Paragraph1_gates :
    (article101Paragraph1.expected .undetermined).first = .undetermined ∧
    (article101Paragraph1.expected .negated).first = .negated := by
  decide

theorem article101Paragraph1_characterization (organAppointingCivilServant : FactStatus) :
    (article101Paragraph1.expected organAppointingCivilServant).first = organAppointingCivilServant :=
  rfl


@[legal_model] def article101Paragraph2 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 101, "2"⟩, "机关聘任公务员应当在规定的编制限额和工资经费限额内进行。"⟩
     methods := [.literal]
     conclusion := "机关聘任公务员应当在规定的编制限额和工资经费限额内进行。"
     scopeNote := "只核第101条第2款限额内聘任：机关聘任公务员时第一项为应当在规定的编制限额内进行、第二项为应当在规定的工资经费限额内进行，两项限额分列；限额数值不在本条结论内。"
     externalFacts := ["机关是否聘任公务员（第101条第2款）"] },
   fun organAppointingWithinLimits => ⟨organAppointingWithinLimits, organAppointingWithinLimits, .negated, .negated⟩⟩

theorem article101Paragraph2_established :
    article101Paragraph2.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article101Paragraph2.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article101Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article101Paragraph2_gates :
    (article101Paragraph2.expected .undetermined).first = .undetermined ∧
    (article101Paragraph2.expected .negated).first = .negated := by
  decide

theorem article101Paragraph2_characterization (organAppointingWithinLimits : FactStatus) :
    (article101Paragraph2.expected organAppointingWithinLimits).first = organAppointingWithinLimits :=
  rfl


@[legal_model] def article102Paragraph1Contract :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 102, "1"⟩, "机关聘任公务员，应当按照平等自愿、协商一致的原则，签订书面的聘任合同，确定机关与所聘公务员双方的权利、义务。"⟩
     methods := [.literal]
     conclusion := "机关聘任公务员，应当按照平等自愿、协商一致的原则，签订书面的聘任合同，确定机关与所聘公务员双方的权利、义务。"
     scopeNote := "只核第102条第1款前句聘任合同签订：机关聘任公务员时第一项为应当按照平等自愿协商一致原则签订书面聘任合同、第二项为确定机关与所聘公务员双方权利义务触发。"
     externalFacts := ["机关是否聘任公务员（第102条第1款）"] },
   fun organAppointingForContract => ⟨organAppointingForContract, organAppointingForContract, .negated, .negated⟩⟩

theorem article102Paragraph1Contract_established :
    article102Paragraph1Contract.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article102Paragraph1Contract.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article102Paragraph1Contract.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article102Paragraph1Contract_gates :
    (article102Paragraph1Contract.expected .undetermined).first = .undetermined ∧
    (article102Paragraph1Contract.expected .negated).first = .negated := by
  decide

theorem article102Paragraph1Contract_characterization (organAppointingForContract : FactStatus) :
    (article102Paragraph1Contract.expected organAppointingForContract).first = organAppointingForContract :=
  rfl


@[legal_model] def article102Paragraph1Change :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 102, "1"⟩, "聘任合同经双方协商一致可以变更或者解除。"⟩
     methods := [.literal]
     conclusion := "聘任合同经双方协商一致可以变更或者解除。"
     scopeNote := "只核第102条第1款后句合同变更解除许可：聘任合同经双方协商一致时第一项为可以变更、第二项为可以解除，两项分列，可以系许可不建模为必然变更或者解除。"
     externalFacts := ["聘任合同是否经双方协商一致（变更或者解除）"] },
   fun bothPartiesAgreedContractChange => ⟨bothPartiesAgreedContractChange, bothPartiesAgreedContractChange, .negated, .negated⟩⟩

theorem article102Paragraph1Change_established :
    article102Paragraph1Change.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article102Paragraph1Change.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article102Paragraph1Change.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article102Paragraph1Change_gates :
    (article102Paragraph1Change.expected .undetermined).first = .undetermined ∧
    (article102Paragraph1Change.expected .negated).first = .negated := by
  decide

theorem article102Paragraph1Change_characterization (bothPartiesAgreedContractChange : FactStatus) :
    (article102Paragraph1Change.expected bothPartiesAgreedContractChange).first = bothPartiesAgreedContractChange :=
  rfl


@[legal_model] def article102Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 102, "2"⟩, "聘任合同的签订、变更或者解除，应当报同级公务员主管部门备案。"⟩
     methods := [.literal]
     conclusion := "聘任合同的签订、变更或者解除，应当报同级公务员主管部门备案。"
     scopeNote := "只核第102条第2款备案：聘任合同签订、变更、解除三类事项并列独立入参，任一确立时第一项为应当报同级公务员主管部门备案触发。"
     externalFacts := ["聘任合同是否签订", "聘任合同是否变更", "聘任合同是否解除"] },
   fun appointmentContractSigned appointmentContractChanged appointmentContractTerminated => ⟨((appointmentContractSigned.or appointmentContractChanged).or appointmentContractTerminated), .negated, .negated, .negated⟩⟩

theorem article102Paragraph2_established :
    article102Paragraph2.expected .undetermined .established .undetermined = ⟨.established, .negated, .negated, .negated⟩ ∧
    article102Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article102Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article102Paragraph2_gates :
    (article102Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article102Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article102Paragraph2_characterization (appointmentContractSigned : FactStatus) (appointmentContractChanged : FactStatus) (appointmentContractTerminated : FactStatus) :
    (article102Paragraph2.expected appointmentContractSigned appointmentContractChanged appointmentContractTerminated).first = ((appointmentContractSigned.or appointmentContractChanged).or appointmentContractTerminated) :=
  rfl


@[legal_model] def article103Paragraph1 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 103, "1"⟩, "聘任合同应当具备合同期限，职位及其职责要求，工资、福利、保险待遇，违约责任等条款。"⟩
     methods := [.literal]
     conclusion := "聘任合同应当具备合同期限，职位及其职责要求，工资、福利、保险待遇，违约责任等条款。"
     scopeNote := "只核第103条第1款合同必备条款：主体为聘任合同时第一至第四项依次为应当具备合同期限、职位及其职责要求、工资福利保险待遇、违约责任条款；等字所指其他条款不在本条结论内。"
     externalFacts := ["主体是否为聘任合同"] },
   fun subjectIsAppointmentContract => ⟨subjectIsAppointmentContract, subjectIsAppointmentContract, subjectIsAppointmentContract, subjectIsAppointmentContract⟩⟩

theorem article103Paragraph1_established :
    article103Paragraph1.expected .established = ⟨.established, .established, .established, .established⟩ ∧
    article103Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article103Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article103Paragraph1_gates :
    (article103Paragraph1.expected .undetermined).first = .undetermined ∧
    (article103Paragraph1.expected .negated).first = .negated := by
  decide

theorem article103Paragraph1_characterization (subjectIsAppointmentContract : FactStatus) :
    (article103Paragraph1.expected subjectIsAppointmentContract).first = subjectIsAppointmentContract :=
  rfl


@[legal_model] def article103Paragraph2Term :
    LegalModel (Nat → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 103, "2"⟩, "聘任合同期限为一年至五年。"⟩
     methods := [.literal]
     conclusion := "聘任合同期限为一年至五年。"
     scopeNote := "只核第103条第2款前句合同期限范围：期限以月计数时，十二个月至六十个月（含两端，对应一年至五年）第一项为在法定范围内，范围外为否定；历法起止日与不足整月折算待法学复核。"
     externalFacts := ["聘任合同期限月数"] },
   fun contractTermMonths => ⟨(if 12 ≤ contractTermMonths ∧ contractTermMonths ≤ 60 then FactStatus.established else FactStatus.negated), .negated, .negated, .negated⟩⟩

theorem article103Paragraph2Term_established :
    article103Paragraph2Term.expected 11 = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article103Paragraph2Term.expected 12 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article103Paragraph2Term.expected 60 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article103Paragraph2Term.expected 61 = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article103Paragraph2Term_gates :
    (article103Paragraph2Term.expected 11).first = .negated ∧
    (article103Paragraph2Term.expected 61).first = .negated := by
  decide

theorem article103Paragraph2Term_characterization (contractTermMonths : Nat) :
    (article103Paragraph2Term.expected contractTermMonths).first = (if 12 ≤ contractTermMonths ∧ contractTermMonths ≤ 60 then FactStatus.established else FactStatus.negated) :=
  rfl


@[legal_model] def article103Paragraph2Probation :
    LegalModel (FactStatus → Nat → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 103, "2"⟩, "聘任合同可以约定试用期，试用期为一个月至十二个月。"⟩
     methods := [.literal]
     conclusion := "聘任合同可以约定试用期，试用期为一个月至十二个月。"
     scopeNote := "只核第103条第2款后句试用期：约定试用期且试用期为一个月至十二个月（含两端）时第一项为可以约定之许可在法定范围内；试用期月数在范围外时即使约定未定也为否定，可以系许可不建模为必然约定。"
     externalFacts := ["聘任合同是否约定试用期", "试用期月数"] },
   fun probationAgreed probationMonths => ⟨(probationAgreed.and (if 1 ≤ probationMonths ∧ probationMonths ≤ 12 then FactStatus.established else FactStatus.negated)), .negated, .negated, .negated⟩⟩

theorem article103Paragraph2Probation_established :
    article103Paragraph2Probation.expected .established 0 = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article103Paragraph2Probation.expected .established 1 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article103Paragraph2Probation.expected .established 12 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article103Paragraph2Probation.expected .established 13 = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article103Paragraph2Probation_gates :
    (article103Paragraph2Probation.expected .undetermined 1).first = .undetermined ∧
    (article103Paragraph2Probation.expected .undetermined 13).first = .negated := by
  decide

theorem article103Paragraph2Probation_characterization (probationAgreed : FactStatus) (probationMonths : Nat) :
    (article103Paragraph2Probation.expected probationAgreed probationMonths).first = (probationAgreed.and (if 1 ≤ probationMonths ∧ probationMonths ≤ 12 then FactStatus.established else FactStatus.negated)) :=
  rfl


@[legal_model] def article103Paragraph3 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 103, "3"⟩, "聘任制公务员实行协议工资制，具体办法由中央公务员主管部门规定。"⟩
     methods := [.literal]
     conclusion := "聘任制公务员实行协议工资制，具体办法由中央公务员主管部门规定。"
     scopeNote := "只核第103条第3款协议工资制：主体为聘任制公务员时第一项为实行协议工资制、第二项为具体办法由中央公务员主管部门规定触发；协议工资数额不在本条结论内。"
     externalFacts := ["主体是否为聘任制公务员"] },
   fun subjectIsAppointedCivilServant => ⟨subjectIsAppointedCivilServant, subjectIsAppointedCivilServant, .negated, .negated⟩⟩

theorem article103Paragraph3_established :
    article103Paragraph3.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article103Paragraph3.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article103Paragraph3.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article103Paragraph3_gates :
    (article103Paragraph3.expected .undetermined).first = .undetermined ∧
    (article103Paragraph3.expected .negated).first = .negated := by
  decide

theorem article103Paragraph3_characterization (subjectIsAppointedCivilServant : FactStatus) :
    (article103Paragraph3.expected subjectIsAppointedCivilServant).first = subjectIsAppointedCivilServant :=
  rfl


@[legal_model] def article104 :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 104, "1"⟩, "机关依据本法和聘任合同对所聘公务员进行管理。"⟩
     methods := [.literal]
     conclusion := "机关依据本法和聘任合同对所聘公务员进行管理。"
     scopeNote := "只核第104条聘任管理依据：机关对所聘公务员进行管理时第一项为依据本法管理、第二项为依据聘任合同管理，两项依据分列。"
     externalFacts := ["机关是否对所聘公务员进行管理"] },
   fun organManagingAppointedCivilServant => ⟨organManagingAppointedCivilServant, organManagingAppointedCivilServant, .negated, .negated⟩⟩

theorem article104_established :
    article104.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article104.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article104.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article104_gates :
    (article104.expected .undetermined).first = .undetermined ∧
    (article104.expected .negated).first = .negated := by
  decide

theorem article104_characterization (organManagingAppointedCivilServant : FactStatus) :
    (article104.expected organManagingAppointedCivilServant).first = organManagingAppointedCivilServant :=
  rfl


@[legal_model] def article105Paragraph1 :
    LegalModel (FactStatus → Nat → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 105, "1"⟩, "聘任制公务员与所在机关之间因履行聘任合同发生争议的，可以自争议发生之日起六十日内申请仲裁。"⟩
     methods := [.literal]
     conclusion := "聘任制公务员与所在机关之间因履行聘任合同发生争议的，可以自争议发生之日起六十日内申请仲裁。"
     scopeNote := "只核第105条第1款仲裁申请许可与期限：因履行聘任合同发生争议且自争议发生之日起六十日内（含第六十日）时第一项为可以申请仲裁之许可触发；超过六十日时即使争议未定也为否定，起算日与期间计算待法学复核，可以系许可不建模为必然申请。"
     externalFacts := ["聘任制公务员与所在机关之间是否因履行聘任合同发生争议", "自争议发生之日起的日数"] },
   fun contractPerformanceDispute daysSinceDisputeArose => ⟨(contractPerformanceDispute.and (if 0 ≤ daysSinceDisputeArose ∧ daysSinceDisputeArose ≤ 60 then FactStatus.established else FactStatus.negated)), .negated, .negated, .negated⟩⟩

theorem article105Paragraph1_established :
    article105Paragraph1.expected .established 60 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article105Paragraph1.expected .established 61 = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article105Paragraph1_gates :
    (article105Paragraph1.expected .undetermined 60).first = .undetermined ∧
    (article105Paragraph1.expected .undetermined 61).first = .negated := by
  decide

theorem article105Paragraph1_characterization (contractPerformanceDispute : FactStatus) (daysSinceDisputeArose : Nat) :
    (article105Paragraph1.expected contractPerformanceDispute daysSinceDisputeArose).first = (contractPerformanceDispute.and (if 0 ≤ daysSinceDisputeArose ∧ daysSinceDisputeArose ≤ 60 then FactStatus.established else FactStatus.negated)) :=
  rfl


@[legal_model] def article105Paragraph2Committee :
    LegalModel (FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 105, "2"⟩, "省级以上公务员主管部门根据需要设立人事争议仲裁委员会，受理仲裁申请。"⟩
     methods := [.literal]
     conclusion := "省级以上公务员主管部门根据需要设立人事争议仲裁委员会，受理仲裁申请。"
     scopeNote := "只核第105条第2款前句仲裁委员会设立：主体为省级以上公务员主管部门且根据需要时第一项为设立人事争议仲裁委员会、第二项为受理仲裁申请触发。"
     externalFacts := ["主体是否为省级以上公务员主管部门（第105条第2款）", "是否根据需要设立人事争议仲裁委员会"] },
   fun subjectIsProvincialOrAboveDepartment needForArbitrationCommittee => ⟨(subjectIsProvincialOrAboveDepartment.and needForArbitrationCommittee), (subjectIsProvincialOrAboveDepartment.and needForArbitrationCommittee), .negated, .negated⟩⟩

theorem article105Paragraph2Committee_established :
    article105Paragraph2Committee.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article105Paragraph2Committee.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article105Paragraph2Committee.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article105Paragraph2Committee_gates :
    (article105Paragraph2Committee.expected .undetermined .undetermined).first = .undetermined ∧
    (article105Paragraph2Committee.expected .negated .negated).first = .negated := by
  decide

theorem article105Paragraph2Committee_characterization (subjectIsProvincialOrAboveDepartment : FactStatus) (needForArbitrationCommittee : FactStatus) :
    (article105Paragraph2Committee.expected subjectIsProvincialOrAboveDepartment needForArbitrationCommittee).first = (subjectIsProvincialOrAboveDepartment.and needForArbitrationCommittee) :=
  rfl


@[legal_model] def article105Paragraph2Composition :
    LegalModel (FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 105, "2"⟩, "人事争议仲裁委员会由公务员主管部门的代表、聘用机关的代表、聘任制公务员的代表以及法律专家组成。"⟩
     methods := [.literal]
     conclusion := "人事争议仲裁委员会由公务员主管部门的代表、聘用机关的代表、聘任制公务员的代表以及法律专家组成。"
     scopeNote := "只核第105条第2款后句仲裁委员会组成：主体为人事争议仲裁委员会时第一至第四项依次为由公务员主管部门的代表、聘用机关的代表、聘任制公务员的代表、法律专家组成。"
     externalFacts := ["主体是否为人事争议仲裁委员会"] },
   fun subjectIsPersonnelDisputeArbitrationCommittee => ⟨subjectIsPersonnelDisputeArbitrationCommittee, subjectIsPersonnelDisputeArbitrationCommittee, subjectIsPersonnelDisputeArbitrationCommittee, subjectIsPersonnelDisputeArbitrationCommittee⟩⟩

theorem article105Paragraph2Composition_established :
    article105Paragraph2Composition.expected .established = ⟨.established, .established, .established, .established⟩ ∧
    article105Paragraph2Composition.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article105Paragraph2Composition.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article105Paragraph2Composition_gates :
    (article105Paragraph2Composition.expected .undetermined).first = .undetermined ∧
    (article105Paragraph2Composition.expected .negated).first = .negated := by
  decide

theorem article105Paragraph2Composition_characterization (subjectIsPersonnelDisputeArbitrationCommittee : FactStatus) :
    (article105Paragraph2Composition.expected subjectIsPersonnelDisputeArbitrationCommittee).first = subjectIsPersonnelDisputeArbitrationCommittee :=
  rfl


@[legal_model] def article105Paragraph3Suit :
    LegalModel (FactStatus → Nat → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 105, "3"⟩, "当事人对仲裁裁决不服的，可以自接到仲裁裁决书之日起十五日内向人民法院提起诉讼。"⟩
     methods := [.literal]
     conclusion := "当事人对仲裁裁决不服的，可以自接到仲裁裁决书之日起十五日内向人民法院提起诉讼。"
     scopeNote := "只核第105条第3款前句不服裁决起诉许可与期限：当事人对仲裁裁决不服且自接到仲裁裁决书之日起十五日内（含第十五日）时第一项为可以向人民法院提起诉讼之许可触发；超过十五日时即使不服未定也为否定，起算日与期间计算待法学复核。"
     externalFacts := ["当事人是否对仲裁裁决不服", "自接到仲裁裁决书之日起的日数"] },
   fun dissatisfiedWithArbitrationAward daysSinceAwardReceived => ⟨(dissatisfiedWithArbitrationAward.and (if 0 ≤ daysSinceAwardReceived ∧ daysSinceAwardReceived ≤ 15 then FactStatus.established else FactStatus.negated)), .negated, .negated, .negated⟩⟩

theorem article105Paragraph3Suit_established :
    article105Paragraph3Suit.expected .established 15 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article105Paragraph3Suit.expected .established 16 = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article105Paragraph3Suit_gates :
    (article105Paragraph3Suit.expected .undetermined 15).first = .undetermined ∧
    (article105Paragraph3Suit.expected .undetermined 16).first = .negated := by
  decide

theorem article105Paragraph3Suit_characterization (dissatisfiedWithArbitrationAward : FactStatus) (daysSinceAwardReceived : Nat) :
    (article105Paragraph3Suit.expected dissatisfiedWithArbitrationAward daysSinceAwardReceived).first = (dissatisfiedWithArbitrationAward.and (if 0 ≤ daysSinceAwardReceived ∧ daysSinceAwardReceived ≤ 15 then FactStatus.established else FactStatus.negated)) :=
  rfl


@[legal_model] def article105Paragraph3Enforcement :
    LegalModel (FactStatus → FactStatus → ExitAppealAppointmentOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 105, "3"⟩, "仲裁裁决生效后，一方当事人不履行的，另一方当事人可以申请人民法院执行。"⟩
     methods := [.literal]
     conclusion := "仲裁裁决生效后，一方当事人不履行的，另一方当事人可以申请人民法院执行。"
     scopeNote := "只核第105条第3款后句申请执行许可：仲裁裁决生效且一方当事人不履行时第一项为另一方当事人可以申请人民法院执行之许可触发；可以系许可不建模为必然申请。"
     externalFacts := ["仲裁裁决是否生效", "一方当事人是否不履行生效仲裁裁决"] },
   fun arbitrationAwardEffective onePartyNotPerformingAward => ⟨(arbitrationAwardEffective.and onePartyNotPerformingAward), .negated, .negated, .negated⟩⟩

theorem article105Paragraph3Enforcement_established :
    article105Paragraph3Enforcement.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article105Paragraph3Enforcement.expected .undetermined .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article105Paragraph3Enforcement.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article105Paragraph3Enforcement_gates :
    (article105Paragraph3Enforcement.expected .undetermined .undetermined).first = .undetermined ∧
    (article105Paragraph3Enforcement.expected .negated .negated).first = .negated := by
  decide

theorem article105Paragraph3Enforcement_characterization (arbitrationAwardEffective : FactStatus) (onePartyNotPerformingAward : FactStatus) :
    (article105Paragraph3Enforcement.expected arbitrationAwardEffective onePartyNotPerformingAward).first = (arbitrationAwardEffective.and onePartyNotPerformingAward) :=
  rfl


end CnLaw.Semantics.Administrative.CivilServant.ExitAppealAppointment
