import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公务员法》第57至61、106至110条 · 监督、纪律责任与法律责任

2018年修订、2019年6月1日起施行文本（版本键
2019-06-01），全法共113条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S045）。
主干既有登记第85至90、93、95、96条不触碰；在审
专题第25条第1款、第26、34、38、39、62条、第63条
第2至3款、第64条第1至2款及第65条不触碰；本专题
接续其未覆盖的第57至61、106至110条。

本专题只核第57至61、106至110条：第57条机关监督、
区分处置与移送监察；第58条自觉接受监督与请示
报告；第59条遵纪守法禁止；第60条执行明显违法
决定或者命令的责任；第61条纪律责任处置、免予
处分资格与同一行为不再处分；第106条违反本法
规定情形的纠正、无效与责任人员处置；第107条
离职后任职与营利活动限制期间及责令限期改正；
第108条公务员主管部门工作人员责任分流；第109条
录用聘任工作中不当行为处理；第110条错误人事
处理救济。

第59、106条引文止于冒号，列举行为与情形未见于
镜像规范层原文，以带本条限定的外部事实入参、
未逐项建模并披露；第60条镜像仅存末句，前段
不承担责任规则未建模；第107条第2款镜像仅存
责令限期改正分句，其余处置未建模，均在范围
说明中写明，不补造引文。并列主体、行为与处置
逐项独立入参；合取与析取为强克莱尼语义，任一
析取分支确立时析取即确立，未定只在可能影响
结果时传播、不塌陷为否定、也不污染无关结论。
或者关系处置不建模为同时必然发生，可以系裁量
许可、不建模为必然。结论字段依次为第一至第四项
处置或者禁止触发状态，未设该项者记为否定；否定
只表示本条该项未触发，不表示其他条文无相应
义务或者权利，见各模型范围说明。第107条第1款
离职月数以完整月计数入参，原系领导成员、县处级
以上领导职务者限制期为离职三年内、其他公务员
为离职两年内，恰满二十四或者三十六个月时按
期间届满编码，含周年日口径待法学复核。
-/

namespace CnLaw.Semantics.Administrative.CivilServant.SupervisionLiability
open CnLaw CnLaw.Organization

/-- 监督与责任结论：第一至第四项处置或者禁止触发状态；未设该项者记为否定。 -/
@[legal_model] structure SupervisionOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article57Paragraph1 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 57, "1"⟩, "机关应当对公务员的思想政治、履行职责、作风表现、遵纪守法等情况进行监督，开展勤政廉政教育，建立日常管理监督制度。"⟩
     methods := [.literal]
     conclusion := "机关应当对公务员的思想政治、履行职责、作风表现、遵纪守法等情况进行监督，开展勤政廉政教育，建立日常管理监督制度。"
     scopeNote := "只核第57条第1款三项并列义务：对公务员思想政治、履行职责、作风表现、遵纪守法等情况进行监督、开展勤政廉政教育、建立日常管理监督制度，第一至第三项依次为相应义务触发，均以主体为机关为门控；等字所指其他监督方面未逐项建模。"
     externalFacts := ["主体是否为机关"] },
   fun subjectIsOrgan => ⟨subjectIsOrgan, subjectIsOrgan, subjectIsOrgan, .negated⟩⟩

theorem article57Paragraph1_established :
    article57Paragraph1.expected .established = ⟨.established, .established, .established, .negated⟩ ∧
    article57Paragraph1.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article57Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article57Paragraph1_gates :
    (article57Paragraph1.expected .undetermined).first = .undetermined ∧
    (article57Paragraph1.expected .negated).first = .negated := by
  decide

theorem article57Paragraph1_characterization (subjectIsOrgan : FactStatus) :
    (article57Paragraph1.expected subjectIsOrgan).first = subjectIsOrgan ∧
    (article57Paragraph1.expected subjectIsOrgan).second = subjectIsOrgan ∧
    (article57Paragraph1.expected subjectIsOrgan).third = subjectIsOrgan :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article57Paragraph2 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 57, "2"⟩, "对公务员监督发现问题的，应当区分不同情况，予以谈话提醒、批评教育、责令检查、诫勉、组织调整、处分。"⟩
     methods := [.literal]
     conclusion := "对公务员监督发现问题的，应当区分不同情况，予以谈话提醒、批评教育、责令检查、诫勉、组织调整、处分。"
     scopeNote := "只核第57条第2款区分处置触发：监督发现问题时应当区分不同情况予以处置，第一项为该处置义务触发；谈话提醒、批评教育、责令检查、诫勉、组织调整、处分六种方式系按不同情况择一或者并用之裁量，不建模为六项同时必然发生，具体方式选择待法学复核。"
     externalFacts := ["对公务员监督是否发现问题"] },
   fun problemFoundInSupervision => ⟨problemFoundInSupervision, .negated, .negated, .negated⟩⟩

theorem article57Paragraph2_established :
    article57Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article57Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article57Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article57Paragraph2_gates :
    (article57Paragraph2.expected .undetermined).first = .undetermined ∧
    (article57Paragraph2.expected .negated).first = .negated := by
  decide

theorem article57Paragraph2_characterization (problemFoundInSupervision : FactStatus) :
    (article57Paragraph2.expected problemFoundInSupervision).first = problemFoundInSupervision :=
  rfl

@[legal_model] def article57Paragraph3 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 57, "3"⟩, "对公务员涉嫌职务违法和职务犯罪的，应当依法移送监察机关处理。"⟩
     methods := [.literal]
     conclusion := "对公务员涉嫌职务违法和职务犯罪的，应当依法移送监察机关处理。"
     scopeNote := "只核第57条第3款移送触发：公务员涉嫌职务违法和职务犯罪时应当依法移送监察机关处理，第一项为移送义务触发；涉嫌之认定标准与移送程序不在本条结论内。"
     externalFacts := ["公务员是否涉嫌职务违法和职务犯罪"] },
   fun suspectedDutyViolationOrCrime => ⟨suspectedDutyViolationOrCrime, .negated, .negated, .negated⟩⟩

theorem article57Paragraph3_established :
    article57Paragraph3.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article57Paragraph3.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article57Paragraph3.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article57Paragraph3_gates :
    (article57Paragraph3.expected .undetermined).first = .undetermined ∧
    (article57Paragraph3.expected .negated).first = .negated := by
  decide

theorem article57Paragraph3_characterization (suspectedDutyViolationOrCrime : FactStatus) :
    (article57Paragraph3.expected suspectedDutyViolationOrCrime).first = suspectedDutyViolationOrCrime :=
  rfl

@[legal_model] def article58 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 58, "1"⟩, "公务员应当自觉接受监督，按照规定请示报告工作、报告个人有关事项。"⟩
     methods := [.literal]
     conclusion := "公务员应当自觉接受监督，按照规定请示报告工作、报告个人有关事项。"
     scopeNote := "只核第58条三项并列义务：自觉接受监督、按照规定请示报告工作、报告个人有关事项，第一至第三项依次为相应义务触发，均以主体为公务员为门控；按照规定之具体规定范围不在本条结论内。"
     externalFacts := ["主体是否为公务员"] },
   fun subjectIsCivilServant => ⟨subjectIsCivilServant, subjectIsCivilServant, subjectIsCivilServant, .negated⟩⟩

theorem article58_established :
    article58.expected .established = ⟨.established, .established, .established, .negated⟩ ∧
    article58.expected .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article58.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article58_gates :
    (article58.expected .undetermined).first = .undetermined ∧
    (article58.expected .negated).first = .negated := by
  decide

theorem article58_characterization (subjectIsCivilServant : FactStatus) :
    (article58.expected subjectIsCivilServant).first = subjectIsCivilServant ∧
    (article58.expected subjectIsCivilServant).second = subjectIsCivilServant ∧
    (article58.expected subjectIsCivilServant).third = subjectIsCivilServant :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 59, "1"⟩, "公务员应当遵纪守法，不得有下列行为："⟩
     methods := [.literal]
     conclusion := "公务员应当遵纪守法，不得有下列行为："
     scopeNote := "只核第59条禁止触发：公务员实施本条列举行为时第一项为禁止被触发；引文止于冒号，列举行为未见于镜像规范层原文，以带本条限定的外部事实入参、未逐项建模并披露，不补造引文。"
     externalFacts := ["主体是否为公务员", "是否实施本法第五十九条列举的行为"] },
   fun subjectIsCivilServant listedConductArticle59 => ⟨(subjectIsCivilServant.and listedConductArticle59), .negated, .negated, .negated⟩⟩

theorem article59_established :
    article59.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article59.expected .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article59.expected .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article59_gates :
    (article59.expected .undetermined .undetermined).first = .undetermined ∧
    (article59.expected .negated .negated).first = .negated := by
  decide

theorem article59_characterization (subjectIsCivilServant : FactStatus) (listedConductArticle59 : FactStatus) :
    (article59.expected subjectIsCivilServant listedConductArticle59).first = (subjectIsCivilServant.and listedConductArticle59) :=
  rfl

@[legal_model] def article60 :
    LegalModel (FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 60, "1"⟩, "但是，公务员执行明显违法的决定或者命令的，应当依法承担相应的责任。"⟩
     methods := [.literal]
     conclusion := "但是，公务员执行明显违法的决定或者命令的，应当依法承担相应的责任。"
     scopeNote := "只核第60条末句明显违法执行责任：公务员执行明显违法的决定或者命令时第一项为依法承担相应责任触发；镜像规范层原文仅存此末句，本条前段提出改正或者撤销意见、上级不改变决定时执行后果由上级负责而公务员不承担责任之规则未见于镜像、未建模并披露，明显违法之认定不在本条结论内。"
     externalFacts := ["公务员是否执行了决定或者命令", "所执行决定或者命令是否明显违法"] },
   fun executedDecisionOrOrder decisionOrOrderObviouslyIllegal => ⟨(executedDecisionOrOrder.and decisionOrOrderObviouslyIllegal), .negated, .negated, .negated⟩⟩

theorem article60_established :
    article60.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article60.expected .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article60.expected .established .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article60_gates :
    (article60.expected .undetermined .undetermined).first = .undetermined ∧
    (article60.expected .negated .negated).first = .negated := by
  decide

theorem article60_characterization (executedDecisionOrOrder : FactStatus) (decisionOrOrderObviouslyIllegal : FactStatus) :
    (article60.expected executedDecisionOrOrder decisionOrOrderObviouslyIllegal).first = (executedDecisionOrOrder.and decisionOrOrderObviouslyIllegal) :=
  rfl

@[legal_model] def article61Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 61, "1"⟩, "公务员因违纪违法应当承担纪律责任的，依照本法给予处分或者由监察机关依法给予政务处分；违纪违法行为情节轻微，经批评教育后改正的，可以免予处分。"⟩
     methods := [.literal]
     conclusion := "公务员因违纪违法应当承担纪律责任的，依照本法给予处分或者由监察机关依法给予政务处分；违纪违法行为情节轻微，经批评教育后改正的，可以免予处分。"
     scopeNote := "只核第61条第1款两项：因违纪违法应当承担纪律责任时第一项为处分或者政务处分处置触发，两条处置路径系或者关系、不建模为同时必然发生；违纪违法行为情节轻微且经批评教育后改正时第二项为可以免予处分之资格触发，可以系裁量许可、不建模为必然免予。"
     externalFacts := ["公务员是否因违纪违法应当承担纪律责任", "违纪违法行为是否情节轻微", "是否经批评教育后改正"] },
   fun disciplinaryLiability minorCircumstances correctedAfterCriticismEducation => ⟨disciplinaryLiability, ((disciplinaryLiability.and minorCircumstances).and correctedAfterCriticismEducation), .negated, .negated⟩⟩

theorem article61Paragraph1_established :
    article61Paragraph1.expected .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article61Paragraph1.expected .established .undetermined .established = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article61Paragraph1.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article61Paragraph1_gates :
    (article61Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article61Paragraph1.expected .negated .negated .negated).first = .negated := by
  decide

theorem article61Paragraph1_characterization (disciplinaryLiability : FactStatus) (minorCircumstances : FactStatus) (correctedAfterCriticismEducation : FactStatus) :
    (article61Paragraph1.expected disciplinaryLiability minorCircumstances correctedAfterCriticismEducation).first = disciplinaryLiability ∧
    (article61Paragraph1.expected disciplinaryLiability minorCircumstances correctedAfterCriticismEducation).second = ((disciplinaryLiability.and minorCircumstances).and correctedAfterCriticismEducation) :=
  ⟨rfl, rfl⟩

@[legal_model] def article61Paragraph2 :
    LegalModel (FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 61, "2"⟩, "对同一违纪违法行为，监察机关已经作出政务处分决定的，公务员所在机关不再给予处分。"⟩
     methods := [.literal]
     conclusion := "对同一违纪违法行为，监察机关已经作出政务处分决定的，公务员所在机关不再给予处分。"
     scopeNote := "只核第61条第2款同一行为不再处分：对同一违纪违法行为监察机关已经作出政务处分决定时，第一项为公务员所在机关不再给予处分之禁止触发；同一行为之认定不在本条结论内，行为是否同一未定时保留未定、不塌陷为否定。"
     externalFacts := ["是否为同一违纪违法行为", "监察机关是否已经作出政务处分决定"] },
   fun sameDisciplinaryViolation supervisorySanctionDecided => ⟨(sameDisciplinaryViolation.and supervisorySanctionDecided), .negated, .negated, .negated⟩⟩

theorem article61Paragraph2_established :
    article61Paragraph2.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article61Paragraph2.expected .undetermined .established = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article61Paragraph2.expected .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article61Paragraph2_gates :
    (article61Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article61Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article61Paragraph2_characterization (sameDisciplinaryViolation : FactStatus) (supervisorySanctionDecided : FactStatus) :
    (article61Paragraph2.expected sameDisciplinaryViolation supervisorySanctionDecided).first = (sameDisciplinaryViolation.and supervisorySanctionDecided) :=
  rfl

@[legal_model] def article106 :
    LegalModel (FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 106, "1"⟩, "对有下列违反本法规定情形的，由县级以上领导机关或者公务员主管部门按照管理权限，区别不同情况，分别予以责令纠正或者宣布无效；对负有责任的领导人员和直接责任人员，根据情节轻重，给予批评教育、责令检查、诫勉、组织调整、处分；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal]
     conclusion := "对有下列违反本法规定情形的，由县级以上领导机关或者公务员主管部门按照管理权限，区别不同情况，分别予以责令纠正或者宣布无效；对负有责任的领导人员和直接责任人员，根据情节轻重，给予批评教育、责令检查、诫勉、组织调整、处分；构成犯罪的，依法追究刑事责任："
     scopeNote := "只核第106条三项处置触发：有本条列举违反本法规定情形时第一项为责令纠正或者宣布无效触发，两者系区别不同情况分别予以之或者关系；第二项为对负有责任的领导人员和直接责任人员给予批评教育、责令检查、诫勉、组织调整、处分之处置触发，具体方式按情节轻重裁量；第三项为构成犯罪时依法追究刑事责任触发。引文止于冒号，列举情形未见于镜像规范层原文，以带本条限定的外部事实入参、未逐项建模并披露。"
     externalFacts := ["是否有本法第一百零六条列举的违反本法规定情形", "是否为负有责任的领导人员或者直接责任人员", "是否构成犯罪"] },
   fun listedViolationArticle106 responsibleLeaderOrDirectPerson constitutesCrime => ⟨listedViolationArticle106, (listedViolationArticle106.and responsibleLeaderOrDirectPerson), constitutesCrime, .negated⟩⟩

theorem article106_established :
    article106.expected .established .established .undetermined = ⟨.established, .established, .undetermined, .negated⟩ ∧
    article106.expected .established .undetermined .negated = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article106.expected .negated .established .established = ⟨.negated, .negated, .established, .negated⟩ := by
  decide

theorem article106_gates :
    (article106.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article106.expected .negated .negated .negated).first = .negated := by
  decide

theorem article106_characterization (listedViolationArticle106 : FactStatus) (responsibleLeaderOrDirectPerson : FactStatus) (constitutesCrime : FactStatus) :
    (article106.expected listedViolationArticle106 responsibleLeaderOrDirectPerson constitutesCrime).first = listedViolationArticle106 ∧
    (article106.expected listedViolationArticle106 responsibleLeaderOrDirectPerson constitutesCrime).second = (listedViolationArticle106.and responsibleLeaderOrDirectPerson) ∧
    (article106.expected listedViolationArticle106 responsibleLeaderOrDirectPerson constitutesCrime).third = constitutesCrime :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article107Paragraph1 :
    LegalModel (FactStatus → Nat → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 107, "1"⟩, "公务员辞去公职或者退休的，原系领导成员、县处级以上领导职务的公务员在离职三年内，其他公务员在离职两年内，不得到与原工作业务直接相关的企业或者其他营利性组织任职，不得从事与原工作业务直接相关的营利性活动。"⟩
     methods := [.literal]
     conclusion := "公务员辞去公职或者退休的，原系领导成员、县处级以上领导职务的公务员在离职三年内，其他公务员在离职两年内，不得到与原工作业务直接相关的企业或者其他营利性组织任职，不得从事与原工作业务直接相关的营利性活动。"
     scopeNote := "只核第107条第1款离职后两项禁止：离职完整月数未满二十四个月时两类公务员均在限制期内，满三十六个月时均已届满，二十四至三十五个月时只取决于是否原系领导成员、县处级以上领导职务，该身份未定时保留未定；第一项为不得任职禁止触发，第二项为不得从事营利性活动禁止触发，均以与原工作业务直接相关为门控。恰满二十四或者三十六个月按期间届满编码，含周年日口径待法学复核。"
     externalFacts := ["是否原系领导成员、县处级以上领导职务的公务员", "离职完整月数", "拟任职企业或者营利性活动是否与原工作业务直接相关"] },
   fun leaderOrCountyAbove monthsSinceDeparture directlyRelated =>
     let withinPeriod : FactStatus :=
       if monthsSinceDeparture < 24 then .established
       else if monthsSinceDeparture < 36 then leaderOrCountyAbove
       else .negated
     ⟨(withinPeriod.and directlyRelated), (withinPeriod.and directlyRelated), .negated, .negated⟩⟩

theorem article107Paragraph1_established :
    article107Paragraph1.expected .undetermined 23 .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article107Paragraph1.expected .undetermined 24 .established = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article107Paragraph1.expected .established 35 .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article107Paragraph1.expected .established 36 .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article107Paragraph1.expected .negated 24 .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article107Paragraph1_gates (monthsSinceDeparture : Nat) :
    monthsSinceDeparture < 24 →
      (article107Paragraph1.expected .undetermined monthsSinceDeparture .established).first = .established := by
  intro h
  simp [article107Paragraph1, h, FactStatus.and]

theorem article107Paragraph1_characterization (leaderOrCountyAbove : FactStatus) (monthsSinceDeparture : Nat) (directlyRelated : FactStatus) :
    ((article107Paragraph1.expected leaderOrCountyAbove monthsSinceDeparture directlyRelated).first =
      (((if monthsSinceDeparture < 24 then FactStatus.established
         else if monthsSinceDeparture < 36 then leaderOrCountyAbove
         else FactStatus.negated).and directlyRelated))) ∧
    (36 ≤ monthsSinceDeparture →
      (article107Paragraph1.expected leaderOrCountyAbove monthsSinceDeparture directlyRelated).first = .negated) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [article107Paragraph1, Nat.not_lt.mpr (by omega : 24 ≤ monthsSinceDeparture),
    Nat.not_lt.mpr h]
  cases directlyRelated <;> rfl

@[legal_model] def article107Paragraph2 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 107, "2"⟩, "由其原所在机关的同级公务员主管部门责令限期改正"⟩
     methods := [.literal]
     conclusion := "由其原所在机关的同级公务员主管部门责令限期改正"
     scopeNote := "只核第107条第2款责令限期改正触发：违反第107条第1款离职后任职或者营利活动限制时，第一项为由原所在机关的同级公务员主管部门责令限期改正触发；镜像规范层原文仅存此分句且无句末标点，违法所得没收等其余处置未见于镜像、未建模并披露，不补造引文。"
     externalFacts := ["是否违反本法第一百零七条第一款离职后任职或者营利活动限制"] },
   fun violatedPostDepartureRestriction => ⟨violatedPostDepartureRestriction, .negated, .negated, .negated⟩⟩

theorem article107Paragraph2_established :
    article107Paragraph2.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article107Paragraph2.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article107Paragraph2.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article107Paragraph2_gates :
    (article107Paragraph2.expected .undetermined).first = .undetermined ∧
    (article107Paragraph2.expected .negated).first = .negated := by
  decide

theorem article107Paragraph2_characterization (violatedPostDepartureRestriction : FactStatus) :
    (article107Paragraph2.expected violatedPostDepartureRestriction).first = violatedPostDepartureRestriction :=
  rfl

@[legal_model] def article108 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 108, "1"⟩, "公务员主管部门的工作人员，违反本法规定，滥用职权、玩忽职守、徇私舞弊，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，给予处分或者由监察机关依法给予政务处分。"⟩
     methods := [.literal]
     conclusion := "公务员主管部门的工作人员，违反本法规定，滥用职权、玩忽职守、徇私舞弊，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，给予处分或者由监察机关依法给予政务处分。"
     scopeNote := "只核第108条两项分流：公务员主管部门工作人员违反本法规定且滥用职权、玩忽职守、徇私舞弊三者任一成立时，构成犯罪的依第一项追究刑事责任，尚不构成犯罪的依第二项给予处分或者政务处分，两条处分路径系或者关系；构成犯罪未定时两项均保留未定、不塌陷为否定。违反本法规定以三项列举行为之析取编码并在此披露。"
     externalFacts := ["主体是否为公务员主管部门的工作人员", "是否滥用职权", "是否玩忽职守", "是否徇私舞弊", "是否构成犯罪"] },
   fun subjectIsCompetentAuthorityStaff abuseOfPower derelictionOfDuty favoritism constitutesCrime => ⟨((subjectIsCompetentAuthorityStaff.and ((abuseOfPower.or derelictionOfDuty).or favoritism)).and constitutesCrime), ((subjectIsCompetentAuthorityStaff.and ((abuseOfPower.or derelictionOfDuty).or favoritism)).and constitutesCrime.not), .negated, .negated⟩⟩

theorem article108_established :
    article108.expected .established .negated .established .undetermined .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article108.expected .established .established .negated .negated .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article108.expected .established .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article108_gates :
    (article108.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article108.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article108_characterization (subjectIsCompetentAuthorityStaff : FactStatus) (abuseOfPower : FactStatus) (derelictionOfDuty : FactStatus) (favoritism : FactStatus) (constitutesCrime : FactStatus) :
    (article108.expected subjectIsCompetentAuthorityStaff abuseOfPower derelictionOfDuty favoritism constitutesCrime).first = ((subjectIsCompetentAuthorityStaff.and ((abuseOfPower.or derelictionOfDuty).or favoritism)).and constitutesCrime) ∧
    (article108.expected subjectIsCompetentAuthorityStaff abuseOfPower derelictionOfDuty favoritism constitutesCrime).second = ((subjectIsCompetentAuthorityStaff.and ((abuseOfPower.or derelictionOfDuty).or favoritism)).and constitutesCrime.not) :=
  ⟨rfl, rfl⟩

@[legal_model] def article109 :
    LegalModel (FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 109, "1"⟩, "在公务员录用、聘任等工作中，有隐瞒真实信息、弄虚作假、考试作弊、扰乱考试秩序等行为的，由公务员主管部门根据情节作出考试成绩无效、取消资格、限制报考等处理；情节严重的，依法追究法律责任。"⟩
     methods := [.literal]
     conclusion := "在公务员录用、聘任等工作中，有隐瞒真实信息、弄虚作假、考试作弊、扰乱考试秩序等行为的，由公务员主管部门根据情节作出考试成绩无效、取消资格、限制报考等处理；情节严重的，依法追究法律责任。"
     scopeNote := "只核第109条两项：录用、聘任等工作中实施隐瞒真实信息、弄虚作假、考试作弊、扰乱考试秩序等行为时第一项为公务员主管部门根据情节作出考试成绩无效、取消资格、限制报考等处理之触发，具体处理按情节裁量、等字所指其他行为与处理以带本条限定外部事实入参；情节严重时第二项为依法追究法律责任触发，情节严重未定不污染第一项。"
     externalFacts := ["是否在公务员录用、聘任等工作中实施本法第一百零九条所列等行为", "是否情节严重"] },
   fun listedConductArticle109 seriousCircumstances => ⟨listedConductArticle109, (listedConductArticle109.and seriousCircumstances), .negated, .negated⟩⟩

theorem article109_established :
    article109.expected .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article109.expected .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article109.expected .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article109_gates :
    (article109.expected .undetermined .undetermined).first = .undetermined ∧
    (article109.expected .negated .negated).first = .negated := by
  decide

theorem article109_characterization (listedConductArticle109 : FactStatus) (seriousCircumstances : FactStatus) :
    (article109.expected listedConductArticle109 seriousCircumstances).first = listedConductArticle109 ∧
    (article109.expected listedConductArticle109 seriousCircumstances).second = (listedConductArticle109.and seriousCircumstances) :=
  ⟨rfl, rfl⟩

@[legal_model] def article110 :
    LegalModel (FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_045", "2019-06-01", 110, "1"⟩, "机关因错误的人事处理对公务员造成名誉损害的，应当赔礼道歉、恢复名誉、消除影响；造成经济损失的，应当依法给予赔偿。"⟩
     methods := [.literal]
     conclusion := "机关因错误的人事处理对公务员造成名誉损害的，应当赔礼道歉、恢复名誉、消除影响；造成经济损失的，应当依法给予赔偿。"
     scopeNote := "只核第110条两项救济：机关因错误的人事处理对公务员造成名誉损害时第一项为赔礼道歉、恢复名誉、消除影响触发；造成经济损失时第二项为依法给予赔偿触发；两项损害并列独立，名誉损害未定不污染经济损失赔偿，赔偿数额不在本条结论内。"
     externalFacts := ["机关是否作出错误的人事处理", "是否对公务员造成名誉损害", "是否造成经济损失"] },
   fun erroneousPersonnelDecision reputationHarm economicLoss => ⟨(erroneousPersonnelDecision.and reputationHarm), (erroneousPersonnelDecision.and economicLoss), .negated, .negated⟩⟩

theorem article110_established :
    article110.expected .established .undetermined .established = ⟨.undetermined, .established, .negated, .negated⟩ ∧
    article110.expected .established .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article110.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article110_gates :
    (article110.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article110.expected .negated .negated .negated).first = .negated := by
  decide

theorem article110_characterization (erroneousPersonnelDecision : FactStatus) (reputationHarm : FactStatus) (economicLoss : FactStatus) :
    (article110.expected erroneousPersonnelDecision reputationHarm economicLoss).first = (erroneousPersonnelDecision.and reputationHarm) ∧
    (article110.expected erroneousPersonnelDecision reputationHarm economicLoss).second = (erroneousPersonnelDecision.and economicLoss) :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.CivilServant.SupervisionLiability
