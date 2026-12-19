import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第61至74条 · 妨害社会管理行为处罚档次

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条与第47至60条、既有登记第27条、
传唤询问专题（第96条起）与条号转致专题不触碰。

本专题只核第三章第四节第61至74条：第61条阻碍
执行职务；第62条招摇撞骗；第63条伪造变造买卖
公文证件印章与票证；第64条船舶擅自进入停靠；
第65条社会组织与许可行业；第66条煽动策划非法
集会游行示威；第67条旅馆业登记与报告；第68条
房屋出租登记与报告；第69条登记信息行业；第70条
窃听窃照器材；第71条典当与收购；第72条妨害
执法与赃物；第73条违反禁止令告诫书保护措施；
第74条被关押人脱逃。第75条起不在本专题内。

第61、63、65、67、71、72、73条引文止于镜像规范
层所载冒号，列举行为据镜像条件字段逐项独立入参、
不编造镜像外文字，在范围说明中写明；第63条第四项
与第72条第四项镜像条件字段截断，完整范围待法学
复核与语料补齐。并列行为、并列主体、并列处置逐项
独立入参；合取与析取为强克莱尼语义，任一析取分支
确立时析取即确立，未定只在可能影响结果时传播、
不塌陷为否定、也不污染无关结论。拘留以日计、
罚款以分计（整数分）；「五日以下」等条文未明示
下限者下限以零计。情节档位未定时处罚档位未定、
数值字段为零，不编码为无处罚；警告或者罚款、
拘留或者警告、拘留或者罚款、可以并处罚款、
并处罚款分别入档，未设该处置的档位记为否定。
从重处罚、予以取缔、可以吊销、依照他法处罚与
处警告以附随处置入档、数值字段为零不表示无处置，
见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.SocialAdministration
open CnLaw CnLaw.Organization

/-- 处罚档位结论：状态、拘留日数区间、罚款分区间、警告替代、罚款替代、可以并处罚款、并处罚款与两项附随处置触发状态；状态未确立时数值字段为零。 -/
@[legal_model] structure PenaltyOutcome where
  status : FactStatus
  detentionMinDays : Nat
  detentionMaxDays : Nat
  fineMinFen : Nat
  fineMaxFen : Nat
  warningAlternative : FactStatus
  fineAlternative : FactStatus
  optionalFine : FactStatus
  mandatoryFine : FactStatus
  firstAncillary : FactStatus
  secondAncillary : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "单档处罚门控：行为确立时取该档，行为未定时结论未定，行为否定时结论否定"]
def singleOutcome (act : FactStatus) (tier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act with
  | .established => tier
  | .undetermined => undeterminedTier
  | .negated => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "两档处罚门控：行为与情节档位均确立或否定时取相应档，任一未定且可能影响档位时结论未定，行为否定时结论否定"]
def tierOutcome (act severity : FactStatus) (baseTier altTier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act, severity with
  | .established, .established => altTier
  | .established, .negated => baseTier
  | .established, .undetermined => undeterminedTier
  | .undetermined, _ => undeterminedTier
  | .negated, _ => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "单档处罚确证条件，供各条刻画证明"]
theorem singleOutcome_status_established_iff (act : FactStatus) (tier undeterminedTier : PenaltyOutcome)
    (htier : tier.status = .established) (hundet : undeterminedTier.status = .undetermined) :
    (singleOutcome act tier undeterminedTier).status = .established ↔ act = .established := by
  cases act <;> simp [singleOutcome, htier, hundet]

@[legal_auxiliary "两档处罚确证条件，供各条刻画证明"]
theorem tierOutcome_status_established_iff (act severity : FactStatus)
    (baseTier altTier undeterminedTier : PenaltyOutcome)
    (hbase : baseTier.status = .established) (halt : altTier.status = .established)
    (hundet : undeterminedTier.status = .undetermined) :
    (tierOutcome act severity baseTier altTier undeterminedTier).status = .established ↔
      act = .established ∧ (severity = .established ∨ severity = .negated) := by
  cases act <;> cases severity <;> simp [tierOutcome, hbase, halt, hundet]


@[legal_model] def article61Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 61, "1"⟩, "有下列行为之一的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "拒不执行人民政府在紧急状态情况下依法发布的决定、命令，阻碍国家机关工作人员依法执行职务，阻碍执行紧急任务的消防车、救护车、工程抢险车、警车或者执行上述紧急任务的专用船舶通行，或者强行冲闯公安机关设置的警戒带、警戒区或者检查点四类行为之一的，处警告或者五百元以下罚款；情节严重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第61条第1款两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，阻碍紧急任务车辆与专用船舶、强行冲闯警戒带警戒区与检查点分别入参；基础档警告或者罚款替代，情节严重未定时档位未定。"
     externalFacts := ["是否拒不执行人民政府在紧急状态情况下依法发布的决定、命令", "是否阻碍国家机关工作人员依法执行职务", "是否阻碍执行紧急任务的消防车、救护车、工程抢险车或者警车通行", "是否阻碍执行紧急任务的专用船舶通行", "是否强行冲闯公安机关设置的警戒带或者警戒区", "是否强行冲闯公安机关设置的检查点", "情节是否严重"] },
   fun refuseEmergencyOrder obstructStateStaff obstructEmergencyVehicle obstructDedicatedShip forceCordon forceCheckpoint serious => tierOutcome (((((refuseEmergencyOrder.or obstructStateStaff).or obstructEmergencyVehicle).or obstructDedicatedShip).or forceCordon).or forceCheckpoint) serious ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article61Paragraph1_established :
    article61Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article61Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article61Paragraph1_gates :
    (article61Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article61Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article61Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article61Paragraph1_characterization (refuseEmergencyOrder : FactStatus) (obstructStateStaff : FactStatus) (obstructEmergencyVehicle : FactStatus) (obstructDedicatedShip : FactStatus) (forceCordon : FactStatus) (forceCheckpoint : FactStatus) (serious : FactStatus) :
    ((article61Paragraph1.expected refuseEmergencyOrder obstructStateStaff obstructEmergencyVehicle obstructDedicatedShip forceCordon forceCheckpoint serious).status = .established ↔
      (((((refuseEmergencyOrder.or obstructStateStaff).or obstructEmergencyVehicle).or obstructDedicatedShip).or forceCordon).or forceCheckpoint) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article61Paragraph2 :
    LegalModel (FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 61, "2"⟩, "阻碍人民警察依法执行职务的，从重处罚。"⟩
     methods := [.literal]
     conclusion := "阻碍人民警察依法执行职务的，从重处罚。"
     scopeNote := "只核第61条第2款从重处罚触发；第一项附随结论为从重处罚，从重幅度依第61条第1款档次与总则规定、本模型不另设数值档次，数值字段为零不表示无处罚。"
     externalFacts := ["是否阻碍人民警察依法执行职务"] },
   fun obstructPolice => singleOutcome (obstructPolice) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article61Paragraph2_established :
    article61Paragraph2.expected .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article61Paragraph2_gates :
    (article61Paragraph2.expected .undetermined).status = .undetermined ∧
    (article61Paragraph2.expected .undetermined).detentionMaxDays = 0 ∧
    (article61Paragraph2.expected .negated).status = .negated := by
  decide

theorem article61Paragraph2_characterization (obstructPolice : FactStatus) :
    ((article61Paragraph2.expected obstructPolice).status = .established ↔
      (obstructPolice) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article62Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 62, "1"⟩, "冒充国家机关工作人员招摇撞骗的，处十日以上十五日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "冒充国家机关工作人员招摇撞骗的，处十日以上十五日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以上十日以下拘留。"
     scopeNote := "只核第62条第1款两档；冒充国家机关工作人员与招摇撞骗须同时确立；基础档可以并处罚款，情节较轻未定时档位未定。"
     externalFacts := ["是否冒充国家机关工作人员", "是否招摇撞骗", "情节是否较轻"] },
   fun impersonateStateOrgan swindle minor => tierOutcome (impersonateStateOrgan.and swindle) minor ⟨.established, 10, 15, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article62Paragraph1_established :
    article62Paragraph1.expected .established .established .negated = ⟨.established, 10, 15, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article62Paragraph1.expected .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article62Paragraph1_gates :
    (article62Paragraph1.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article62Paragraph1.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article62Paragraph1.expected .negated .negated .negated).status = .negated := by
  decide

theorem article62Paragraph1_characterization (impersonateStateOrgan : FactStatus) (swindle : FactStatus) (minor : FactStatus) :
    ((article62Paragraph1.expected impersonateStateOrgan swindle minor).status = .established ↔
      (impersonateStateOrgan.and swindle) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article62Paragraph2 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 62, "2"⟩, "冒充军警人员招摇撞骗的，从重处罚。"⟩
     methods := [.literal]
     conclusion := "冒充军警人员招摇撞骗的，从重处罚。"
     scopeNote := "只核第62条第2款从重处罚触发；冒充军警人员与招摇撞骗须同时确立，第一项附随结论为从重处罚，从重幅度依第62条第1款档次与总则规定、本模型不另设数值档次，数值字段为零不表示无处罚。"
     externalFacts := ["是否冒充军警人员", "是否招摇撞骗"] },
   fun impersonateMilitaryPolice swindle => singleOutcome (impersonateMilitaryPolice.and swindle) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article62Paragraph2_established :
    article62Paragraph2.expected .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article62Paragraph2_gates :
    (article62Paragraph2.expected .undetermined .undetermined).status = .undetermined ∧
    (article62Paragraph2.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article62Paragraph2.expected .negated .negated).status = .negated := by
  decide

theorem article62Paragraph2_characterization (impersonateMilitaryPolice : FactStatus) (swindle : FactStatus) :
    ((article62Paragraph2.expected impersonateMilitaryPolice swindle).status = .established ↔
      (impersonateMilitaryPolice.and swindle) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article62Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 62, "3"⟩, "盗用、冒用个人、组织的身份、名义或者以其他虚假身份招摇撞骗的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "盗用、冒用个人、组织的身份、名义或者以其他虚假身份招摇撞骗的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第62条第3款两档；盗用身份名义、冒用身份名义、其他虚假身份逐项独立入参、任一确立并与招摇撞骗同时确立即可；基础档拘留或者罚款替代、五日以下下限以零日计，情节较重未定时档位未定。"
     externalFacts := ["是否盗用个人、组织的身份或者名义", "是否冒用个人、组织的身份或者名义", "是否以其他虚假身份", "是否招摇撞骗", "情节是否较重"] },
   fun stealUseIdentity assumeIdentity otherFalseIdentity swindle heavier => tierOutcome (((stealUseIdentity.or assumeIdentity).or otherFalseIdentity).and swindle) heavier ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article62Paragraph3_established :
    article62Paragraph3.expected .established .established .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article62Paragraph3.expected .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article62Paragraph3_gates :
    (article62Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article62Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article62Paragraph3.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article62Paragraph3_characterization (stealUseIdentity : FactStatus) (assumeIdentity : FactStatus) (otherFalseIdentity : FactStatus) (swindle : FactStatus) (heavier : FactStatus) :
    ((article62Paragraph3.expected stealUseIdentity assumeIdentity otherFalseIdentity swindle heavier).status = .established ↔
      (((stealUseIdentity.or assumeIdentity).or otherFalseIdentity).and swindle) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 63, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处三千元以下罚款："⟩
     methods := [.literal]
     conclusion := "伪造、变造或者买卖国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件、印章，出租、出借上述公文、证件、证明文件、印章供他人非法使用，买卖或者使用伪造、变造的上述公文、证件、证明文件、印章，或者伪造、变造或者倒卖车票、船票、航空客票、文艺（镜像条件字段至此截断）等四类行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留，可以并处三千元以下罚款。"
     scopeNote := "只核第63条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，伪造变造与买卖、出租与出借并供他人非法使用、买卖与使用伪造变造件分别入参；镜像条件字段第四项止于「文艺」二字、其后文字镜像未载，本专题只按镜像所载伪造、变造、倒卖车票船票航空客票文艺字样入参、不编造镜像外文字，第四项完整范围待法学复核与语料补齐；两档均可以并处罚款，情节较轻未定时档位未定。"
     externalFacts := ["是否伪造或者变造国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件或者印章", "是否买卖国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件或者印章", "是否出租国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件或者印章", "是否出借国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件或者印章", "是否供他人非法使用", "是否买卖伪造、变造的国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件或者印章", "是否使用伪造、变造的国家机关、人民团体、企业、事业单位或者其他组织的公文、证件、证明文件或者印章", "是否伪造或者变造车票、船票、航空客票或者镜像所载文艺字样票证", "是否倒卖车票、船票、航空客票或者镜像所载文艺字样票证", "情节是否较轻"] },
   fun forgeAlterDocuments tradeDocuments rentDocuments lendDocuments forIllegalUse tradeForgedDocuments useForgedDocuments forgeAlterTickets scalpTickets minor => tierOutcome ((((((((forgeAlterDocuments.or tradeDocuments).or ((rentDocuments.or lendDocuments).and forIllegalUse)).or tradeForgedDocuments).or useForgedDocuments).or forgeAlterTickets).or scalpTickets))) minor ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article63_established :
    article63.expected .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article63.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article63_gates :
    (article63.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article63.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article63.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article63_characterization (forgeAlterDocuments : FactStatus) (tradeDocuments : FactStatus) (rentDocuments : FactStatus) (lendDocuments : FactStatus) (forIllegalUse : FactStatus) (tradeForgedDocuments : FactStatus) (useForgedDocuments : FactStatus) (forgeAlterTickets : FactStatus) (scalpTickets : FactStatus) (minor : FactStatus) :
    ((article63.expected forgeAlterDocuments tradeDocuments rentDocuments lendDocuments forIllegalUse tradeForgedDocuments useForgedDocuments forgeAlterTickets scalpTickets minor).status = .established ↔
      ((((((((forgeAlterDocuments.or tradeDocuments).or ((rentDocuments.or lendDocuments).and forIllegalUse)).or tradeForgedDocuments).or useForgedDocuments).or forgeAlterTickets).or scalpTickets))) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 64, "1"⟩, "船舶擅自进入、停靠国家禁止、限制进入的水域或者岛屿的，对船舶负责人及有关责任人员处一千元以上二千元以下罚款；情节严重的，处五日以下拘留，可以并处二千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "船舶擅自进入、停靠国家禁止、限制进入的水域或者岛屿的，对船舶负责人及有关责任人员处一千元以上二千元以下罚款；情节严重的，处五日以下拘留，可以并处二千元以下罚款。"
     scopeNote := "只核第64条两档；船舶负责人及有关责任人员主体、擅自进入或者停靠、禁止或者限制进入的水域或者岛屿须同时确立，进入与停靠、禁止与限制分别入参；基础档只处罚款并有一千元下限，情节严重档五日以下拘留下限以零日计、可以并处罚款，情节严重未定时档位未定。"
     externalFacts := ["是否为船舶负责人或者有关责任人员", "船舶是否擅自进入国家禁止、限制进入的水域或者岛屿", "船舶是否擅自停靠国家禁止、限制进入的水域或者岛屿", "所涉水域或者岛屿是否为国家禁止进入", "所涉水域或者岛屿是否为国家限制进入", "情节是否严重"] },
   fun shipResponsiblePerson unauthorizedEnter unauthorizedDock prohibitedArea restrictedArea serious => tierOutcome (shipResponsiblePerson.and ((unauthorizedEnter.or unauthorizedDock).and (prohibitedArea.or restrictedArea))) serious ⟨.established, 0, 0, 100000, 200000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article64_established :
    article64.expected .established .established .established .established .established .negated = ⟨.established, 0, 0, 100000, 200000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article64.expected .established .established .established .established .established .established = ⟨.established, 0, 5, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article64_gates :
    (article64.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article64.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article64.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article64_characterization (shipResponsiblePerson : FactStatus) (unauthorizedEnter : FactStatus) (unauthorizedDock : FactStatus) (prohibitedArea : FactStatus) (restrictedArea : FactStatus) (serious : FactStatus) :
    ((article64.expected shipResponsiblePerson unauthorizedEnter unauthorizedDock prohibitedArea restrictedArea serious).status = .established ↔
      (shipResponsiblePerson.and ((unauthorizedEnter.or unauthorizedDock).and (prohibitedArea.or restrictedArea))) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article65Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 65, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留或者一千元以上三千元以下罚款："⟩
     methods := [.literal]
     conclusion := "违反国家规定、未经注册登记、以社会团体、基金会、社会服务机构等社会组织名义进行活动、被取缔后仍进行活动，被依法撤销登记或者吊销登记证书的社会团体、基金会、社会服务机构等社会组织仍以原社会组织名义进行活动，或者未经许可擅自经营按照国家规定需要由公安机关许可的行业三类行为之一的，处十日以上十五日以下拘留，可以并处五千元以下罚款；情节较轻的，处五日以上十日以下拘留或者一千元以上三千元以下罚款。"
     scopeNote := "只核第65条第1款两档；引文止于镜像规范层所载冒号，三项列举行为据镜像条件字段逐项独立入参，第一项违反国家规定、未经注册登记、以社会组织名义活动、被取缔后仍活动须同时确立，第二项被撤销登记或者吊销登记证书与仍以原名义活动须同时确立，第三项未经许可与擅自经营须同时确立；基础档可以并处罚款，情节较轻档拘留或者罚款替代且罚款有一千元下限，情节较轻未定时档位未定。"
     externalFacts := ["是否违反国家规定", "是否未经注册登记", "是否以社会团体、基金会、社会服务机构等社会组织名义进行活动", "被取缔后是否仍进行活动", "是否为被依法撤销登记的社会团体、基金会、社会服务机构等社会组织", "是否为被吊销登记证书的社会团体、基金会、社会服务机构等社会组织", "是否仍以原社会组织名义进行活动", "是否未经许可", "是否擅自经营按照国家规定需要由公安机关许可的行业", "情节是否较轻"] },
   fun violateStateRules unregistered actInSocialOrgName continueAfterBan registrationRevoked certificateRevoked actInOriginalName withoutPermission operateLicensedIndustry minor => tierOutcome ((((violateStateRules.and unregistered).and actInSocialOrgName).and continueAfterBan).or (((registrationRevoked.or certificateRevoked).and actInOriginalName).or (withoutPermission.and operateLicensedIndustry))) minor ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article65Paragraph1_established :
    article65Paragraph1.expected .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article65Paragraph1.expected .established .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article65Paragraph1_gates :
    (article65Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article65Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article65Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article65Paragraph1_characterization (violateStateRules : FactStatus) (unregistered : FactStatus) (actInSocialOrgName : FactStatus) (continueAfterBan : FactStatus) (registrationRevoked : FactStatus) (certificateRevoked : FactStatus) (actInOriginalName : FactStatus) (withoutPermission : FactStatus) (operateLicensedIndustry : FactStatus) (minor : FactStatus) :
    ((article65Paragraph1.expected violateStateRules unregistered actInSocialOrgName continueAfterBan registrationRevoked certificateRevoked actInOriginalName withoutPermission operateLicensedIndustry minor).status = .established ↔
      ((((violateStateRules.and unregistered).and actInSocialOrgName).and continueAfterBan).or (((registrationRevoked.or certificateRevoked).and actInOriginalName).or (withoutPermission.and operateLicensedIndustry))) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article65Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 65, "2"⟩, "有前款第三项行为的，予以取缔。被取缔一年以内又实施的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "有前款第三项行为的，予以取缔。被取缔一年以内又实施的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款。"
     scopeNote := "只核第65条第2款；有前款第三项行为即未经许可擅自经营需要公安机关许可行业，第一项附随结论为予以取缔，两档均确立；被取缔与一年以内又实施须同时确立才进入拘留并处罚款档，罚款有三千元下限，被取缔后又实施未定时档位未定。"
     externalFacts := ["是否有前款第三项行为", "是否已被取缔", "被取缔一年以内是否又实施"] },
   fun item3Act banned repeatWithinOneYear => tierOutcome (item3Act) (banned.and repeatWithinOneYear) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.established, 10, 15, 300000, 500000, .negated, .negated, .negated, .established, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article65Paragraph2_established :
    article65Paragraph2.expected .established .negated .negated = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ∧
    article65Paragraph2.expected .established .established .established = ⟨.established, 10, 15, 300000, 500000, .negated, .negated, .negated, .established, .established, .negated⟩ := by
  decide

theorem article65Paragraph2_gates :
    (article65Paragraph2.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article65Paragraph2.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article65Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article65Paragraph2_characterization (item3Act : FactStatus) (banned : FactStatus) (repeatWithinOneYear : FactStatus) :
    ((article65Paragraph2.expected item3Act banned repeatWithinOneYear).status = .established ↔
      (item3Act) = .established ∧ (((banned.and repeatWithinOneYear)) = .established ∨ ((banned.and repeatWithinOneYear)) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article65Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 65, "3"⟩, "取得公安机关许可的经营者，违反国家有关管理规定，情节严重的，公安机关可以吊销许可证件。"⟩
     methods := [.literal]
     conclusion := "取得公安机关许可的经营者，违反国家有关管理规定，情节严重的，公安机关可以吊销许可证件。"
     scopeNote := "只核第65条第3款吊销资格触发；取得公安机关许可的经营者、违反国家有关管理规定、情节严重须同时确立，第一项附随结论为公安机关可以吊销许可证件之资格、非必然吊销，本款未设拘留罚款档次、数值字段为零不表示无处置。"
     externalFacts := ["是否为取得公安机关许可的经营者", "是否违反国家有关管理规定", "情节是否严重"] },
   fun licensedOperator violateManagementRules serious => singleOutcome ((licensedOperator.and violateManagementRules).and serious) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article65Paragraph3_established :
    article65Paragraph3.expected .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article65Paragraph3_gates :
    (article65Paragraph3.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article65Paragraph3.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article65Paragraph3.expected .negated .negated .negated).status = .negated := by
  decide

theorem article65Paragraph3_characterization (licensedOperator : FactStatus) (violateManagementRules : FactStatus) (serious : FactStatus) :
    ((article65Paragraph3.expected licensedOperator violateManagementRules serious).status = .established ↔
      ((licensedOperator.and violateManagementRules).and serious) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article66 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 66, "1"⟩, "煽动、策划非法集会、游行、示威，不听劝阻的，处十日以上十五日以下拘留。"⟩
     methods := [.literal]
     conclusion := "煽动、策划非法集会、游行、示威，不听劝阻的，处十日以上十五日以下拘留。"
     scopeNote := "只核第66条一档；煽动与策划、非法集会游行示威三类、不听劝阻逐项独立入参，煽动或者策划、集会游行示威任一、与不听劝阻须同时确立。"
     externalFacts := ["是否煽动", "是否策划", "是否为非法集会", "是否为非法游行", "是否为非法示威", "是否不听劝阻"] },
   fun incite plan illegalAssembly illegalParade illegalDemonstration refuseDissuasion => singleOutcome (((incite.or plan).and ((illegalAssembly.or illegalParade).or illegalDemonstration)).and refuseDissuasion) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article66_established :
    article66.expected .established .established .established .established .established .established = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article66_gates :
    (article66.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article66.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article66.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article66_characterization (incite : FactStatus) (plan : FactStatus) (illegalAssembly : FactStatus) (illegalParade : FactStatus) (illegalDemonstration : FactStatus) (refuseDissuasion : FactStatus) :
    ((article66.expected incite plan illegalAssembly illegalParade illegalDemonstration refuseDissuasion).status = .established ↔
      (((incite.or plan).and ((illegalAssembly.or illegalParade).or illegalDemonstration)).and refuseDissuasion) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article67Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 67, "1"⟩, "从事旅馆业经营活动不按规定登记住宿人员姓名、有效身份证件种类和号码等信息的，或者为身份不明、拒绝登记身份信息的人提供住宿服务的，对其直接负责的主管人员和其他直接责任人员处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"⟩
     methods := [.literal]
     conclusion := "从事旅馆业经营活动不按规定登记住宿人员姓名、有效身份证件种类和号码等信息的，或者为身份不明、拒绝登记身份信息的人提供住宿服务的，对其直接负责的主管人员和其他直接责任人员处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"
     scopeNote := "只核第67条第1款两档；旅馆业经营活动、直接负责的主管人员和其他直接责任人员主体须同时确立，不按规定登记与为身份不明或者拒绝登记身份信息的人提供住宿分别入参；基础档罚款有五百元下限，情节较轻档警告或者罚款替代，情节较轻未定时档位未定。"
     externalFacts := ["是否从事旅馆业经营活动", "是否为直接负责的主管人员或者其他直接责任人员", "是否不按规定登记住宿人员姓名、有效身份证件种类和号码等信息", "是否为身份不明的人提供住宿服务", "是否为拒绝登记身份信息的人提供住宿服务", "情节是否较轻"] },
   fun hotelOperation responsiblePerson failRegisterGuest lodgeUnknownIdentity lodgeRefusingRegistration minor => tierOutcome ((hotelOperation.and responsiblePerson).and ((failRegisterGuest.or lodgeUnknownIdentity).or lodgeRefusingRegistration)) minor ⟨.established, 0, 0, 50000, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article67Paragraph1_established :
    article67Paragraph1.expected .established .established .established .established .established .negated = ⟨.established, 0, 0, 50000, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article67Paragraph1.expected .established .established .established .established .established .established = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph1_gates :
    (article67Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article67Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article67Paragraph1.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article67Paragraph1_characterization (hotelOperation : FactStatus) (responsiblePerson : FactStatus) (failRegisterGuest : FactStatus) (lodgeUnknownIdentity : FactStatus) (lodgeRefusingRegistration : FactStatus) (minor : FactStatus) :
    ((article67Paragraph1.expected hotelOperation responsiblePerson failRegisterGuest lodgeUnknownIdentity lodgeRefusingRegistration minor).status = .established ↔
      ((hotelOperation.and responsiblePerson).and ((failRegisterGuest.or lodgeUnknownIdentity).or lodgeRefusingRegistration)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article67Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 67, "2"⟩, "实施前款行为，妨害反恐怖主义工作进行，违反《中华人民共和国反恐怖主义法》规定的，依照其规定处罚。"⟩
     methods := [.literal]
     conclusion := "实施前款行为，妨害反恐怖主义工作进行，违反《中华人民共和国反恐怖主义法》规定的，依照其规定处罚。"
     scopeNote := "只核第67条第2款转致触发；实施前款行为、妨害反恐怖主义工作进行、违反反恐怖主义法规定须同时确立，第一项附随结论为依照反恐怖主义法规定处罚，本款未设本法处罚档次、数值字段为零不表示无处罚。"
     externalFacts := ["是否实施前款行为", "是否妨害反恐怖主义工作进行", "是否违反《中华人民共和国反恐怖主义法》规定"] },
   fun priorParagraphAct hinderCounterterrorism violateCounterterrorismLaw => singleOutcome ((priorParagraphAct.and hinderCounterterrorism).and violateCounterterrorismLaw) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article67Paragraph2_established :
    article67Paragraph2.expected .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article67Paragraph2_gates :
    (article67Paragraph2.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article67Paragraph2.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article67Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article67Paragraph2_characterization (priorParagraphAct : FactStatus) (hinderCounterterrorism : FactStatus) (violateCounterterrorismLaw : FactStatus) :
    ((article67Paragraph2.expected priorParagraphAct hinderCounterterrorism violateCounterterrorismLaw).status = .established ↔
      ((priorParagraphAct.and hinderCounterterrorism).and violateCounterterrorismLaw) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article67Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 67, "3"⟩, "从事旅馆业经营活动有下列行为之一的，对其直接负责的主管人员和其他直接责任人员处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款："⟩
     methods := [.literal]
     conclusion := "从事旅馆业经营活动，明知住宿人员违反规定将危险物质带入住宿区域不予制止，明知住宿人员是犯罪嫌疑人员或者被公安机关通缉的人员不向公安机关报告，或者明知住宿人员利用旅馆实施犯罪活动不向公安机关报告三类行为之一的，对其直接负责的主管人员和其他直接责任人员处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款。"
     scopeNote := "只核第67条第3款两档；引文止于镜像规范层所载冒号，三项列举行为据镜像条件字段逐项独立入参，旅馆业经营活动与直接负责的主管人员和其他直接责任人员主体须同时确立；基础档罚款有一千元下限，情节严重档五日以下拘留下限以零日计、可以并处三千元以上罚款，情节严重未定时档位未定。"
     externalFacts := ["是否从事旅馆业经营活动", "是否为直接负责的主管人员或者其他直接责任人员", "是否明知住宿人员违反规定将危险物质带入住宿区域而不予制止", "是否明知住宿人员是犯罪嫌疑人员或者被公安机关通缉的人员而不向公安机关报告", "是否明知住宿人员利用旅馆实施犯罪活动而不向公安机关报告", "情节是否严重"] },
   fun hotelOperation responsiblePerson knowDangerousNoStop knowSuspectNoReport knowCrimeUseNoReport serious => tierOutcome ((hotelOperation.and responsiblePerson).and ((knowDangerousNoStop.or knowSuspectNoReport).or knowCrimeUseNoReport)) serious ⟨.established, 0, 0, 100000, 300000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 300000, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article67Paragraph3_established :
    article67Paragraph3.expected .established .established .established .established .established .negated = ⟨.established, 0, 0, 100000, 300000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article67Paragraph3.expected .established .established .established .established .established .established = ⟨.established, 0, 5, 300000, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article67Paragraph3_gates :
    (article67Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article67Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article67Paragraph3.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article67Paragraph3_characterization (hotelOperation : FactStatus) (responsiblePerson : FactStatus) (knowDangerousNoStop : FactStatus) (knowSuspectNoReport : FactStatus) (knowCrimeUseNoReport : FactStatus) (serious : FactStatus) :
    ((article67Paragraph3.expected hotelOperation responsiblePerson knowDangerousNoStop knowSuspectNoReport knowCrimeUseNoReport serious).status = .established ↔
      ((hotelOperation.and responsiblePerson).and ((knowDangerousNoStop.or knowSuspectNoReport).or knowCrimeUseNoReport)) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article68Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 68, "1"⟩, "房屋出租人将房屋出租给身份不明、拒绝登记身份信息的人的，或者不按规定登记承租人姓名、有效身份证件种类和号码等信息的，处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"⟩
     methods := [.literal]
     conclusion := "房屋出租人将房屋出租给身份不明、拒绝登记身份信息的人的，或者不按规定登记承租人姓名、有效身份证件种类和号码等信息的，处五百元以上一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"
     scopeNote := "只核第68条第1款两档；房屋出租人主体须确立，出租给身份不明的人、出租给拒绝登记身份信息的人、不按规定登记承租人信息逐项独立入参；基础档罚款有五百元下限，情节较轻档警告或者罚款替代，情节较轻未定时档位未定。"
     externalFacts := ["是否为房屋出租人", "是否将房屋出租给身份不明的人", "是否将房屋出租给拒绝登记身份信息的人", "是否不按规定登记承租人姓名、有效身份证件种类和号码等信息", "情节是否较轻"] },
   fun landlord rentToUnknown rentToRefusing failRegisterTenant minor => tierOutcome (landlord.and ((rentToUnknown.or rentToRefusing).or failRegisterTenant)) minor ⟨.established, 0, 0, 50000, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article68Paragraph1_established :
    article68Paragraph1.expected .established .established .established .established .negated = ⟨.established, 0, 0, 50000, 100000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article68Paragraph1.expected .established .established .established .established .established = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article68Paragraph1_gates :
    (article68Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article68Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article68Paragraph1.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article68Paragraph1_characterization (landlord : FactStatus) (rentToUnknown : FactStatus) (rentToRefusing : FactStatus) (failRegisterTenant : FactStatus) (minor : FactStatus) :
    ((article68Paragraph1.expected landlord rentToUnknown rentToRefusing failRegisterTenant minor).status = .established ↔
      (landlord.and ((rentToUnknown.or rentToRefusing).or failRegisterTenant)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article68Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 68, "2"⟩, "房屋出租人明知承租人利用出租房屋实施犯罪活动，不向公安机关报告的，处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "房屋出租人明知承租人利用出租房屋实施犯罪活动，不向公安机关报告的，处一千元以上三千元以下罚款；情节严重的，处五日以下拘留，可以并处三千元以上五千元以下罚款。"
     scopeNote := "只核第68条第2款两档；房屋出租人主体、明知承租人利用出租房屋实施犯罪活动、不向公安机关报告须同时确立；基础档罚款有一千元下限，情节严重档五日以下拘留下限以零日计、可以并处三千元以上罚款，情节严重未定时档位未定。"
     externalFacts := ["是否为房屋出租人", "是否明知承租人利用出租房屋实施犯罪活动", "是否不向公安机关报告", "情节是否严重"] },
   fun landlord knowTenantCrime noReport serious => tierOutcome ((landlord.and knowTenantCrime).and noReport) serious ⟨.established, 0, 0, 100000, 300000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 300000, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article68Paragraph2_established :
    article68Paragraph2.expected .established .established .established .negated = ⟨.established, 0, 0, 100000, 300000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article68Paragraph2.expected .established .established .established .established = ⟨.established, 0, 5, 300000, 500000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article68Paragraph2_gates :
    (article68Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article68Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article68Paragraph2.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article68Paragraph2_characterization (landlord : FactStatus) (knowTenantCrime : FactStatus) (noReport : FactStatus) (serious : FactStatus) :
    ((article68Paragraph2.expected landlord knowTenantCrime noReport serious).status = .established ↔
      ((landlord.and knowTenantCrime).and noReport) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article69 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 69, "1"⟩, "娱乐场所和公章刻制、机动车修理、报废机动车回收行业经营者违反法律法规关于要求登记信息的规定，不登记信息的，处警告；拒不改正或者造成后果的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留或者三千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "娱乐场所和公章刻制、机动车修理、报废机动车回收行业经营者违反法律法规关于要求登记信息的规定，不登记信息的，处警告；拒不改正或者造成后果的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留或者三千元以下罚款。"
     scopeNote := "只核第69条两档；娱乐场所、公章刻制、机动车修理、报废机动车回收行业经营者四类主体逐项独立入参，违反登记信息规定与不登记信息须同时确立；基础档第一项附随结论为处警告，拒不改正或者造成后果且为直接负责的主管人员和其他直接责任人员时进入拘留或者罚款替代档、五日以下下限以零日计，责任人员主体未确立时不进入第二档。"
     externalFacts := ["是否为娱乐场所经营者", "是否为公章刻制行业经营者", "是否为机动车修理行业经营者", "是否为报废机动车回收行业经营者", "是否违反法律法规关于要求登记信息的规定", "是否不登记信息", "是否为直接负责的主管人员或者其他直接责任人员", "是否拒不改正", "是否造成后果"] },
   fun entertainmentOperator sealEngravingOperator vehicleRepairOperator scrapVehicleOperator violateRegistrationRules failRegister responsiblePerson refuseCorrect causeConsequence => tierOutcome (((((entertainmentOperator.or sealEngravingOperator).or vehicleRepairOperator).or scrapVehicleOperator).and violateRegistrationRules).and failRegister) (responsiblePerson.and (refuseCorrect.or causeConsequence)) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.established, 0, 5, 0, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article69_established :
    article69.expected .established .established .established .established .established .established .negated .negated .negated = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ∧
    article69.expected .established .established .established .established .established .established .established .established .established = ⟨.established, 0, 5, 0, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article69_gates :
    (article69.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article69.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article69.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article69_characterization (entertainmentOperator : FactStatus) (sealEngravingOperator : FactStatus) (vehicleRepairOperator : FactStatus) (scrapVehicleOperator : FactStatus) (violateRegistrationRules : FactStatus) (failRegister : FactStatus) (responsiblePerson : FactStatus) (refuseCorrect : FactStatus) (causeConsequence : FactStatus) :
    ((article69.expected entertainmentOperator sealEngravingOperator vehicleRepairOperator scrapVehicleOperator violateRegistrationRules failRegister responsiblePerson refuseCorrect causeConsequence).status = .established ↔
      (((((entertainmentOperator.or sealEngravingOperator).or vehicleRepairOperator).or scrapVehicleOperator).and violateRegistrationRules).and failRegister) = .established ∧ (((responsiblePerson.and (refuseCorrect.or causeConsequence))) = .established ∨ ((responsiblePerson.and (refuseCorrect.or causeConsequence))) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 70, "1"⟩, "非法安装、使用、提供窃听、窃照专用器材的，处五日以下拘留或者一千元以上三千元以下罚款；情节较重的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "非法安装、使用、提供窃听、窃照专用器材的，处五日以下拘留或者一千元以上三千元以下罚款；情节较重的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款。"
     scopeNote := "只核第70条两档；非法安装、使用、提供与窃听、窃照专用器材逐项独立入参，安装使用提供任一与窃听窃照任一须同时确立；基础档拘留或者罚款替代且罚款有一千元下限、五日以下下限以零日计，情节较重档并处罚款且有三千元下限，情节较重未定时档位未定。"
     externalFacts := ["是否非法安装", "是否非法使用", "是否非法提供", "是否为窃听专用器材", "是否为窃照专用器材", "情节是否较重"] },
   fun illegalInstall illegalUse illegalProvide eavesdropDevice covertPhotoDevice heavier => tierOutcome (((illegalInstall.or illegalUse).or illegalProvide).and (eavesdropDevice.or covertPhotoDevice)) heavier ⟨.established, 0, 5, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 300000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article70_established :
    article70.expected .established .established .established .established .established .negated = ⟨.established, 0, 5, 100000, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article70.expected .established .established .established .established .established .established = ⟨.established, 5, 10, 300000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article70_gates :
    (article70.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article70.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article70.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article70_characterization (illegalInstall : FactStatus) (illegalUse : FactStatus) (illegalProvide : FactStatus) (eavesdropDevice : FactStatus) (covertPhotoDevice : FactStatus) (heavier : FactStatus) :
    ((article70.expected illegalInstall illegalUse illegalProvide eavesdropDevice covertPhotoDevice heavier).status = .established ↔
      (((illegalInstall.or illegalUse).or illegalProvide).and (eavesdropDevice.or covertPhotoDevice)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article71 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 71, "1"⟩, "有下列行为之一的，处一千元以上三千元以下罚款；情节严重的，处五日以上十日以下拘留，并处一千元以上三千元以下罚款："⟩
     methods := [.literal]
     conclusion := "典当业工作人员承接典当的物品不查验有关证明、不履行登记手续，或者违反国家规定对明知是违法犯罪嫌疑人、赃物而不向公安机关报告，违反国家规定收购铁路、油田、供电、电信、矿山、水利、测量和城市公用设施等废旧专用器材，收购公安机关通报寻查的赃物或者有赃物嫌疑的物品，或者收购国家禁止收购的其他物品四类行为之一的，处一千元以上三千元以下罚款；情节严重的，处五日以上十日以下拘留，并处一千元以上三千元以下罚款。"
     scopeNote := "只核第71条两档；引文止于镜像规范层所载冒号，四项列举行为据镜像条件字段逐项独立入参，典当不查验、不登记、明知嫌疑人赃物不报告分别入参，收购废旧专用器材须与违反国家规定同时确立；两档罚款均有一千元下限，情节严重档并处罚款，情节严重未定时档位未定。"
     externalFacts := ["典当业工作人员承接典当的物品是否不查验有关证明", "典当业工作人员承接典当的物品是否不履行登记手续", "是否违反国家规定对明知是违法犯罪嫌疑人、赃物而不向公安机关报告", "收购废旧专用器材是否违反国家规定", "是否收购铁路、油田、供电、电信、矿山、水利、测量和城市公用设施等废旧专用器材", "是否收购公安机关通报寻查的赃物", "是否收购有赃物嫌疑的物品", "是否收购国家禁止收购的其他物品", "情节是否严重"] },
   fun pawnNoCheck pawnNoRegister pawnKnowNoReport violateStateRulesAcquire acquireSpecialScrap acquireNotifiedStolen acquireSuspectedStolen acquireProhibited serious => tierOutcome (((((((pawnNoCheck.or pawnNoRegister).or pawnKnowNoReport).or (violateStateRulesAcquire.and acquireSpecialScrap)).or acquireNotifiedStolen).or acquireSuspectedStolen).or acquireProhibited)) serious ⟨.established, 0, 0, 100000, 300000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 100000, 300000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article71_established :
    article71.expected .established .established .established .established .established .established .established .established .negated = ⟨.established, 0, 0, 100000, 300000, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article71.expected .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 100000, 300000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article71_gates :
    (article71.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article71.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article71.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article71_characterization (pawnNoCheck : FactStatus) (pawnNoRegister : FactStatus) (pawnKnowNoReport : FactStatus) (violateStateRulesAcquire : FactStatus) (acquireSpecialScrap : FactStatus) (acquireNotifiedStolen : FactStatus) (acquireSuspectedStolen : FactStatus) (acquireProhibited : FactStatus) (serious : FactStatus) :
    ((article71.expected pawnNoCheck pawnNoRegister pawnKnowNoReport violateStateRulesAcquire acquireSpecialScrap acquireNotifiedStolen acquireSuspectedStolen acquireProhibited serious).status = .established ↔
      (((((((pawnNoCheck.or pawnNoRegister).or pawnKnowNoReport).or (violateStateRulesAcquire.and acquireSpecialScrap)).or acquireNotifiedStolen).or acquireSuspectedStolen).or acquireProhibited)) = .established ∧ ((serious) = .established ∨ (serious) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 72, "1"⟩, "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "隐藏、转移、变卖、擅自使用或者损毁行政执法机关依法扣押、查封、冻结、扣留、先行登记保存的财物，伪造、隐匿、毁灭证据或者提供虚假证言、谎报案情影响行政执法机关依法办案，明知是赃物而窝藏、转移或者代为销售，或者被依法执行管制、剥夺政治权利或者在缓刑、暂予监外执行中的罪犯或者被依法采取刑事强制措施的人有违反法律、行政法规或者国务院有关部门的监（镜像条件字段至此截断）等四类行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者一千元以下罚款。"
     scopeNote := "只核第72条两档；引文止于镜像规范层所载冒号，四项列举行为据镜像条件字段逐项独立入参，第一项五种处置方式、第二项五种行为并影响依法办案、第三项明知赃物与窝藏转移代为销售分别入参；镜像条件字段第四项止于「监」字、其后文字镜像未载，本专题只按镜像所载主体与违反字样入参、不编造镜像外文字，第四项完整范围待法学复核与语料补齐；基础档可以并处罚款，情节较轻档警告或者罚款替代，情节较轻未定时档位未定。"
     externalFacts := ["是否隐藏行政执法机关依法扣押、查封、冻结、扣留或者先行登记保存的财物", "是否转移行政执法机关依法扣押、查封、冻结、扣留或者先行登记保存的财物", "是否变卖行政执法机关依法扣押、查封、冻结、扣留或者先行登记保存的财物", "是否擅自使用行政执法机关依法扣押、查封、冻结、扣留或者先行登记保存的财物", "是否损毁行政执法机关依法扣押、查封、冻结、扣留或者先行登记保存的财物", "是否伪造证据", "是否隐匿证据", "是否毁灭证据", "是否提供虚假证言", "是否谎报案情", "是否影响行政执法机关依法办案", "是否明知是赃物", "是否窝藏赃物", "是否转移赃物", "是否代为销售赃物", "是否为被依法执行管制、剥夺政治权利或者在缓刑、暂予监外执行中的罪犯或者被依法采取刑事强制措施的人且有镜像所载违反法律、行政法规或者国务院有关部门的监字样行为", "情节是否较轻"] },
   fun concealSeized transferSeized sellSeized useSeized damageSeized forgeEvidence concealEvidence destroyEvidence falseTestimony falseReport affectCaseHandling knowStolen harborStolen transferStolen sellStolenForOther supervisedPersonViolation minor => tierOutcome ((((((((((((concealSeized.or transferSeized).or sellSeized).or useSeized).or damageSeized).or (((((forgeEvidence.or concealEvidence).or destroyEvidence).or falseTestimony).or falseReport).and affectCaseHandling)).or (knowStolen.and ((harborStolen.or transferStolen).or sellStolenForOther))).or supervisedPersonViolation)))))) minor ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 0, 0, 100000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article72_established :
    article72.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article72.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, 0, 0, 0, 100000, .established, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article72_gates :
    (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article72.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article72_characterization (concealSeized : FactStatus) (transferSeized : FactStatus) (sellSeized : FactStatus) (useSeized : FactStatus) (damageSeized : FactStatus) (forgeEvidence : FactStatus) (concealEvidence : FactStatus) (destroyEvidence : FactStatus) (falseTestimony : FactStatus) (falseReport : FactStatus) (affectCaseHandling : FactStatus) (knowStolen : FactStatus) (harborStolen : FactStatus) (transferStolen : FactStatus) (sellStolenForOther : FactStatus) (supervisedPersonViolation : FactStatus) (minor : FactStatus) :
    ((article72.expected concealSeized transferSeized sellSeized useSeized damageSeized forgeEvidence concealEvidence destroyEvidence falseTestimony falseReport affectCaseHandling knowStolen harborStolen transferStolen sellStolenForOther supervisedPersonViolation minor).status = .established ↔
      ((((((((((((concealSeized.or transferSeized).or sellSeized).or useSeized).or damageSeized).or (((((forgeEvidence.or concealEvidence).or destroyEvidence).or falseTestimony).or falseReport).and affectCaseHandling)).or (knowStolen.and ((harborStolen.or transferStolen).or sellStolenForOther))).or supervisedPersonViolation)))))) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article73 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 73, "1"⟩, "有下列行为之一的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "违反人民法院刑事判决中的禁止令或者职业禁止决定，拒不执行公安机关出具的禁止家庭暴力告诫书、禁止性骚扰告诫书，或者违反监察机关或司法机关依法采取的禁止接触证人、鉴定人、被害人及其近亲属保护措施三类行为之一的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第73条两档；引文止于镜像规范层所载冒号，三项列举行为据镜像条件字段逐项独立入参，禁止令与职业禁止、两类告诫书分别入参；基础档警告或者罚款替代，情节较重档可以并处罚款，情节较重未定时档位未定。"
     externalFacts := ["是否违反人民法院刑事判决中的禁止令", "是否违反人民法院刑事判决中的职业禁止决定", "是否拒不执行公安机关出具的禁止家庭暴力告诫书", "是否拒不执行公安机关出具的禁止性骚扰告诫书", "是否违反监察机关或司法机关依法采取的禁止接触证人、鉴定人、被害人及其近亲属保护措施", "情节是否较重"] },
   fun violateCourtBan violateOccupationalBan refuseDomesticViolenceAdmonition refuseSexualHarassmentAdmonition violateNoContactProtection heavier => tierOutcome (((((violateCourtBan.or violateOccupationalBan).or refuseDomesticViolenceAdmonition).or refuseSexualHarassmentAdmonition).or violateNoContactProtection)) heavier ⟨.established, 0, 0, 0, 100000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article73_established :
    article73.expected .established .established .established .established .established .negated = ⟨.established, 0, 0, 0, 100000, .established, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article73.expected .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article73_gates :
    (article73.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article73.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article73.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article73_characterization (violateCourtBan : FactStatus) (violateOccupationalBan : FactStatus) (refuseDomesticViolenceAdmonition : FactStatus) (refuseSexualHarassmentAdmonition : FactStatus) (violateNoContactProtection : FactStatus) (heavier : FactStatus) :
    ((article73.expected violateCourtBan violateOccupationalBan refuseDomesticViolenceAdmonition refuseSexualHarassmentAdmonition violateNoContactProtection heavier).status = .established ↔
      (((((violateCourtBan.or violateOccupationalBan).or refuseDomesticViolenceAdmonition).or refuseSexualHarassmentAdmonition).or violateNoContactProtection)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article74 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 74, "1"⟩, "依法被关押的违法行为人脱逃的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "依法被关押的违法行为人脱逃的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     scopeNote := "只核第74条两档；依法被关押的违法行为人主体与脱逃须同时确立；情节较轻未定时档位未定。"
     externalFacts := ["是否为依法被关押的违法行为人", "是否脱逃", "情节是否较轻"] },
   fun lawfullyDetained escape minor => tierOutcome (lawfullyDetained.and escape) minor ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article74_established :
    article74.expected .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article74.expected .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article74_gates :
    (article74.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article74.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article74.expected .negated .negated .negated).status = .negated := by
  decide

theorem article74_characterization (lawfullyDetained : FactStatus) (escape : FactStatus) (minor : FactStatus) :
    ((article74.expected lawfullyDetained escape minor).status = .established ↔
      (lawfullyDetained.and escape) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl


theorem article61_police_aggravation_ancillary :
    (article61Paragraph2.expected .established).firstAncillary = .established ∧
    (article61Paragraph2.expected .established).detentionMaxDays = 0 ∧
    (article61Paragraph2.expected .undetermined).status = .undetermined ∧
    (article62Paragraph2.expected .established .negated).status = .negated := by
  decide

theorem article63_minor_fine_cap_drops :
    (article63.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated).fineMaxFen = 500000 ∧
    (article63.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .established).fineMaxFen = 300000 ∧
    (article63.expected .negated .negated .established .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article65_ban_ancillary_in_both_tiers :
    (article65Paragraph2.expected .established .negated .negated).firstAncillary = .established ∧
    (article65Paragraph2.expected .established .negated .negated).detentionMaxDays = 0 ∧
    (article65Paragraph2.expected .established .established .established).firstAncillary = .established ∧
    (article65Paragraph2.expected .established .established .established).fineMinFen = 300000 ∧
    (article65Paragraph2.expected .established .established .undetermined).status = .undetermined := by
  decide

theorem article67_transfer_without_tier :
    (article67Paragraph2.expected .established .established .established).firstAncillary = .established ∧
    (article67Paragraph2.expected .established .established .established).fineMaxFen = 0 ∧
    (article67Paragraph2.expected .established .negated .established).status = .negated := by
  decide

theorem article69_second_tier_requires_responsible_person :
    (article69.expected .established .negated .negated .negated .established .established .negated .established .negated).firstAncillary = .established ∧
    (article69.expected .established .negated .negated .negated .established .established .established .established .negated).fineAlternative = .established ∧
    (article69.expected .established .negated .negated .negated .established .established .undetermined .established .negated).status = .undetermined := by
  decide

theorem article72_minor_warning_alternative :
    (article72.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).optionalFine = .established ∧
    (article72.expected .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .established).warningAlternative = .established ∧
    (article72.expected .negated .negated .negated .negated .negated .established .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.SocialAdministration
