import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第36至46条 · 妨害公共安全行为处罚档次

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
既有登记第1至11、24条（在审专题）、第12至23、25条
（在审专题）与第27条，不重证；在审的传唤询问专题
（第96条起）与条号转致专题不触碰。

本专题只核十一条：第36条危险物质行为；第37条危险
物质被盗被抢丢失未报告；第38条非法携带管制器具；
第39条公共设施与边境标志设施行为；第40条航空设施
与公共交通工具干扰；第41条铁路城市轨道交通设施
行为；第42条擅自进入防护网与抢越线路；第43条电网、
施工、公共设施、明火升空物体与高空抛物；第44条
大型群众性活动安全；第45条公众活动场所安全；
第46条飞行空域与非法穿越国（边）境。第26至35条
扰乱公共秩序、第47条起侵犯人身权利财产权利与
妨害社会管理、程序章不在本专题内。

第39、41、43条引文止于镜像规范层所载冒号，列举
行为据镜像条件字段逐项独立入参、不编造镜像外文字，
在范围说明中写明。并列主体、并列行为、并列处置逐项
独立入参；合取与析取为强克莱尼语义，任一析取分支
确立时析取即确立，未定只在可能影响结果时传播、
不塌陷为否定、也不污染无关结论。拘留以日计、罚款
以分计（整数分）；「五日以下」等条文未明示下限者
下限以零计。情节档位未定时处罚档位未定、数值字段
为零，不编码为无处罚；警告或者罚款、拘留或者罚款、
可以并处罚款、并处罚款分别入档，未设该处置的档位
记为否定。附随处置结论顺序见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.PublicSafety
open CnLaw CnLaw.Organization

/-- 处罚档位结论：状态、拘留日数区间、罚款分区间，以及警告替代、罚款替代、可以并处罚款、并处罚款与两项附随处置的触发状态；状态未确立时数值字段为零。 -/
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


@[legal_model] def article36 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 36, "1"⟩, "违反国家规定，制造、买卖、储存、运输、邮寄、携带、使用、提供、处置爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "违反国家规定对危险物质实施制造、买卖、储存、运输、邮寄、携带、使用、提供、处置九类行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以上十日以下拘留。"
     scopeNote := "只核第36条两档拘留；九类行为逐项独立入参、任一确立即可，违反国家规定与危险物质属性须同时确立，等字所指其他危险物质以危险物质属性外部事实涵盖、不逐项编造；情节较轻未定时档位未定。"
     externalFacts := ["是否违反国家规定", "是否制造危险物质", "是否买卖危险物质", "是否储存危险物质", "是否运输危险物质", "是否邮寄危险物质", "是否携带危险物质", "是否使用危险物质", "是否提供危险物质", "是否处置危险物质", "是否属爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质", "情节是否较轻"] },
   fun stateRules manufacture trade store transport mail carry use provide dispose hazardous minor => tierOutcome ((stateRules.and ((((((((manufacture.or trade).or store).or transport).or mail).or carry).or use).or provide).or dispose)).and hazardous) minor ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article36_established :
    article36.expected .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article36.expected .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article36_gates :
    (article36.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article36.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article36.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article36_characterization (stateRules : FactStatus) (manufacture : FactStatus) (trade : FactStatus) (store : FactStatus) (transport : FactStatus) (mail : FactStatus) (carry : FactStatus) (use : FactStatus) (provide : FactStatus) (dispose : FactStatus) (hazardous : FactStatus) (minor : FactStatus) :
    ((article36.expected stateRules manufacture trade store transport mail carry use provide dispose hazardous minor).status = .established ↔
      ((stateRules.and ((((((((manufacture.or trade).or store).or transport).or mail).or carry).or use).or provide).or dispose)).and hazardous) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article37 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 37, "1"⟩, "爆炸性、毒害性、放射性、腐蚀性物质或者传染病病原体等危险物质被盗、被抢或者丢失，未按规定报告的，处五日以下拘留；故意隐瞒不报的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "危险物质被盗、被抢或者丢失后未按规定报告的，处五日以下拘留；故意隐瞒不报的，处五日以上十日以下拘留。"
     scopeNote := "只核第37条两档拘留；被盗、被抢、丢失逐项独立入参、任一确立即可，未按规定报告须同时确立；故意隐瞒不报未定时档位未定，五日以下下限条文未明示以零日计。"
     externalFacts := ["危险物质是否被盗", "危险物质是否被抢", "危险物质是否丢失", "是否未按规定报告", "是否故意隐瞒不报"] },
   fun stolen robbed lost notReported concealed => tierOutcome (((stolen.or robbed).or lost).and notReported) concealed ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article37_established :
    article37.expected .established .established .established .established .negated = ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article37.expected .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article37_gates :
    (article37.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article37.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article37.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article37_characterization (stolen : FactStatus) (robbed : FactStatus) (lost : FactStatus) (notReported : FactStatus) (concealed : FactStatus) :
    ((article37.expected stolen robbed lost notReported concealed).status = .established ↔
      (((stolen.or robbed).or lost).and notReported) = .established ∧ (concealed = .established ∨ concealed = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article38Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 38, "1"⟩, "非法携带枪支、弹药或者弩、匕首等国家规定的管制器具的，处五日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"⟩
     methods := [.literal]
     conclusion := "非法携带国家规定的管制器具的，处五日以下拘留，可以并处一千元以下罚款；情节较轻的，处警告或者五百元以下罚款。"
     scopeNote := "只核第38条第1款两档；枪支、弹药、弩、匕首等管制器具类别以管制器具属性外部事实涵盖、等字范围不逐项编造；可以并处罚款与警告或者罚款的替代关系分别入档，情节较轻未定时档位未定。"
     externalFacts := ["是否非法携带", "是否属枪支、弹药或者弩、匕首等国家规定的管制器具", "情节是否较轻"] },
   fun illegalCarry controlled minor => tierOutcome (illegalCarry.and controlled) minor ⟨.established, 0, 5, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 0, 0, 50000, .established, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article38Paragraph1_established :
    article38Paragraph1.expected .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article38Paragraph1.expected .established .established .established = ⟨.established, 0, 0, 0, 50000, .established, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article38Paragraph1_gates :
    (article38Paragraph1.expected .established .established .undetermined).status = .undetermined ∧
    (article38Paragraph1.expected .established .established .undetermined).detentionMaxDays = 0 ∧
    (article38Paragraph1.expected .negated .negated .negated).status = .negated := by
  decide

theorem article38Paragraph1_characterization (illegalCarry : FactStatus) (controlled : FactStatus) (minor : FactStatus) :
    ((article38Paragraph1.expected illegalCarry controlled minor).status = .established ↔
      (illegalCarry.and controlled) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article38Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 38, "2"⟩, "非法携带枪支、弹药或者弩、匕首等国家规定的管制器具进入公共场所或者公共交通工具的，处五日以上十日以下拘留，可以并处一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "非法携带国家规定的管制器具进入公共场所或者公共交通工具的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第38条第2款；进入公共场所与进入公共交通工具逐项独立入参、任一确立即可，非法携带与管制器具属性须同时确立；可以并处罚款入档。"
     externalFacts := ["是否非法携带", "是否属枪支、弹药或者弩、匕首等国家规定的管制器具", "是否进入公共场所", "是否进入公共交通工具"] },
   fun illegalCarry controlled publicPlace publicTransport => singleOutcome ((illegalCarry.and controlled).and (publicPlace.or publicTransport)) ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article38Paragraph2_established :
    article38Paragraph2.expected .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article38Paragraph2_gates :
    (article38Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article38Paragraph2.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article38Paragraph2_characterization (illegalCarry : FactStatus) (controlled : FactStatus) (publicPlace : FactStatus) (publicTransport : FactStatus) :
    ((article38Paragraph2.expected illegalCarry controlled publicPlace publicTransport).status = .established ↔
      ((illegalCarry.and controlled).and (publicPlace.or publicTransport)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article39 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 39, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留："⟩
     methods := [.literal]
     conclusion := "盗窃、损毁公共设施危及公共安全，移动、损毁边境标志设施，非法进行影响国（边）界线走向的活动或者修建有碍国（边）境管理的设施三类行为之一的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留。"
     scopeNote := "只核第39条两档拘留；引文止于镜像规范层所载冒号，三类行为据镜像条件字段逐项独立入参、任一确立即可，不编造镜像外文字；情节较轻未定时档位未定。"
     externalFacts := ["是否盗窃、损毁公共设施危及公共安全", "是否移动、损毁边境标志设施", "是否非法进行影响国（边）界线走向的活动或者修建有碍国（边）境管理的设施", "情节是否较轻"] },
   fun publicFacilities borderMarkers borderLine minor => tierOutcome ((publicFacilities.or borderMarkers).or borderLine) minor ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article39_established :
    article39.expected .established .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article39.expected .established .established .established .established = ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article39_gates :
    (article39.expected .established .established .established .undetermined).status = .undetermined ∧
    (article39.expected .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article39.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article39_characterization (publicFacilities : FactStatus) (borderMarkers : FactStatus) (borderLine : FactStatus) (minor : FactStatus) :
    ((article39.expected publicFacilities borderMarkers borderLine minor).status = .established ↔
      ((publicFacilities.or borderMarkers).or borderLine) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article40Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 40, "1"⟩, "盗窃、损坏、擅自移动使用中的航空设施，或者强行进入航空器驾驶舱的，处十日以上十五日以下拘留。"⟩
     methods := [.literal]
     conclusion := "盗窃、损坏、擅自移动使用中的航空设施，或者强行进入航空器驾驶舱的，处十日以上十五日以下拘留。"
     scopeNote := "只核第40条第1款；盗窃、损坏、擅自移动与强行进入驾驶舱逐项独立入参、任一确立即可，使用中状态须就航空设施确立。"
     externalFacts := ["是否盗窃使用中的航空设施", "是否损坏使用中的航空设施", "是否擅自移动使用中的航空设施", "是否强行进入航空器驾驶舱"] },
   fun steal damage move cockpit => singleOutcome (((steal.or damage).or move).or cockpit) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article40Paragraph1_established :
    article40Paragraph1.expected .established .established .established .established = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article40Paragraph1_gates :
    (article40Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article40Paragraph1.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article40Paragraph1_characterization (steal : FactStatus) (damage : FactStatus) (move : FactStatus) (cockpit : FactStatus) :
    ((article40Paragraph1.expected steal damage move cockpit).status = .established ↔
      (((steal.or damage).or move).or cockpit) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article40Paragraph2 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 40, "2"⟩, "在使用中的航空器上使用可能影响导航系统正常功能的器具、工具，不听劝阻的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "在使用中的航空器上使用可能影响导航系统正常功能的器具、工具且不听劝阻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第40条第2款；使用可能影响导航系统正常功能的器具、工具与不听劝阻须同时确立，拘留或者罚款的替代关系入档。"
     externalFacts := ["是否在使用中的航空器上使用可能影响导航系统正常功能的器具、工具", "是否不听劝阻"] },
   fun deviceUse refusedAdvice => singleOutcome (deviceUse.and refusedAdvice) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article40Paragraph2_established :
    article40Paragraph2.expected .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article40Paragraph2_gates :
    (article40Paragraph2.expected .undetermined .undetermined).status = .undetermined ∧
    (article40Paragraph2.expected .negated .negated).status = .negated := by
  decide

theorem article40Paragraph2_characterization (deviceUse : FactStatus) (refusedAdvice : FactStatus) :
    ((article40Paragraph2.expected deviceUse refusedAdvice).status = .established ↔
      (deviceUse.and refusedAdvice) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article40Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 40, "3"⟩, "盗窃、损坏、擅自移动使用中的其他公共交通工具设施、设备，或者以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式，干扰公共交通工具正常行驶的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "盗窃、损坏、擅自移动使用中的其他公共交通工具设施、设备，或者以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式干扰公共交通工具正常行驶的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     scopeNote := "只核第40条第3款两档；设施设备三类行为与干扰正常行驶逐项独立入参、任一确立即可，等字所指其他干扰方式以干扰正常行驶外部事实涵盖；情节较重未定时档位未定，较重档条文未设罚款替代。"
     externalFacts := ["是否盗窃使用中的其他公共交通工具设施、设备", "是否损坏使用中的其他公共交通工具设施、设备", "是否擅自移动使用中的其他公共交通工具设施、设备", "是否以抢控驾驶操纵装置、拉扯、殴打驾驶人员等方式干扰公共交通工具正常行驶", "情节是否较重"] },
   fun steal damage move interfere heavier => tierOutcome (((steal.or damage).or move).or interfere) heavier ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article40Paragraph3_established :
    article40Paragraph3.expected .established .established .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article40Paragraph3.expected .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article40Paragraph3_gates :
    (article40Paragraph3.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article40Paragraph3.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article40Paragraph3.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article40Paragraph3_characterization (steal : FactStatus) (damage : FactStatus) (move : FactStatus) (interfere : FactStatus) (heavier : FactStatus) :
    ((article40Paragraph3.expected steal damage move interfere heavier).status = .established ↔
      (((steal.or damage).or move).or interfere) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article41 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 41, "1"⟩, "有下列行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "盗窃、损毁、擅自移动铁路、城市轨道交通设施设备等，在线路上放置障碍物或者故意向列车投掷物品，在线路、桥梁、隧道、涵洞处挖掘坑穴、采石取沙，在线路上私设道口或者平交过道四类行为之一的，处五日以上十日以下拘留，可以并处一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第41条两档；引文止于镜像规范层所载冒号，四类行为据镜像条件字段逐项独立入参、任一确立即可，不编造镜像外文字；可以并处罚款与拘留或者罚款的替代关系分别入档，情节较轻未定时档位未定。"
     externalFacts := ["是否盗窃、损毁、擅自移动铁路、城市轨道交通设施、设备、机车车辆配件或者安全标志", "是否在铁路、城市轨道交通线路上放置障碍物，或者故意向列车投掷物品", "是否在铁路、城市轨道交通线路、桥梁、隧道、涵洞处挖掘坑穴、采石取沙", "是否在铁路、城市轨道交通线路上私设道口或者平交过道", "情节是否较轻"] },
   fun facilities obstacle excavation crossing minor => tierOutcome (((facilities.or obstacle).or excavation).or crossing) minor ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article41_established :
    article41.expected .established .established .established .established .negated = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article41.expected .established .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article41_gates :
    (article41.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article41.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article41.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article41_characterization (facilities : FactStatus) (obstacle : FactStatus) (excavation : FactStatus) (crossing : FactStatus) (minor : FactStatus) :
    ((article41.expected facilities obstacle excavation crossing minor).status = .established ↔
      (((facilities.or obstacle).or excavation).or crossing) = .established ∧ (minor = .established ∨ minor = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article42 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 42, "1"⟩, "擅自进入铁路、城市轨道交通防护网或者火车、城市轨道交通列车来临时在铁路、城市轨道交通线路上行走坐卧，抢越铁路、城市轨道，影响行车安全的，处警告或者五百元以下罚款。"⟩
     methods := [.literal]
     conclusion := "擅自进入铁路、城市轨道交通防护网，或者列车来临时在线路上行走坐卧、抢越铁路、城市轨道，影响行车安全的，处警告或者五百元以下罚款。"
     scopeNote := "只核第42条；擅自进入防护网与列车来临时行走坐卧、抢越逐项独立入参、任一确立即可，影响行车安全须同时确立；警告或者罚款的替代关系入档。"
     externalFacts := ["是否擅自进入铁路、城市轨道交通防护网", "是否在火车、城市轨道交通列车来临时在铁路、城市轨道交通线路上行走坐卧", "是否在火车、城市轨道交通列车来临时抢越铁路、城市轨道", "是否影响行车安全"] },
   fun enterNet walkSit crossTrack affectsSafety => singleOutcome (((enterNet.or walkSit).or crossTrack).and affectsSafety) ⟨.established, 0, 0, 0, 50000, .established, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article42_established :
    article42.expected .established .established .established .established = ⟨.established, 0, 0, 0, 50000, .established, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article42_gates :
    (article42.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article42.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article42_characterization (enterNet : FactStatus) (walkSit : FactStatus) (crossTrack : FactStatus) (affectsSafety : FactStatus) :
    ((article42.expected enterNet walkSit crossTrack affectsSafety).status = .established ↔
      (((enterNet.or walkSit).or crossTrack).and affectsSafety) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article43 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 43, "1"⟩, "有下列行为之一的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "未经批准安装、使用电网或者安装、使用电网不符合安全规定，施工对沟井坎穴不设覆盖物、防围和警示标志或者故意损毁、移动之，盗窃、损毁路面井盖、照明等公共设施，升放携带明火的升空物体有火灾危险不听劝阻，从建筑物或者其他高空抛掷物品危害安全五类行为之一的，处五日以下拘留或者一千元以下罚款；情节严重的，处十日以上十五日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第43条两档；引文止于镜像规范层所载冒号，五类行为据镜像条件字段逐项独立入参、任一确立即可，第五类镜像条件字段止于危害公共安全分句、不补造其后文字；拘留或者罚款与可以并处罚款分别入档，情节严重未定时档位未定。"
     externalFacts := ["是否未经批准安装、使用电网，或者安装、使用电网不符合安全规定", "是否在车辆、行人通行的地方施工，对沟井坎穴不设覆盖物、防围和警示标志，或者故意损毁、移动覆盖物、防围和警示标志", "是否盗窃、损毁路面井盖、照明等公共设施", "是否违反有关法律法规规定，升放携带明火的升空物体，有发生火灾事故危险，不听劝阻", "是否从建筑物或者其他高空抛掷物品，有危害他人人身安全、公私财产安全或者公共安全的情形", "情节是否严重"] },
   fun powerGrid construction publicFacilities flameObject throwing severe => tierOutcome (((((powerGrid.or construction).or publicFacilities).or flameObject).or throwing)) severe ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 10, 15, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article43_established :
    article43.expected .established .established .established .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article43.expected .established .established .established .established .established .established = ⟨.established, 10, 15, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article43_gates :
    (article43.expected .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article43.expected .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article43.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article43_characterization (powerGrid : FactStatus) (construction : FactStatus) (publicFacilities : FactStatus) (flameObject : FactStatus) (throwing : FactStatus) (severe : FactStatus) :
    ((article43.expected powerGrid construction publicFacilities flameObject throwing severe).status = .established ↔
      (((((powerGrid.or construction).or publicFacilities).or flameObject).or throwing)) = .established ∧ (severe = .established ∨ severe = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article44 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 44, "1"⟩, "举办体育、文化等大型群众性活动，违反有关规定，有发生安全事故危险，经公安机关责令改正而拒不改正或者无法改正的，责令停止活动，立即疏散；对其直接负责的主管人员和其他直接责任人员处五日以上十日以下拘留，并处一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留，并处三千元以上五千元以下罚款，可以同时责令六个月至一年以内不得举办大型群众性活动。"⟩
     methods := [.literal]
     conclusion := "举办体育、文化等大型群众性活动违反有关规定、有发生安全事故危险、经公安机关责令改正而拒不改正或者无法改正的，责令停止活动、立即疏散，对直接负责的主管人员和其他直接责任人员处五日以上十日以下拘留并处一千元以上三千元以下罚款；情节较重的，处十日以上十五日以下拘留并处三千元以上五千元以下罚款，可以同时责令六个月至一年以内不得举办大型群众性活动。"
     scopeNote := "只核第44条两档与两项附随处置，第一项附随结论为责令停止活动、立即疏散，第二项为可以同时责令六个月至一年以内不得举办大型群众性活动；拒不改正与无法改正逐项独立入参、任一确立即可，责令停止活动不依赖情节档位、情节较重未定时仍确立而档位与禁止举办资格未定；并处罚款入档，处罚对象限于直接负责的主管人员和其他直接责任人员。"
     externalFacts := ["是否举办体育、文化等大型群众性活动", "是否违反有关规定", "是否有发生安全事故危险", "是否经公安机关责令改正", "是否拒不改正", "是否无法改正", "是否属直接负责的主管人员或者其他直接责任人员", "情节是否较重"] },
   fun event violation danger ordered refused unable responsible heavier => tierOutcome (((((event.and violation).and danger).and ordered).and (refused.or unable)).and responsible) heavier ⟨.established, 5, 10, 100000, 300000, .negated, .negated, .negated, .established, .established, .negated⟩ ⟨.established, 10, 15, 300000, 500000, .negated, .negated, .negated, .established, .established, .established⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .established, .undetermined⟩⟩

theorem article44_established :
    article44.expected .established .established .established .established .established .established .established .negated = ⟨.established, 5, 10, 100000, 300000, .negated, .negated, .negated, .established, .established, .negated⟩ ∧
    article44.expected .established .established .established .established .established .established .established .established = ⟨.established, 10, 15, 300000, 500000, .negated, .negated, .negated, .established, .established, .established⟩ := by
  decide

theorem article44_gates :
    (article44.expected .established .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article44.expected .established .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article44.expected .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article44_characterization (event : FactStatus) (violation : FactStatus) (danger : FactStatus) (ordered : FactStatus) (refused : FactStatus) (unable : FactStatus) (responsible : FactStatus) (heavier : FactStatus) :
    ((article44.expected event violation danger ordered refused unable responsible heavier).status = .established ↔
      (((((event.and violation).and danger).and ordered).and (refused.or unable)).and responsible) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article45 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 45, "1"⟩, "旅馆、饭店、影剧院、娱乐场、体育场馆、展览馆或者其他供社会公众活动的场所违反安全规定，致使该场所有发生安全事故危险，经公安机关责令改正而拒不改正的，对其直接负责的主管人员和其他直接责任人员处五日以下拘留；情节较重的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "供社会公众活动的场所违反安全规定、致使该场所有发生安全事故危险、经公安机关责令改正而拒不改正的，对直接负责的主管人员和其他直接责任人员处五日以下拘留；情节较重的，处五日以上十日以下拘留。"
     scopeNote := "只核第45条两档拘留；旅馆、饭店、影剧院、娱乐场、体育场馆、展览馆或者其他供社会公众活动的场所类别逐项独立入参、任一确立即可，违反安全规定、事故危险、责令改正与拒不改正须同时确立；处罚对象限于直接负责的主管人员和其他直接责任人员，情节较重未定时档位未定。"
     externalFacts := ["是否属旅馆", "是否属饭店", "是否属影剧院", "是否属娱乐场", "是否属体育场馆", "是否属展览馆", "是否属其他供社会公众活动的场所", "场所是否违反安全规定", "是否致使该场所有发生安全事故危险", "是否经公安机关责令改正", "是否拒不改正", "是否属直接负责的主管人员或者其他直接责任人员", "情节是否较重"] },
   fun hotel restaurant theatre entertainment stadium exhibition otherVenue violation danger ordered refused responsible heavier => tierOutcome (((((((((((hotel.or restaurant).or theatre).or entertainment).or stadium).or exhibition).or otherVenue).and violation).and danger).and ordered).and refused).and responsible) heavier ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article45_established :
    article45.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article45.expected .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article45_gates :
    (article45.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article45.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article45.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article45_characterization (hotel : FactStatus) (restaurant : FactStatus) (theatre : FactStatus) (entertainment : FactStatus) (stadium : FactStatus) (exhibition : FactStatus) (otherVenue : FactStatus) (violation : FactStatus) (danger : FactStatus) (ordered : FactStatus) (refused : FactStatus) (responsible : FactStatus) (heavier : FactStatus) :
    ((article45.expected hotel restaurant theatre entertainment stadium exhibition otherVenue violation danger ordered refused responsible heavier).status = .established ↔
      (((((((((((hotel.or restaurant).or theatre).or entertainment).or stadium).or exhibition).or otherVenue).and violation).and danger).and ordered).and refused).and responsible) = .established ∧ (heavier = .established ∨ heavier = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article46Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 46, "1"⟩, "违反有关法律法规关于飞行空域管理规定，飞行民用无人驾驶航空器、航空运动器材，或者升放无人驾驶自由气球、系留气球等升空物体，情节较重的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "违反飞行空域管理规定飞行民用无人驾驶航空器、航空运动器材，或者升放无人驾驶自由气球、系留气球等升空物体，情节较重的，处五日以上十日以下拘留。"
     scopeNote := "只核第46条第1款；飞行与升放两类行为及所涉物体逐项独立入参、任一确立即可，等字所指其他升空物体以升空物体属性外部事实涵盖；情节较重为本款构成要件而非分档，未定时结论未定、否定时本款不触发。"
     externalFacts := ["是否违反有关法律法规关于飞行空域管理规定", "是否飞行民用无人驾驶航空器", "是否飞行航空运动器材", "是否升放无人驾驶自由气球", "是否升放系留气球", "是否升放其他升空物体", "情节是否较重"] },
   fun airspace drone sportsCraft freeBalloon tetheredBalloon otherObject heavier => singleOutcome ((airspace.and ((((drone.or sportsCraft).or freeBalloon).or tetheredBalloon).or otherObject)).and heavier) ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article46Paragraph1_established :
    article46Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46Paragraph1_gates :
    (article46Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article46Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article46Paragraph1_characterization (airspace : FactStatus) (drone : FactStatus) (sportsCraft : FactStatus) (freeBalloon : FactStatus) (tetheredBalloon : FactStatus) (otherObject : FactStatus) (heavier : FactStatus) :
    ((article46Paragraph1.expected airspace drone sportsCraft freeBalloon tetheredBalloon otherObject heavier).status = .established ↔
      ((airspace.and ((((drone.or sportsCraft).or freeBalloon).or tetheredBalloon).or otherObject)).and heavier) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article46Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 46, "2"⟩, "飞行、升放前款规定的物体非法穿越国（边）境的，处十日以上十五日以下拘留。"⟩
     methods := [.literal]
     conclusion := "飞行、升放前款规定的物体非法穿越国（边）境的，处十日以上十五日以下拘留。"
     scopeNote := "只核第46条第2款；飞行与升放前款规定物体逐项独立入参、任一确立即可，非法穿越国（边）境须同时确立，前款物体范围不在本款重复展开。"
     externalFacts := ["是否飞行前款规定的物体", "是否升放前款规定的物体", "是否非法穿越国（边）境"] },
   fun fly release crossBorder => singleOutcome ((fly.or release).and crossBorder) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article46Paragraph2_established :
    article46Paragraph2.expected .established .established .established = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article46Paragraph2_gates :
    (article46Paragraph2.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article46Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article46Paragraph2_characterization (fly : FactStatus) (release : FactStatus) (crossBorder : FactStatus) :
    ((article46Paragraph2.expected fly release crossBorder).status = .established ↔
      ((fly.or release).and crossBorder) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

theorem article44_ancillary_independent_of_tier :
    (article44.expected .established .established .established .established .negated .established .established .undetermined).firstAncillary = .established ∧
    (article44.expected .established .established .established .established .negated .established .established .undetermined).secondAncillary = .undetermined ∧
    (article44.expected .established .established .established .established .established .undetermined .established .negated).status = .established := by
  decide

theorem article39_single_act_established :
    (article39.expected .established .undetermined .undetermined .negated).status = .established ∧
    (article39.expected .undetermined .undetermined .undetermined .negated).status = .undetermined := by
  decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.PublicSafety
