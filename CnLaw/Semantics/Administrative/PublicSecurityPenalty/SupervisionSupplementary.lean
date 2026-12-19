import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第131至143条 · 执法监督、法律责任与附则适用

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条、第61至74条、
第75至89条、第90至95条、第102至107条、第111至
116条、第117至122条与第123至130条、既有登记
第27条、传唤询问专题（第96至101、108至110条）
与条号转致专题不触碰；本专题接续其未覆盖的
第131至143条。第144条施行条款因共享效力事件
登记未覆盖本法而不建模，见第143条范围说明。

本专题只核第131至143条：第131条依法办理治安
案件与三项禁止；第132条禁止打骂、虐待、侮辱；
第133条接受监督、检举控告与及时处理；第134条
公职人员通报；第135条罚款决定与收缴分离、上缴
国库与两项禁止；第136条记录封存、提供公开禁止
与查询保密；第137条同步录音录像安全管理；
第138条个人信息与样本使用、出售、提供禁止；
第139条人民警察与公安机关处分、刑事责任；
第140条赔礼道歉与赔偿责任；第141条处罚程序
适用与相关主管部门处罚分流；第142条海警机构
职权；第143条以上、以下、以内包括本数。

第139条第1款引文止于冒号，列举的十四种行为
未见于镜像规范层原文，以带本款限定的外部事实
入参、未逐项建模并披露；第134条、第138条、
第141条第3款引文在镜像规范层原文中即以应当、
不得、由起句，主体与条件据镜像规范层主体、
条件字段逐项入参并披露，不补造引文；第131、
133、135、136、140条引文分属镜像规范层多项
规范、逐句子串拼合，均在范围说明中写明。并列
主体、行为、法源与处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为
否定、也不污染无关结论；除外情形未定时依赖
结论保留未定。结论字段依次为第一至第四项处置
或者禁止触发状态，未设该项者记为否定；否定只
表示本条该项未触发，不表示其他条文无相应义务
或者权利，见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.SupervisionSupplementary
open CnLaw CnLaw.Organization

/-- 监督处置结论：第一至第四项处置或者禁止触发状态；未设该项者记为否定。 -/
@[legal_model] structure SupervisionOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article131 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 131, "1"⟩, "公安机关及其人民警察应当依法、公正、严格、高效办理治安案件，文明执法，不得徇私舞弊、玩忽职守、滥用职权。"⟩
     methods := [.literal]
     conclusion := "公安机关及其人民警察应当依法、公正、严格、高效办理治安案件，文明执法，不得徇私舞弊、玩忽职守、滥用职权。"
     scopeNote := "只核第131条四项：依法、公正、严格、高效办理治安案件、文明执法以主体为公安机关及其人民警察为门控；不得徇私舞弊、不得玩忽职守、不得滥用职权三项禁止逐项独立入参，第二至第四项为相应禁止被触发（主体实施该行为），任一行为未定只影响该项、不污染其余项。引文由镜像规范层两项规范逐句子串拼合，第一项规范原文无句末标点、拼合处以逗号连接并在此披露。"
     externalFacts := ["主体是否为公安机关及其人民警察", "是否徇私舞弊", "是否玩忽职守", "是否滥用职权"] },
   fun subjectIsOrganOrPolice corruptFavoritism derelictionOfDuty abuseOfPower => ⟨subjectIsOrganOrPolice, (subjectIsOrganOrPolice.and corruptFavoritism), (subjectIsOrganOrPolice.and derelictionOfDuty), (subjectIsOrganOrPolice.and abuseOfPower)⟩⟩

theorem article131_established :
    article131.expected .established .established .undetermined .negated = ⟨.established, .established, .undetermined, .negated⟩ ∧
    article131.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article131.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article131_gates :
    (article131.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article131.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article131_characterization (subjectIsOrganOrPolice : FactStatus) (corruptFavoritism : FactStatus) (derelictionOfDuty : FactStatus) (abuseOfPower : FactStatus) :
    (article131.expected subjectIsOrganOrPolice corruptFavoritism derelictionOfDuty abuseOfPower).first = subjectIsOrganOrPolice ∧
    (article131.expected subjectIsOrganOrPolice corruptFavoritism derelictionOfDuty abuseOfPower).second = (subjectIsOrganOrPolice.and corruptFavoritism) ∧
    (article131.expected subjectIsOrganOrPolice corruptFavoritism derelictionOfDuty abuseOfPower).third = (subjectIsOrganOrPolice.and derelictionOfDuty) ∧
    (article131.expected subjectIsOrganOrPolice corruptFavoritism derelictionOfDuty abuseOfPower).fourth = (subjectIsOrganOrPolice.and abuseOfPower) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article132 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 132, "1"⟩, "公安机关及其人民警察办理治安案件，禁止对违反治安管理行为人打骂、虐待或者侮辱。"⟩
     methods := [.literal]
     conclusion := "公安机关及其人民警察办理治安案件，禁止对违反治安管理行为人打骂、虐待或者侮辱。"
     scopeNote := "只核第132条三项禁止：禁止对违反治安管理行为人打骂、虐待、侮辱逐项独立入参，均以主体为公安机关及其人民警察且正在办理治安案件为合取门控，第一至第三项为相应禁止被触发；任一行为未定只影响该项。"
     externalFacts := ["主体是否为公安机关及其人民警察", "是否正在办理治安案件", "是否对违反治安管理行为人打骂", "是否对违反治安管理行为人虐待", "是否对违反治安管理行为人侮辱"] },
   fun subjectIsOrganOrPolice handlingCase beatingOrScolding abuse insult => ⟨((subjectIsOrganOrPolice.and handlingCase).and beatingOrScolding), ((subjectIsOrganOrPolice.and handlingCase).and abuse), ((subjectIsOrganOrPolice.and handlingCase).and insult), .negated⟩⟩

theorem article132_established :
    article132.expected .established .established .established .undetermined .negated = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article132.expected .established .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article132.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article132_gates :
    (article132.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article132.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article132_characterization (subjectIsOrganOrPolice : FactStatus) (handlingCase : FactStatus) (beatingOrScolding : FactStatus) (abuse : FactStatus) (insult : FactStatus) :
    (article132.expected subjectIsOrganOrPolice handlingCase beatingOrScolding abuse insult).first = ((subjectIsOrganOrPolice.and handlingCase).and beatingOrScolding) ∧
    (article132.expected subjectIsOrganOrPolice handlingCase beatingOrScolding abuse insult).second = ((subjectIsOrganOrPolice.and handlingCase).and abuse) ∧
    (article132.expected subjectIsOrganOrPolice handlingCase beatingOrScolding abuse insult).third = ((subjectIsOrganOrPolice.and handlingCase).and insult) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article133Paragraph1 :
    LegalModel (FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 133, "1"⟩, "公安机关及其人民警察办理治安案件，应当自觉接受社会和公民的监督。"⟩
     methods := [.literal]
     conclusion := "公安机关及其人民警察办理治安案件，应当自觉接受社会和公民的监督。"
     scopeNote := "只核第133条第1款自觉接受社会和公民的监督：以主体为公安机关及其人民警察且正在办理治安案件为合取门控，任一未定而另一确立时未定，不塌陷为否定。"
     externalFacts := ["主体是否为公安机关及其人民警察", "是否正在办理治安案件"] },
   fun subjectIsOrganOrPolice handlingCase => ⟨(subjectIsOrganOrPolice.and handlingCase), .negated, .negated, .negated⟩⟩

theorem article133Paragraph1_established :
    article133Paragraph1.expected .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article133Paragraph1.expected .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article133Paragraph1.expected .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article133Paragraph1_gates :
    (article133Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article133Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article133Paragraph1_characterization (subjectIsOrganOrPolice : FactStatus) (handlingCase : FactStatus) :
    (article133Paragraph1.expected subjectIsOrganOrPolice handlingCase).first = (subjectIsOrganOrPolice.and handlingCase) :=
  rfl

@[legal_model] def article133Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 133, "2"⟩, "任何单位和个人都有权向公安机关或者人民检察院、监察机关检举、控告。收到检举、控告的机关，应当依据职责及时处理。"⟩
     methods := [.literal]
     conclusion := "任何单位和个人都有权向公安机关或者人民检察院、监察机关检举、控告。收到检举、控告的机关，应当依据职责及时处理。"
     scopeNote := "只核第133条第2款四项：任何单位和个人有权向公安机关、人民检察院、监察机关检举、控告三项逐项独立，第一至第三项均以公安机关及其人民警察办理治安案件不严格执法或者有违法违纪行为之一为条件（逐项独立入参，任一确立时检举、控告权确立、另一未定不污染）；收到检举、控告的机关应当依据职责及时处理以收到检举、控告为门控，与前三项互不污染。引文由镜像规范层两项规范逐句子串拼合，第一项规范原文无句末标点、拼合处以句号连接并在此披露。及时处理的时限认定待法学复核。"
     externalFacts := ["公安机关及其人民警察办理治安案件是否不严格执法", "公安机关及其人民警察办理治安案件是否有违法违纪行为", "机关是否收到检举、控告"] },
   fun notStrictLawEnforcement illegalOrDisciplinaryConduct complaintReceived => ⟨(notStrictLawEnforcement.or illegalOrDisciplinaryConduct), (notStrictLawEnforcement.or illegalOrDisciplinaryConduct), (notStrictLawEnforcement.or illegalOrDisciplinaryConduct), complaintReceived⟩⟩

theorem article133Paragraph2_established :
    article133Paragraph2.expected .undetermined .established .undetermined = ⟨.established, .established, .established, .undetermined⟩ ∧
    article133Paragraph2.expected .established .undetermined .established = ⟨.established, .established, .established, .established⟩ ∧
    article133Paragraph2.expected .negated .negated .undetermined = ⟨.negated, .negated, .negated, .undetermined⟩ := by
  decide

theorem article133Paragraph2_gates :
    (article133Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article133Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article133Paragraph2_characterization (notStrictLawEnforcement : FactStatus) (illegalOrDisciplinaryConduct : FactStatus) (complaintReceived : FactStatus) :
    (article133Paragraph2.expected notStrictLawEnforcement illegalOrDisciplinaryConduct complaintReceived).first = (notStrictLawEnforcement.or illegalOrDisciplinaryConduct) ∧
    (article133Paragraph2.expected notStrictLawEnforcement illegalOrDisciplinaryConduct complaintReceived).second = (notStrictLawEnforcement.or illegalOrDisciplinaryConduct) ∧
    (article133Paragraph2.expected notStrictLawEnforcement illegalOrDisciplinaryConduct complaintReceived).third = (notStrictLawEnforcement.or illegalOrDisciplinaryConduct) ∧
    (article133Paragraph2.expected notStrictLawEnforcement illegalOrDisciplinaryConduct complaintReceived).fourth = complaintReceived :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article134 :
    LegalModel (FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 134, "1"⟩, "应当依照有关规定及时通报监察机关等有关单位。"⟩
     methods := [.literal]
     conclusion := "应当依照有关规定及时通报监察机关等有关单位。"
     scopeNote := "只核第134条及时通报监察机关等有关单位：以公安机关作出治安管理处罚决定、发现被处罚人是公职人员、依照《中华人民共和国公职人员政务处分法》的规定需要给予政务处分三项为合取条件，逐项独立入参。引文在镜像规范层原文中即以应当起句、主体与条件未见于该句原文，三项条件据镜像规范层条件字段逐项入参并在此披露，不补造引文。及时通报的时限与有关规定范围待法学复核。"
     externalFacts := ["公安机关是否作出治安管理处罚决定", "是否发现被处罚人是公职人员", "是否依照《中华人民共和国公职人员政务处分法》的规定需要给予政务处分"] },
   fun penaltyDecisionMade punishedIsPublicOfficial governmentalSanctionNeeded => ⟨((penaltyDecisionMade.and punishedIsPublicOfficial).and governmentalSanctionNeeded), .negated, .negated, .negated⟩⟩

theorem article134_established :
    article134.expected .established .established .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article134.expected .established .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article134.expected .established .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article134_gates :
    (article134.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article134.expected .negated .negated .negated).first = .negated := by
  decide

theorem article134_characterization (penaltyDecisionMade : FactStatus) (punishedIsPublicOfficial : FactStatus) (governmentalSanctionNeeded : FactStatus) :
    (article134.expected penaltyDecisionMade punishedIsPublicOfficial governmentalSanctionNeeded).first = ((penaltyDecisionMade.and punishedIsPublicOfficial).and governmentalSanctionNeeded) :=
  rfl

@[legal_model] def article135 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 135, "1"⟩, "公安机关依法实施罚款处罚，应当依照有关法律、行政法规的规定，实行罚款决定与罚款收缴分离；收缴的罚款应当全部上缴国库，不得返还、变相返还，不得与经费保障挂钩。"⟩
     methods := [.literal]
     conclusion := "公安机关依法实施罚款处罚，应当依照有关法律、行政法规的规定，实行罚款决定与罚款收缴分离；收缴的罚款应当全部上缴国库，不得返还、变相返还，不得与经费保障挂钩。"
     scopeNote := "只核第135条四项：实行罚款决定与罚款收缴分离以公安机关依法实施罚款处罚为门控；收缴的罚款全部上缴国库以公安机关收缴罚款为门控；不得返还、变相返还与不得与经费保障挂钩两项禁止逐项独立入参，第三、第四项为相应禁止被触发（收缴罚款后返还或者变相返还、与经费保障挂钩）。引文由镜像规范层三项规范逐句子串拼合，前两项规范原文无句末标点、拼合处以分号、逗号连接并在此披露。"
     externalFacts := ["主体是否为公安机关", "是否依法实施罚款处罚", "是否收缴罚款", "是否返还或者变相返还罚款", "是否将罚款与经费保障挂钩"] },
   fun subjectIsOrgan lawfullyImposingFine fineCollected fineReturnedOrDisguised linkedToFunding => ⟨(subjectIsOrgan.and lawfullyImposingFine), (subjectIsOrgan.and fineCollected), ((subjectIsOrgan.and fineCollected).and fineReturnedOrDisguised), ((subjectIsOrgan.and fineCollected).and linkedToFunding)⟩⟩

theorem article135_established :
    article135.expected .established .established .established .undetermined .established = ⟨.established, .established, .undetermined, .established⟩ ∧
    article135.expected .established .undetermined .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article135.expected .established .established .negated .established .established = ⟨.established, .negated, .negated, .negated⟩ := by
  decide

theorem article135_gates :
    (article135.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article135.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article135_characterization (subjectIsOrgan : FactStatus) (lawfullyImposingFine : FactStatus) (fineCollected : FactStatus) (fineReturnedOrDisguised : FactStatus) (linkedToFunding : FactStatus) :
    (article135.expected subjectIsOrgan lawfullyImposingFine fineCollected fineReturnedOrDisguised linkedToFunding).first = (subjectIsOrgan.and lawfullyImposingFine) ∧
    (article135.expected subjectIsOrgan lawfullyImposingFine fineCollected fineReturnedOrDisguised linkedToFunding).second = (subjectIsOrgan.and fineCollected) ∧
    (article135.expected subjectIsOrgan lawfullyImposingFine fineCollected fineReturnedOrDisguised linkedToFunding).third = ((subjectIsOrgan.and fineCollected).and fineReturnedOrDisguised) ∧
    (article135.expected subjectIsOrgan lawfullyImposingFine fineCollected fineReturnedOrDisguised linkedToFunding).fourth = ((subjectIsOrgan.and fineCollected).and linkedToFunding) :=
  ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] def article136 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 136, "1"⟩, "违反治安管理的记录应当予以封存，不得向任何单位和个人提供或者公开，但有关国家机关为办案需要或者有关单位根据国家规定进行查询的除外。依法进行查询的单位，应当对被封存的违法记录的情况予以保密。"⟩
     methods := [.literal]
     conclusion := "违反治安管理的记录应当予以封存，不得向任何单位和个人提供或者公开，但有关国家机关为办案需要或者有关单位根据国家规定进行查询的除外。依法进行查询的单位，应当对被封存的违法记录的情况予以保密。"
     scopeNote := "只核第136条三项：违反治安管理的记录应当予以封存以存在违反治安管理的记录为门控；不得向任何单位和个人提供或者公开以记录已封存且提供或者公开为条件，并以有关国家机关为办案需要、有关单位根据国家规定进行查询两项除外情形逐项独立入参，任一除外情形确立时禁止未触发、除外情形未定而其余确立时禁止项未定不塌陷；依法进行查询的单位应当对被封存的违法记录的情况予以保密以依法进行查询为门控。引文由镜像规范层三项规范逐句子串拼合，第一项规范原文无句末标点、拼合处以逗号连接并在此披露。"
     externalFacts := ["是否存在违反治安管理的记录", "记录是否已封存", "是否向任何单位和个人提供或者公开违反治安管理的记录", "是否有关国家机关为办案需要查询", "是否有关单位根据国家规定进行查询", "单位是否依法进行查询"] },
   fun recordExists recordSealed providedOrPublished stateOrganCaseNeedQuery unitQueryUnderStateRules lawfulQueryByUnit => ⟨recordExists, ((recordSealed.and providedOrPublished).and (stateOrganCaseNeedQuery.or unitQueryUnderStateRules).not), lawfulQueryByUnit, .negated⟩⟩

theorem article136_established :
    article136.expected .established .established .established .negated .negated .undetermined = ⟨.established, .established, .undetermined, .negated⟩ ∧
    article136.expected .established .established .established .undetermined .negated .established = ⟨.established, .undetermined, .established, .negated⟩ ∧
    article136.expected .undetermined .established .established .established .negated .established = ⟨.undetermined, .negated, .established, .negated⟩ := by
  decide

theorem article136_gates :
    (article136.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article136.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article136_characterization (recordExists : FactStatus) (recordSealed : FactStatus) (providedOrPublished : FactStatus) (stateOrganCaseNeedQuery : FactStatus) (unitQueryUnderStateRules : FactStatus) (lawfulQueryByUnit : FactStatus) :
    (article136.expected recordExists recordSealed providedOrPublished stateOrganCaseNeedQuery unitQueryUnderStateRules lawfulQueryByUnit).first = recordExists ∧
    (article136.expected recordExists recordSealed providedOrPublished stateOrganCaseNeedQuery unitQueryUnderStateRules lawfulQueryByUnit).second = ((recordSealed.and providedOrPublished).and (stateOrganCaseNeedQuery.or unitQueryUnderStateRules).not) ∧
    (article136.expected recordExists recordSealed providedOrPublished stateOrganCaseNeedQuery unitQueryUnderStateRules lawfulQueryByUnit).third = lawfulQueryByUnit :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article137 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 137, "1"⟩, "公安机关应当履行同步录音录像运行安全管理职责，完善技术措施，定期维护设施设备，保障录音录像设备运行连续、稳定、安全。"⟩
     methods := [.literal]
     conclusion := "公安机关应当履行同步录音录像运行安全管理职责，完善技术措施，定期维护设施设备，保障录音录像设备运行连续、稳定、安全。"
     scopeNote := "只核第137条同步录音录像运行安全管理职责：履行同步录音录像运行安全管理职责、完善技术措施、定期维护设施设备、保障录音录像设备运行连续、稳定、安全以主体为公安机关为门控；定期的周期认定待法学复核。"
     externalFacts := ["主体是否为公安机关"] },
   fun subjectIsOrgan => ⟨subjectIsOrgan, .negated, .negated, .negated⟩⟩

theorem article137_established :
    article137.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article137.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article137.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article137_gates :
    (article137.expected .undetermined).first = .undetermined ∧
    (article137.expected .negated).first = .negated := by
  decide

theorem article137_characterization (subjectIsOrgan : FactStatus) :
    (article137.expected subjectIsOrgan).first = subjectIsOrgan :=
  rfl

@[legal_model] def article138 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 138, "1"⟩, "不得将在办理治安案件过程中获得的个人信息，依法提取、采集的相关信息、样本用于与治安管理、查处犯罪无关的用途，不得出售、提供给其他单位或者个人。"⟩
     methods := [.literal]
     conclusion := "不得将在办理治安案件过程中获得的个人信息，依法提取、采集的相关信息、样本用于与治安管理、查处犯罪无关的用途，不得出售、提供给其他单位或者个人。"
     scopeNote := "只核第138条三项禁止：不得将在办理治安案件过程中获得的个人信息、依法提取、采集的相关信息、样本用于与治安管理、查处犯罪无关的用途，不得出售，不得提供给其他单位或者个人，逐项独立入参，均以主体为公安机关及其人民警察且信息、样本系在办理治安案件过程中获得或者依法提取、采集为合取门控，第一至第三项为相应禁止被触发。引文在镜像规范层原文中即以不得起句、主体未见于该句原文，主体据镜像规范层主体字段入参并在此披露，不补造引文。"
     externalFacts := ["主体是否为公安机关及其人民警察", "个人信息或者依法提取、采集的相关信息、样本是否在办理治安案件过程中获得", "是否用于与治安管理、查处犯罪无关的用途", "是否出售", "是否提供给其他单位或者个人"] },
   fun subjectIsOrganOrPolice informationObtainedInCase unrelatedUse sold providedToOthers => ⟨((subjectIsOrganOrPolice.and informationObtainedInCase).and unrelatedUse), ((subjectIsOrganOrPolice.and informationObtainedInCase).and sold), ((subjectIsOrganOrPolice.and informationObtainedInCase).and providedToOthers), .negated⟩⟩

theorem article138_established :
    article138.expected .established .established .established .undetermined .negated = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article138.expected .established .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article138.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article138_gates :
    (article138.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article138.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article138_characterization (subjectIsOrganOrPolice : FactStatus) (informationObtainedInCase : FactStatus) (unrelatedUse : FactStatus) (sold : FactStatus) (providedToOthers : FactStatus) :
    (article138.expected subjectIsOrganOrPolice informationObtainedInCase unrelatedUse sold providedToOthers).first = ((subjectIsOrganOrPolice.and informationObtainedInCase).and unrelatedUse) ∧
    (article138.expected subjectIsOrganOrPolice informationObtainedInCase unrelatedUse sold providedToOthers).second = ((subjectIsOrganOrPolice.and informationObtainedInCase).and sold) ∧
    (article138.expected subjectIsOrganOrPolice informationObtainedInCase unrelatedUse sold providedToOthers).third = ((subjectIsOrganOrPolice.and informationObtainedInCase).and providedToOthers) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article139Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 139, "1"⟩, "人民警察办理治安案件，有下列行为之一的，依法给予处分；构成犯罪的，依法追究刑事责任："⟩
     methods := [.literal]
     conclusion := "人民警察办理治安案件，有下列行为之一的，依法给予处分；构成犯罪的，依法追究刑事责任："
     scopeNote := "只核第139条第1款两项处置：依法给予处分以主体为人民警察、正在办理治安案件、有列举行为之一为合取条件；依法追究刑事责任再合取构成犯罪，构成犯罪未定时处分项仍确立、刑事责任项未定。引文止于冒号、列举的十四种行为未见于镜像规范层原文，有列举行为之一据镜像规范层条件字段作为带本款限定的外部事实入参、未逐项建模并在此披露，不补造引文；列举行为逐项建模待语料修复后另行补充。"
     externalFacts := ["主体是否为人民警察", "是否正在办理治安案件", "是否有本款列举行为之一", "是否构成犯罪"] },
   fun subjectIsPolice handlingCase enumeratedConduct constitutesCrime => ⟨((subjectIsPolice.and handlingCase).and enumeratedConduct), (((subjectIsPolice.and handlingCase).and enumeratedConduct).and constitutesCrime), .negated, .negated⟩⟩

theorem article139Paragraph1_established :
    article139Paragraph1.expected .established .established .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article139Paragraph1.expected .established .established .established .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article139Paragraph1.expected .established .established .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article139Paragraph1_gates :
    (article139Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article139Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article139Paragraph1_characterization (subjectIsPolice : FactStatus) (handlingCase : FactStatus) (enumeratedConduct : FactStatus) (constitutesCrime : FactStatus) :
    (article139Paragraph1.expected subjectIsPolice handlingCase enumeratedConduct constitutesCrime).first = ((subjectIsPolice.and handlingCase).and enumeratedConduct) ∧
    (article139Paragraph1.expected subjectIsPolice handlingCase enumeratedConduct constitutesCrime).second = (((subjectIsPolice.and handlingCase).and enumeratedConduct).and constitutesCrime) :=
  ⟨rfl, rfl⟩

@[legal_model] def article139Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 139, "2"⟩, "办理治安案件的公安机关有前款所列行为的，对负有责任的领导人员和直接责任人员，依法给予处分。"⟩
     methods := [.literal]
     conclusion := "办理治安案件的公安机关有前款所列行为的，对负有责任的领导人员和直接责任人员，依法给予处分。"
     scopeNote := "只核第139条第2款两项处置：对负有责任的领导人员依法给予处分与对直接责任人员依法给予处分逐项独立入参，均以办理治安案件的公安机关有前款所列行为为合取门控，前款所列行为为带条款限定的外部事实。"
     externalFacts := ["主体是否为办理治安案件的公安机关", "是否有前款所列行为", "对象是否为负有责任的领导人员", "对象是否为直接责任人员"] },
   fun subjectIsHandlingOrgan priorParagraphConduct responsibleLeader directlyResponsiblePerson => ⟨((subjectIsHandlingOrgan.and priorParagraphConduct).and responsibleLeader), ((subjectIsHandlingOrgan.and priorParagraphConduct).and directlyResponsiblePerson), .negated, .negated⟩⟩

theorem article139Paragraph2_established :
    article139Paragraph2.expected .established .established .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article139Paragraph2.expected .established .undetermined .established .established = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article139Paragraph2.expected .established .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article139Paragraph2_gates :
    (article139Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article139Paragraph2.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article139Paragraph2_characterization (subjectIsHandlingOrgan : FactStatus) (priorParagraphConduct : FactStatus) (responsibleLeader : FactStatus) (directlyResponsiblePerson : FactStatus) :
    (article139Paragraph2.expected subjectIsHandlingOrgan priorParagraphConduct responsibleLeader directlyResponsiblePerson).first = ((subjectIsHandlingOrgan.and priorParagraphConduct).and responsibleLeader) ∧
    (article139Paragraph2.expected subjectIsHandlingOrgan priorParagraphConduct responsibleLeader directlyResponsiblePerson).second = ((subjectIsHandlingOrgan.and priorParagraphConduct).and directlyResponsiblePerson) :=
  ⟨rfl, rfl⟩

@[legal_model] def article140 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 140, "1"⟩, "公安机关及其人民警察违法行使职权，侵犯公民、法人和其他组织合法权益的，应当赔礼道歉；造成损害的，应当依法承担赔偿责任。"⟩
     methods := [.literal]
     conclusion := "公安机关及其人民警察违法行使职权，侵犯公民、法人和其他组织合法权益的，应当赔礼道歉；造成损害的，应当依法承担赔偿责任。"
     scopeNote := "只核第140条两项处置：应当赔礼道歉以主体为公安机关及其人民警察、违法行使职权、侵犯公民、法人或者其他组织合法权益之一为合取条件，三类权益主体逐项独立入参；应当依法承担赔偿责任以主体为公安机关及其人民警察、违法行使职权、造成损害为合取条件。引文由镜像规范层两项规范逐句子串拼合，第一项规范原文无句末标点、拼合处以分号连接并在此披露。"
     externalFacts := ["主体是否为公安机关及其人民警察", "是否违法行使职权", "是否侵犯公民合法权益", "是否侵犯法人合法权益", "是否侵犯其他组织合法权益", "是否造成损害"] },
   fun subjectIsOrganOrPolice unlawfulExerciseOfPower infringesCitizenRights infringesLegalPersonRights infringesOtherOrganizationRights damageCaused => ⟨((subjectIsOrganOrPolice.and unlawfulExerciseOfPower).and ((infringesCitizenRights.or infringesLegalPersonRights).or infringesOtherOrganizationRights)), ((subjectIsOrganOrPolice.and unlawfulExerciseOfPower).and damageCaused), .negated, .negated⟩⟩

theorem article140_established :
    article140.expected .established .established .undetermined .established .negated .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article140.expected .established .established .established .negated .negated .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article140.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article140_gates :
    (article140.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article140.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article140_characterization (subjectIsOrganOrPolice : FactStatus) (unlawfulExerciseOfPower : FactStatus) (infringesCitizenRights : FactStatus) (infringesLegalPersonRights : FactStatus) (infringesOtherOrganizationRights : FactStatus) (damageCaused : FactStatus) :
    (article140.expected subjectIsOrganOrPolice unlawfulExerciseOfPower infringesCitizenRights infringesLegalPersonRights infringesOtherOrganizationRights damageCaused).first = ((subjectIsOrganOrPolice.and unlawfulExerciseOfPower).and ((infringesCitizenRights.or infringesLegalPersonRights).or infringesOtherOrganizationRights)) ∧
    (article140.expected subjectIsOrganOrPolice unlawfulExerciseOfPower infringesCitizenRights infringesLegalPersonRights infringesOtherOrganizationRights damageCaused).second = ((subjectIsOrganOrPolice.and unlawfulExerciseOfPower).and damageCaused) :=
  ⟨rfl, rfl⟩

@[legal_model] def article141Paragraph1 :
    LegalModel (FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 141, "1"⟩, "其他法律中规定由公安机关给予行政拘留处罚的，其处罚程序适用本法规定。"⟩
     methods := [.literal]
     conclusion := "其他法律中规定由公安机关给予行政拘留处罚的，其处罚程序适用本法规定。"
     scopeNote := "只核第141条第1款处罚程序适用本法规定：以其他法律中规定由公安机关给予行政拘留处罚为门控，未定时程序适用项未定，不塌陷为否定。"
     externalFacts := ["其他法律中是否规定由公安机关给予行政拘留处罚"] },
   fun otherLawDetentionByOrgan => ⟨otherLawDetentionByOrgan, .negated, .negated, .negated⟩⟩

theorem article141Paragraph1_established :
    article141Paragraph1.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article141Paragraph1.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article141Paragraph1.expected .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article141Paragraph1_gates :
    (article141Paragraph1.expected .undetermined).first = .undetermined ∧
    (article141Paragraph1.expected .negated).first = .negated := by
  decide

theorem article141Paragraph1_characterization (otherLawDetentionByOrgan : FactStatus) :
    (article141Paragraph1.expected otherLawDetentionByOrgan).first = otherLawDetentionByOrgan :=
  rfl

@[legal_model] def article141Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 141, "2"⟩, "公安机关依照《中华人民共和国枪支管理法》、《民用爆炸物品安全管理条例》等直接关系公共安全和社会治安秩序的法律、行政法规实施处罚的，其处罚程序适用本法规定。"⟩
     methods := [.literal]
     conclusion := "公安机关依照《中华人民共和国枪支管理法》、《民用爆炸物品安全管理条例》等直接关系公共安全和社会治安秩序的法律、行政法规实施处罚的，其处罚程序适用本法规定。"
     scopeNote := "只核第141条第2款处罚程序适用本法规定：以主体为公安机关、实施处罚、且依照《中华人民共和国枪支管理法》、《民用爆炸物品安全管理条例》或者等字所指其他直接关系公共安全和社会治安秩序的法律、行政法规之一为合取条件，三项法源逐项独立入参；等字所指法源范围待法学复核。"
     externalFacts := ["主体是否为公安机关", "是否实施处罚", "是否依照《中华人民共和国枪支管理法》", "是否依照《民用爆炸物品安全管理条例》", "是否依照等字所指其他直接关系公共安全和社会治安秩序的法律、行政法规"] },
   fun subjectIsOrgan implementingPenalty underFirearmsLaw underExplosivesRegulation underOtherPublicSecurityLawOrRegulation => ⟨((subjectIsOrgan.and implementingPenalty).and ((underFirearmsLaw.or underExplosivesRegulation).or underOtherPublicSecurityLawOrRegulation)), .negated, .negated, .negated⟩⟩

theorem article141Paragraph2_established :
    article141Paragraph2.expected .established .established .undetermined .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article141Paragraph2.expected .established .established .negated .negated .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article141Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article141Paragraph2_gates :
    (article141Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article141Paragraph2.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article141Paragraph2_characterization (subjectIsOrgan : FactStatus) (implementingPenalty : FactStatus) (underFirearmsLaw : FactStatus) (underExplosivesRegulation : FactStatus) (underOtherPublicSecurityLawOrRegulation : FactStatus) :
    (article141Paragraph2.expected subjectIsOrgan implementingPenalty underFirearmsLaw underExplosivesRegulation underOtherPublicSecurityLawOrRegulation).first = ((subjectIsOrgan.and implementingPenalty).and ((underFirearmsLaw.or underExplosivesRegulation).or underOtherPublicSecurityLawOrRegulation)) :=
  rfl

@[legal_model] def article141Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 141, "3"⟩, "由相关主管部门依照相应规定处罚；需要给予行政拘留处罚的，由公安机关依照本法规定处理。"⟩
     methods := [.literal]
     conclusion := "由相关主管部门依照相应规定处罚；需要给予行政拘留处罚的，由公安机关依照本法规定处理。"
     scopeNote := "只核第141条第3款两项处置：由相关主管部门依照相应规定处罚以本法第三十二条、第三十四条、第四十六条或者第五十六条规定给予行政拘留处罚的行为之一（逐项独立入参）、且其他法律、行政法规同时规定给予罚款、没收违法所得、没收非法财物等其他行政处罚为合取条件；需要给予行政拘留处罚的由公安机关依照本法规定处理以需要给予行政拘留处罚为门控。引文第一句在镜像规范层原文中即以由起句、行为与并行处罚条件未见于该句原文，相关条件据镜像规范层条件字段逐项入参并在此披露，不补造引文；等字所指其他行政处罚范围待法学复核。"
     externalFacts := ["是否为本法第三十二条规定给予行政拘留处罚的行为", "是否为本法第三十四条规定给予行政拘留处罚的行为", "是否为本法第四十六条规定给予行政拘留处罚的行为", "是否为本法第五十六条规定给予行政拘留处罚的行为", "其他法律、行政法规是否同时规定给予罚款、没收违法所得、没收非法财物等其他行政处罚", "是否需要给予行政拘留处罚"] },
   fun article32Conduct article34Conduct article46Conduct article56Conduct parallelOtherPenalty detentionNeeded => ⟨((((article32Conduct.or article34Conduct).or article46Conduct).or article56Conduct).and parallelOtherPenalty), detentionNeeded, .negated, .negated⟩⟩

theorem article141Paragraph3_established :
    article141Paragraph3.expected .undetermined .established .negated .negated .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article141Paragraph3.expected .negated .negated .negated .negated .established .established = ⟨.negated, .established, .negated, .negated⟩ ∧
    article141Paragraph3.expected .established .negated .negated .negated .undetermined .established = ⟨.undetermined, .established, .negated, .negated⟩ := by
  decide

theorem article141Paragraph3_gates :
    (article141Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article141Paragraph3.expected .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article141Paragraph3_characterization (article32Conduct : FactStatus) (article34Conduct : FactStatus) (article46Conduct : FactStatus) (article56Conduct : FactStatus) (parallelOtherPenalty : FactStatus) (detentionNeeded : FactStatus) :
    (article141Paragraph3.expected article32Conduct article34Conduct article46Conduct article56Conduct parallelOtherPenalty detentionNeeded).first = ((((article32Conduct.or article34Conduct).or article46Conduct).or article56Conduct).and parallelOtherPenalty) ∧
    (article141Paragraph3.expected article32Conduct article34Conduct article46Conduct article56Conduct parallelOtherPenalty detentionNeeded).second = detentionNeeded :=
  ⟨rfl, rfl⟩

@[legal_model] def article142 :
    LegalModel (FactStatus → FactStatus → FactStatus → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 142, "1"⟩, "海警机构履行海上治安管理职责，行使本法规定的公安机关的职权，但是法律另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "海警机构履行海上治安管理职责，行使本法规定的公安机关的职权，但是法律另有规定的除外。"
     scopeNote := "只核第142条海警机构行使本法规定的公安机关的职权：以主体为海警机构且履行海上治安管理职责为合取门控，并以法律另有规定为例外逐项入参，例外确立时职权项否定、例外未定而其余确立时职权项未定不塌陷。"
     externalFacts := ["主体是否为海警机构", "是否履行海上治安管理职责", "法律是否另有规定"] },
   fun subjectIsCoastGuard maritimePublicSecurityDuty lawOtherwiseProvides => ⟨((subjectIsCoastGuard.and maritimePublicSecurityDuty).and lawOtherwiseProvides.not), .negated, .negated, .negated⟩⟩

theorem article142_established :
    article142.expected .established .established .negated = ⟨.established, .negated, .negated, .negated⟩ ∧
    article142.expected .established .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article142.expected .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article142_gates :
    (article142.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article142.expected .negated .negated .negated).first = .negated := by
  decide

theorem article142_characterization (subjectIsCoastGuard : FactStatus) (maritimePublicSecurityDuty : FactStatus) (lawOtherwiseProvides : FactStatus) :
    (article142.expected subjectIsCoastGuard maritimePublicSecurityDuty lawOtherwiseProvides).first = ((subjectIsCoastGuard.and maritimePublicSecurityDuty).and lawOtherwiseProvides.not) :=
  rfl

@[legal_model] def article143 :
    LegalModel (Nat → Nat → SupervisionOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 143, "1"⟩, "本法所称以上、以下、以内，包括本数。"⟩
     methods := [.literal]
     conclusion := "本法所称以上、以下、以内，包括本数。"
     scopeNote := "只核第143条以上、以下、以内包括本数：以自然数计的数量与界限比较，第一项为数量达到界限以上（界限不大于数量）、第二项为数量在界限以下（数量不大于界限）、第三项为数量在界限以内（数量不大于界限），数量恰等于界限时三项均确立，界限上下相邻数量逐项断言。第144条本法自2026年1月1日起施行属施行条款，共享效力事件登记未覆盖本法，本专题不另设本地日期比较、不建模第144条，待登记后绑定。"
     externalFacts := ["数量（自然数）", "界限（自然数）"] },
   fun quantity bound => ⟨(if bound ≤ quantity then FactStatus.established else FactStatus.negated), (if quantity ≤ bound then FactStatus.established else FactStatus.negated), (if quantity ≤ bound then FactStatus.established else FactStatus.negated), .negated⟩⟩

theorem article143_established :
    article143.expected 5 5 = ⟨.established, .established, .established, .negated⟩ ∧
    article143.expected 6 5 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article143.expected 4 5 = ⟨.negated, .established, .established, .negated⟩ ∧
    article143.expected 0 0 = ⟨.established, .established, .established, .negated⟩ := by
  decide

theorem article143_gates (bound : Nat) :
    article143.expected bound bound = ⟨.established, .established, .established, .negated⟩ ∧
    (article143.expected (bound + 1) bound).first = .established ∧
    (article143.expected (bound + 1) bound).second = .negated := by
  simp [article143]

theorem article143_characterization (quantity : Nat) (bound : Nat) :
    (article143.expected quantity bound).first = (if bound ≤ quantity then FactStatus.established else FactStatus.negated) ∧
    (article143.expected quantity bound).second = (if quantity ≤ bound then FactStatus.established else FactStatus.negated) ∧
    (article143.expected quantity bound).third = (if quantity ≤ bound then FactStatus.established else FactStatus.negated) :=
  ⟨rfl, rfl, rfl⟩
