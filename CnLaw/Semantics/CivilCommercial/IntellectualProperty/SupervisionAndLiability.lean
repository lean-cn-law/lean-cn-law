import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反不正当竞争法》第16—38条 · 监督检查、举报与平台义务、民事赔偿及法律责任
1993-09-02 第八届全国人民代表大会常务委员会第三次会议通过；2017-11-04 第一次修正、2019-04-23 第二次修正；
2025-06-27 第十四届全国人民代表大会常务委员会第十六次会议修订，2025-10-15 施行，共 41 条。
本专题以 2025 年修订后的现行文本为准，与 2019 年修正版（33 条）条号体系严格分开，不存在旧版条号误用；
edition 取通过日 2025-06-27、effective 取施行日 2025-10-15，与 corpus/national/cn_05_016/source.json
及 reports/national_300_skeleton_index.json（41 条、71 款、effective_date 2025-10-15）一致。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S016（i_34—i_66 对应 s_16—s_38，71 款/92 规范）
及 corpus/national/cn_05_016/articles 逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有权威目录 CnLaw/Semantics/CivilCommercial/IntellectualProperty，
覆盖第三章对涉嫌不正当竞争行为的调查第16—21条（监督检查措施与批准层级、如实提供义务、约谈、保密义务、
举报与受理渠道、平台经营者公平竞争规则与处置报告义务），第四章法律责任第22—38条
（民事责任与赔偿数额确定、混淆行为与商业贿赂等各条罚则分档、从轻减轻与不予处罚、信用记录与公示、
民事责任优先、妨害调查罚则、复议与诉讼救济、工作人员处分、治安处罚与刑责转致）。
第1—15条（总则与不正当竞争行为）与第39—41条不在本专题范围，同法既有登记分片覆盖第7—15、39条，
本专题 16—38 条区间与之零重叠。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，授权、批准、认定与必要条
作失败关闭门控，开放列举与兜底由外部事实核定，范围外保持未定。
第16条措施列举与批准层级、第22条五倍倍数与五百万元上限、第23—31条各档罚款额度与情节严重、
第31条责令限期改正期限、第35条一万元与十万元上限均由外部核定，
本模块不硬编码天数、金额、比例或技术清单；多分量输出逐分量锁死，术语相对性按法按条限定作用域。
-/

namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.SupervisionAndLiability
open CnLaw CnLaw.Organization

/-- 监督检查部门调查涉嫌不正当竞争行为，可以采取下列措施。 -/
@[legal_model] def art16InvestigationMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 16) "1"
       "监督检查部门调查涉嫌不正当竞争行为，可以采取下列措施："
     methods := [.literal, .systematic]
     conclusion := "监督检查部门调查涉嫌不正当竞争行为，可以采取下列措施。"
     scopeNote := "「可以采取」为裁量授权恒等传播，以调查涉嫌不正当竞争行为为必要条失败关闭；第（一）至（五）项措施为法定列举，是否采取、采取哪一项及措施具体内容由外部核定，不臆断穷尽也不推导为必须采取全部措施的羁束义务；授权不因措施未定而返回禁止。"
     externalFacts := ["监督检查部门是否调查涉嫌不正当竞争行为", "是否采取第16条第1款所列措施"] },
   fun investigationOfSuspectedAct measuresTaken => if investigationOfSuspectedAct = .established then measuresTaken else .undetermined⟩

/-- 采取前款规定的措施，应当向监督检查部门主要负责人书面报告，并经批准；采取前款第四项、第五项规定的措施，应当向设区的市级以上人民政府监督检查部门主要负责人书面报告，并经批准。 -/
@[legal_model] def art16WrittenApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 16) "2"
       "采取前款规定的措施，应当向监督检查部门主要负责人书面报告，并经批准。采取前款第四项、第五项规定的措施，应当向设区的市级以上人民政府监督检查部门主要负责人书面报告，并经批准。"
     methods := [.literal, .systematic]
     conclusion := "采取前款规定的措施，应当向监督检查部门主要负责人书面报告，并经批准；采取前款第四项、第五项规定的措施，应当向设区的市级以上人民政府监督检查部门主要负责人书面报告，并经批准。"
     scopeNote := "两分量逐分量锁死、按批准层级术语相对性分列：第一分量为一般措施的书面报告并经批准（羁束必要条失败关闭），第二分量为第（四）项查封扣押财物与第（五）项查询银行账户另需设区的市级以上人民政府监督检查部门主要负责人书面报告并经批准；批准未获确证（未定或明确否定）时输出保持未定，不编码为禁止采取措施、也不越级认定已获批准。"
     externalFacts := ["是否采取前款规定措施", "是否向监督检查部门主要负责人书面报告并经批准", "是否采取第（四）项或第（五）项措施", "是否向设区的市级以上人民政府监督检查部门主要负责人书面报告并经批准"] },
   fun measuresAdopted writtenReportAndApproval item4Or5Measures cityLevelWrittenApproval => (if measuresAdopted = .established then writtenReportAndApproval else .undetermined, if (measuresAdopted).and (item4Or5Measures) = .established then cityLevelWrittenApproval else .undetermined)⟩

/-- 监督检查部门调查涉嫌不正当竞争行为，应当遵守《中华人民共和国行政强制法》和其他有关法律、行政法规的规定，并应当依法将查处结果及时向社会公开。 -/
@[legal_model] def art16ComplianceAndPublicity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 16) "3"
       "监督检查部门调查涉嫌不正当竞争行为，应当遵守《中华人民共和国行政强制法》和其他有关法律、行政法规的规定，并应当依法将查处结果及时向社会公开。"
     methods := [.literal, .systematic]
     conclusion := "监督检查部门调查涉嫌不正当竞争行为，应当遵守《中华人民共和国行政强制法》和其他有关法律、行政法规的规定，并应当依法将查处结果及时向社会公开。"
     scopeNote := "两分量逐分量锁死：第一分量为遵守行政强制法及其他有关法律、行政法规的羁束义务，第二分量为依法将查处结果及时向社会公开的羁束义务，二者以同一调查事实为必要条失败关闭且不互推；所援引规范内容、公开范围与「及时」由外部核定，不重造行政强制法实体规则。"
     externalFacts := ["监督检查部门是否调查涉嫌不正当竞争行为", "是否遵守行政强制法及其他有关法律、行政法规", "是否依法将查处结果及时向社会公开"] },
   fun investigationOfSuspectedAct complianceWithAdminCoercionLaw resultPublicity => (if investigationOfSuspectedAct = .established then complianceWithAdminCoercionLaw else .undetermined, if investigationOfSuspectedAct = .established then resultPublicity else .undetermined)⟩

/-- 监督检查部门调查涉嫌不正当竞争行为，被调查的经营者、利害关系人及其他有关单位、个人应当如实提供有关资料或者情况。 -/
@[legal_model] def art17DutyToProvideTruthfully : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 17) "1"
       "监督检查部门调查涉嫌不正当竞争行为，被调查的经营者、利害关系人及其他有关单位、个人应当如实提供有关资料或者情况。"
     methods := [.literal, .systematic]
     conclusion := "监督检查部门调查涉嫌不正当竞争行为，被调查的经营者、利害关系人及其他有关单位、个人应当如实提供有关资料或者情况。"
     scopeNote := "「应当如实提供」为羁束义务恒等映射，以监督检查部门依法进行调查为必要条失败关闭；被调查的经营者、利害关系人及其他有关单位、个人为法定开放列举，主体范围与「如实」标准由外部核定，不与第16条措施授权或第35条拒绝阻碍调查罚则互推。"
     externalFacts := ["监督检查部门是否调查涉嫌不正当竞争行为", "被调查者是否如实提供有关资料或者情况"] },
   fun investigationOfSuspectedAct truthfulProvision => if investigationOfSuspectedAct = .established then truthfulProvision else .undetermined⟩

/-- 经营者涉嫌违反本法规定的，监督检查部门可以对其有关负责人进行约谈，要求其说明情况、提出改进措施。 -/
@[legal_model] def art18InterviewDiscretion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 18) "1"
       "经营者涉嫌违反本法规定的，监督检查部门可以对其有关负责人进行约谈，要求其说明情况、提出改进措施。"
     methods := [.literal, .systematic]
     conclusion := "经营者涉嫌违反本法规定的，监督检查部门可以对其有关负责人进行约谈，要求其说明情况、提出改进措施。"
     scopeNote := "「可以……进行约谈」为裁量授权恒等传播，以经营者涉嫌违反本法规定为必要条失败关闭；约谈不推导为必须约谈的羁束义务，要求说明情况与提出改进措施的内容由外部核定，约谈与监督检查措施、行政处罚分列。"
     externalFacts := ["经营者是否涉嫌违反本法规定", "监督检查部门是否对有关负责人进行约谈"] },
   fun suspectedViolation interviewConducted => if suspectedViolation = .established then interviewConducted else .undetermined⟩

/-- 监督检查部门及其工作人员对调查过程中知悉的商业秘密、个人隐私和个人信息依法负有保密义务。 -/
@[legal_model] def art19ConfidentialityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 19) "1"
       "监督检查部门及其工作人员对调查过程中知悉的商业秘密、个人隐私和个人信息依法负有保密义务。"
     methods := [.literal, .systematic]
     conclusion := "监督检查部门及其工作人员对调查过程中知悉的商业秘密、个人隐私和个人信息依法负有保密义务。"
     scopeNote := "「依法负有保密义务」为羁束义务恒等映射，以调查过程中知悉为必要条失败关闭；商业秘密、个人隐私和个人信息三类为法定列举由外部核定，禁止规范不以 .not 倒置；与第20条为举报人保密、第37条工作人员泄露处分按主体与作用域分列不互推。"
     externalFacts := ["监督检查部门及其工作人员是否在调查过程中知悉商业秘密、个人隐私和个人信息", "是否依法履行保密义务"] },
   fun knowledgeInInvestigation confidentialityObserved => if knowledgeInInvestigation = .established then confidentialityObserved else .undetermined⟩

/-- 对涉嫌不正当竞争行为，任何单位和个人有权向监督检查部门举报，监督检查部门接到举报后应当依法及时处理。 -/
@[legal_model] def art20ReportingRightAndTimelyHandling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 20) "1"
       "对涉嫌不正当竞争行为，任何单位和个人有权向监督检查部门举报，监督检查部门接到举报后应当依法及时处理。"
     methods := [.literal, .systematic]
     conclusion := "对涉嫌不正当竞争行为，任何单位和个人有权向监督检查部门举报，监督检查部门接到举报后应当依法及时处理。"
     scopeNote := "两分量逐分量锁死、权利与义务分列：第一分量「有权举报」为权利性恒等映射，不推导为必须举报的义务；第二分量「接到举报后应当依法及时处理」为羁束义务，以接到举报为必要条失败关闭；「任何单位和个人」范围与「依法及时处理」标准由外部核定。"
     externalFacts := ["任何单位和个人是否行使举报权", "监督检查部门是否接到举报", "监督检查部门是否依法及时处理"] },
   fun reportRightExercised reportReceived timelyHandling => (reportRightExercised, if reportReceived = .established then timelyHandling else .undetermined)⟩

/-- 监督检查部门应当向社会公开受理举报的电话、信箱或者电子邮件地址，并为举报人保密。 -/
@[legal_model] def art20ChannelDisclosureAndNamedReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 20) "2"
       "监督检查部门应当向社会公开受理举报的电话、信箱或者电子邮件地址，并为举报人保密。"
     methods := [.literal, .systematic]
     conclusion := "监督检查部门应当向社会公开受理举报的电话、信箱或者电子邮件地址，并为举报人保密。"
     scopeNote := "两分量逐分量锁死：第一分量公开受理渠道与为举报人保密为两项并列羁束义务合取、negated 主导，二者不互推，电话、信箱或者电子邮件地址为择一法定列举由外部核定；第二分量对实名举报并提供相关事实和证据的，应当将处理结果及时告知举报人，以该事实为必要条失败关闭。"
     externalFacts := ["是否向社会公开受理举报的电话、信箱或者电子邮件地址", "是否为举报人保密", "是否为实名举报并提供相关事实和证据", "是否将处理结果及时告知举报人"] },
   fun channelDisclosure reporterConfidentiality namedReportWithFacts resultNotified => ((channelDisclosure).and (reporterConfidentiality), if namedReportWithFacts = .established then resultNotified else .undetermined)⟩

/-- 平台经营者应当在平台服务协议和交易规则中明确平台内公平竞争规则，建立不正当竞争举报投诉和纠纷处置机制，引导、规范平台内经营者依法公平竞争。 -/
@[legal_model] def art21PlatformRules : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 21) "1"
       "平台经营者应当在平台服务协议和交易规则中明确平台内公平竞争规则，建立不正当竞争举报投诉和纠纷处置机制，引导、规范平台内经营者依法公平竞争；"
     methods := [.literal, .systematic]
     conclusion := "平台经营者应当在平台服务协议和交易规则中明确平台内公平竞争规则，建立不正当竞争举报投诉和纠纷处置机制，引导、规范平台内经营者依法公平竞争。"
     scopeNote := "「应当……明确」「建立……机制」为两项并列羁束义务合取、negated 主导，无明确否定且至少一项未定时整体为未定，任一项明确否定即主导整体；引导、规范平台内经营者依法公平竞争属倡导性表述另由外部核定，不编码为新的羁束义务；平台服务协议与交易规则内容由外部核定。"
     externalFacts := ["平台经营者是否在平台服务协议和交易规则中明确平台内公平竞争规则", "是否建立不正当竞争举报投诉和纠纷处置机制"] },
   fun platformRulesSpecified mechanismEstablished => (platformRulesSpecified).and (mechanismEstablished)⟩

/-- 发现平台内经营者实施不正当竞争行为的，应当及时依法采取必要的处置措施，保存有关记录，并按规定向平台经营者住所地县级以上人民政府监督检查部门报告。 -/
@[legal_model] def art21PlatformDisposalAndReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 21) "1"
       "发现平台内经营者实施不正当竞争行为的，应当及时依法采取必要的处置措施，保存有关记录，并按规定向平台经营者住所地县级以上人民政府监督检查部门报告。"
     methods := [.literal, .systematic]
     conclusion := "发现平台内经营者实施不正当竞争行为的，应当及时依法采取必要的处置措施，保存有关记录，并按规定向平台经营者住所地县级以上人民政府监督检查部门报告。"
     scopeNote := "两分量逐分量锁死：以「发现平台内经营者实施不正当竞争行为」为共同必要条失败关闭；第一分量为及时依法采取必要处置措施与保存有关记录两项羁束义务合取，第二分量为按规定向平台经营者住所地县级以上人民政府监督检查部门报告的羁束义务；「必要」「及时」「按规定」与报告层级由外部核定，不与第30条平台经营者强制低价销售罚则互推。"
     externalFacts := ["是否发现平台内经营者实施不正当竞争行为", "是否及时依法采取必要的处置措施", "是否保存有关记录", "是否按规定向平台经营者住所地县级以上人民政府监督检查部门报告"] },
   fun infringementDiscovered necessaryDisposal recordsPreserved reportToAuthority => (if infringementDiscovered = .established then (necessaryDisposal).and (recordsPreserved) else .undetermined, if infringementDiscovered = .established then reportToAuthority else .undetermined)⟩

/-- 经营者违反本法规定，给他人造成损害的，应当依法承担民事责任。 -/
@[legal_model] def art22CivilLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 22) "1"
       "经营者违反本法规定，给他人造成损害的，应当依法承担民事责任。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法规定，给他人造成损害的，应当依法承担民事责任。"
     scopeNote := "「违反本法规定」与「给他人造成损害」两项合取失败关闭后，「应当依法承担民事责任」为羁束义务恒等映射；责任形式、归责原则、因果关系与损害范围「依法」由外部核定，不推导为自动确定的赔偿数额，不与第34条民事责任优先规则互推。"
     externalFacts := ["经营者是否违反本法规定", "是否给他人造成损害", "是否依法承担民事责任"] },
   fun violationOfThisLaw damageCaused civilLiability => if (violationOfThisLaw).and (damageCaused) = .established then civilLiability else .undetermined⟩

/-- 经营者的合法权益受到不正当竞争行为损害的，可以向人民法院提起诉讼。 -/
@[legal_model] def art22RightToSue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 22) "2"
       "经营者的合法权益受到不正当竞争行为损害的，可以向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     conclusion := "经营者的合法权益受到不正当竞争行为损害的，可以向人民法院提起诉讼。"
     scopeNote := "「可以向人民法院提起诉讼」为裁量授权恒等传播，以合法权益受到不正当竞争行为损害为必要条失败关闭；起诉不推导为必须起诉的羁束义务，管辖、诉讼主体与请求范围由外部核定，不与第36条对监督检查部门决定不服的救济分列混淆。"
     externalFacts := ["经营者的合法权益是否受到不正当竞争行为损害", "是否向人民法院提起诉讼"] },
   fun legitimateRightsDamaged lawsuitFiled => if legitimateRightsDamaged = .established then lawsuitFiled else .undetermined⟩

/-- 因不正当竞争行为受到损害的经营者的赔偿数额，按照其因被侵权所受到的实际损失或者侵权人因侵权所获得的利益确定；经营者故意实施侵犯商业秘密行为，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。 -/
@[legal_model] def art22DamagesBasis : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 22) "3"
       "因不正当竞争行为受到损害的经营者的赔偿数额，按照其因被侵权所受到的实际损失或者侵权人因侵权所获得的利益确定。经营者故意实施侵犯商业秘密行为，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。赔偿数额还应当包括经营者为制止侵权行为所支付的合理开支。"
     methods := [.literal, .systematic]
     conclusion := "因不正当竞争行为受到损害的经营者的赔偿数额，按照其因被侵权所受到的实际损失或者侵权人因侵权所获得的利益确定；经营者故意实施侵犯商业秘密行为，情节严重的，可以在按照上述方法确定数额的一倍以上五倍以下确定赔偿数额。"
     scopeNote := "两分量逐分量锁死：第一分量为实际损失与侵权人获利两种确定方法择一析取、established 主导，不臆断优先顺位；第二分量为故意实施侵犯商业秘密行为且情节严重两项合取门控后「可以在一倍以上五倍以下确定赔偿数额」的裁量授权，未获确证时保持未定，不编码为必须加重；一倍以上五倍以下的具体倍数、合理开支与「情节严重」由外部核定，不硬编码金额或比例。"
     externalFacts := ["是否按被侵权所受到的实际损失确定赔偿数额", "是否按侵权人因侵权所获得的利益确定赔偿数额", "经营者是否故意实施侵犯商业秘密行为", "情节是否严重", "是否在一倍以上五倍以下确定赔偿数额"] },
   fun actualLossDetermined infringerProfitDetermined intentionalTradeSecretInfringement seriousCircumstances punitiveMultipleDetermined => ((actualLossDetermined).or (infringerProfitDetermined), if (intentionalTradeSecretInfringement).and (seriousCircumstances) = .established then punitiveMultipleDetermined else .undetermined)⟩

/-- 经营者违反本法第七条、第十条规定，权利人因被侵权所受到的实际损失、侵权人因侵权所获得的利益难以确定的，由人民法院根据侵权行为的情节判决给予权利人五百万元以下的赔偿。 -/
@[legal_model] def art22StatutoryDamages : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 22) "4"
       "经营者违反本法第七条、第十条规定，权利人因被侵权所受到的实际损失、侵权人因侵权所获得的利益难以确定的，由人民法院根据侵权行为的情节判决给予权利人五百万元以下的赔偿。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第七条、第十条规定，权利人因被侵权所受到的实际损失、侵权人因侵权所获得的利益难以确定的，由人民法院根据侵权行为的情节判决给予权利人五百万元以下的赔偿。"
     scopeNote := "「违反本法第七条、第十条规定」与「实际损失、侵权人获利难以确定」两项合取失败关闭后，由人民法院根据侵权行为的情节判决五百万元以下赔偿为效力性恒等映射；五百万元上限与「根据侵权行为的情节」由外部核定，不硬编码金额，不推导为必须顶格判赔或排除第22条第3款其他确定方法。"
     externalFacts := ["经营者是否违反本法第七条、第十条规定", "实际损失与侵权人获利是否难以确定", "人民法院是否根据侵权行为的情节判决五百万元以下的赔偿"] },
   fun article7Or10Violation damagesHardToDetermine statutoryDamagesAwarded => if (article7Or10Violation).and (damagesHardToDetermine) = .established then statutoryDamagesAwarded else .undetermined⟩

/-- 经营者违反本法第七条规定实施混淆行为或者帮助他人实施混淆行为的，由监督检查部门责令停止违法行为，没收违法商品；违法经营额五万元以上的，可以并处违法经营额五倍以下的罚款；情节严重的，并处吊销营业执照。 -/
@[legal_model] def art23ConfusionPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 23) "1"
       "经营者违反本法第七条规定实施混淆行为或者帮助他人实施混淆行为的，由监督检查部门责令停止违法行为，没收违法商品。违法经营额五万元以上的，可以并处违法经营额五倍以下的罚款；没有违法经营额或者违法经营额不足五万元的，可以并处二十五万元以下的罚款；情节严重的，并处吊销营业执照。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第七条规定实施混淆行为或者帮助他人实施混淆行为的，由监督检查部门责令停止违法行为，没收违法商品；违法经营额五万元以上的，可以并处违法经营额五倍以下的罚款；情节严重的，并处吊销营业执照。"
     scopeNote := "两分量逐分量锁死：第一分量以实施混淆行为或帮助他人实施混淆行为与违法经营额五万元以上两项合取门控「可以并处违法经营额五倍以下的罚款」的裁量授权，不推导为必须并罚；第二分量以混淆行为与情节严重两项合取门控「并处吊销营业执照」的羁束后果；五万元阈值、五倍上限与情节严重认定由外部核定，不硬编码金额或比例；没有违法经营额或不足五万元的另一档「可以并处二十五万元以下的罚款」在范围说明披露、另由外部核定。"
     externalFacts := ["是否实施混淆行为或者帮助他人实施混淆行为", "违法经营额是否五万元以上", "情节是否严重", "是否并处违法经营额五倍以下的罚款", "是否并处吊销营业执照"] },
   fun confusionAct turnoverAtLeast50000 seriousCircumstances additionalFineImposed licenseRevoked => (if (confusionAct).and (turnoverAtLeast50000) = .established then additionalFineImposed else .undetermined, if (confusionAct).and (seriousCircumstances) = .established then licenseRevoked else .undetermined)⟩

/-- 销售者不知道其销售的商品属于违法商品，能证明该商品是自己合法取得并说明提供者的，由监督检查部门责令停止销售，不予行政处罚。 -/
@[legal_model] def art23SellerGoodFaithExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 23) "2"
       "销售本法第七条规定的违法商品的，依照前款规定予以处罚；销售者不知道其销售的商品属于违法商品，能证明该商品是自己合法取得并说明提供者的，由监督检查部门责令停止销售，不予行政处罚。"
     methods := [.literal, .systematic]
     conclusion := "销售者不知道其销售的商品属于违法商品，能证明该商品是自己合法取得并说明提供者的，由监督检查部门责令停止销售，不予行政处罚。"
     scopeNote := "三项事实合取失败关闭后「不予行政处罚」为效力性恒等映射，不以 .not 倒置造成「无善意事实反而免罚成立」；责令停止销售与不予行政处罚按规范性质分列，前句「依照前款规定予以处罚」的转致适用由外部核定；「不知道」「合法取得」「说明提供者」由外部核定。"
     externalFacts := ["销售者是否不知道其销售的商品属于违法商品", "是否能证明该商品是自己合法取得", "是否说明提供者", "是否不予行政处罚"] },
   fun sellerUnaware lawfulAcquisitionProven supplierIdentified noAdministrativePenalty => if ((sellerUnaware).and (lawfulAcquisitionProven)).and (supplierIdentified) = .established then noAdministrativePenalty else .undetermined⟩

/-- 经营者登记的名称违反本法第七条规定的，应当及时办理名称变更登记；名称变更前，由登记机关以统一社会信用代码代替其名称。 -/
@[legal_model] def art23NameChange : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 23) "3"
       "经营者登记的名称违反本法第七条规定的，应当及时办理名称变更登记；名称变更前，由登记机关以统一社会信用代码代替其名称。"
     methods := [.literal, .systematic]
     conclusion := "经营者登记的名称违反本法第七条规定的，应当及时办理名称变更登记；名称变更前，由登记机关以统一社会信用代码代替其名称。"
     scopeNote := "两分量逐分量锁死、按时点与主体相对性分列：第一分量以登记名称违反第7条为必要条失败关闭后「应当及时办理名称变更登记」为羁束义务；第二分量为名称变更前由登记机关以统一社会信用代码代替其名称的效力性恒等映射，登记机关与统一社会信用代码由外部核定。"
     externalFacts := ["经营者登记的名称是否违反本法第七条规定", "是否及时办理名称变更登记", "是否处于名称变更前", "登记机关是否以统一社会信用代码代替其名称"] },
   fun nameViolation nameChangeRegistration nameBeforeChange unifiedCodeUsed => (if nameViolation = .established then nameChangeRegistration else .undetermined, if nameBeforeChange = .established then unifiedCodeUsed else .undetermined)⟩

/-- 有关单位违反本法第八条规定贿赂他人或者收受贿赂的，由监督检查部门没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款，可以并处吊销营业执照。 -/
@[legal_model] def art24BriberyUnitPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 24) "1"
       "有关单位违反本法第八条规定贿赂他人或者收受贿赂的，由监督检查部门没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款，可以并处吊销营业执照。"
     methods := [.literal, .systematic]
     conclusion := "有关单位违反本法第八条规定贿赂他人或者收受贿赂的，由监督检查部门没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款，可以并处吊销营业执照。"
     scopeNote := "两分量逐分量锁死：以「贿赂他人或者收受贿赂」择一析取、established 主导为共同触发；第一分量为没收违法所得与十万元以上一百万元以下罚款的羁束后果，第二分量为情节严重门控后「可以并处吊销营业执照」的裁量授权；十万元、一百万元、五百万元额度与情节严重由外部核定，不硬编码金额。"
     externalFacts := ["有关单位是否贿赂他人", "有关单位是否收受贿赂", "情节是否严重", "是否没收违法所得并处十万元以上一百万元以下的罚款", "是否可以并处吊销营业执照"] },
   fun bribingOthers receivingBribes seriousCircumstances basePenalty licenseRevocationDiscretion => (if (bribingOthers).or (receivingBribes) = .established then basePenalty else .undetermined, if ((bribingOthers).or (receivingBribes)).and (seriousCircumstances) = .established then licenseRevocationDiscretion else .undetermined)⟩

/-- 经营者的法定代表人、主要负责人和直接责任人员对实施贿赂负有个人责任，以及有关个人收受贿赂的，由监督检查部门没收违法所得，处一百万元以下的罚款。 -/
@[legal_model] def art24IndividualLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 24) "2"
       "经营者的法定代表人、主要负责人和直接责任人员对实施贿赂负有个人责任，以及有关个人收受贿赂的，由监督检查部门没收违法所得，处一百万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "经营者的法定代表人、主要负责人和直接责任人员对实施贿赂负有个人责任，以及有关个人收受贿赂的，由监督检查部门没收违法所得，处一百万元以下的罚款。"
     scopeNote := "法定代表人、主要负责人和直接责任人员负个人责任与有关个人收受贿赂为择一析取、established 主导的必要条失败关闭，其后没收违法所得与一百万元以下罚款为羁束后果恒等映射；一百万元上限与主体范围由外部核定，与第24条第1款对有关单位的罚则按主体相对性分列。"
     externalFacts := ["经营者的法定代表人、主要负责人和直接责任人员是否对实施贿赂负有个人责任", "有关个人是否收受贿赂", "是否没收违法所得并处一百万元以下的罚款"] },
   fun responsiblePersonLiability individualReceivedBribes individualPenalty => if (responsiblePersonLiability).or (individualReceivedBribes) = .established then individualPenalty else .undetermined⟩

/-- 经营者违反本法第九条规定对其商品作虚假或者引人误解的商业宣传，或者通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传的，由监督检查部门责令停止违法行为，处一百万元以下的罚款；情节严重的，处一百万元以上二百万元以下的罚款，可以并处吊销营业执照。 -/
@[legal_model] def art25FalsePublicityPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 25) "1"
       "经营者违反本法第九条规定对其商品作虚假或者引人误解的商业宣传，或者通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传的，由监督检查部门责令停止违法行为，处一百万元以下的罚款；情节严重的，处一百万元以上二百万元以下的罚款，可以并处吊销营业执照。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第九条规定对其商品作虚假或者引人误解的商业宣传，或者通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传的，由监督检查部门责令停止违法行为，处一百万元以下的罚款；情节严重的，处一百万元以上二百万元以下的罚款，可以并处吊销营业执照。"
     scopeNote := "两分量逐分量锁死：以「对其商品作虚假或者引人误解的商业宣传」与「通过组织虚假交易、虚假评价等方式帮助其他经营者」择一析取、established 主导为共同触发；第一分量为责令停止违法行为与一百万元以下罚款的羁束后果，第二分量为情节严重门控后「可以并处吊销营业执照」的裁量授权；组织虚假交易、虚假评价等「等方式」为开放列举由外部核定，一百万元、二百万元额度与情节严重由外部核定。"
     externalFacts := ["是否对其商品作虚假或者引人误解的商业宣传", "是否通过组织虚假交易、虚假评价等方式帮助其他经营者进行虚假或者引人误解的商业宣传", "情节是否严重", "是否责令停止违法行为并处一百万元以下的罚款", "是否可以并处吊销营业执照"] },
   fun falsePublicity assistingFalsePublicity seriousCircumstances basePenalty licenseRevocationDiscretion => (if (falsePublicity).or (assistingFalsePublicity) = .established then basePenalty else .undetermined, if ((falsePublicity).or (assistingFalsePublicity)).and (seriousCircumstances) = .established then licenseRevocationDiscretion else .undetermined)⟩

/-- 经营者违反本法第九条规定，属于发布虚假广告的，依照《中华人民共和国广告法》的规定处罚。 -/
@[legal_model] def art25FalseAdvertisementReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 25) "2"
       "经营者违反本法第九条规定，属于发布虚假广告的，依照《中华人民共和国广告法》的规定处罚。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第九条规定，属于发布虚假广告的，依照《中华人民共和国广告法》的规定处罚。"
     scopeNote := "「属于发布虚假广告」为必要条失败关闭，「依照《中华人民共和国广告法》的规定处罚」为转致链接恒等映射，只锁定适用规范指向，不重造广告法实体罚则、不臆断处罚种类与幅度；是否属于发布虚假广告由外部核定，与第25条第1款本法规定的罚则按条款作用域分列。"
     externalFacts := ["经营者违反本法第九条规定是否属于发布虚假广告", "是否依照广告法的规定处罚"] },
   fun falseAdvertisement advertisingLawPenalty => if falseAdvertisement = .established then advertisingLawPenalty else .undetermined⟩

/-- 经营者以及其他自然人、法人和非法人组织违反本法第十条规定侵犯商业秘密的，由监督检查部门责令停止违法行为，没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。 -/
@[legal_model] def art26TradeSecretPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 26) "1"
       "经营者以及其他自然人、法人和非法人组织违反本法第十条规定侵犯商业秘密的，由监督检查部门责令停止违法行为，没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "经营者以及其他自然人、法人和非法人组织违反本法第十条规定侵犯商业秘密的，由监督检查部门责令停止违法行为，没收违法所得，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     scopeNote := "两分量逐分量锁死：以违反第10条侵犯商业秘密为共同必要条失败关闭；第一分量为责令停止违法行为、没收违法所得与十万元以上一百万元以下罚款的羁束后果，第二分量为情节严重门控后一百万元以上五百万元以下罚款的羁束后果；「经营者以及其他自然人、法人和非法人组织」为开放列举由外部核定，罚款额度与情节严重由外部核定，不硬编码金额。"
     externalFacts := ["是否违反本法第十条规定侵犯商业秘密", "情节是否严重", "是否责令停止违法行为、没收违法所得并处十万元以上一百万元以下的罚款", "是否处一百万元以上五百万元以下的罚款"] },
   fun tradeSecretInfringement seriousCircumstances basePenalty aggravatedPenalty => (if tradeSecretInfringement = .established then basePenalty else .undetermined, if (tradeSecretInfringement).and (seriousCircumstances) = .established then aggravatedPenalty else .undetermined)⟩

/-- 经营者违反本法第十一条规定进行有奖销售的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款。 -/
@[legal_model] def art27PrizeSalesPenalty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 27) "1"
       "经营者违反本法第十一条规定进行有奖销售的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第十一条规定进行有奖销售的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款。"
     scopeNote := "「违反本法第十一条规定进行有奖销售」为必要条失败关闭，责令停止违法行为与五万元以上五十万元以下罚款为羁束后果恒等映射；五万元、五十万元额度由外部核定，不硬编码金额，第11条有奖销售禁止情形由外部核定。"
     externalFacts := ["经营者是否违反本法第十一条规定进行有奖销售", "是否责令停止违法行为并处五万元以上五十万元以下的罚款"] },
   fun prizeSalesViolation penalty => if prizeSalesViolation = .established then penalty else .undetermined⟩

/-- 经营者违反本法第十二条规定损害其他经营者商业信誉、商品声誉的，由监督检查部门责令停止违法行为、消除影响，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。 -/
@[legal_model] def art28CommercialReputationPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 28) "1"
       "经营者违反本法第十二条规定损害其他经营者商业信誉、商品声誉的，由监督检查部门责令停止违法行为、消除影响，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第十二条规定损害其他经营者商业信誉、商品声誉的，由监督检查部门责令停止违法行为、消除影响，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     scopeNote := "两分量逐分量锁死：以违反第12条损害其他经营者商业信誉、商品声誉为共同必要条失败关闭；第一分量为责令停止违法行为、消除影响与十万元以上一百万元以下罚款的羁束后果，第二分量为情节严重门控后一百万元以上五百万元以下罚款的羁束后果；罚款额度与情节严重由外部核定。"
     externalFacts := ["是否违反本法第十二条规定损害其他经营者商业信誉、商品声誉", "情节是否严重", "是否责令停止违法行为、消除影响并处十万元以上一百万元以下的罚款", "是否处一百万元以上五百万元以下的罚款"] },
   fun reputationDamage seriousCircumstances basePenalty aggravatedPenalty => (if reputationDamage = .established then basePenalty else .undetermined, if (reputationDamage).and (seriousCircumstances) = .established then aggravatedPenalty else .undetermined)⟩

/-- 经营者违反本法第十三条第二款、第三款、第四款规定利用网络从事不正当竞争的，由监督检查部门责令停止违法行为，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。 -/
@[legal_model] def art29OnlineUnfairCompetitionPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 29) "1"
       "经营者违反本法第十三条第二款、第三款、第四款规定利用网络从事不正当竞争的，由监督检查部门责令停止违法行为，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第十三条第二款、第三款、第四款规定利用网络从事不正当竞争的，由监督检查部门责令停止违法行为，处十万元以上一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     scopeNote := "两分量逐分量锁死：以违反第13条第二款、第三款、第四款利用网络从事不正当竞争为共同必要条失败关闭；第一分量为责令停止违法行为与十万元以上一百万元以下罚款的羁束后果，第二分量为情节严重门控后一百万元以上五百万元以下罚款的羁束后果；第13条所引三款内容由外部核定，不重造其实体规则。"
     externalFacts := ["是否违反本法第十三条第二款、第三款、第四款规定利用网络从事不正当竞争", "情节是否严重", "是否责令停止违法行为并处十万元以上一百万元以下的罚款", "是否处一百万元以上五百万元以下的罚款"] },
   fun onlineUnfairCompetition seriousCircumstances basePenalty aggravatedPenalty => (if onlineUnfairCompetition = .established then basePenalty else .undetermined, if (onlineUnfairCompetition).and (seriousCircumstances) = .established then aggravatedPenalty else .undetermined)⟩

/-- 平台经营者违反本法第十四条规定强制或者变相强制平台内经营者以低于成本的价格销售商品的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款。 -/
@[legal_model] def art30PlatformCoercionPenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 30) "1"
       "平台经营者违反本法第十四条规定强制或者变相强制平台内经营者以低于成本的价格销售商品的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "平台经营者违反本法第十四条规定强制或者变相强制平台内经营者以低于成本的价格销售商品的，由监督检查部门责令停止违法行为，处五万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款。"
     scopeNote := "两分量逐分量锁死：以「强制或者变相强制平台内经营者以低于成本的价格销售商品」为共同必要条失败关闭，强制与变相强制的择一关系由外部核定不另建有限枚举；第一分量为责令停止违法行为与五万元以上五十万元以下罚款的羁束后果，第二分量为情节严重门控后五十万元以上二百万元以下罚款的羁束后果；成本认定与罚款额度由外部核定。"
     externalFacts := ["平台经营者是否强制或者变相强制平台内经营者以低于成本的价格销售商品", "情节是否严重", "是否责令停止违法行为并处五万元以上五十万元以下的罚款", "是否处五十万元以上二百万元以下的罚款"] },
   fun coercionOrDisguisedCoercion seriousCircumstances basePenalty aggravatedPenalty => (if coercionOrDisguisedCoercion = .established then basePenalty else .undetermined, if (coercionOrDisguisedCoercion).and (seriousCircumstances) = .established then aggravatedPenalty else .undetermined)⟩

/-- 经营者违反本法第十五条规定滥用自身优势地位的，由省级以上人民政府监督检查部门责令限期改正，逾期不改正的，处一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。 -/
@[legal_model] def art31AbuseOfAdvantagePenalty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 31) "1"
       "经营者违反本法第十五条规定滥用自身优势地位的，由省级以上人民政府监督检查部门责令限期改正，逾期不改正的，处一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法第十五条规定滥用自身优势地位的，由省级以上人民政府监督检查部门责令限期改正，逾期不改正的，处一百万元以下的罚款；情节严重的，处一百万元以上五百万元以下的罚款。"
     scopeNote := "两分量逐分量锁死：以违反第15条滥用自身优势地位为共同必要条失败关闭；第一分量为省级以上人民政府监督检查部门责令限期改正的羁束措施，第二分量为逾期不改正门控后处一百万元以下罚款的羁束后果；情节严重加重档与一百万元、五百万元额度由外部核定，责令限期改正的期限不硬编码天数。"
     externalFacts := ["经营者是否违反本法第十五条规定滥用自身优势地位", "省级以上人民政府监督检查部门是否责令限期改正", "是否逾期不改正", "是否处一百万元以下的罚款"] },
   fun abuseOfAdvantage orderToCorrect overdueNonCorrection fine => (if abuseOfAdvantage = .established then orderToCorrect else .undetermined, if (abuseOfAdvantage).and (overdueNonCorrection) = .established then fine else .undetermined)⟩

/-- 经营者违反本法规定从事不正当竞争，有主动消除或者减轻违法行为危害后果等法定情形的，依法从轻或者减轻行政处罚；违法行为轻微并及时纠正，没有造成危害后果的，不予行政处罚。 -/
@[legal_model] def art32MitigationAndExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 32) "1"
       "经营者违反本法规定从事不正当竞争，有主动消除或者减轻违法行为危害后果等法定情形的，依法从轻或者减轻行政处罚；违法行为轻微并及时纠正，没有造成危害后果的，不予行政处罚。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法规定从事不正当竞争，有主动消除或者减轻违法行为危害后果等法定情形的，依法从轻或者减轻行政处罚；违法行为轻微并及时纠正，没有造成危害后果的，不予行政处罚。"
     scopeNote := "两分量逐分量锁死：第一分量以「有主动消除或者减轻违法行为危害后果等法定情形」为必要条失败关闭后依法从轻或者减轻行政处罚，从轻与减轻择一由外部核定不建有限枚举；第二分量为违法行为轻微、及时纠正、没有造成危害后果三项合取失败关闭后不予行政处罚的效力性恒等映射，不以 .not 倒置；「等法定情形」「轻微」「及时」由外部核定。"
     externalFacts := ["是否有主动消除或者减轻违法行为危害后果等法定情形", "是否依法从轻或者减轻行政处罚", "违法行为是否轻微", "是否及时纠正", "是否没有造成危害后果", "是否不予行政处罚"] },
   fun voluntaryMitigationOfHarm lenientOrReducedPenalty minorViolation timelyCorrection noHarmfulConsequences noAdministrativePenalty => (if voluntaryMitigationOfHarm = .established then lenientOrReducedPenalty else .undetermined, if ((minorViolation).and (timelyCorrection)).and (noHarmfulConsequences) = .established then noAdministrativePenalty else .undetermined)⟩

/-- 经营者违反本法规定从事不正当竞争，受到行政处罚的，由监督检查部门记入信用记录，并依照有关法律、行政法规的规定予以公示。 -/
@[legal_model] def art33CreditRecordAndPublicity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 33) "1"
       "经营者违反本法规定从事不正当竞争，受到行政处罚的，由监督检查部门记入信用记录，并依照有关法律、行政法规的规定予以公示。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法规定从事不正当竞争，受到行政处罚的，由监督检查部门记入信用记录，并依照有关法律、行政法规的规定予以公示。"
     scopeNote := "两分量逐分量锁死：以受到行政处罚为共同必要条失败关闭；第一分量为监督检查部门记入信用记录的羁束义务，第二分量为依照有关法律、行政法规的规定予以公示的羁束义务，所援引规范内容由外部核定不臆造；两分量按规范性质分列不互推。"
     externalFacts := ["经营者是否因违反本法规定从事不正当竞争受到行政处罚", "监督检查部门是否记入信用记录", "是否依照有关法律、行政法规的规定予以公示"] },
   fun administrativePenalty creditRecord publicityAccordingToLaw => (if administrativePenalty = .established then creditRecord else .undetermined, if administrativePenalty = .established then publicityAccordingToLaw else .undetermined)⟩

/-- 经营者违反本法规定，应当承担民事责任、行政责任和刑事责任，其财产不足以支付的，优先用于承担民事责任。 -/
@[legal_model] def art34CivilLiabilityPriority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 34) "1"
       "经营者违反本法规定，应当承担民事责任、行政责任和刑事责任，其财产不足以支付的，优先用于承担民事责任。"
     methods := [.literal, .systematic]
     conclusion := "经营者违反本法规定，应当承担民事责任、行政责任和刑事责任，其财产不足以支付的，优先用于承担民事责任。"
     scopeNote := "「其财产不足以支付」为必要条失败关闭后「优先用于承担民事责任」为顺位性恒等映射；财产是否足以支付由外部核定，不以 .not 倒置造成「财产充足反而优先成立」；民事责任、行政责任和刑事责任三类责任由外部核定，不推导各类责任的具体数额或免除。"
     externalFacts := ["经营者财产是否不足以支付", "是否优先用于承担民事责任"] },
   fun propertyInsufficient civilLiabilityPriority => if propertyInsufficient = .established then civilLiabilityPriority else .undetermined⟩

/-- 妨害监督检查部门依照本法履行职责，拒绝、阻碍调查的，由监督检查部门责令改正。 -/
@[legal_model] def art35OrderToCorrect : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 35) "1"
       "妨害监督检查部门依照本法履行职责，拒绝、阻碍调查的，由监督检查部门责令改正，对个人可以处一万元以下的罚款，对单位可以处十万元以下的罚款。"
     methods := [.literal, .systematic]
     conclusion := "妨害监督检查部门依照本法履行职责，拒绝、阻碍调查的，由监督检查部门责令改正。"
     scopeNote := "「妨害……拒绝、阻碍调查」为必要条失败关闭后「由监督检查部门责令改正」为羁束措施恒等映射；妨害、拒绝、阻碍的具体形态由外部核定，与第35条对个人、对单位的裁量罚款按规范性质分列。"
     externalFacts := ["是否妨害监督检查部门依照本法履行职责、拒绝或阻碍调查", "监督检查部门是否责令改正"] },
   fun obstructionOfInvestigation orderToCorrect => if obstructionOfInvestigation = .established then orderToCorrect else .undetermined⟩

/-- 由监督检查部门责令改正，对个人可以处一万元以下的罚款，对单位可以处十万元以下的罚款。 -/
@[legal_model] def art35IndividualAndUnitFines : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 35) "1"
       "由监督检查部门责令改正，对个人可以处一万元以下的罚款，对单位可以处十万元以下的罚款"
     methods := [.literal, .systematic]
     conclusion := "由监督检查部门责令改正，对个人可以处一万元以下的罚款，对单位可以处十万元以下的罚款。"
     scopeNote := "两分量逐分量锁死、按主体相对性分列：以妨害调查为共同必要条失败关闭后，第一分量为「对个人可以处一万元以下的罚款」的裁量授权，第二分量为「对单位可以处十万元以下的罚款」的裁量授权；「可以」不推导为必须罚款，一万元、十万元上限由外部核定，不硬编码金额。"
     externalFacts := ["是否妨害监督检查部门依照本法履行职责、拒绝或阻碍调查", "是否对个人处一万元以下的罚款", "是否对单位处十万元以下的罚款"] },
   fun obstructionOfInvestigation individualFine unitFine => (if obstructionOfInvestigation = .established then individualFine else .undetermined, if obstructionOfInvestigation = .established then unitFine else .undetermined)⟩

/-- 当事人对监督检查部门作出的决定不服的，可以依法申请行政复议或者提起行政诉讼。 -/
@[legal_model] def art36ReconsiderationOrLitigation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 36) "1"
       "当事人对监督检查部门作出的决定不服的，可以依法申请行政复议或者提起行政诉讼。"
     methods := [.literal, .systematic]
     conclusion := "当事人对监督检查部门作出的决定不服的，可以依法申请行政复议或者提起行政诉讼。"
     scopeNote := "「可以依法申请行政复议或者提起行政诉讼」为两条救济途径择一析取、established 主导，属权利性裁量授权，不编码为必须先行复议或必须起诉；当事人不服的决定范围、复议与诉讼期间及管辖「依法」由外部核定，不硬编码天数。"
     externalFacts := ["当事人是否依法申请行政复议", "当事人是否提起行政诉讼"] },
   fun reconsiderationApplied litigationFiled => (reconsiderationApplied).or (litigationFiled)⟩

/-- 监督检查部门的工作人员滥用职权、玩忽职守、徇私舞弊或者泄露调查过程中知悉的商业秘密、个人隐私或者个人信息的，依法给予处分。 -/
@[legal_model] def art37StaffDiscipline : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 37) "1"
       "监督检查部门的工作人员滥用职权、玩忽职守、徇私舞弊或者泄露调查过程中知悉的商业秘密、个人隐私或者个人信息的，依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "监督检查部门的工作人员滥用职权、玩忽职守、徇私舞弊或者泄露调查过程中知悉的商业秘密、个人隐私或者个人信息的，依法给予处分。"
     scopeNote := "滥用职权、玩忽职守、徇私舞弊与泄露调查过程中知悉的商业秘密、个人隐私或者个人信息四项择一析取、established 主导（显式括号逐层构造）为必要条失败关闭后「依法给予处分」为羁束后果恒等映射；四类情形由外部核定，处分种类与程序「依法」由外部核定，不与第19条保密义务或第38条刑事责任互推。"
     externalFacts := ["监督检查部门的工作人员是否滥用职权", "是否玩忽职守", "是否徇私舞弊", "是否泄露调查过程中知悉的商业秘密、个人隐私或者个人信息", "是否依法给予处分"] },
   fun abuseOfPower neglectOfDuty favoritism leakageOfConfidentialInfo disciplinaryAction => if (((abuseOfPower).or (neglectOfDuty)).or (favoritism)).or (leakageOfConfidentialInfo) = .established then disciplinaryAction else .undetermined⟩

/-- 违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art38PublicSecurityAndCriminal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_016", "2025-06-27"⟩ (.ordinary 38) "1"
       "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     scopeNote := "两分量逐分量锁死、按触发条件相对性分列：第一分量以构成违反治安管理行为为必要条失败关闭后依法给予治安管理处罚，第二分量以构成犯罪为必要条失败关闭后依法追究刑事责任；两类构成要件、处罚与罪名刑罚由治安管理处罚法、刑法外部核定，不重造实体规则、不臆断两分量互相排斥或同时成立。"
     externalFacts := ["是否构成违反治安管理行为", "是否依法给予治安管理处罚", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun publicSecurityOffence publicSecurityPunishment crimeConstituted criminalLiability => (if publicSecurityOffence = .established then publicSecurityPunishment else .undetermined, if crimeConstituted = .established then criminalLiability else .undetermined)⟩

theorem art16_investigation_measures_states :
    art16InvestigationMeasures.expected .established .established = .established ∧
    art16InvestigationMeasures.expected .established .negated = .negated ∧
    art16InvestigationMeasures.expected .established .undetermined = .undetermined := by decide

theorem art16_investigation_measures_established_iff (investigationOfSuspectedAct : FactStatus) (measuresTaken : FactStatus) :
    art16InvestigationMeasures.expected investigationOfSuspectedAct measuresTaken = .established ↔ (investigationOfSuspectedAct = .established ∧ measuresTaken = .established) := by
  cases investigationOfSuspectedAct <;> cases measuresTaken <;> decide

theorem art16_investigation_measures_negated_iff (investigationOfSuspectedAct : FactStatus) (measuresTaken : FactStatus) :
    art16InvestigationMeasures.expected investigationOfSuspectedAct measuresTaken = .negated ↔ (investigationOfSuspectedAct = .established ∧ measuresTaken = .negated) := by
  cases investigationOfSuspectedAct <;> cases measuresTaken <;> decide

theorem art16_investigation_measures_gate_undetermined_witness :
    art16InvestigationMeasures.expected .undetermined .established = .undetermined := by decide

theorem art16_investigation_measures_provision_article : art16InvestigationMeasures.provision.article = .ordinary 16 := by decide

theorem art16_written_approval_states :
    (art16WrittenApproval.expected .established .established .established .established).1 = .established ∧ (art16WrittenApproval.expected .established .established .established .established).2 = .established ∧
    (art16WrittenApproval.expected .established .negated .established .established).1 = .negated ∧ (art16WrittenApproval.expected .established .negated .established .established).2 = .established ∧
    (art16WrittenApproval.expected .established .undetermined .established .established).1 = .undetermined ∧ (art16WrittenApproval.expected .established .undetermined .established .established).2 = .established ∧
    (art16WrittenApproval.expected .established .established .established .undetermined).1 = .established ∧ (art16WrittenApproval.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art16_written_approval_components_distinct :
    (art16WrittenApproval.expected .established .established .established .negated).1 = .established ∧ (art16WrittenApproval.expected .established .established .established .negated).2 = .negated := by decide

theorem art16_written_approval_gate_undetermined_witness :
    (art16WrittenApproval.expected .undetermined .established .established .established).1 = .undetermined ∧ (art16WrittenApproval.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art16WrittenApproval.expected .established .established .undetermined .established).1 = .established ∧ (art16WrittenApproval.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art16WrittenApproval.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art16WrittenApproval.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art16_written_approval_provision_article : art16WrittenApproval.provision.article = .ordinary 16 := by decide

theorem art16_compliance_and_publicity_states :
    (art16ComplianceAndPublicity.expected .established .established .established).1 = .established ∧ (art16ComplianceAndPublicity.expected .established .established .established).2 = .established ∧
    (art16ComplianceAndPublicity.expected .established .negated .established).1 = .negated ∧ (art16ComplianceAndPublicity.expected .established .negated .established).2 = .established ∧
    (art16ComplianceAndPublicity.expected .established .undetermined .established).1 = .undetermined ∧ (art16ComplianceAndPublicity.expected .established .undetermined .established).2 = .established ∧
    (art16ComplianceAndPublicity.expected .established .established .undetermined).1 = .established ∧ (art16ComplianceAndPublicity.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art16_compliance_and_publicity_components_distinct :
    (art16ComplianceAndPublicity.expected .established .established .negated).1 = .established ∧ (art16ComplianceAndPublicity.expected .established .established .negated).2 = .negated := by decide

theorem art16_compliance_and_publicity_gate_undetermined_witness :
    (art16ComplianceAndPublicity.expected .undetermined .established .established).1 = .undetermined ∧ (art16ComplianceAndPublicity.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art16_compliance_and_publicity_provision_article : art16ComplianceAndPublicity.provision.article = .ordinary 16 := by decide

theorem art17_duty_to_provide_truthfully_states :
    art17DutyToProvideTruthfully.expected .established .established = .established ∧
    art17DutyToProvideTruthfully.expected .established .negated = .negated ∧
    art17DutyToProvideTruthfully.expected .established .undetermined = .undetermined := by decide

theorem art17_duty_to_provide_truthfully_established_iff (investigationOfSuspectedAct : FactStatus) (truthfulProvision : FactStatus) :
    art17DutyToProvideTruthfully.expected investigationOfSuspectedAct truthfulProvision = .established ↔ (investigationOfSuspectedAct = .established ∧ truthfulProvision = .established) := by
  cases investigationOfSuspectedAct <;> cases truthfulProvision <;> decide

theorem art17_duty_to_provide_truthfully_negated_iff (investigationOfSuspectedAct : FactStatus) (truthfulProvision : FactStatus) :
    art17DutyToProvideTruthfully.expected investigationOfSuspectedAct truthfulProvision = .negated ↔ (investigationOfSuspectedAct = .established ∧ truthfulProvision = .negated) := by
  cases investigationOfSuspectedAct <;> cases truthfulProvision <;> decide

theorem art17_duty_to_provide_truthfully_gate_undetermined_witness :
    art17DutyToProvideTruthfully.expected .undetermined .established = .undetermined := by decide

theorem art17_duty_to_provide_truthfully_provision_article : art17DutyToProvideTruthfully.provision.article = .ordinary 17 := by decide

theorem art18_interview_discretion_states :
    art18InterviewDiscretion.expected .established .established = .established ∧
    art18InterviewDiscretion.expected .established .negated = .negated ∧
    art18InterviewDiscretion.expected .established .undetermined = .undetermined := by decide

theorem art18_interview_discretion_established_iff (suspectedViolation : FactStatus) (interviewConducted : FactStatus) :
    art18InterviewDiscretion.expected suspectedViolation interviewConducted = .established ↔ (suspectedViolation = .established ∧ interviewConducted = .established) := by
  cases suspectedViolation <;> cases interviewConducted <;> decide

theorem art18_interview_discretion_negated_iff (suspectedViolation : FactStatus) (interviewConducted : FactStatus) :
    art18InterviewDiscretion.expected suspectedViolation interviewConducted = .negated ↔ (suspectedViolation = .established ∧ interviewConducted = .negated) := by
  cases suspectedViolation <;> cases interviewConducted <;> decide

theorem art18_interview_discretion_gate_undetermined_witness :
    art18InterviewDiscretion.expected .undetermined .established = .undetermined := by decide

theorem art18_interview_discretion_provision_article : art18InterviewDiscretion.provision.article = .ordinary 18 := by decide

theorem art19_confidentiality_duty_states :
    art19ConfidentialityDuty.expected .established .established = .established ∧
    art19ConfidentialityDuty.expected .established .negated = .negated ∧
    art19ConfidentialityDuty.expected .established .undetermined = .undetermined := by decide

theorem art19_confidentiality_duty_established_iff (knowledgeInInvestigation : FactStatus) (confidentialityObserved : FactStatus) :
    art19ConfidentialityDuty.expected knowledgeInInvestigation confidentialityObserved = .established ↔ (knowledgeInInvestigation = .established ∧ confidentialityObserved = .established) := by
  cases knowledgeInInvestigation <;> cases confidentialityObserved <;> decide

theorem art19_confidentiality_duty_negated_iff (knowledgeInInvestigation : FactStatus) (confidentialityObserved : FactStatus) :
    art19ConfidentialityDuty.expected knowledgeInInvestigation confidentialityObserved = .negated ↔ (knowledgeInInvestigation = .established ∧ confidentialityObserved = .negated) := by
  cases knowledgeInInvestigation <;> cases confidentialityObserved <;> decide

theorem art19_confidentiality_duty_gate_undetermined_witness :
    art19ConfidentialityDuty.expected .undetermined .established = .undetermined := by decide

theorem art19_confidentiality_duty_provision_article : art19ConfidentialityDuty.provision.article = .ordinary 19 := by decide

theorem art20_reporting_right_and_timely_handling_states :
    (art20ReportingRightAndTimelyHandling.expected .established .established .established).1 = .established ∧ (art20ReportingRightAndTimelyHandling.expected .established .established .established).2 = .established ∧
    (art20ReportingRightAndTimelyHandling.expected .negated .established .established).1 = .negated ∧ (art20ReportingRightAndTimelyHandling.expected .negated .established .established).2 = .established ∧
    (art20ReportingRightAndTimelyHandling.expected .undetermined .established .established).1 = .undetermined ∧ (art20ReportingRightAndTimelyHandling.expected .undetermined .established .established).2 = .established ∧
    (art20ReportingRightAndTimelyHandling.expected .established .established .undetermined).1 = .established ∧ (art20ReportingRightAndTimelyHandling.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art20_reporting_right_and_timely_handling_components_distinct :
    (art20ReportingRightAndTimelyHandling.expected .established .established .negated).1 = .established ∧ (art20ReportingRightAndTimelyHandling.expected .established .established .negated).2 = .negated := by decide

theorem art20_reporting_right_and_timely_handling_gate_undetermined_witness :
    (art20ReportingRightAndTimelyHandling.expected .established .undetermined .established).1 = .established ∧ (art20ReportingRightAndTimelyHandling.expected .established .undetermined .established).2 = .undetermined := by decide

theorem art20_reporting_right_and_timely_handling_provision_article : art20ReportingRightAndTimelyHandling.provision.article = .ordinary 20 := by decide

theorem art20_channel_disclosure_and_named_report_states :
    (art20ChannelDisclosureAndNamedReport.expected .established .established .established .established).1 = .established ∧ (art20ChannelDisclosureAndNamedReport.expected .established .established .established .established).2 = .established ∧
    (art20ChannelDisclosureAndNamedReport.expected .established .negated .established .established).1 = .negated ∧ (art20ChannelDisclosureAndNamedReport.expected .established .negated .established .established).2 = .established ∧
    (art20ChannelDisclosureAndNamedReport.expected .established .undetermined .established .established).1 = .undetermined ∧ (art20ChannelDisclosureAndNamedReport.expected .established .undetermined .established .established).2 = .established ∧
    (art20ChannelDisclosureAndNamedReport.expected .established .established .established .undetermined).1 = .established ∧ (art20ChannelDisclosureAndNamedReport.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art20_channel_disclosure_and_named_report_components_distinct :
    (art20ChannelDisclosureAndNamedReport.expected .established .established .established .negated).1 = .established ∧ (art20ChannelDisclosureAndNamedReport.expected .established .established .established .negated).2 = .negated := by decide

theorem art20_channel_disclosure_and_named_report_gate_undetermined_witness :
    (art20ChannelDisclosureAndNamedReport.expected .established .established .undetermined .established).1 = .established ∧ (art20ChannelDisclosureAndNamedReport.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art20_channel_disclosure_and_named_report_provision_article : art20ChannelDisclosureAndNamedReport.provision.article = .ordinary 20 := by decide

theorem art21_platform_rules_states :
    art21PlatformRules.expected .established .established = .established ∧
    art21PlatformRules.expected .established .negated = .negated ∧
    art21PlatformRules.expected .established .undetermined = .undetermined := by decide

theorem art21_platform_rules_established_iff (platformRulesSpecified : FactStatus) (mechanismEstablished : FactStatus) :
    art21PlatformRules.expected platformRulesSpecified mechanismEstablished = .established ↔ (platformRulesSpecified = .established ∧ mechanismEstablished = .established) := by
  cases platformRulesSpecified <;> cases mechanismEstablished <;> decide

theorem art21_platform_rules_negated_iff (platformRulesSpecified : FactStatus) (mechanismEstablished : FactStatus) :
    art21PlatformRules.expected platformRulesSpecified mechanismEstablished = .negated ↔ (platformRulesSpecified = .negated ∨ mechanismEstablished = .negated) := by
  cases platformRulesSpecified <;> cases mechanismEstablished <;> decide

theorem art21_platform_rules_provision_article : art21PlatformRules.provision.article = .ordinary 21 := by decide

theorem art21_platform_disposal_and_report_states :
    (art21PlatformDisposalAndReport.expected .established .established .established .established).1 = .established ∧ (art21PlatformDisposalAndReport.expected .established .established .established .established).2 = .established ∧
    (art21PlatformDisposalAndReport.expected .established .established .negated .established).1 = .negated ∧ (art21PlatformDisposalAndReport.expected .established .established .negated .established).2 = .established ∧
    (art21PlatformDisposalAndReport.expected .established .established .undetermined .established).1 = .undetermined ∧ (art21PlatformDisposalAndReport.expected .established .established .undetermined .established).2 = .established ∧
    (art21PlatformDisposalAndReport.expected .established .established .established .undetermined).1 = .established ∧ (art21PlatformDisposalAndReport.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art21_platform_disposal_and_report_components_distinct :
    (art21PlatformDisposalAndReport.expected .established .established .established .negated).1 = .established ∧ (art21PlatformDisposalAndReport.expected .established .established .established .negated).2 = .negated := by decide

theorem art21_platform_disposal_and_report_gate_undetermined_witness :
    (art21PlatformDisposalAndReport.expected .undetermined .established .established .established).1 = .undetermined ∧ (art21PlatformDisposalAndReport.expected .undetermined .established .established .established).2 = .undetermined := by decide

theorem art21_platform_disposal_and_report_provision_article : art21PlatformDisposalAndReport.provision.article = .ordinary 21 := by decide

theorem art22_civil_liability_states :
    art22CivilLiability.expected .established .established .established = .established ∧
    art22CivilLiability.expected .established .established .negated = .negated ∧
    art22CivilLiability.expected .established .established .undetermined = .undetermined := by decide

theorem art22_civil_liability_established_iff (violationOfThisLaw : FactStatus) (damageCaused : FactStatus) (civilLiability : FactStatus) :
    art22CivilLiability.expected violationOfThisLaw damageCaused civilLiability = .established ↔ ((violationOfThisLaw = .established ∧ damageCaused = .established) ∧ civilLiability = .established) := by
  cases violationOfThisLaw <;> cases damageCaused <;> cases civilLiability <;> decide

theorem art22_civil_liability_negated_iff (violationOfThisLaw : FactStatus) (damageCaused : FactStatus) (civilLiability : FactStatus) :
    art22CivilLiability.expected violationOfThisLaw damageCaused civilLiability = .negated ↔ ((violationOfThisLaw = .established ∧ damageCaused = .established) ∧ civilLiability = .negated) := by
  cases violationOfThisLaw <;> cases damageCaused <;> cases civilLiability <;> decide

theorem art22_civil_liability_gate_undetermined_witness :
    art22CivilLiability.expected .established .undetermined .established = .undetermined ∧
    art22CivilLiability.expected .undetermined .established .established = .undetermined ∧
    art22CivilLiability.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art22_civil_liability_provision_article : art22CivilLiability.provision.article = .ordinary 22 := by decide

theorem art22_right_to_sue_states :
    art22RightToSue.expected .established .established = .established ∧
    art22RightToSue.expected .established .negated = .negated ∧
    art22RightToSue.expected .established .undetermined = .undetermined := by decide

theorem art22_right_to_sue_established_iff (legitimateRightsDamaged : FactStatus) (lawsuitFiled : FactStatus) :
    art22RightToSue.expected legitimateRightsDamaged lawsuitFiled = .established ↔ (legitimateRightsDamaged = .established ∧ lawsuitFiled = .established) := by
  cases legitimateRightsDamaged <;> cases lawsuitFiled <;> decide

theorem art22_right_to_sue_negated_iff (legitimateRightsDamaged : FactStatus) (lawsuitFiled : FactStatus) :
    art22RightToSue.expected legitimateRightsDamaged lawsuitFiled = .negated ↔ (legitimateRightsDamaged = .established ∧ lawsuitFiled = .negated) := by
  cases legitimateRightsDamaged <;> cases lawsuitFiled <;> decide

theorem art22_right_to_sue_gate_undetermined_witness :
    art22RightToSue.expected .undetermined .established = .undetermined := by decide

theorem art22_right_to_sue_provision_article : art22RightToSue.provision.article = .ordinary 22 := by decide

theorem art22_damages_basis_states :
    (art22DamagesBasis.expected .established .established .established .established .established).1 = .established ∧ (art22DamagesBasis.expected .established .established .established .established .established).2 = .established ∧
    (art22DamagesBasis.expected .negated .negated .established .established .established).1 = .negated ∧ (art22DamagesBasis.expected .negated .negated .established .established .established).2 = .established ∧
    (art22DamagesBasis.expected .negated .undetermined .established .established .established).1 = .undetermined ∧ (art22DamagesBasis.expected .negated .undetermined .established .established .established).2 = .established ∧
    (art22DamagesBasis.expected .established .established .established .established .undetermined).1 = .established ∧ (art22DamagesBasis.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art22_damages_basis_components_distinct :
    (art22DamagesBasis.expected .established .established .established .established .negated).1 = .established ∧ (art22DamagesBasis.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art22_damages_basis_gate_undetermined_witness :
    (art22DamagesBasis.expected .established .established .undetermined .established .established).1 = .established ∧ (art22DamagesBasis.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art22DamagesBasis.expected .established .established .established .undetermined .established).1 = .established ∧ (art22DamagesBasis.expected .established .established .established .undetermined .established).2 = .undetermined ∧
    (art22DamagesBasis.expected .established .established .undetermined .undetermined .established).1 = .established ∧ (art22DamagesBasis.expected .established .established .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art22_damages_basis_provision_article : art22DamagesBasis.provision.article = .ordinary 22 := by decide

theorem art22_statutory_damages_states :
    art22StatutoryDamages.expected .established .established .established = .established ∧
    art22StatutoryDamages.expected .established .established .negated = .negated ∧
    art22StatutoryDamages.expected .established .established .undetermined = .undetermined := by decide

theorem art22_statutory_damages_established_iff (article7Or10Violation : FactStatus) (damagesHardToDetermine : FactStatus) (statutoryDamagesAwarded : FactStatus) :
    art22StatutoryDamages.expected article7Or10Violation damagesHardToDetermine statutoryDamagesAwarded = .established ↔ ((article7Or10Violation = .established ∧ damagesHardToDetermine = .established) ∧ statutoryDamagesAwarded = .established) := by
  cases article7Or10Violation <;> cases damagesHardToDetermine <;> cases statutoryDamagesAwarded <;> decide

theorem art22_statutory_damages_negated_iff (article7Or10Violation : FactStatus) (damagesHardToDetermine : FactStatus) (statutoryDamagesAwarded : FactStatus) :
    art22StatutoryDamages.expected article7Or10Violation damagesHardToDetermine statutoryDamagesAwarded = .negated ↔ ((article7Or10Violation = .established ∧ damagesHardToDetermine = .established) ∧ statutoryDamagesAwarded = .negated) := by
  cases article7Or10Violation <;> cases damagesHardToDetermine <;> cases statutoryDamagesAwarded <;> decide

theorem art22_statutory_damages_gate_undetermined_witness :
    art22StatutoryDamages.expected .undetermined .established .established = .undetermined ∧
    art22StatutoryDamages.expected .established .undetermined .established = .undetermined ∧
    art22StatutoryDamages.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art22_statutory_damages_provision_article : art22StatutoryDamages.provision.article = .ordinary 22 := by decide

theorem art23_confusion_penalty_states :
    (art23ConfusionPenalty.expected .established .established .established .established .established).1 = .established ∧ (art23ConfusionPenalty.expected .established .established .established .established .established).2 = .established ∧
    (art23ConfusionPenalty.expected .established .established .established .negated .established).1 = .negated ∧ (art23ConfusionPenalty.expected .established .established .established .negated .established).2 = .established ∧
    (art23ConfusionPenalty.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art23ConfusionPenalty.expected .established .established .established .undetermined .established).2 = .established ∧
    (art23ConfusionPenalty.expected .established .established .established .established .undetermined).1 = .established ∧ (art23ConfusionPenalty.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art23_confusion_penalty_components_distinct :
    (art23ConfusionPenalty.expected .established .established .established .established .negated).1 = .established ∧ (art23ConfusionPenalty.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art23_confusion_penalty_gate_undetermined_witness :
    (art23ConfusionPenalty.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art23ConfusionPenalty.expected .undetermined .established .established .established .established).2 = .undetermined ∧
    (art23ConfusionPenalty.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art23ConfusionPenalty.expected .established .undetermined .established .established .established).2 = .established ∧
    (art23ConfusionPenalty.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art23ConfusionPenalty.expected .undetermined .undetermined .established .established .established).2 = .undetermined ∧
    (art23ConfusionPenalty.expected .established .established .undetermined .established .established).1 = .established ∧ (art23ConfusionPenalty.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art23ConfusionPenalty.expected .undetermined .established .undetermined .established .established).1 = .undetermined ∧ (art23ConfusionPenalty.expected .undetermined .established .undetermined .established .established).2 = .undetermined := by decide

theorem art23_confusion_penalty_provision_article : art23ConfusionPenalty.provision.article = .ordinary 23 := by decide

theorem art23_seller_good_faith_exemption_states :
    art23SellerGoodFaithExemption.expected .established .established .established .established = .established ∧
    art23SellerGoodFaithExemption.expected .established .established .established .negated = .negated ∧
    art23SellerGoodFaithExemption.expected .established .established .established .undetermined = .undetermined := by decide

theorem art23_seller_good_faith_exemption_established_iff (sellerUnaware : FactStatus) (lawfulAcquisitionProven : FactStatus) (supplierIdentified : FactStatus) (noAdministrativePenalty : FactStatus) :
    art23SellerGoodFaithExemption.expected sellerUnaware lawfulAcquisitionProven supplierIdentified noAdministrativePenalty = .established ↔ (((sellerUnaware = .established ∧ lawfulAcquisitionProven = .established) ∧ supplierIdentified = .established) ∧ noAdministrativePenalty = .established) := by
  cases sellerUnaware <;> cases lawfulAcquisitionProven <;> cases supplierIdentified <;> cases noAdministrativePenalty <;> decide

theorem art23_seller_good_faith_exemption_gate_undetermined_witness :
    art23SellerGoodFaithExemption.expected .established .undetermined .established .established = .undetermined ∧
    art23SellerGoodFaithExemption.expected .undetermined .established .established .established = .undetermined ∧
    art23SellerGoodFaithExemption.expected .established .established .undetermined .established = .undetermined ∧
    art23SellerGoodFaithExemption.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art23_seller_good_faith_exemption_provision_article : art23SellerGoodFaithExemption.provision.article = .ordinary 23 := by decide

theorem art23_name_change_states :
    (art23NameChange.expected .established .established .established .established).1 = .established ∧ (art23NameChange.expected .established .established .established .established).2 = .established ∧
    (art23NameChange.expected .established .negated .established .established).1 = .negated ∧ (art23NameChange.expected .established .negated .established .established).2 = .established ∧
    (art23NameChange.expected .established .undetermined .established .established).1 = .undetermined ∧ (art23NameChange.expected .established .undetermined .established .established).2 = .established ∧
    (art23NameChange.expected .established .established .established .undetermined).1 = .established ∧ (art23NameChange.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art23_name_change_components_distinct :
    (art23NameChange.expected .established .established .established .negated).1 = .established ∧ (art23NameChange.expected .established .established .established .negated).2 = .negated := by decide

theorem art23_name_change_gate_undetermined_witness :
    (art23NameChange.expected .undetermined .established .established .established).1 = .undetermined ∧ (art23NameChange.expected .undetermined .established .established .established).2 = .established ∧
    (art23NameChange.expected .established .established .undetermined .established).1 = .established ∧ (art23NameChange.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art23_name_change_provision_article : art23NameChange.provision.article = .ordinary 23 := by decide

theorem art24_bribery_unit_penalty_states :
    (art24BriberyUnitPenalty.expected .established .established .established .established .established).1 = .established ∧ (art24BriberyUnitPenalty.expected .established .established .established .established .established).2 = .established ∧
    (art24BriberyUnitPenalty.expected .established .established .established .negated .established).1 = .negated ∧ (art24BriberyUnitPenalty.expected .established .established .established .negated .established).2 = .established ∧
    (art24BriberyUnitPenalty.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art24BriberyUnitPenalty.expected .established .established .established .undetermined .established).2 = .established ∧
    (art24BriberyUnitPenalty.expected .established .established .established .established .undetermined).1 = .established ∧ (art24BriberyUnitPenalty.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art24_bribery_unit_penalty_components_distinct :
    (art24BriberyUnitPenalty.expected .established .established .established .established .negated).1 = .established ∧ (art24BriberyUnitPenalty.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art24_bribery_unit_penalty_gate_undetermined_witness :
    (art24BriberyUnitPenalty.expected .undetermined .established .established .established .established).1 = .established ∧ (art24BriberyUnitPenalty.expected .undetermined .established .established .established .established).2 = .established ∧
    (art24BriberyUnitPenalty.expected .established .undetermined .established .established .established).1 = .established ∧ (art24BriberyUnitPenalty.expected .established .undetermined .established .established .established).2 = .established ∧
    (art24BriberyUnitPenalty.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art24BriberyUnitPenalty.expected .undetermined .undetermined .established .established .established).2 = .undetermined ∧
    (art24BriberyUnitPenalty.expected .established .established .undetermined .established .established).1 = .established ∧ (art24BriberyUnitPenalty.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art24BriberyUnitPenalty.expected .undetermined .undetermined .undetermined .established .established).1 = .undetermined ∧ (art24BriberyUnitPenalty.expected .undetermined .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art24_bribery_unit_penalty_provision_article : art24BriberyUnitPenalty.provision.article = .ordinary 24 := by decide

theorem art24_individual_liability_states :
    art24IndividualLiability.expected .established .established .established = .established ∧
    art24IndividualLiability.expected .established .established .negated = .negated ∧
    art24IndividualLiability.expected .established .established .undetermined = .undetermined := by decide

theorem art24_individual_liability_established_iff (responsiblePersonLiability : FactStatus) (individualReceivedBribes : FactStatus) (individualPenalty : FactStatus) :
    art24IndividualLiability.expected responsiblePersonLiability individualReceivedBribes individualPenalty = .established ↔ ((responsiblePersonLiability = .established ∨ individualReceivedBribes = .established) ∧ individualPenalty = .established) := by
  cases responsiblePersonLiability <;> cases individualReceivedBribes <;> cases individualPenalty <;> decide

theorem art24_individual_liability_negated_iff (responsiblePersonLiability : FactStatus) (individualReceivedBribes : FactStatus) (individualPenalty : FactStatus) :
    art24IndividualLiability.expected responsiblePersonLiability individualReceivedBribes individualPenalty = .negated ↔ ((responsiblePersonLiability = .established ∨ individualReceivedBribes = .established) ∧ individualPenalty = .negated) := by
  cases responsiblePersonLiability <;> cases individualReceivedBribes <;> cases individualPenalty <;> decide

theorem art24_individual_liability_gate_undetermined_witness :
    art24IndividualLiability.expected .established .undetermined .established = .established ∧
    art24IndividualLiability.expected .undetermined .established .established = .established ∧
    art24IndividualLiability.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art24_individual_liability_provision_article : art24IndividualLiability.provision.article = .ordinary 24 := by decide

theorem art25_false_publicity_penalty_states :
    (art25FalsePublicityPenalty.expected .established .established .established .established .established).1 = .established ∧ (art25FalsePublicityPenalty.expected .established .established .established .established .established).2 = .established ∧
    (art25FalsePublicityPenalty.expected .established .established .established .negated .established).1 = .negated ∧ (art25FalsePublicityPenalty.expected .established .established .established .negated .established).2 = .established ∧
    (art25FalsePublicityPenalty.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art25FalsePublicityPenalty.expected .established .established .established .undetermined .established).2 = .established ∧
    (art25FalsePublicityPenalty.expected .established .established .established .established .undetermined).1 = .established ∧ (art25FalsePublicityPenalty.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art25_false_publicity_penalty_components_distinct :
    (art25FalsePublicityPenalty.expected .established .established .established .established .negated).1 = .established ∧ (art25FalsePublicityPenalty.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art25_false_publicity_penalty_gate_undetermined_witness :
    (art25FalsePublicityPenalty.expected .established .undetermined .established .established .established).1 = .established ∧ (art25FalsePublicityPenalty.expected .established .undetermined .established .established .established).2 = .established ∧
    (art25FalsePublicityPenalty.expected .undetermined .established .established .established .established).1 = .established ∧ (art25FalsePublicityPenalty.expected .undetermined .established .established .established .established).2 = .established ∧
    (art25FalsePublicityPenalty.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art25FalsePublicityPenalty.expected .undetermined .undetermined .established .established .established).2 = .undetermined ∧
    (art25FalsePublicityPenalty.expected .established .established .undetermined .established .established).1 = .established ∧ (art25FalsePublicityPenalty.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art25FalsePublicityPenalty.expected .undetermined .undetermined .undetermined .established .established).1 = .undetermined ∧ (art25FalsePublicityPenalty.expected .undetermined .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art25_false_publicity_penalty_provision_article : art25FalsePublicityPenalty.provision.article = .ordinary 25 := by decide

theorem art25_false_advertisement_referral_states :
    art25FalseAdvertisementReferral.expected .established .established = .established ∧
    art25FalseAdvertisementReferral.expected .established .negated = .negated ∧
    art25FalseAdvertisementReferral.expected .established .undetermined = .undetermined := by decide

theorem art25_false_advertisement_referral_established_iff (falseAdvertisement : FactStatus) (advertisingLawPenalty : FactStatus) :
    art25FalseAdvertisementReferral.expected falseAdvertisement advertisingLawPenalty = .established ↔ (falseAdvertisement = .established ∧ advertisingLawPenalty = .established) := by
  cases falseAdvertisement <;> cases advertisingLawPenalty <;> decide

theorem art25_false_advertisement_referral_negated_iff (falseAdvertisement : FactStatus) (advertisingLawPenalty : FactStatus) :
    art25FalseAdvertisementReferral.expected falseAdvertisement advertisingLawPenalty = .negated ↔ (falseAdvertisement = .established ∧ advertisingLawPenalty = .negated) := by
  cases falseAdvertisement <;> cases advertisingLawPenalty <;> decide

theorem art25_false_advertisement_referral_gate_undetermined_witness :
    art25FalseAdvertisementReferral.expected .undetermined .established = .undetermined := by decide

theorem art25_false_advertisement_referral_provision_article : art25FalseAdvertisementReferral.provision.article = .ordinary 25 := by decide

theorem art26_trade_secret_penalty_states :
    (art26TradeSecretPenalty.expected .established .established .established .established).1 = .established ∧ (art26TradeSecretPenalty.expected .established .established .established .established).2 = .established ∧
    (art26TradeSecretPenalty.expected .established .established .negated .established).1 = .negated ∧ (art26TradeSecretPenalty.expected .established .established .negated .established).2 = .established ∧
    (art26TradeSecretPenalty.expected .established .established .undetermined .established).1 = .undetermined ∧ (art26TradeSecretPenalty.expected .established .established .undetermined .established).2 = .established ∧
    (art26TradeSecretPenalty.expected .established .established .established .undetermined).1 = .established ∧ (art26TradeSecretPenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art26_trade_secret_penalty_components_distinct :
    (art26TradeSecretPenalty.expected .established .established .established .negated).1 = .established ∧ (art26TradeSecretPenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art26_trade_secret_penalty_gate_undetermined_witness :
    (art26TradeSecretPenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art26TradeSecretPenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art26TradeSecretPenalty.expected .established .undetermined .established .established).1 = .established ∧ (art26TradeSecretPenalty.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art26TradeSecretPenalty.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art26TradeSecretPenalty.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art26_trade_secret_penalty_provision_article : art26TradeSecretPenalty.provision.article = .ordinary 26 := by decide

theorem art27_prize_sales_penalty_states :
    art27PrizeSalesPenalty.expected .established .established = .established ∧
    art27PrizeSalesPenalty.expected .established .negated = .negated ∧
    art27PrizeSalesPenalty.expected .established .undetermined = .undetermined := by decide

theorem art27_prize_sales_penalty_established_iff (prizeSalesViolation : FactStatus) (penalty : FactStatus) :
    art27PrizeSalesPenalty.expected prizeSalesViolation penalty = .established ↔ (prizeSalesViolation = .established ∧ penalty = .established) := by
  cases prizeSalesViolation <;> cases penalty <;> decide

theorem art27_prize_sales_penalty_negated_iff (prizeSalesViolation : FactStatus) (penalty : FactStatus) :
    art27PrizeSalesPenalty.expected prizeSalesViolation penalty = .negated ↔ (prizeSalesViolation = .established ∧ penalty = .negated) := by
  cases prizeSalesViolation <;> cases penalty <;> decide

theorem art27_prize_sales_penalty_gate_undetermined_witness :
    art27PrizeSalesPenalty.expected .undetermined .established = .undetermined := by decide

theorem art27_prize_sales_penalty_provision_article : art27PrizeSalesPenalty.provision.article = .ordinary 27 := by decide

theorem art28_commercial_reputation_penalty_states :
    (art28CommercialReputationPenalty.expected .established .established .established .established).1 = .established ∧ (art28CommercialReputationPenalty.expected .established .established .established .established).2 = .established ∧
    (art28CommercialReputationPenalty.expected .established .established .negated .established).1 = .negated ∧ (art28CommercialReputationPenalty.expected .established .established .negated .established).2 = .established ∧
    (art28CommercialReputationPenalty.expected .established .established .undetermined .established).1 = .undetermined ∧ (art28CommercialReputationPenalty.expected .established .established .undetermined .established).2 = .established ∧
    (art28CommercialReputationPenalty.expected .established .established .established .undetermined).1 = .established ∧ (art28CommercialReputationPenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art28_commercial_reputation_penalty_components_distinct :
    (art28CommercialReputationPenalty.expected .established .established .established .negated).1 = .established ∧ (art28CommercialReputationPenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art28_commercial_reputation_penalty_gate_undetermined_witness :
    (art28CommercialReputationPenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art28CommercialReputationPenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art28CommercialReputationPenalty.expected .established .undetermined .established .established).1 = .established ∧ (art28CommercialReputationPenalty.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art28CommercialReputationPenalty.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art28CommercialReputationPenalty.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art28_commercial_reputation_penalty_provision_article : art28CommercialReputationPenalty.provision.article = .ordinary 28 := by decide

theorem art29_online_unfair_competition_penalty_states :
    (art29OnlineUnfairCompetitionPenalty.expected .established .established .established .established).1 = .established ∧ (art29OnlineUnfairCompetitionPenalty.expected .established .established .established .established).2 = .established ∧
    (art29OnlineUnfairCompetitionPenalty.expected .established .established .negated .established).1 = .negated ∧ (art29OnlineUnfairCompetitionPenalty.expected .established .established .negated .established).2 = .established ∧
    (art29OnlineUnfairCompetitionPenalty.expected .established .established .undetermined .established).1 = .undetermined ∧ (art29OnlineUnfairCompetitionPenalty.expected .established .established .undetermined .established).2 = .established ∧
    (art29OnlineUnfairCompetitionPenalty.expected .established .established .established .undetermined).1 = .established ∧ (art29OnlineUnfairCompetitionPenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art29_online_unfair_competition_penalty_components_distinct :
    (art29OnlineUnfairCompetitionPenalty.expected .established .established .established .negated).1 = .established ∧ (art29OnlineUnfairCompetitionPenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art29_online_unfair_competition_penalty_gate_undetermined_witness :
    (art29OnlineUnfairCompetitionPenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art29OnlineUnfairCompetitionPenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art29OnlineUnfairCompetitionPenalty.expected .established .undetermined .established .established).1 = .established ∧ (art29OnlineUnfairCompetitionPenalty.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art29OnlineUnfairCompetitionPenalty.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art29OnlineUnfairCompetitionPenalty.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art29_online_unfair_competition_penalty_provision_article : art29OnlineUnfairCompetitionPenalty.provision.article = .ordinary 29 := by decide

theorem art30_platform_coercion_penalty_states :
    (art30PlatformCoercionPenalty.expected .established .established .established .established).1 = .established ∧ (art30PlatformCoercionPenalty.expected .established .established .established .established).2 = .established ∧
    (art30PlatformCoercionPenalty.expected .established .established .negated .established).1 = .negated ∧ (art30PlatformCoercionPenalty.expected .established .established .negated .established).2 = .established ∧
    (art30PlatformCoercionPenalty.expected .established .established .undetermined .established).1 = .undetermined ∧ (art30PlatformCoercionPenalty.expected .established .established .undetermined .established).2 = .established ∧
    (art30PlatformCoercionPenalty.expected .established .established .established .undetermined).1 = .established ∧ (art30PlatformCoercionPenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art30_platform_coercion_penalty_components_distinct :
    (art30PlatformCoercionPenalty.expected .established .established .established .negated).1 = .established ∧ (art30PlatformCoercionPenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art30_platform_coercion_penalty_gate_undetermined_witness :
    (art30PlatformCoercionPenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art30PlatformCoercionPenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art30PlatformCoercionPenalty.expected .established .undetermined .established .established).1 = .established ∧ (art30PlatformCoercionPenalty.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art30PlatformCoercionPenalty.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art30PlatformCoercionPenalty.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art30_platform_coercion_penalty_provision_article : art30PlatformCoercionPenalty.provision.article = .ordinary 30 := by decide

theorem art31_abuse_of_advantage_penalty_states :
    (art31AbuseOfAdvantagePenalty.expected .established .established .established .established).1 = .established ∧ (art31AbuseOfAdvantagePenalty.expected .established .established .established .established).2 = .established ∧
    (art31AbuseOfAdvantagePenalty.expected .established .negated .established .established).1 = .negated ∧ (art31AbuseOfAdvantagePenalty.expected .established .negated .established .established).2 = .established ∧
    (art31AbuseOfAdvantagePenalty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art31AbuseOfAdvantagePenalty.expected .established .undetermined .established .established).2 = .established ∧
    (art31AbuseOfAdvantagePenalty.expected .established .established .established .undetermined).1 = .established ∧ (art31AbuseOfAdvantagePenalty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art31_abuse_of_advantage_penalty_components_distinct :
    (art31AbuseOfAdvantagePenalty.expected .established .established .established .negated).1 = .established ∧ (art31AbuseOfAdvantagePenalty.expected .established .established .established .negated).2 = .negated := by decide

theorem art31_abuse_of_advantage_penalty_gate_undetermined_witness :
    (art31AbuseOfAdvantagePenalty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art31AbuseOfAdvantagePenalty.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art31AbuseOfAdvantagePenalty.expected .established .established .undetermined .established).1 = .established ∧ (art31AbuseOfAdvantagePenalty.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art31AbuseOfAdvantagePenalty.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art31AbuseOfAdvantagePenalty.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art31_abuse_of_advantage_penalty_provision_article : art31AbuseOfAdvantagePenalty.provision.article = .ordinary 31 := by decide

theorem art32_mitigation_and_exemption_states :
    (art32MitigationAndExemption.expected .established .established .established .established .established .established).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .established .established .established .established).2 = .established ∧
    (art32MitigationAndExemption.expected .established .negated .established .established .established .established).1 = .negated ∧ (art32MitigationAndExemption.expected .established .negated .established .established .established .established).2 = .established ∧
    (art32MitigationAndExemption.expected .established .undetermined .established .established .established .established).1 = .undetermined ∧ (art32MitigationAndExemption.expected .established .undetermined .established .established .established .established).2 = .established ∧
    (art32MitigationAndExemption.expected .established .established .established .established .established .undetermined).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art32_mitigation_and_exemption_components_distinct :
    (art32MitigationAndExemption.expected .established .established .established .established .established .negated).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .established .established .established .negated).2 = .negated := by decide

theorem art32_mitigation_and_exemption_gate_undetermined_witness :
    (art32MitigationAndExemption.expected .undetermined .established .established .established .established .established).1 = .undetermined ∧ (art32MitigationAndExemption.expected .undetermined .established .established .established .established .established).2 = .established ∧
    (art32MitigationAndExemption.expected .established .established .undetermined .established .established .established).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .undetermined .established .established .established).2 = .undetermined ∧
    (art32MitigationAndExemption.expected .established .established .established .established .undetermined .established).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .established .established .undetermined .established).2 = .undetermined ∧
    (art32MitigationAndExemption.expected .established .established .established .undetermined .established .established).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .established .undetermined .established .established).2 = .undetermined ∧
    (art32MitigationAndExemption.expected .established .established .undetermined .undetermined .undetermined .established).1 = .established ∧ (art32MitigationAndExemption.expected .established .established .undetermined .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art32_mitigation_and_exemption_provision_article : art32MitigationAndExemption.provision.article = .ordinary 32 := by decide

theorem art33_credit_record_and_publicity_states :
    (art33CreditRecordAndPublicity.expected .established .established .established).1 = .established ∧ (art33CreditRecordAndPublicity.expected .established .established .established).2 = .established ∧
    (art33CreditRecordAndPublicity.expected .established .negated .established).1 = .negated ∧ (art33CreditRecordAndPublicity.expected .established .negated .established).2 = .established ∧
    (art33CreditRecordAndPublicity.expected .established .undetermined .established).1 = .undetermined ∧ (art33CreditRecordAndPublicity.expected .established .undetermined .established).2 = .established ∧
    (art33CreditRecordAndPublicity.expected .established .established .undetermined).1 = .established ∧ (art33CreditRecordAndPublicity.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art33_credit_record_and_publicity_components_distinct :
    (art33CreditRecordAndPublicity.expected .established .established .negated).1 = .established ∧ (art33CreditRecordAndPublicity.expected .established .established .negated).2 = .negated := by decide

theorem art33_credit_record_and_publicity_gate_undetermined_witness :
    (art33CreditRecordAndPublicity.expected .undetermined .established .established).1 = .undetermined ∧ (art33CreditRecordAndPublicity.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art33_credit_record_and_publicity_provision_article : art33CreditRecordAndPublicity.provision.article = .ordinary 33 := by decide

theorem art34_civil_liability_priority_states :
    art34CivilLiabilityPriority.expected .established .established = .established ∧
    art34CivilLiabilityPriority.expected .established .negated = .negated ∧
    art34CivilLiabilityPriority.expected .established .undetermined = .undetermined := by decide

theorem art34_civil_liability_priority_established_iff (propertyInsufficient : FactStatus) (civilLiabilityPriority : FactStatus) :
    art34CivilLiabilityPriority.expected propertyInsufficient civilLiabilityPriority = .established ↔ (propertyInsufficient = .established ∧ civilLiabilityPriority = .established) := by
  cases propertyInsufficient <;> cases civilLiabilityPriority <;> decide

theorem art34_civil_liability_priority_negated_iff (propertyInsufficient : FactStatus) (civilLiabilityPriority : FactStatus) :
    art34CivilLiabilityPriority.expected propertyInsufficient civilLiabilityPriority = .negated ↔ (propertyInsufficient = .established ∧ civilLiabilityPriority = .negated) := by
  cases propertyInsufficient <;> cases civilLiabilityPriority <;> decide

theorem art34_civil_liability_priority_gate_undetermined_witness :
    art34CivilLiabilityPriority.expected .undetermined .established = .undetermined := by decide

theorem art34_civil_liability_priority_provision_article : art34CivilLiabilityPriority.provision.article = .ordinary 34 := by decide

theorem art35_order_to_correct_states :
    art35OrderToCorrect.expected .established .established = .established ∧
    art35OrderToCorrect.expected .established .negated = .negated ∧
    art35OrderToCorrect.expected .established .undetermined = .undetermined := by decide

theorem art35_order_to_correct_established_iff (obstructionOfInvestigation : FactStatus) (orderToCorrect : FactStatus) :
    art35OrderToCorrect.expected obstructionOfInvestigation orderToCorrect = .established ↔ (obstructionOfInvestigation = .established ∧ orderToCorrect = .established) := by
  cases obstructionOfInvestigation <;> cases orderToCorrect <;> decide

theorem art35_order_to_correct_negated_iff (obstructionOfInvestigation : FactStatus) (orderToCorrect : FactStatus) :
    art35OrderToCorrect.expected obstructionOfInvestigation orderToCorrect = .negated ↔ (obstructionOfInvestigation = .established ∧ orderToCorrect = .negated) := by
  cases obstructionOfInvestigation <;> cases orderToCorrect <;> decide

theorem art35_order_to_correct_gate_undetermined_witness :
    art35OrderToCorrect.expected .undetermined .established = .undetermined := by decide

theorem art35_order_to_correct_provision_article : art35OrderToCorrect.provision.article = .ordinary 35 := by decide

theorem art35_individual_and_unit_fines_states :
    (art35IndividualAndUnitFines.expected .established .established .established).1 = .established ∧ (art35IndividualAndUnitFines.expected .established .established .established).2 = .established ∧
    (art35IndividualAndUnitFines.expected .established .negated .established).1 = .negated ∧ (art35IndividualAndUnitFines.expected .established .negated .established).2 = .established ∧
    (art35IndividualAndUnitFines.expected .established .undetermined .established).1 = .undetermined ∧ (art35IndividualAndUnitFines.expected .established .undetermined .established).2 = .established ∧
    (art35IndividualAndUnitFines.expected .established .established .undetermined).1 = .established ∧ (art35IndividualAndUnitFines.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art35_individual_and_unit_fines_components_distinct :
    (art35IndividualAndUnitFines.expected .established .established .negated).1 = .established ∧ (art35IndividualAndUnitFines.expected .established .established .negated).2 = .negated := by decide

theorem art35_individual_and_unit_fines_gate_undetermined_witness :
    (art35IndividualAndUnitFines.expected .undetermined .established .established).1 = .undetermined ∧ (art35IndividualAndUnitFines.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art35_individual_and_unit_fines_provision_article : art35IndividualAndUnitFines.provision.article = .ordinary 35 := by decide

theorem art36_reconsideration_or_litigation_states :
    art36ReconsiderationOrLitigation.expected .established .established = .established ∧
    art36ReconsiderationOrLitigation.expected .negated .negated = .negated ∧
    art36ReconsiderationOrLitigation.expected .negated .undetermined = .undetermined ∧
    art36ReconsiderationOrLitigation.expected .established .undetermined = .established := by decide

theorem art36_reconsideration_or_litigation_established_iff (reconsiderationApplied : FactStatus) (litigationFiled : FactStatus) :
    art36ReconsiderationOrLitigation.expected reconsiderationApplied litigationFiled = .established ↔ (reconsiderationApplied = .established ∨ litigationFiled = .established) := by
  cases reconsiderationApplied <;> cases litigationFiled <;> decide

theorem art36_reconsideration_or_litigation_negated_iff (reconsiderationApplied : FactStatus) (litigationFiled : FactStatus) :
    art36ReconsiderationOrLitigation.expected reconsiderationApplied litigationFiled = .negated ↔ (reconsiderationApplied = .negated ∧ litigationFiled = .negated) := by
  cases reconsiderationApplied <;> cases litigationFiled <;> decide

theorem art36_reconsideration_or_litigation_provision_article : art36ReconsiderationOrLitigation.provision.article = .ordinary 36 := by decide

theorem art37_staff_discipline_states :
    art37StaffDiscipline.expected .established .established .established .established .established = .established ∧
    art37StaffDiscipline.expected .established .established .established .established .negated = .negated ∧
    art37StaffDiscipline.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art37_staff_discipline_gate_undetermined_witness :
    art37StaffDiscipline.expected .undetermined .established .established .established .established = .established ∧
    art37StaffDiscipline.expected .established .established .undetermined .established .established = .established ∧
    art37StaffDiscipline.expected .established .established .established .undetermined .established = .established ∧
    art37StaffDiscipline.expected .established .undetermined .established .established .established = .established ∧
    art37StaffDiscipline.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art37_staff_discipline_provision_article : art37StaffDiscipline.provision.article = .ordinary 37 := by decide

theorem art38_public_security_and_criminal_states :
    (art38PublicSecurityAndCriminal.expected .established .established .established .established).1 = .established ∧ (art38PublicSecurityAndCriminal.expected .established .established .established .established).2 = .established ∧
    (art38PublicSecurityAndCriminal.expected .established .negated .established .established).1 = .negated ∧ (art38PublicSecurityAndCriminal.expected .established .negated .established .established).2 = .established ∧
    (art38PublicSecurityAndCriminal.expected .established .undetermined .established .established).1 = .undetermined ∧ (art38PublicSecurityAndCriminal.expected .established .undetermined .established .established).2 = .established ∧
    (art38PublicSecurityAndCriminal.expected .established .established .established .undetermined).1 = .established ∧ (art38PublicSecurityAndCriminal.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art38_public_security_and_criminal_components_distinct :
    (art38PublicSecurityAndCriminal.expected .established .established .established .negated).1 = .established ∧ (art38PublicSecurityAndCriminal.expected .established .established .established .negated).2 = .negated := by decide

theorem art38_public_security_and_criminal_gate_undetermined_witness :
    (art38PublicSecurityAndCriminal.expected .undetermined .established .established .established).1 = .undetermined ∧ (art38PublicSecurityAndCriminal.expected .undetermined .established .established .established).2 = .established ∧
    (art38PublicSecurityAndCriminal.expected .established .established .undetermined .established).1 = .established ∧ (art38PublicSecurityAndCriminal.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art38_public_security_and_criminal_provision_article : art38PublicSecurityAndCriminal.provision.article = .ordinary 38 := by decide

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.SupervisionAndLiability
