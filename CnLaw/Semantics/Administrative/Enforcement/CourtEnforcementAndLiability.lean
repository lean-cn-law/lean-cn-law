import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政强制法》第52—60、62—71条 · 申请人民法院强制执行、法律责任与附则前段
2011-06-30 第十一届全国人民代表大会常务委员会第二十一次会议通过，2012-01-01 施行，共 7 章 71 条，施行以来未修正。
版别键取施行日 2012-01-01，与同目录既有 ExecutionLimits 等模块的 inEdition 绑定一致；
corpus/national/cn_04_057/source.json（edition 2011-06-30、effective 2012-01-01、
kind consolidated_edition、mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；
本区间无条号位移，旧版条号陷阱已排除。
官方法条全文（国家法律法规数据库 flk.npc.gov.cn 现行有效文本、中国人大网公布文本）与仓库固定镜像
CnLawNational.N.Administrative.S057（122 款规范节点／156 条霍菲尔德规范，i_92—i_121 对应 s_52—s_71，
33 条目标逐字引文）及 corpus/national/cn_04_057/articles 逐条语料三方双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Enforcement，覆盖第52—60、62—71条共19条：
立即代履行与不在场通知、申请法院强制执行的三个月期限、催告与不动产管辖、申请材料与申请书形式、
受理与不予受理复议、书面审查与七日执行裁定、听取意见与三十日裁定及不予执行裁定复议、
立即执行与院长批准、申请费免除与费用承担与扣除、拍卖转致与款项归属及截留禁止、
四类责任情形、追缴与处分档次、金融机构责任、二倍罚款与指令主体处分、法院违法执行责任、
赔偿与刑事责任、十日以内期限的工作日口径、授权组织适用。
同法既有登记分片覆盖第37、43、61条；第61条已登记故从本专题剔除，第71条为纯施行日期条款不立模型；
在审专题仅主张第1—17条（#4103）、第25条（#2653）与第18/24条（#2649），本区间零重叠。

镜像引文 i_92#1、i_98#1、i_102#1、i_107#1 止于分号或逗号；i_95#1、i_100#1、i_109#1、i_113#1
的列举项或引导句截断处，其列举项文字在逐条语料、externalFacts 与双语映射披露，
不虚构镜像不存在的引文字句，也不把列举项建成有限枚举。
第54、60条及第60条第4款的二分量输出逐分量锁死；第60条第4款禁止规范以被禁止事实成立为触发作恒等映射、
不以 .not 倒置；第57条「除本法第五十八条规定的情形外」以明确否定作必要条件（本专题唯一 .not 用法）；
第54条不动产管辖、第60条款项去向与各项择一授权作独立分量或 established 主导析取、不否定一般规则。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼三值表达：合取由 negated
主导、析取由 established 主导，未核实事实保持 undetermined。「可以」裁量授权与「应当」羁束义务
分列；禁止与排除性定义不以取反倒置含义，排除以失败关闭门控表达；法定例外与但书作独立门控、不否定一般规则；
授权、批准、受理与必要条作失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；
开放列举与兜底由外部事实核定，不臆断穷尽；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
场所与客体清单、法定情形与列举项、处分档次、工作日与法定节假日、授权范围等开放列举、开放概念与转致内容
均由外部核定；期限数值与倍数经外部核定并衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，本模块不硬编码
天数、月数、金额、比例或周期，不以裸 Nat 表达日期；按反假阴性门禁语法以具体理由透明豁免，
声明体与防御措辞一律不改，豁免在预检输出中以 WAIVED 呈递独立审查者核验。

信源状态：官方现行全文 + 仓库固定镜像 CnLawNational.N.Administrative.S057 +
corpus/national/cn_04_057/articles 逐条语料三方双向逐字核定；法大大睿契法律检索工具在本轮
运行前探测未检出可用连接，故未使用；gov.cn/npc.gov.cn 旧公报链跳转首页时回退固定镜像与逐条
语料并在此披露；未使用任何案号识别工具认定案号真实性；仅引法定原文，未复制受版权保护的释义或评注。
-/

namespace CnLaw.Semantics.Administrative.Enforcement.CourtEnforcementAndLiability
open CnLaw CnLaw.Organization

/-- 行政机关可以决定立即实施代履行 -/
@[legal_model] def art52ImmediateSubstitutePerformanceAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 52) "1"
       "行政机关可以决定立即实施代履行；"
     methods := [.literal, .systematic]
     conclusion := "行政机关可以决定立即实施代履行"
     scopeNote := "「需要立即清除道路、河道、航道或者公共场所的遗洒物、障碍物或者污染物，当事人不能清除的，行政机关可以决定立即实施代履行」为裁量授权，以需要立即清除与当事人不能清除两项合取作失败关闭门控；道路、河道、航道或者公共场所与遗洒物、障碍物或者污染物为法条列举的场所与客体，清单作开放列举由外部核定、不建有限枚举，授权不编码为羁束义务，不臆造代履行费用或事后程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["需要立即清除道路、河道、航道或者公共场所的遗洒物、障碍物或者污染物", "当事人不能清除的", "行政机关可以决定立即实施代履行", "第52条前段情形见逐条语料，镜像引文自「行政机关可以决定」起"] },
   fun urgentClearanceOfObstaclesOrPollutantsNeeded partyCannotClear mayDecideImmediateSubstitutePerformance => if (urgentClearanceOfObstaclesOrPollutantsNeeded).and (partyCannotClear) = .established then mayDecideImmediateSubstitutePerformance else .undetermined⟩

/-- 当事人不在场的，行政机关应当在事后立即通知当事人，并依法作出处理 -/
@[legal_model] def art52AbsentPartyNotificationAndHandlingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 52) "1"
       "当事人不在场的，行政机关应当在事后立即通知当事人，并依法作出处理。"
     methods := [.literal, .systematic]
     conclusion := "当事人不在场的，行政机关应当在事后立即通知当事人，并依法作出处理"
     scopeNote := "「当事人不在场的，行政机关应当在事后立即通知当事人，并依法作出处理」为羁束义务，以当事人不在场为必要条失败关闭门控，触发事后立即通知当事人与依法作出处理两项并列合取、由 negated 主导；「立即」「事后」与依法处理的内容为开放概念与转致由外部核定，不把羁束义务弱化为可以，不与前段立即实施代履行的裁量授权互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["当事人不在场的", "行政机关应当在事后立即通知当事人", "并依法作出处理"] },
   fun partyAbsent shallImmediatelyNotifyPartyAfterwards shallHandleAccordingToLaw => if partyAbsent = .established then (shallImmediatelyNotifyPartyAfterwards).and (shallHandleAccordingToLaw) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 没有行政强制执行权的行政机关可以自期限届满之日起三个月内，依照本章规定申请人民法院强制执行 -/
@[legal_model] def art53CourtEnforcementApplicationWithinThreeMonths : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 53) "1"
       "没有行政强制执行权的行政机关可以自期限届满之日起三个月内，依照本章规定申请人民法院强制执行。"
     methods := [.literal, .systematic]
     conclusion := "没有行政强制执行权的行政机关可以自期限届满之日起三个月内，依照本章规定申请人民法院强制执行"
     scopeNote := "「当事人在法定期限内不申请行政复议或者提起行政诉讼，又不履行行政决定的，没有行政强制执行权的行政机关可以自期限届满之日起三个月内，依照本章规定申请人民法院强制执行」为裁量授权，以法定期限内未申请复议或提起诉讼、又不履行行政决定、行政机关没有行政强制执行权三项合取作失败关闭门控；三个月与期限届满之日为期限数值与起算锚点由外部核定，依照本章规定为转致由外部核定，授权不编码为羁束义务，不外推为超期申请绝对失权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["当事人在法定期限内不申请行政复议或者提起行政诉讼", "又不履行行政决定的", "没有行政强制执行权的行政机关", "可以自期限届满之日起三个月内，依照本章规定申请人民法院强制执行"] },
   fun noReconsiderationOrLitigationWithinStatutoryPeriod doesNotPerformAdministrativeDecision agencyLacksAdministrativeEnforcementPower mayApplyToCourtWithinThreeMonths => if ((noReconsiderationOrLitigationWithinStatutoryPeriod).and (doesNotPerformAdministrativeDecision)).and (agencyLacksAdministrativeEnforcementPower) = .established then mayApplyToCourtWithinThreeMonths else .undetermined⟩

/-- 行政机关申请人民法院强制执行前，应当催告当事人履行义务 -/
@[legal_model] def art54DutyToUrgePerformanceBeforeApplication : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 54) "1"
       "行政机关申请人民法院强制执行前，应当催告当事人履行义务。"
     methods := [.literal, .systematic]
     conclusion := "行政机关申请人民法院强制执行前，应当催告当事人履行义务"
     scopeNote := "「行政机关申请人民法院强制执行前，应当催告当事人履行义务」为羁束义务，以行政机关申请人民法院强制执行为必要条失败关闭门控；催告书的形式、内容与送达效果为转致与开放概念由外部核定，不把羁束义务弱化为可以，不外推为未催告即申请的程序后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关申请人民法院强制执行前", "应当催告当事人履行义务"] },
   fun agencyAppliesToCourtForEnforcement shallUrgePartyToPerformObligations => if agencyAppliesToCourtForEnforcement = .established then shallUrgePartyToPerformObligations else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 催告书送达十日后当事人仍未履行义务的，行政机关可以向所在地有管辖权的人民法院申请强制执行；执行对象是不动产的，向不动产所在地有管辖权的人民法院申请强制执行 -/
@[legal_model] def art54ApplicationAfterUrgeAndImmovablePropertyForum : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 54) "1"
       "催告书送达十日后当事人仍未履行义务的，行政机关可以向所在地有管辖权的人民法院申请强制执行；执行对象是不动产的，向不动产所在地有管辖权的人民法院申请强制执行。"
     methods := [.literal, .systematic]
     conclusion := "催告书送达十日后当事人仍未履行义务的，行政机关可以向所在地有管辖权的人民法院申请强制执行；执行对象是不动产的，向不动产所在地有管辖权的人民法院申请强制执行"
     scopeNote := "按二分量逐分量锁死：第一分量以催告书送达十日后与当事人仍未履行义务两项合取作失败关闭门控，触发可以向所在地有管辖权的人民法院申请强制执行的裁量授权；第二分量为独立管辖规范，以执行对象是不动产为必要条失败关闭门控，固定向不动产所在地有管辖权的人民法院申请强制执行。十日为期限数值由外部核定，两个分量不互推，管辖规范不弱化为可以，也不以 .not 倒置否定一般管辖。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["催告书送达十日后当事人仍未履行义务的", "行政机关可以向所在地有管辖权的人民法院申请强制执行", "执行对象是不动产的", "向不动产所在地有管辖权的人民法院申请强制执行"] },
   fun tenDaysAfterServiceOfUrgeNotice partyStillFailsToPerform mayApplyToCourtWithLocalJurisdiction enforcementObjectIsImmovableProperty shallApplyToCourtOfImmovableLocation => (if (tenDaysAfterServiceOfUrgeNotice).and (partyStillFailsToPerform) = .established then mayApplyToCourtWithLocalJurisdiction else .undetermined, if enforcementObjectIsImmovableProperty = .established then shallApplyToCourtOfImmovableLocation else .undetermined)⟩

/-- 行政机关向人民法院申请强制执行，应当提供下列材料：（一）强制执行申请书；（二）行政决定书及作出决定的事实、理由和依据；（三）当事人的意见及行政机关催告情况；（四）申请强制执行标的情况；（五）法律、行政法规规定的其他材料 -/
@[legal_model] def art55ApplicationMaterialsDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 55) "1"
       "行政机关向人民法院申请强制执行，应当提供下列材料：（一）强制执行申请书；（二）行政决定书及作出决定的事实、理由和依据；（三）当事人的意见及行政机关催告情况；（四）申请强制执行标的情况；（五）法律、行政法规规定的其他材料。"
     methods := [.literal, .systematic]
     conclusion := "行政机关向人民法院申请强制执行，应当提供下列材料：（一）强制执行申请书；（二）行政决定书及作出决定的事实、理由和依据；（三）当事人的意见及行政机关催告情况；（四）申请强制执行标的情况；（五）法律、行政法规规定的其他材料"
     scopeNote := "「行政机关向人民法院申请强制执行，应当提供下列材料」为羁束义务，以申请人民法院强制执行为必要条失败关闭门控，触发提供法定材料与法律、行政法规规定的其他材料由外部核定两项并列合取、由 negated 主导；第（一）至（四）项法定材料与第（五）项兜底作开放列举由外部核定、不建有限枚举，不把羁束义务弱化为可以，不臆造材料欠缺的受理后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关向人民法院申请强制执行，应当提供下列材料", "（一）强制执行申请书；（二）行政决定书及作出决定的事实、理由和依据；（三）当事人的意见及行政机关催告情况；（四）申请强制执行标的情况", "（五）法律、行政法规规定的其他材料"] },
   fun agencyAppliesToCourtForEnforcement shallProvideStatutoryApplicationMaterials otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally => if agencyAppliesToCourtForEnforcement = .established then (shallProvideStatutoryApplicationMaterials).and (otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally) else .undetermined⟩

/-- 强制执行申请书应当由行政机关负责人签名，加盖行政机关的印章，并注明日期 -/
@[legal_model] def art55ApplicationSignatureSealAndDateDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 55) "2"
       "强制执行申请书应当由行政机关负责人签名，加盖行政机关的印章，并注明日期。"
     methods := [.literal, .systematic]
     conclusion := "强制执行申请书应当由行政机关负责人签名，加盖行政机关的印章，并注明日期"
     scopeNote := "「强制执行申请书应当由行政机关负责人签名，加盖行政机关的印章，并注明日期」为羁束义务，以强制执行申请书为必要条失败关闭门控，触发负责人签名、加盖印章与注明日期三项并列合取、由 negated 主导；不把羁束义务弱化为可以，不外推为形式欠缺的裁定结论，日期不以裸 Nat 表达。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["强制执行申请书", "应当由行政机关负责人签名", "加盖行政机关的印章", "并注明日期"] },
   fun enforcementApplicationInWriting shallBeSignedByAgencyHead shallBearAgencySeal shallStateDate => if enforcementApplicationInWriting = .established then ((shallBeSignedByAgencyHead).and (shallBearAgencySeal)).and (shallStateDate) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 人民法院接到行政机关强制执行的申请，应当在五日内受理 -/
@[legal_model] def art56CourtAcceptanceWithinFiveDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 56) "1"
       "人民法院接到行政机关强制执行的申请，应当在五日内受理。"
     methods := [.literal, .systematic]
     conclusion := "人民法院接到行政机关强制执行的申请，应当在五日内受理"
     scopeNote := "「人民法院接到行政机关强制执行的申请，应当在五日内受理」为羁束性程序义务，以人民法院接到申请为必要条失败关闭门控；五日为期限数值由外部核定，不把羁束义务弱化为可以，不外推为逾期受理的效力或对申请的实质审查结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["人民法院接到行政机关强制执行的申请", "应当在五日内受理"] },
   fun courtReceivesEnforcementApplication shallAcceptWithinFiveDays => if courtReceivesEnforcementApplication = .established then shallAcceptWithinFiveDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 行政机关对人民法院不予受理的裁定有异议的，可以在十五日内向上一级人民法院申请复议 -/
@[legal_model] def art56ObjectionToNonAcceptanceRuling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 56) "2"
       "行政机关对人民法院不予受理的裁定有异议的，可以在十五日内向上一级人民法院申请复议，"
     methods := [.literal, .systematic]
     conclusion := "行政机关对人民法院不予受理的裁定有异议的，可以在十五日内向上一级人民法院申请复议"
     scopeNote := "「行政机关对人民法院不予受理的裁定有异议的，可以在十五日内向上一级人民法院申请复议」为裁量授权，以人民法院不予受理的裁定与行政机关有异议两项合取作失败关闭门控；镜像引文止于逗号，其后「上一级人民法院应当自收到复议申请之日起十五日内作出是否受理的裁定」另由 i_98#2 建模，十五日与收到裁定之日为期限数值与起算锚点由外部核定，授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关对人民法院不予受理的裁定有异议的", "可以在十五日内向上一级人民法院申请复议", "第56条第2款后段见 i_98#2 与逐条语料"] },
   fun courtRulesNotToAccept agencyObjectsToRuling mayApplyToHigherCourtForReconsiderationWithinFifteenDays => if (courtRulesNotToAccept).and (agencyObjectsToRuling) = .established then mayApplyToHigherCourtForReconsiderationWithinFifteenDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 上一级人民法院应当自收到复议申请之日起十五日内作出是否受理的裁定 -/
@[legal_model] def art56HigherCourtRulingOnReconsiderationOfAcceptance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 56) "2"
       "上一级人民法院应当自收到复议申请之日起十五日内作出是否受理的裁定。"
     methods := [.literal, .systematic]
     conclusion := "上一级人民法院应当自收到复议申请之日起十五日内作出是否受理的裁定"
     scopeNote := "「上一级人民法院应当自收到复议申请之日起十五日内作出是否受理的裁定」为羁束性程序义务，以收到复议申请为必要条失败关闭门控；十五日为期限数值由外部核定，不把羁束义务弱化为可以，是否受理的裁定结论为开放结果由外部核定，不与 i_98#1 的裁量授权互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["上一级人民法院应当自收到复议申请之日起十五日内作出是否受理的裁定"] },
   fun higherCourtReceivesReconsiderationApplication shallRuleOnAcceptanceWithinFifteenDays => if higherCourtReceivesReconsiderationApplication = .established then shallRuleOnAcceptanceWithinFifteenDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 人民法院对行政机关强制执行的申请进行书面审查，对符合本法第五十五条规定，且行政决定具备法定执行效力的，除本法第五十八条规定的情形外，人民法院应当自受理之日起七日内作出执行裁定 -/
@[legal_model] def art57WrittenReviewAndExecutionRulingWithinSevenDays : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 57) "1"
       "人民法院对行政机关强制执行的申请进行书面审查，对符合本法第五十五条规定，且行政决定具备法定执行效力的，除本法第五十八条规定的情形外，人民法院应当自受理之日起七日内作出执行裁定。"
     methods := [.literal, .systematic]
     conclusion := "人民法院对行政机关强制执行的申请进行书面审查，对符合本法第五十五条规定，且行政决定具备法定执行效力的，除本法第五十八条规定的情形外，人民法院应当自受理之日起七日内作出执行裁定"
     scopeNote := "「人民法院对行政机关强制执行的申请进行书面审查，对符合本法第五十五条规定，且行政决定具备法定执行效力的，除本法第五十八条规定的情形外，人民法院应当自受理之日起七日内作出执行裁定」为羁束性程序义务，以符合第55条规定、行政决定具备法定执行效力与不属于第58条规定的情形三项合取作失败关闭门控；「除……情形外」以明确否定作必要条件（唯一 .not 用法），符合第55条、法定执行效力与第58条情形均为转致由外部核定，七日为期限数值由外部核定，不把羁束义务弱化为可以，不臆造执行裁定的结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["人民法院对行政机关强制执行的申请进行书面审查", "对符合本法第五十五条规定", "且行政决定具备法定执行效力的", "除本法第五十八条规定的情形外", "人民法院应当自受理之日起七日内作出执行裁定"] },
   fun conformsToArticle55 administrativeDecisionHasStatutoryEnforcementEffect fallsUnderArticle58Circumstances shallMakeExecutionRulingWithinSevenDays => if ((conformsToArticle55).and (administrativeDecisionHasStatutoryEnforcementEffect)).and ((fallsUnderArticle58Circumstances).not) = .established then shallMakeExecutionRulingWithinSevenDays else .undetermined⟩

/-- 人民法院发现有下列情形之一的，在作出裁定前可以听取被执行人和行政机关的意见：（一）明显缺乏事实根据的；（二）明显缺乏法律、法规依据的；（三）其他明显违法并损害被执行人合法权益的 -/
@[legal_model] def art58HearingOpinionsBeforeRuling : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 58) "1"
       "人民法院发现有下列情形之一的，在作出裁定前可以听取被执行人和行政机关的意见：（一）明显缺乏事实根据的；（二）明显缺乏法律、法规依据的；（三）其他明显违法并损害被执行人合法权益的。"
     methods := [.literal, .systematic]
     conclusion := "人民法院发现有下列情形之一的，在作出裁定前可以听取被执行人和行政机关的意见：（一）明显缺乏事实根据的；（二）明显缺乏法律、法规依据的；（三）其他明显违法并损害被执行人合法权益的"
     scopeNote := "「人民法院发现有下列情形之一的，在作出裁定前可以听取被执行人和行政机关的意见」为裁量授权，以法定情形之一成立为必要条失败关闭门控；第（一）明显缺乏事实根据、第（二）明显缺乏法律、法规依据、第（三）其他明显违法并损害被执行人合法权益的列举作开放列举由外部核定、不建有限枚举，授权不编码为羁束义务，不外推为应当听取或听取后的裁定结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["人民法院发现有下列情形之一的", "在作出裁定前可以听取被执行人和行政机关的意见", "（一）明显缺乏事实根据的；（二）明显缺乏法律、法规依据的；（三）其他明显违法并损害被执行人合法权益的"] },
   fun courtFindsOneOfStatutoryCircumstances mayHearOpinionsOfExecuteeAndAgencyBeforeRuling => if courtFindsOneOfStatutoryCircumstances = .established then mayHearOpinionsOfExecuteeAndAgencyBeforeRuling else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 人民法院应当自受理之日起三十日内作出是否执行的裁定 -/
@[legal_model] def art58RulingOnExecutionWithinThirtyDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 58) "2"
       "人民法院应当自受理之日起三十日内作出是否执行的裁定。"
     methods := [.literal, .systematic]
     conclusion := "人民法院应当自受理之日起三十日内作出是否执行的裁定"
     scopeNote := "「人民法院应当自受理之日起三十日内作出是否执行的裁定」为羁束性程序义务，以受理申请为必要条失败关闭门控；三十日为期限数值由外部核定，是否执行的裁定结论为开放结果由外部核定，不把羁束义务弱化为可以，不与第57条七日执行裁定的书面审查规则互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["人民法院应当自受理之日起三十日内作出是否执行的裁定"] },
   fun courtAcceptsApplication shallRuleWhetherToExecuteWithinThirtyDays => if courtAcceptsApplication = .established then shallRuleWhetherToExecuteWithinThirtyDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 裁定不予执行的，应当说明理由，并在五日内将不予执行的裁定送达行政机关 -/
@[legal_model] def art58ReasonsAndServiceOfNonExecutionRuling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 58) "2"
       "裁定不予执行的，应当说明理由，并在五日内将不予执行的裁定送达行政机关。"
     methods := [.literal, .systematic]
     conclusion := "裁定不予执行的，应当说明理由，并在五日内将不予执行的裁定送达行政机关"
     scopeNote := "「裁定不予执行的，应当说明理由，并在五日内将不予执行的裁定送达行政机关」为羁束义务，以裁定不予执行为必要条失败关闭门控，触发说明理由与五日内送达两项并列合取、由 negated 主导；五日为期限数值由外部核定，不把羁束义务弱化为可以，不外推为逾期送达或理由不充分的效力。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["裁定不予执行的", "应当说明理由", "并在五日内将不予执行的裁定送达行政机关"] },
   fun courtRulesNotToExecute shallStateReasons shallServeRulingToAgencyWithinFiveDays => if courtRulesNotToExecute = .established then (shallStateReasons).and (shallServeRulingToAgencyWithinFiveDays) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 行政机关对人民法院不予执行的裁定有异议的，可以自收到裁定之日起十五日内向上一级人民法院申请复议 -/
@[legal_model] def art58ObjectionToNonExecutionRuling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 58) "3"
       "行政机关对人民法院不予执行的裁定有异议的，可以自收到裁定之日起十五日内向上一级人民法院申请复议，"
     methods := [.literal, .systematic]
     conclusion := "行政机关对人民法院不予执行的裁定有异议的，可以自收到裁定之日起十五日内向上一级人民法院申请复议"
     scopeNote := "「行政机关对人民法院不予执行的裁定有异议的，可以自收到裁定之日起十五日内向上一级人民法院申请复议」为裁量授权，以不予执行的裁定与行政机关有异议两项合取作失败关闭门控；镜像引文止于逗号，其后上级法院三十日内作出是否执行裁定的规则另由 i_102#2 建模，十五日与收到裁定之日为期限数值与起算锚点由外部核定，授权不编码为羁束义务，与第56条第2款不予受理裁定的复议授权按裁定类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关对人民法院不予执行的裁定有异议的", "可以自收到裁定之日起十五日内向上一级人民法院申请复议", "第58条第3款后段见 i_102#2 与逐条语料"] },
   fun courtRulesNotToExecute agencyObjectsToRuling mayApplyToHigherCourtForReconsiderationWithinFifteenDays => if (courtRulesNotToExecute).and (agencyObjectsToRuling) = .established then mayApplyToHigherCourtForReconsiderationWithinFifteenDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 上一级人民法院应当自收到复议申请之日起三十日内作出是否执行的裁定 -/
@[legal_model] def art58HigherCourtRulingOnReconsiderationOfExecution : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 58) "3"
       "上一级人民法院应当自收到复议申请之日起三十日内作出是否执行的裁定。"
     methods := [.literal, .systematic]
     conclusion := "上一级人民法院应当自收到复议申请之日起三十日内作出是否执行的裁定"
     scopeNote := "「上一级人民法院应当自收到复议申请之日起三十日内作出是否执行的裁定」为羁束性程序义务，以收到复议申请为必要条失败关闭门控；三十日为期限数值由外部核定，不把羁束义务弱化为可以，是否执行的裁定结论为开放结果由外部核定，与第56条第2款上级法院就受理作出裁定的义务按裁定类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["上一级人民法院应当自收到复议申请之日起三十日内作出是否执行的裁定"] },
   fun higherCourtReceivesReconsiderationApplication shallRuleWhetherToExecuteWithinThirtyDays => if higherCourtReceivesReconsiderationApplication = .established then shallRuleWhetherToExecuteWithinThirtyDays else .undetermined⟩

/-- 因情况紧急，为保障公共安全，行政机关可以申请人民法院立即执行 -/
@[legal_model] def art59ImmediateExecutionApplicationInEmergency : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 59) "1"
       "因情况紧急，为保障公共安全，行政机关可以申请人民法院立即执行。"
     methods := [.literal, .systematic]
     conclusion := "因情况紧急，为保障公共安全，行政机关可以申请人民法院立即执行"
     scopeNote := "「因情况紧急，为保障公共安全，行政机关可以申请人民法院立即执行」为裁量授权，以情况紧急与为保障公共安全两项合取作失败关闭门控；情况紧急与公共安全为开放概念由外部核定，授权不编码为羁束义务，不外推为法院应当立即执行，院长批准与五日内执行的规则另由 i_103#2 建模、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["因情况紧急", "为保障公共安全", "行政机关可以申请人民法院立即执行"] },
   fun circumstancesUrgent toSafeguardPublicSafety mayApplyToCourtForImmediateExecution => if (circumstancesUrgent).and (toSafeguardPublicSafety) = .established then mayApplyToCourtForImmediateExecution else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 经人民法院院长批准，人民法院应当自作出执行裁定之日起五日内执行 -/
@[legal_model] def art59ExecutionWithinFiveDaysAfterPresidentialApproval : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 59) "1"
       "经人民法院院长批准，人民法院应当自作出执行裁定之日起五日内执行。"
     methods := [.literal, .systematic]
     conclusion := "经人民法院院长批准，人民法院应当自作出执行裁定之日起五日内执行"
     scopeNote := "「经人民法院院长批准，人民法院应当自作出执行裁定之日起五日内执行」为羁束性程序义务，以经人民法院院长批准作许可/审批性质的必要条失败关闭门控；五日与作出执行裁定之日为期限数值与起算锚点由外部核定，不把羁束义务弱化为可以，不外推为未获批准时的执行后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["经人民法院院长批准", "人民法院应当自作出执行裁定之日起五日内执行"] },
   fun approvedByPresidentOfCourt shallExecuteWithinFiveDaysOfExecutionRuling => if approvedByPresidentOfCourt = .established then shallExecuteWithinFiveDaysOfExecutionRuling else .undetermined⟩

/-- 行政机关申请人民法院强制执行，不缴纳申请费 -/
@[legal_model] def art60NoApplicationFeeAndCostBorneByExecutee : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 60) "1"
       "行政机关申请人民法院强制执行，不缴纳申请费。"
     methods := [.literal, .systematic]
     conclusion := "行政机关申请人民法院强制执行，不缴纳申请费"
     scopeNote := "按二分量逐分量锁死：第一分量以行政机关申请人民法院强制执行为必要条门控，固定「不缴纳申请费」的免除规范；第二分量为独立羁束义务，以强制执行费用发生为必要条门控，固定费用由被执行人承担。镜像 i_104#1 引文为「行政机关申请人民法院强制执行，不缴纳申请费」，「强制执行的费用由被执行人承担」见 i_104#2 与逐条语料；免除规范不以 .not 倒置为缴费义务，费用数额与项目由外部核定，两个分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关申请人民法院强制执行，不缴纳申请费", "强制执行的费用由被执行人承担"] },
   fun agencyAppliesToCourtForEnforcement shallPayNoApplicationFee enforcementCostsIncurred costsBorneByExecutee => (if agencyAppliesToCourtForEnforcement = .established then shallPayNoApplicationFee else .undetermined, if enforcementCostsIncurred = .established then costsBorneByExecutee else .undetermined)⟩

/-- 人民法院以划拨、拍卖方式强制执行的，可以在划拨、拍卖后将强制执行的费用扣除 -/
@[legal_model] def art60DeductionOfCostsAfterTransferOrAuction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 60) "2"
       "人民法院以划拨、拍卖方式强制执行的，可以在划拨、拍卖后将强制执行的费用扣除。"
     methods := [.literal, .systematic]
     conclusion := "人民法院以划拨、拍卖方式强制执行的，可以在划拨、拍卖后将强制执行的费用扣除"
     scopeNote := "「人民法院以划拨、拍卖方式强制执行的，可以在划拨、拍卖后将强制执行的费用扣除」为裁量授权，以划拨、拍卖方式强制执行与强制执行费用发生两项合取作失败关闭门控；划拨、拍卖方式为法条列举的择一方式作开放列举由外部核定，授权不编码为羁束义务，不外推为扣除顺序或超出费用部分的处理。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["人民法院以划拨、拍卖方式强制执行的", "可以在划拨、拍卖后将强制执行的费用扣除"] },
   fun courtEnforcesByTransferOrAuction enforcementCostsIncurred mayDeductCostsAfterTransferOrAuction => if (courtEnforcesByTransferOrAuction).and (enforcementCostsIncurred) = .established then mayDeductCostsAfterTransferOrAuction else .undetermined⟩

/-- 依法拍卖财物，由人民法院委托拍卖机构依照《中华人民共和国拍卖法》的规定办理 -/
@[legal_model] def art60AuctionEntrustedAccordingToAuctionLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 60) "3"
       "依法拍卖财物，由人民法院委托拍卖机构依照《中华人民共和国拍卖法》的规定办理。"
     methods := [.literal, .systematic]
     conclusion := "依法拍卖财物，由人民法院委托拍卖机构依照《中华人民共和国拍卖法》的规定办理"
     scopeNote := "「依法拍卖财物，由人民法院委托拍卖机构依照《中华人民共和国拍卖法》的规定办理」为羁束性程序规范，以依法拍卖财物为必要条失败关闭门控；委托的拍卖机构与依照拍卖法办理的具体程序为转致与开放概念由外部核定，不把羁束规范弱化为可以，不臆造拍卖机构资质或拍卖效力。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依法拍卖财物", "由人民法院委托拍卖机构依照《中华人民共和国拍卖法》的规定办理"] },
   fun lawfulAuctionOfProperty courtShallEntrustAuctionHouseAccordingToAuctionLaw => if lawfulAuctionOfProperty = .established then courtShallEntrustAuctionHouseAccordingToAuctionLaw else .undetermined⟩

/-- 划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户 -/
@[legal_model] def art60ProceedsToTreasuryAndNoInterception : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 60) "4"
       "划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户，"
     methods := [.literal, .systematic]
     conclusion := "划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户"
     scopeNote := "按二分量逐分量锁死：第一分量以划拨的存款、汇款以及拍卖和依法处理所得款项为必要条门控，触发上缴国库或者划入财政专户作 established 主导择一析取的羁束义务；第二分量为独立禁止规范，以同一款项为必要条门控，以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义，固定不得以任何形式截留、私分或者变相私分。镜像 i_107#1 止于逗号，禁止句见 i_107#2 与逐条语料；「或者」择一不臆断穷尽或排他，两个分量不互推，不外推为违反禁止的责任条款。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户", "不得以任何形式截留、私分或者变相私分"] },
   fun proceedsFromTransferAuctionOrLawfulDisposal shallBeTurnedOverToStateTreasury shallBePaidIntoFiscalSpecialAccount prohibitionOnInterceptionOrPrivateDivision => (if proceedsFromTransferAuctionOrLawfulDisposal = .established then (shallBeTurnedOverToStateTreasury).or (shallBePaidIntoFiscalSpecialAccount) else .undetermined, if proceedsFromTransferAuctionOrLawfulDisposal = .established then prohibitionOnInterceptionOrPrivateDivision else .undetermined)⟩

/-- 违反本法规定，行政机关有下列情形之一的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分 -/
@[legal_model] def art62CorrectionAndSanctionForEnumeratedViolations : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 62) "1"
       "违反本法规定，行政机关有下列情形之一的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分："
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，行政机关有下列情形之一的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分"
     scopeNote := "「违反本法规定，行政机关有下列情形之一的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分」为责任规范，以法定列举情形之一成立为必要条失败关闭门控，触发责令改正与依法给予处分两项并列合取、由 negated 主导；镜像引文止于引导句冒号，第（一）扩大查封、扣押、冻结范围至第（四）在冻结法定期间不作出处理决定或者未依法及时解除冻结的四类列举项在逐条语料与 externalFacts 披露、不虚构，列举作开放列举由外部核定、不建有限枚举，处分种类与责任人员认定为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定，行政机关有下列情形之一的", "由上级行政机关或者有关部门责令改正", "对直接负责的主管人员和其他直接责任人员依法给予处分", "第62条四类列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun agencyCommitsOneOfStatutoryEnumeratedViolations higherAgencyOrDepartmentShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw => if agencyCommitsOneOfStatutoryEnumeratedViolations = .established then (higherAgencyOrDepartmentShallOrderCorrection).and (responsiblePersonsShallBeSanctionedAccordingToLaw) else .undetermined⟩

/-- 行政机关将查封、扣押的财物或者划拨的存款、汇款以及拍卖和依法处理所得的款项，截留、私分或者变相私分的，由财政部门或者有关部门予以追缴；对直接负责的主管人员和其他直接责任人员依法给予记大过、降级、撤职或者开除的处分 -/
@[legal_model] def art63RecoveryAndSanctionForInterceptionOfSeizedProperty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 63) "1"
       "行政机关将查封、扣押的财物或者划拨的存款、汇款以及拍卖和依法处理所得的款项，截留、私分或者变相私分的，由财政部门或者有关部门予以追缴；对直接负责的主管人员和其他直接责任人员依法给予记大过、降级、撤职或者开除的处分。"
     methods := [.literal, .systematic]
     conclusion := "行政机关将查封、扣押的财物或者划拨的存款、汇款以及拍卖和依法处理所得的款项，截留、私分或者变相私分的，由财政部门或者有关部门予以追缴；对直接负责的主管人员和其他直接责任人员依法给予记大过、降级、撤职或者开除的处分"
     scopeNote := "「行政机关将查封、扣押的财物或者划拨的存款、汇款以及拍卖和依法处理所得的款项，截留、私分或者变相私分的，由财政部门或者有关部门予以追缴；对直接负责的主管人员和其他直接责任人员依法给予记大过、降级、撤职或者开除的处分」为责任规范，以截留、私分或者变相私分三类行为作 established 主导择一析取的失败关闭门控，触发予以追缴与依法给予法定处分两项并列合取、由 negated 主导；记大过、降级、撤职或者开除的处分档次为法条列举的开放范围由外部核定、不建有限枚举或臆断唯一档次，追缴主体为财政部门或者有关部门的择一由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关将查封、扣押的财物或者划拨的存款、汇款以及拍卖和依法处理所得的款项，截留、私分或者变相私分的", "由财政部门或者有关部门予以追缴", "依法给予记大过、降级、撤职或者开除的处分"] },
   fun interceptedSeizedPropertyOrProceeds privatelyDividedSeizedPropertyOrProceeds disguisedPrivateDivision financeDepartmentShallRecover shallReceiveStatutoryDisciplinarySanction => if ((interceptedSeizedPropertyOrProceeds).or (privatelyDividedSeizedPropertyOrProceeds)).or (disguisedPrivateDivision) = .established then (financeDepartmentShallRecover).and (shallReceiveStatutoryDisciplinarySanction) else .undetermined⟩

/-- 行政机关工作人员利用职务上的便利，将查封、扣押的场所、设施或者财物据为己有的，由上级行政机关或者有关部门责令改正，依法给予记大过、降级、撤职或者开除的处分 -/
@[legal_model] def art63AppropriationOfSeizedPropertyByStaff : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 63) "2"
       "行政机关工作人员利用职务上的便利，将查封、扣押的场所、设施或者财物据为己有的，由上级行政机关或者有关部门责令改正，依法给予记大过、降级、撤职或者开除的处分。"
     methods := [.literal, .systematic]
     conclusion := "行政机关工作人员利用职务上的便利，将查封、扣押的场所、设施或者财物据为己有的，由上级行政机关或者有关部门责令改正，依法给予记大过、降级、撤职或者开除的处分"
     scopeNote := "「行政机关工作人员利用职务上的便利，将查封、扣押的场所、设施或者财物据为己有的，由上级行政机关或者有关部门责令改正，依法给予记大过、降级、撤职或者开除的处分」为与第1款分列的独立责任规范，以利用职务上的便利与将查封、扣押的场所、设施或者财物据为己有两项合取作失败关闭门控，触发责令改正与法定处分两项并列合取、由 negated 主导；处分档次为开放范围由外部核定，与第1款按主体和行为分列、不互推，不外推为刑事责任的认定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关工作人员利用职务上的便利", "将查封、扣押的场所、设施或者财物据为己有的", "由上级行政机关或者有关部门责令改正", "依法给予记大过、降级、撤职或者开除的处分"] },
   fun staffUsesOfficialPosition appropriatesSeizedPremisesFacilitiesOrProperty higherAgencyOrDepartmentShallOrderCorrection shallReceiveStatutoryDisciplinarySanction => if (staffUsesOfficialPosition).and (appropriatesSeizedPremisesFacilitiesOrProperty) = .established then (higherAgencyOrDepartmentShallOrderCorrection).and (shallReceiveStatutoryDisciplinarySanction) else .undetermined⟩

/-- 行政机关及其工作人员利用行政强制权为单位或者个人谋取利益的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分 -/
@[legal_model] def art64SanctionForSeekingGainByCoercionPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 64) "1"
       "行政机关及其工作人员利用行政强制权为单位或者个人谋取利益的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "行政机关及其工作人员利用行政强制权为单位或者个人谋取利益的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分"
     scopeNote := "「行政机关及其工作人员利用行政强制权为单位或者个人谋取利益的，由上级行政机关或者有关部门责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分」为责任规范，以利用行政强制权为单位或者个人谋取利益为必要条失败关闭门控，触发责令改正与依法给予处分两项并列合取、由 negated 主导；谋取利益的认定为开放概念由外部核定，与第7条不得利用行政强制权谋取利益的禁止规范按行为与责任分列、不互推，不外推为罚款或刑事责任。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关及其工作人员利用行政强制权为单位或者个人谋取利益的", "由上级行政机关或者有关部门责令改正", "对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual higherAgencyOrDepartmentShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw => if agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual = .established then (higherAgencyOrDepartmentShallOrderCorrection).and (responsiblePersonsShallBeSanctionedAccordingToLaw) else .undetermined⟩

/-- 违反本法规定，金融机构有下列行为之一的，由金融业监督管理机构责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分 -/
@[legal_model] def art65FinancialInstitutionViolationsSanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 65) "1"
       "违反本法规定，金融机构有下列行为之一的，由金融业监督管理机构责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分："
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，金融机构有下列行为之一的，由金融业监督管理机构责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分"
     scopeNote := "「违反本法规定，金融机构有下列行为之一的，由金融业监督管理机构责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分」为责任规范，以法定列举行为之一成立为必要条失败关闭门控，触发由金融业监督管理机构责令改正与依法给予处分两项并列合取、由 negated 主导；镜像引文止于引导句冒号，第（一）在冻结前向当事人泄露信息至第（四）未及时解除冻结存款、汇款的四类列举项在逐条语料与 externalFacts 披露、不虚构，列举作开放列举由外部核定、不建有限枚举，第65条与第66条按行为主体和违法类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定，金融机构有下列行为之一的", "由金融业监督管理机构责令改正", "对直接负责的主管人员和其他直接责任人员依法给予处分", "第65条四类列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun financialInstitutionCommitsOneOfStatutoryEnumeratedViolations financialRegulatorShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw => if financialInstitutionCommitsOneOfStatutoryEnumeratedViolations = .established then (financialRegulatorShallOrderCorrection).and (responsiblePersonsShallBeSanctionedAccordingToLaw) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 违反本法规定，金融机构将款项划入国库或者财政专户以外的其他账户的，由金融业监督管理机构责令改正，并处以违法划拨款项二倍的罚款；对直接负责的主管人员和其他直接责任人员依法给予处分 -/
@[legal_model] def art66WrongAccountTransferDoubleFineAndSanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 66) "1"
       "违反本法规定，金融机构将款项划入国库或者财政专户以外的其他账户的，由金融业监督管理机构责令改正，并处以违法划拨款项二倍的罚款；对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，金融机构将款项划入国库或者财政专户以外的其他账户的，由金融业监督管理机构责令改正，并处以违法划拨款项二倍的罚款；对直接负责的主管人员和其他直接责任人员依法给予处分"
     scopeNote := "「违反本法规定，金融机构将款项划入国库或者财政专户以外的其他账户的，由金融业监督管理机构责令改正，并处以违法划拨款项二倍的罚款；对直接负责的主管人员和其他直接责任人员依法给予处分」为责任规范，以金融机构将款项划入国库或者财政专户以外的其他账户为必要条失败关闭门控，触发责令改正、处以二倍罚款与依法给予处分三项并列合取、由 negated 主导；二倍为法定倍数、违法划拨款项金额为金额数值，均由外部核定并衔接 CnLaw.Kernel.TimePeriod 与本法的期间口径，本模型不折算具体金额、不臆造罚款上限，与第66条第2款按主体分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定，金融机构将款项划入国库或者财政专户以外的其他账户的", "由金融业监督管理机构责令改正", "并处以违法划拨款项二倍的罚款", "对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun financialInstitutionTransfersFundsIntoOtherAccount regulatorShallOrderCorrection shallImposeFineTwiceTheUnlawfullyTransferredAmount responsiblePersonsShallBeSanctionedAccordingToLaw => if financialInstitutionTransfersFundsIntoOtherAccount = .established then ((regulatorShallOrderCorrection).and (shallImposeFineTwiceTheUnlawfullyTransferredAmount)).and (responsiblePersonsShallBeSanctionedAccordingToLaw) else .undetermined⟩

/-- 违反本法规定，行政机关、人民法院指令金融机构将款项划入国库或者财政专户以外的其他账户的，对直接负责的主管人员和其他直接责任人员依法给予处分 -/
@[legal_model] def art66InstructionToWrongAccountSanction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 66) "2"
       "违反本法规定，行政机关、人民法院指令金融机构将款项划入国库或者财政专户以外的其他账户的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，行政机关、人民法院指令金融机构将款项划入国库或者财政专户以外的其他账户的，对直接负责的主管人员和其他直接责任人员依法给予处分"
     scopeNote := "「违反本法规定，行政机关、人民法院指令金融机构将款项划入国库或者财政专户以外的其他账户的，对直接负责的主管人员和其他直接责任人员依法给予处分」为与第1款分列的独立责任规范，以行政机关、人民法院指令金融机构将款项划入国库或者财政专户以外的其他账户为必要条失败关闭门控，触发依法给予处分；本款未设责令改正与二倍罚款，不把第1款的罚款与责令改正外推至指令主体，责任人员认定与处分种类为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定，行政机关、人民法院指令金融机构将款项划入国库或者财政专户以外的其他账户的", "对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount responsiblePersonsShallBeSanctionedAccordingToLaw => if agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount = .established then responsiblePersonsShallBeSanctionedAccordingToLaw else .undetermined⟩

/-- 人民法院及其工作人员在强制执行中有违法行为或者扩大强制执行范围的，对直接负责的主管人员和其他直接责任人员依法给予处分 -/
@[legal_model] def art67CourtIllegalEnforcementOrExpandedScopeSanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 67) "1"
       "人民法院及其工作人员在强制执行中有违法行为或者扩大强制执行范围的，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "人民法院及其工作人员在强制执行中有违法行为或者扩大强制执行范围的，对直接负责的主管人员和其他直接责任人员依法给予处分"
     scopeNote := "「人民法院及其工作人员在强制执行中有违法行为或者扩大强制执行范围的，对直接负责的主管人员和其他直接责任人员依法给予处分」为责任规范，以强制执行中有违法行为或者扩大强制执行范围作 established 主导择一析取的失败关闭门控，触发依法给予处分；违法行为的认定与扩大范围的边界为开放概念由外部核定，不臆断两项互斥或穷尽，不外推为赔偿责任或刑事责任的认定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["人民法院及其工作人员在强制执行中有违法行为", "或者扩大强制执行范围的", "对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun courtOrStaffCommitsIllegalActInEnforcement courtExpandsEnforcementScope responsiblePersonsShallBeSanctionedAccordingToLaw => if (courtOrStaffCommitsIllegalActInEnforcement).or (courtExpandsEnforcementScope) = .established then responsiblePersonsShallBeSanctionedAccordingToLaw else .undetermined⟩

/-- 违反本法规定，给公民、法人或者其他组织造成损失的，依法给予赔偿 -/
@[legal_model] def art68CompensationForLoss : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 68) "1"
       "违反本法规定，给公民、法人或者其他组织造成损失的，依法给予赔偿。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，给公民、法人或者其他组织造成损失的，依法给予赔偿"
     scopeNote := "「违反本法规定，给公民、法人或者其他组织造成损失的，依法给予赔偿」为责任规范，以违反本法规定且造成损失为必要条失败关闭门控，触发依法给予赔偿；损失范围、赔偿标准与程序为转致与开放概念由外部核定，不外推为国家赔偿责任的构成认定，与第2款刑事责任按后果分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定，给公民、法人或者其他组织造成损失的", "依法给予赔偿"] },
   fun violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation shallCompensateAccordingToLaw => if violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation = .established then shallCompensateAccordingToLaw else .undetermined⟩

/-- 违反本法规定，构成犯罪的，依法追究刑事责任 -/
@[legal_model] def art68CriminalLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 68) "2"
       "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，构成犯罪的，依法追究刑事责任"
     scopeNote := "「违反本法规定，构成犯罪的，依法追究刑事责任」为转致性责任规范，以构成犯罪为必要条失败关闭门控，触发依法追究刑事责任；犯罪构成、罪名与追诉程序为外部核定与转致，本模型不臆断罪刑内容，不与第1款赔偿义务互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定，构成犯罪的", "依法追究刑事责任"] },
   fun violationOfThisLawConstitutesCrime shallInvestigateCriminalLiabilityAccordingToLaw => if violationOfThisLawConstitutesCrime = .established then shallInvestigateCriminalLiabilityAccordingToLaw else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按月/按倍数起算的期限或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、月数与倍数不作定性判断也不折算为月年近似或具体金额
/-- 本法中十日以内期限的规定是指工作日，不含法定节假日 -/
@[legal_model] def art69WorkingDayDefinitionForShortPeriods : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 69) "1"
       "本法中十日以内期限的规定是指工作日，不含法定节假日。"
     methods := [.literal, .systematic]
     conclusion := "本法中十日以内期限的规定是指工作日，不含法定节假日"
     scopeNote := "「本法中十日以内期限的规定是指工作日，不含法定节假日」为期限计算口径的定义性规范，以本法中十日以内期限的规定为必要条失败关闭门控，触发期限指工作日与不含法定节假日两项并列合取、由 negated 主导；「不含」为定义排除，不以 .not 倒置含义，十日的范围、工作日与法定节假日的认定为开放概念由外部核定并衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，不以裸 Nat 表达日期，不臆造超过十日期限的计算口径。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["本法中十日以内期限的规定", "是指工作日", "不含法定节假日"] },
   fun periodOfTenDaysOrLessUnderThisLaw periodMeansWorkingDays statutoryHolidaysExcluded => if periodOfTenDaysOrLessUnderThisLaw = .established then (periodMeansWorkingDays).and (statutoryHolidaysExcluded) else .undetermined⟩

/-- 法律、行政法规授权的具有管理公共事务职能的组织在法定授权范围内，以自己的名义实施行政强制，适用本法有关行政机关的规定 -/
@[legal_model] def art70AuthorisedOrganisationApplicationOfAgencyProvisions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 70) "1"
       "法律、行政法规授权的具有管理公共事务职能的组织在法定授权范围内，以自己的名义实施行政强制，适用本法有关行政机关的规定。"
     methods := [.literal, .systematic]
     conclusion := "法律、行政法规授权的具有管理公共事务职能的组织在法定授权范围内，以自己的名义实施行政强制，适用本法有关行政机关的规定"
     scopeNote := "「法律、行政法规授权的具有管理公共事务职能的组织在法定授权范围内，以自己的名义实施行政强制，适用本法有关行政机关的规定」为转致性适用规范，以法律、行政法规授权、具有管理公共事务职能、在法定授权范围内与以自己的名义实施行政强制四项合取作失败关闭门控，触发适用本法有关行政机关的规定；授权依据、公共事务职能与法定授权范围为转致与开放概念由外部核定，不臆造具体组织清单或授权内容，不外推为组织取得行政机关地位。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律、行政法规授权的具有管理公共事务职能的组织", "在法定授权范围内", "以自己的名义实施行政强制", "适用本法有关行政机关的规定"] },
   fun organisationAuthorisedByLawsOrAdministrativeRegulations hasPublicAffairsManagementFunction withinStatutoryAuthorisationScope implementsCoercionInItsOwnName provisionsOnAdministrativeAgenciesApply => if ((organisationAuthorisedByLawsOrAdministrativeRegulations).and (hasPublicAffairsManagementFunction)).and ((withinStatutoryAuthorisationScope).and (implementsCoercionInItsOwnName)) = .established then provisionsOnAdministrativeAgenciesApply else .undetermined⟩

theorem art52_immediate_substitute_performance_authorisation_states :
    art52ImmediateSubstitutePerformanceAuthorisation.expected .established .established .established = .established ∧
    art52ImmediateSubstitutePerformanceAuthorisation.expected .established .established .negated = .negated ∧
    art52ImmediateSubstitutePerformanceAuthorisation.expected .established .established .undetermined = .undetermined := by decide

theorem art52_immediate_substitute_performance_authorisation_established_iff (urgentClearanceOfObstaclesOrPollutantsNeeded : FactStatus) (partyCannotClear : FactStatus) (mayDecideImmediateSubstitutePerformance : FactStatus) :
    art52ImmediateSubstitutePerformanceAuthorisation.expected urgentClearanceOfObstaclesOrPollutantsNeeded partyCannotClear mayDecideImmediateSubstitutePerformance = .established ↔ ((urgentClearanceOfObstaclesOrPollutantsNeeded = .established ∧ partyCannotClear = .established) ∧ mayDecideImmediateSubstitutePerformance = .established) := by
  cases urgentClearanceOfObstaclesOrPollutantsNeeded <;> cases partyCannotClear <;> cases mayDecideImmediateSubstitutePerformance <;> decide

theorem art52_immediate_substitute_performance_authorisation_negated_iff (urgentClearanceOfObstaclesOrPollutantsNeeded : FactStatus) (partyCannotClear : FactStatus) (mayDecideImmediateSubstitutePerformance : FactStatus) :
    art52ImmediateSubstitutePerformanceAuthorisation.expected urgentClearanceOfObstaclesOrPollutantsNeeded partyCannotClear mayDecideImmediateSubstitutePerformance = .negated ↔ ((urgentClearanceOfObstaclesOrPollutantsNeeded = .established ∧ partyCannotClear = .established) ∧ mayDecideImmediateSubstitutePerformance = .negated) := by
  cases urgentClearanceOfObstaclesOrPollutantsNeeded <;> cases partyCannotClear <;> cases mayDecideImmediateSubstitutePerformance <;> decide

theorem art52_immediate_substitute_performance_authorisation_gate_undetermined_witness :
    art52ImmediateSubstitutePerformanceAuthorisation.expected .established .undetermined .established = .undetermined ∧
    art52ImmediateSubstitutePerformanceAuthorisation.expected .undetermined .established .established = .undetermined ∧
    art52ImmediateSubstitutePerformanceAuthorisation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art52_immediate_substitute_performance_authorisation_provision_article : art52ImmediateSubstitutePerformanceAuthorisation.provision.article = .ordinary 52 := by decide

theorem art52_absent_party_notification_and_handling_duty_states :
    art52AbsentPartyNotificationAndHandlingDuty.expected .established .established .established = .established ∧
    art52AbsentPartyNotificationAndHandlingDuty.expected .established .established .negated = .negated ∧
    art52AbsentPartyNotificationAndHandlingDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art52_absent_party_notification_and_handling_duty_established_iff (partyAbsent : FactStatus) (shallImmediatelyNotifyPartyAfterwards : FactStatus) (shallHandleAccordingToLaw : FactStatus) :
    art52AbsentPartyNotificationAndHandlingDuty.expected partyAbsent shallImmediatelyNotifyPartyAfterwards shallHandleAccordingToLaw = .established ↔ (partyAbsent = .established ∧ (shallImmediatelyNotifyPartyAfterwards = .established ∧ shallHandleAccordingToLaw = .established)) := by
  cases partyAbsent <;> cases shallImmediatelyNotifyPartyAfterwards <;> cases shallHandleAccordingToLaw <;> decide

theorem art52_absent_party_notification_and_handling_duty_negated_iff (partyAbsent : FactStatus) (shallImmediatelyNotifyPartyAfterwards : FactStatus) (shallHandleAccordingToLaw : FactStatus) :
    art52AbsentPartyNotificationAndHandlingDuty.expected partyAbsent shallImmediatelyNotifyPartyAfterwards shallHandleAccordingToLaw = .negated ↔ (partyAbsent = .established ∧ (shallImmediatelyNotifyPartyAfterwards = .negated ∨ shallHandleAccordingToLaw = .negated)) := by
  cases partyAbsent <;> cases shallImmediatelyNotifyPartyAfterwards <;> cases shallHandleAccordingToLaw <;> decide

theorem art52_absent_party_notification_and_handling_duty_gate_undetermined_witness :
    art52AbsentPartyNotificationAndHandlingDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art52_absent_party_notification_and_handling_duty_provision_article : art52AbsentPartyNotificationAndHandlingDuty.provision.article = .ordinary 52 := by decide

theorem art53_court_enforcement_application_within_three_months_states :
    art53CourtEnforcementApplicationWithinThreeMonths.expected .established .established .established .established = .established ∧
    art53CourtEnforcementApplicationWithinThreeMonths.expected .established .established .established .negated = .negated ∧
    art53CourtEnforcementApplicationWithinThreeMonths.expected .established .established .established .undetermined = .undetermined := by decide

theorem art53_court_enforcement_application_within_three_months_established_iff (noReconsiderationOrLitigationWithinStatutoryPeriod : FactStatus) (doesNotPerformAdministrativeDecision : FactStatus) (agencyLacksAdministrativeEnforcementPower : FactStatus) (mayApplyToCourtWithinThreeMonths : FactStatus) :
    art53CourtEnforcementApplicationWithinThreeMonths.expected noReconsiderationOrLitigationWithinStatutoryPeriod doesNotPerformAdministrativeDecision agencyLacksAdministrativeEnforcementPower mayApplyToCourtWithinThreeMonths = .established ↔ (((noReconsiderationOrLitigationWithinStatutoryPeriod = .established ∧ doesNotPerformAdministrativeDecision = .established) ∧ agencyLacksAdministrativeEnforcementPower = .established) ∧ mayApplyToCourtWithinThreeMonths = .established) := by
  cases noReconsiderationOrLitigationWithinStatutoryPeriod <;> cases doesNotPerformAdministrativeDecision <;> cases agencyLacksAdministrativeEnforcementPower <;> cases mayApplyToCourtWithinThreeMonths <;> decide

theorem art53_court_enforcement_application_within_three_months_gate_undetermined_witness :
    art53CourtEnforcementApplicationWithinThreeMonths.expected .established .established .undetermined .established = .undetermined ∧
    art53CourtEnforcementApplicationWithinThreeMonths.expected .established .undetermined .established .established = .undetermined ∧
    art53CourtEnforcementApplicationWithinThreeMonths.expected .undetermined .established .established .established = .undetermined ∧
    art53CourtEnforcementApplicationWithinThreeMonths.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art53_court_enforcement_application_within_three_months_provision_article : art53CourtEnforcementApplicationWithinThreeMonths.provision.article = .ordinary 53 := by decide

theorem art54_duty_to_urge_performance_before_application_states :
    art54DutyToUrgePerformanceBeforeApplication.expected .established .established = .established ∧
    art54DutyToUrgePerformanceBeforeApplication.expected .established .negated = .negated ∧
    art54DutyToUrgePerformanceBeforeApplication.expected .established .undetermined = .undetermined := by decide

theorem art54_duty_to_urge_performance_before_application_established_iff (agencyAppliesToCourtForEnforcement : FactStatus) (shallUrgePartyToPerformObligations : FactStatus) :
    art54DutyToUrgePerformanceBeforeApplication.expected agencyAppliesToCourtForEnforcement shallUrgePartyToPerformObligations = .established ↔ (agencyAppliesToCourtForEnforcement = .established ∧ shallUrgePartyToPerformObligations = .established) := by
  cases agencyAppliesToCourtForEnforcement <;> cases shallUrgePartyToPerformObligations <;> decide

theorem art54_duty_to_urge_performance_before_application_negated_iff (agencyAppliesToCourtForEnforcement : FactStatus) (shallUrgePartyToPerformObligations : FactStatus) :
    art54DutyToUrgePerformanceBeforeApplication.expected agencyAppliesToCourtForEnforcement shallUrgePartyToPerformObligations = .negated ↔ (agencyAppliesToCourtForEnforcement = .established ∧ shallUrgePartyToPerformObligations = .negated) := by
  cases agencyAppliesToCourtForEnforcement <;> cases shallUrgePartyToPerformObligations <;> decide

theorem art54_duty_to_urge_performance_before_application_gate_undetermined_witness :
    art54DutyToUrgePerformanceBeforeApplication.expected .undetermined .established = .undetermined := by decide

theorem art54_duty_to_urge_performance_before_application_provision_article : art54DutyToUrgePerformanceBeforeApplication.provision.article = .ordinary 54 := by decide

theorem art54_application_after_urge_and_immovable_property_forum_states :
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .established .established).1 = .established ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .established .established).2 = .established ∧
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .negated .established .established).1 = .negated ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .negated .established .established).2 = .established ∧
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .undetermined .established .established).2 = .established ∧
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .established .undetermined).1 = .established ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art54_application_after_urge_and_immovable_property_forum_components_distinct :
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .established .negated).1 = .established ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art54_application_after_urge_and_immovable_property_forum_gate_undetermined_witness :
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .undetermined .established .established .established).2 = .established ∧
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .undetermined .established .established .established .established).2 = .established ∧
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .undetermined .undetermined .established .established .established).2 = .established ∧
    (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .undetermined .established).1 = .established ∧ (art54ApplicationAfterUrgeAndImmovablePropertyForum.expected .established .established .established .undetermined .established).2 = .undetermined := by decide

theorem art54_application_after_urge_and_immovable_property_forum_provision_article : art54ApplicationAfterUrgeAndImmovablePropertyForum.provision.article = .ordinary 54 := by decide

theorem art55_application_materials_duty_states :
    art55ApplicationMaterialsDuty.expected .established .established .established = .established ∧
    art55ApplicationMaterialsDuty.expected .established .established .negated = .negated ∧
    art55ApplicationMaterialsDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art55_application_materials_duty_established_iff (agencyAppliesToCourtForEnforcement : FactStatus) (shallProvideStatutoryApplicationMaterials : FactStatus) (otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally : FactStatus) :
    art55ApplicationMaterialsDuty.expected agencyAppliesToCourtForEnforcement shallProvideStatutoryApplicationMaterials otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally = .established ↔ (agencyAppliesToCourtForEnforcement = .established ∧ (shallProvideStatutoryApplicationMaterials = .established ∧ otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally = .established)) := by
  cases agencyAppliesToCourtForEnforcement <;> cases shallProvideStatutoryApplicationMaterials <;> cases otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally <;> decide

theorem art55_application_materials_duty_negated_iff (agencyAppliesToCourtForEnforcement : FactStatus) (shallProvideStatutoryApplicationMaterials : FactStatus) (otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally : FactStatus) :
    art55ApplicationMaterialsDuty.expected agencyAppliesToCourtForEnforcement shallProvideStatutoryApplicationMaterials otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally = .negated ↔ (agencyAppliesToCourtForEnforcement = .established ∧ (shallProvideStatutoryApplicationMaterials = .negated ∨ otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally = .negated)) := by
  cases agencyAppliesToCourtForEnforcement <;> cases shallProvideStatutoryApplicationMaterials <;> cases otherMaterialsPrescribedByLawsOrRegulationsDeterminedExternally <;> decide

theorem art55_application_materials_duty_gate_undetermined_witness :
    art55ApplicationMaterialsDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art55_application_materials_duty_provision_article : art55ApplicationMaterialsDuty.provision.article = .ordinary 55 := by decide

theorem art55_application_signature_seal_and_date_duty_states :
    art55ApplicationSignatureSealAndDateDuty.expected .established .established .established .established = .established ∧
    art55ApplicationSignatureSealAndDateDuty.expected .established .established .established .negated = .negated ∧
    art55ApplicationSignatureSealAndDateDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art55_application_signature_seal_and_date_duty_established_iff (enforcementApplicationInWriting : FactStatus) (shallBeSignedByAgencyHead : FactStatus) (shallBearAgencySeal : FactStatus) (shallStateDate : FactStatus) :
    art55ApplicationSignatureSealAndDateDuty.expected enforcementApplicationInWriting shallBeSignedByAgencyHead shallBearAgencySeal shallStateDate = .established ↔ (enforcementApplicationInWriting = .established ∧ ((shallBeSignedByAgencyHead = .established ∧ shallBearAgencySeal = .established) ∧ shallStateDate = .established)) := by
  cases enforcementApplicationInWriting <;> cases shallBeSignedByAgencyHead <;> cases shallBearAgencySeal <;> cases shallStateDate <;> decide

theorem art55_application_signature_seal_and_date_duty_gate_undetermined_witness :
    art55ApplicationSignatureSealAndDateDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art55_application_signature_seal_and_date_duty_provision_article : art55ApplicationSignatureSealAndDateDuty.provision.article = .ordinary 55 := by decide

theorem art56_court_acceptance_within_five_days_states :
    art56CourtAcceptanceWithinFiveDays.expected .established .established = .established ∧
    art56CourtAcceptanceWithinFiveDays.expected .established .negated = .negated ∧
    art56CourtAcceptanceWithinFiveDays.expected .established .undetermined = .undetermined := by decide

theorem art56_court_acceptance_within_five_days_established_iff (courtReceivesEnforcementApplication : FactStatus) (shallAcceptWithinFiveDays : FactStatus) :
    art56CourtAcceptanceWithinFiveDays.expected courtReceivesEnforcementApplication shallAcceptWithinFiveDays = .established ↔ (courtReceivesEnforcementApplication = .established ∧ shallAcceptWithinFiveDays = .established) := by
  cases courtReceivesEnforcementApplication <;> cases shallAcceptWithinFiveDays <;> decide

theorem art56_court_acceptance_within_five_days_negated_iff (courtReceivesEnforcementApplication : FactStatus) (shallAcceptWithinFiveDays : FactStatus) :
    art56CourtAcceptanceWithinFiveDays.expected courtReceivesEnforcementApplication shallAcceptWithinFiveDays = .negated ↔ (courtReceivesEnforcementApplication = .established ∧ shallAcceptWithinFiveDays = .negated) := by
  cases courtReceivesEnforcementApplication <;> cases shallAcceptWithinFiveDays <;> decide

theorem art56_court_acceptance_within_five_days_gate_undetermined_witness :
    art56CourtAcceptanceWithinFiveDays.expected .undetermined .established = .undetermined := by decide

theorem art56_court_acceptance_within_five_days_provision_article : art56CourtAcceptanceWithinFiveDays.provision.article = .ordinary 56 := by decide

theorem art56_objection_to_non_acceptance_ruling_states :
    art56ObjectionToNonAcceptanceRuling.expected .established .established .established = .established ∧
    art56ObjectionToNonAcceptanceRuling.expected .established .established .negated = .negated ∧
    art56ObjectionToNonAcceptanceRuling.expected .established .established .undetermined = .undetermined := by decide

theorem art56_objection_to_non_acceptance_ruling_established_iff (courtRulesNotToAccept : FactStatus) (agencyObjectsToRuling : FactStatus) (mayApplyToHigherCourtForReconsiderationWithinFifteenDays : FactStatus) :
    art56ObjectionToNonAcceptanceRuling.expected courtRulesNotToAccept agencyObjectsToRuling mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .established ↔ ((courtRulesNotToAccept = .established ∧ agencyObjectsToRuling = .established) ∧ mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .established) := by
  cases courtRulesNotToAccept <;> cases agencyObjectsToRuling <;> cases mayApplyToHigherCourtForReconsiderationWithinFifteenDays <;> decide

theorem art56_objection_to_non_acceptance_ruling_negated_iff (courtRulesNotToAccept : FactStatus) (agencyObjectsToRuling : FactStatus) (mayApplyToHigherCourtForReconsiderationWithinFifteenDays : FactStatus) :
    art56ObjectionToNonAcceptanceRuling.expected courtRulesNotToAccept agencyObjectsToRuling mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .negated ↔ ((courtRulesNotToAccept = .established ∧ agencyObjectsToRuling = .established) ∧ mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .negated) := by
  cases courtRulesNotToAccept <;> cases agencyObjectsToRuling <;> cases mayApplyToHigherCourtForReconsiderationWithinFifteenDays <;> decide

theorem art56_objection_to_non_acceptance_ruling_gate_undetermined_witness :
    art56ObjectionToNonAcceptanceRuling.expected .established .undetermined .established = .undetermined ∧
    art56ObjectionToNonAcceptanceRuling.expected .undetermined .established .established = .undetermined ∧
    art56ObjectionToNonAcceptanceRuling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art56_objection_to_non_acceptance_ruling_provision_article : art56ObjectionToNonAcceptanceRuling.provision.article = .ordinary 56 := by decide

theorem art56_higher_court_ruling_on_reconsideration_of_acceptance_states :
    art56HigherCourtRulingOnReconsiderationOfAcceptance.expected .established .established = .established ∧
    art56HigherCourtRulingOnReconsiderationOfAcceptance.expected .established .negated = .negated ∧
    art56HigherCourtRulingOnReconsiderationOfAcceptance.expected .established .undetermined = .undetermined := by decide

theorem art56_higher_court_ruling_on_reconsideration_of_acceptance_established_iff (higherCourtReceivesReconsiderationApplication : FactStatus) (shallRuleOnAcceptanceWithinFifteenDays : FactStatus) :
    art56HigherCourtRulingOnReconsiderationOfAcceptance.expected higherCourtReceivesReconsiderationApplication shallRuleOnAcceptanceWithinFifteenDays = .established ↔ (higherCourtReceivesReconsiderationApplication = .established ∧ shallRuleOnAcceptanceWithinFifteenDays = .established) := by
  cases higherCourtReceivesReconsiderationApplication <;> cases shallRuleOnAcceptanceWithinFifteenDays <;> decide

theorem art56_higher_court_ruling_on_reconsideration_of_acceptance_negated_iff (higherCourtReceivesReconsiderationApplication : FactStatus) (shallRuleOnAcceptanceWithinFifteenDays : FactStatus) :
    art56HigherCourtRulingOnReconsiderationOfAcceptance.expected higherCourtReceivesReconsiderationApplication shallRuleOnAcceptanceWithinFifteenDays = .negated ↔ (higherCourtReceivesReconsiderationApplication = .established ∧ shallRuleOnAcceptanceWithinFifteenDays = .negated) := by
  cases higherCourtReceivesReconsiderationApplication <;> cases shallRuleOnAcceptanceWithinFifteenDays <;> decide

theorem art56_higher_court_ruling_on_reconsideration_of_acceptance_gate_undetermined_witness :
    art56HigherCourtRulingOnReconsiderationOfAcceptance.expected .undetermined .established = .undetermined := by decide

theorem art56_higher_court_ruling_on_reconsideration_of_acceptance_provision_article : art56HigherCourtRulingOnReconsiderationOfAcceptance.provision.article = .ordinary 56 := by decide

theorem art57_written_review_and_execution_ruling_within_seven_days_states :
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .established .established .negated .established = .established ∧
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .established .established .negated .negated = .negated ∧
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .established .established .established .established = .undetermined ∧
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .established .established .established .undetermined = .undetermined := by decide

theorem art57_written_review_and_execution_ruling_within_seven_days_established_iff (conformsToArticle55 : FactStatus) (administrativeDecisionHasStatutoryEnforcementEffect : FactStatus) (fallsUnderArticle58Circumstances : FactStatus) (shallMakeExecutionRulingWithinSevenDays : FactStatus) :
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected conformsToArticle55 administrativeDecisionHasStatutoryEnforcementEffect fallsUnderArticle58Circumstances shallMakeExecutionRulingWithinSevenDays = .established ↔ (((conformsToArticle55 = .established ∧ administrativeDecisionHasStatutoryEnforcementEffect = .established) ∧ fallsUnderArticle58Circumstances = .negated) ∧ shallMakeExecutionRulingWithinSevenDays = .established) := by
  cases conformsToArticle55 <;> cases administrativeDecisionHasStatutoryEnforcementEffect <;> cases fallsUnderArticle58Circumstances <;> cases shallMakeExecutionRulingWithinSevenDays <;> decide

theorem art57_written_review_and_execution_ruling_within_seven_days_gate_undetermined_witness :
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .established .undetermined .established .established = .undetermined ∧
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .undetermined .established .established .established = .undetermined ∧
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .established .established .undetermined .established = .undetermined ∧
    art57WrittenReviewAndExecutionRulingWithinSevenDays.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art57_written_review_and_execution_ruling_within_seven_days_provision_article : art57WrittenReviewAndExecutionRulingWithinSevenDays.provision.article = .ordinary 57 := by decide

theorem art58_hearing_opinions_before_ruling_states :
    art58HearingOpinionsBeforeRuling.expected .established .established = .established ∧
    art58HearingOpinionsBeforeRuling.expected .established .negated = .negated ∧
    art58HearingOpinionsBeforeRuling.expected .established .undetermined = .undetermined := by decide

theorem art58_hearing_opinions_before_ruling_established_iff (courtFindsOneOfStatutoryCircumstances : FactStatus) (mayHearOpinionsOfExecuteeAndAgencyBeforeRuling : FactStatus) :
    art58HearingOpinionsBeforeRuling.expected courtFindsOneOfStatutoryCircumstances mayHearOpinionsOfExecuteeAndAgencyBeforeRuling = .established ↔ (courtFindsOneOfStatutoryCircumstances = .established ∧ mayHearOpinionsOfExecuteeAndAgencyBeforeRuling = .established) := by
  cases courtFindsOneOfStatutoryCircumstances <;> cases mayHearOpinionsOfExecuteeAndAgencyBeforeRuling <;> decide

theorem art58_hearing_opinions_before_ruling_negated_iff (courtFindsOneOfStatutoryCircumstances : FactStatus) (mayHearOpinionsOfExecuteeAndAgencyBeforeRuling : FactStatus) :
    art58HearingOpinionsBeforeRuling.expected courtFindsOneOfStatutoryCircumstances mayHearOpinionsOfExecuteeAndAgencyBeforeRuling = .negated ↔ (courtFindsOneOfStatutoryCircumstances = .established ∧ mayHearOpinionsOfExecuteeAndAgencyBeforeRuling = .negated) := by
  cases courtFindsOneOfStatutoryCircumstances <;> cases mayHearOpinionsOfExecuteeAndAgencyBeforeRuling <;> decide

theorem art58_hearing_opinions_before_ruling_gate_undetermined_witness :
    art58HearingOpinionsBeforeRuling.expected .undetermined .established = .undetermined := by decide

theorem art58_hearing_opinions_before_ruling_provision_article : art58HearingOpinionsBeforeRuling.provision.article = .ordinary 58 := by decide

theorem art58_ruling_on_execution_within_thirty_days_states :
    art58RulingOnExecutionWithinThirtyDays.expected .established .established = .established ∧
    art58RulingOnExecutionWithinThirtyDays.expected .established .negated = .negated ∧
    art58RulingOnExecutionWithinThirtyDays.expected .established .undetermined = .undetermined := by decide

theorem art58_ruling_on_execution_within_thirty_days_established_iff (courtAcceptsApplication : FactStatus) (shallRuleWhetherToExecuteWithinThirtyDays : FactStatus) :
    art58RulingOnExecutionWithinThirtyDays.expected courtAcceptsApplication shallRuleWhetherToExecuteWithinThirtyDays = .established ↔ (courtAcceptsApplication = .established ∧ shallRuleWhetherToExecuteWithinThirtyDays = .established) := by
  cases courtAcceptsApplication <;> cases shallRuleWhetherToExecuteWithinThirtyDays <;> decide

theorem art58_ruling_on_execution_within_thirty_days_negated_iff (courtAcceptsApplication : FactStatus) (shallRuleWhetherToExecuteWithinThirtyDays : FactStatus) :
    art58RulingOnExecutionWithinThirtyDays.expected courtAcceptsApplication shallRuleWhetherToExecuteWithinThirtyDays = .negated ↔ (courtAcceptsApplication = .established ∧ shallRuleWhetherToExecuteWithinThirtyDays = .negated) := by
  cases courtAcceptsApplication <;> cases shallRuleWhetherToExecuteWithinThirtyDays <;> decide

theorem art58_ruling_on_execution_within_thirty_days_gate_undetermined_witness :
    art58RulingOnExecutionWithinThirtyDays.expected .undetermined .established = .undetermined := by decide

theorem art58_ruling_on_execution_within_thirty_days_provision_article : art58RulingOnExecutionWithinThirtyDays.provision.article = .ordinary 58 := by decide

theorem art58_reasons_and_service_of_non_execution_ruling_states :
    art58ReasonsAndServiceOfNonExecutionRuling.expected .established .established .established = .established ∧
    art58ReasonsAndServiceOfNonExecutionRuling.expected .established .established .negated = .negated ∧
    art58ReasonsAndServiceOfNonExecutionRuling.expected .established .established .undetermined = .undetermined := by decide

theorem art58_reasons_and_service_of_non_execution_ruling_established_iff (courtRulesNotToExecute : FactStatus) (shallStateReasons : FactStatus) (shallServeRulingToAgencyWithinFiveDays : FactStatus) :
    art58ReasonsAndServiceOfNonExecutionRuling.expected courtRulesNotToExecute shallStateReasons shallServeRulingToAgencyWithinFiveDays = .established ↔ (courtRulesNotToExecute = .established ∧ (shallStateReasons = .established ∧ shallServeRulingToAgencyWithinFiveDays = .established)) := by
  cases courtRulesNotToExecute <;> cases shallStateReasons <;> cases shallServeRulingToAgencyWithinFiveDays <;> decide

theorem art58_reasons_and_service_of_non_execution_ruling_negated_iff (courtRulesNotToExecute : FactStatus) (shallStateReasons : FactStatus) (shallServeRulingToAgencyWithinFiveDays : FactStatus) :
    art58ReasonsAndServiceOfNonExecutionRuling.expected courtRulesNotToExecute shallStateReasons shallServeRulingToAgencyWithinFiveDays = .negated ↔ (courtRulesNotToExecute = .established ∧ (shallStateReasons = .negated ∨ shallServeRulingToAgencyWithinFiveDays = .negated)) := by
  cases courtRulesNotToExecute <;> cases shallStateReasons <;> cases shallServeRulingToAgencyWithinFiveDays <;> decide

theorem art58_reasons_and_service_of_non_execution_ruling_gate_undetermined_witness :
    art58ReasonsAndServiceOfNonExecutionRuling.expected .undetermined .established .established = .undetermined := by decide

theorem art58_reasons_and_service_of_non_execution_ruling_provision_article : art58ReasonsAndServiceOfNonExecutionRuling.provision.article = .ordinary 58 := by decide

theorem art58_objection_to_non_execution_ruling_states :
    art58ObjectionToNonExecutionRuling.expected .established .established .established = .established ∧
    art58ObjectionToNonExecutionRuling.expected .established .established .negated = .negated ∧
    art58ObjectionToNonExecutionRuling.expected .established .established .undetermined = .undetermined := by decide

theorem art58_objection_to_non_execution_ruling_established_iff (courtRulesNotToExecute : FactStatus) (agencyObjectsToRuling : FactStatus) (mayApplyToHigherCourtForReconsiderationWithinFifteenDays : FactStatus) :
    art58ObjectionToNonExecutionRuling.expected courtRulesNotToExecute agencyObjectsToRuling mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .established ↔ ((courtRulesNotToExecute = .established ∧ agencyObjectsToRuling = .established) ∧ mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .established) := by
  cases courtRulesNotToExecute <;> cases agencyObjectsToRuling <;> cases mayApplyToHigherCourtForReconsiderationWithinFifteenDays <;> decide

theorem art58_objection_to_non_execution_ruling_negated_iff (courtRulesNotToExecute : FactStatus) (agencyObjectsToRuling : FactStatus) (mayApplyToHigherCourtForReconsiderationWithinFifteenDays : FactStatus) :
    art58ObjectionToNonExecutionRuling.expected courtRulesNotToExecute agencyObjectsToRuling mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .negated ↔ ((courtRulesNotToExecute = .established ∧ agencyObjectsToRuling = .established) ∧ mayApplyToHigherCourtForReconsiderationWithinFifteenDays = .negated) := by
  cases courtRulesNotToExecute <;> cases agencyObjectsToRuling <;> cases mayApplyToHigherCourtForReconsiderationWithinFifteenDays <;> decide

theorem art58_objection_to_non_execution_ruling_gate_undetermined_witness :
    art58ObjectionToNonExecutionRuling.expected .established .undetermined .established = .undetermined ∧
    art58ObjectionToNonExecutionRuling.expected .undetermined .established .established = .undetermined ∧
    art58ObjectionToNonExecutionRuling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art58_objection_to_non_execution_ruling_provision_article : art58ObjectionToNonExecutionRuling.provision.article = .ordinary 58 := by decide

theorem art58_higher_court_ruling_on_reconsideration_of_execution_states :
    art58HigherCourtRulingOnReconsiderationOfExecution.expected .established .established = .established ∧
    art58HigherCourtRulingOnReconsiderationOfExecution.expected .established .negated = .negated ∧
    art58HigherCourtRulingOnReconsiderationOfExecution.expected .established .undetermined = .undetermined := by decide

theorem art58_higher_court_ruling_on_reconsideration_of_execution_established_iff (higherCourtReceivesReconsiderationApplication : FactStatus) (shallRuleWhetherToExecuteWithinThirtyDays : FactStatus) :
    art58HigherCourtRulingOnReconsiderationOfExecution.expected higherCourtReceivesReconsiderationApplication shallRuleWhetherToExecuteWithinThirtyDays = .established ↔ (higherCourtReceivesReconsiderationApplication = .established ∧ shallRuleWhetherToExecuteWithinThirtyDays = .established) := by
  cases higherCourtReceivesReconsiderationApplication <;> cases shallRuleWhetherToExecuteWithinThirtyDays <;> decide

theorem art58_higher_court_ruling_on_reconsideration_of_execution_negated_iff (higherCourtReceivesReconsiderationApplication : FactStatus) (shallRuleWhetherToExecuteWithinThirtyDays : FactStatus) :
    art58HigherCourtRulingOnReconsiderationOfExecution.expected higherCourtReceivesReconsiderationApplication shallRuleWhetherToExecuteWithinThirtyDays = .negated ↔ (higherCourtReceivesReconsiderationApplication = .established ∧ shallRuleWhetherToExecuteWithinThirtyDays = .negated) := by
  cases higherCourtReceivesReconsiderationApplication <;> cases shallRuleWhetherToExecuteWithinThirtyDays <;> decide

theorem art58_higher_court_ruling_on_reconsideration_of_execution_gate_undetermined_witness :
    art58HigherCourtRulingOnReconsiderationOfExecution.expected .undetermined .established = .undetermined := by decide

theorem art58_higher_court_ruling_on_reconsideration_of_execution_provision_article : art58HigherCourtRulingOnReconsiderationOfExecution.provision.article = .ordinary 58 := by decide

theorem art59_immediate_execution_application_in_emergency_states :
    art59ImmediateExecutionApplicationInEmergency.expected .established .established .established = .established ∧
    art59ImmediateExecutionApplicationInEmergency.expected .established .established .negated = .negated ∧
    art59ImmediateExecutionApplicationInEmergency.expected .established .established .undetermined = .undetermined := by decide

theorem art59_immediate_execution_application_in_emergency_established_iff (circumstancesUrgent : FactStatus) (toSafeguardPublicSafety : FactStatus) (mayApplyToCourtForImmediateExecution : FactStatus) :
    art59ImmediateExecutionApplicationInEmergency.expected circumstancesUrgent toSafeguardPublicSafety mayApplyToCourtForImmediateExecution = .established ↔ ((circumstancesUrgent = .established ∧ toSafeguardPublicSafety = .established) ∧ mayApplyToCourtForImmediateExecution = .established) := by
  cases circumstancesUrgent <;> cases toSafeguardPublicSafety <;> cases mayApplyToCourtForImmediateExecution <;> decide

theorem art59_immediate_execution_application_in_emergency_negated_iff (circumstancesUrgent : FactStatus) (toSafeguardPublicSafety : FactStatus) (mayApplyToCourtForImmediateExecution : FactStatus) :
    art59ImmediateExecutionApplicationInEmergency.expected circumstancesUrgent toSafeguardPublicSafety mayApplyToCourtForImmediateExecution = .negated ↔ ((circumstancesUrgent = .established ∧ toSafeguardPublicSafety = .established) ∧ mayApplyToCourtForImmediateExecution = .negated) := by
  cases circumstancesUrgent <;> cases toSafeguardPublicSafety <;> cases mayApplyToCourtForImmediateExecution <;> decide

theorem art59_immediate_execution_application_in_emergency_gate_undetermined_witness :
    art59ImmediateExecutionApplicationInEmergency.expected .undetermined .established .established = .undetermined ∧
    art59ImmediateExecutionApplicationInEmergency.expected .established .undetermined .established = .undetermined ∧
    art59ImmediateExecutionApplicationInEmergency.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art59_immediate_execution_application_in_emergency_provision_article : art59ImmediateExecutionApplicationInEmergency.provision.article = .ordinary 59 := by decide

theorem art59_execution_within_five_days_after_presidential_approval_states :
    art59ExecutionWithinFiveDaysAfterPresidentialApproval.expected .established .established = .established ∧
    art59ExecutionWithinFiveDaysAfterPresidentialApproval.expected .established .negated = .negated ∧
    art59ExecutionWithinFiveDaysAfterPresidentialApproval.expected .established .undetermined = .undetermined := by decide

theorem art59_execution_within_five_days_after_presidential_approval_established_iff (approvedByPresidentOfCourt : FactStatus) (shallExecuteWithinFiveDaysOfExecutionRuling : FactStatus) :
    art59ExecutionWithinFiveDaysAfterPresidentialApproval.expected approvedByPresidentOfCourt shallExecuteWithinFiveDaysOfExecutionRuling = .established ↔ (approvedByPresidentOfCourt = .established ∧ shallExecuteWithinFiveDaysOfExecutionRuling = .established) := by
  cases approvedByPresidentOfCourt <;> cases shallExecuteWithinFiveDaysOfExecutionRuling <;> decide

theorem art59_execution_within_five_days_after_presidential_approval_negated_iff (approvedByPresidentOfCourt : FactStatus) (shallExecuteWithinFiveDaysOfExecutionRuling : FactStatus) :
    art59ExecutionWithinFiveDaysAfterPresidentialApproval.expected approvedByPresidentOfCourt shallExecuteWithinFiveDaysOfExecutionRuling = .negated ↔ (approvedByPresidentOfCourt = .established ∧ shallExecuteWithinFiveDaysOfExecutionRuling = .negated) := by
  cases approvedByPresidentOfCourt <;> cases shallExecuteWithinFiveDaysOfExecutionRuling <;> decide

theorem art59_execution_within_five_days_after_presidential_approval_gate_undetermined_witness :
    art59ExecutionWithinFiveDaysAfterPresidentialApproval.expected .undetermined .established = .undetermined := by decide

theorem art59_execution_within_five_days_after_presidential_approval_provision_article : art59ExecutionWithinFiveDaysAfterPresidentialApproval.provision.article = .ordinary 59 := by decide

theorem art60_no_application_fee_and_cost_borne_by_executee_states :
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .established .established).1 = .established ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .established .established).2 = .established ∧
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .negated .established .established).1 = .negated ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .negated .established .established).2 = .established ∧
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .undetermined .established .established).1 = .undetermined ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .undetermined .established .established).2 = .established ∧
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .established .undetermined).1 = .established ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art60_no_application_fee_and_cost_borne_by_executee_components_distinct :
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .established .negated).1 = .established ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .established .negated).2 = .negated := by decide

theorem art60_no_application_fee_and_cost_borne_by_executee_gate_undetermined_witness :
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .undetermined .established .established .established).1 = .undetermined ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .undetermined .established .established .established).2 = .established ∧
    (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .undetermined .established).1 = .established ∧ (art60NoApplicationFeeAndCostBorneByExecutee.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art60_no_application_fee_and_cost_borne_by_executee_provision_article : art60NoApplicationFeeAndCostBorneByExecutee.provision.article = .ordinary 60 := by decide

theorem art60_deduction_of_costs_after_transfer_or_auction_states :
    art60DeductionOfCostsAfterTransferOrAuction.expected .established .established .established = .established ∧
    art60DeductionOfCostsAfterTransferOrAuction.expected .established .established .negated = .negated ∧
    art60DeductionOfCostsAfterTransferOrAuction.expected .established .established .undetermined = .undetermined := by decide

theorem art60_deduction_of_costs_after_transfer_or_auction_established_iff (courtEnforcesByTransferOrAuction : FactStatus) (enforcementCostsIncurred : FactStatus) (mayDeductCostsAfterTransferOrAuction : FactStatus) :
    art60DeductionOfCostsAfterTransferOrAuction.expected courtEnforcesByTransferOrAuction enforcementCostsIncurred mayDeductCostsAfterTransferOrAuction = .established ↔ ((courtEnforcesByTransferOrAuction = .established ∧ enforcementCostsIncurred = .established) ∧ mayDeductCostsAfterTransferOrAuction = .established) := by
  cases courtEnforcesByTransferOrAuction <;> cases enforcementCostsIncurred <;> cases mayDeductCostsAfterTransferOrAuction <;> decide

theorem art60_deduction_of_costs_after_transfer_or_auction_negated_iff (courtEnforcesByTransferOrAuction : FactStatus) (enforcementCostsIncurred : FactStatus) (mayDeductCostsAfterTransferOrAuction : FactStatus) :
    art60DeductionOfCostsAfterTransferOrAuction.expected courtEnforcesByTransferOrAuction enforcementCostsIncurred mayDeductCostsAfterTransferOrAuction = .negated ↔ ((courtEnforcesByTransferOrAuction = .established ∧ enforcementCostsIncurred = .established) ∧ mayDeductCostsAfterTransferOrAuction = .negated) := by
  cases courtEnforcesByTransferOrAuction <;> cases enforcementCostsIncurred <;> cases mayDeductCostsAfterTransferOrAuction <;> decide

theorem art60_deduction_of_costs_after_transfer_or_auction_gate_undetermined_witness :
    art60DeductionOfCostsAfterTransferOrAuction.expected .undetermined .established .established = .undetermined ∧
    art60DeductionOfCostsAfterTransferOrAuction.expected .established .undetermined .established = .undetermined ∧
    art60DeductionOfCostsAfterTransferOrAuction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art60_deduction_of_costs_after_transfer_or_auction_provision_article : art60DeductionOfCostsAfterTransferOrAuction.provision.article = .ordinary 60 := by decide

theorem art60_auction_entrusted_according_to_auction_law_states :
    art60AuctionEntrustedAccordingToAuctionLaw.expected .established .established = .established ∧
    art60AuctionEntrustedAccordingToAuctionLaw.expected .established .negated = .negated ∧
    art60AuctionEntrustedAccordingToAuctionLaw.expected .established .undetermined = .undetermined := by decide

theorem art60_auction_entrusted_according_to_auction_law_established_iff (lawfulAuctionOfProperty : FactStatus) (courtShallEntrustAuctionHouseAccordingToAuctionLaw : FactStatus) :
    art60AuctionEntrustedAccordingToAuctionLaw.expected lawfulAuctionOfProperty courtShallEntrustAuctionHouseAccordingToAuctionLaw = .established ↔ (lawfulAuctionOfProperty = .established ∧ courtShallEntrustAuctionHouseAccordingToAuctionLaw = .established) := by
  cases lawfulAuctionOfProperty <;> cases courtShallEntrustAuctionHouseAccordingToAuctionLaw <;> decide

theorem art60_auction_entrusted_according_to_auction_law_negated_iff (lawfulAuctionOfProperty : FactStatus) (courtShallEntrustAuctionHouseAccordingToAuctionLaw : FactStatus) :
    art60AuctionEntrustedAccordingToAuctionLaw.expected lawfulAuctionOfProperty courtShallEntrustAuctionHouseAccordingToAuctionLaw = .negated ↔ (lawfulAuctionOfProperty = .established ∧ courtShallEntrustAuctionHouseAccordingToAuctionLaw = .negated) := by
  cases lawfulAuctionOfProperty <;> cases courtShallEntrustAuctionHouseAccordingToAuctionLaw <;> decide

theorem art60_auction_entrusted_according_to_auction_law_gate_undetermined_witness :
    art60AuctionEntrustedAccordingToAuctionLaw.expected .undetermined .established = .undetermined := by decide

theorem art60_auction_entrusted_according_to_auction_law_provision_article : art60AuctionEntrustedAccordingToAuctionLaw.provision.article = .ordinary 60 := by decide

theorem art60_proceeds_to_treasury_and_no_interception_states :
    (art60ProceedsToTreasuryAndNoInterception.expected .established .established .established .established).1 = .established ∧ (art60ProceedsToTreasuryAndNoInterception.expected .established .established .established .established).2 = .established ∧
    (art60ProceedsToTreasuryAndNoInterception.expected .established .negated .negated .established).1 = .negated ∧ (art60ProceedsToTreasuryAndNoInterception.expected .established .negated .negated .established).2 = .established ∧
    (art60ProceedsToTreasuryAndNoInterception.expected .established .negated .undetermined .established).1 = .undetermined ∧ (art60ProceedsToTreasuryAndNoInterception.expected .established .negated .undetermined .established).2 = .established ∧
    (art60ProceedsToTreasuryAndNoInterception.expected .established .established .established .undetermined).1 = .established ∧ (art60ProceedsToTreasuryAndNoInterception.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art60_proceeds_to_treasury_and_no_interception_components_distinct :
    (art60ProceedsToTreasuryAndNoInterception.expected .established .established .established .negated).1 = .established ∧ (art60ProceedsToTreasuryAndNoInterception.expected .established .established .established .negated).2 = .negated := by decide

theorem art60_proceeds_to_treasury_and_no_interception_gate_undetermined_witness :
    (art60ProceedsToTreasuryAndNoInterception.expected .undetermined .established .established .established).1 = .undetermined ∧ (art60ProceedsToTreasuryAndNoInterception.expected .undetermined .established .established .established).2 = .undetermined := by decide

theorem art60_proceeds_to_treasury_and_no_interception_provision_article : art60ProceedsToTreasuryAndNoInterception.provision.article = .ordinary 60 := by decide

theorem art62_correction_and_sanction_for_enumerated_violations_states :
    art62CorrectionAndSanctionForEnumeratedViolations.expected .established .established .established = .established ∧
    art62CorrectionAndSanctionForEnumeratedViolations.expected .established .established .negated = .negated ∧
    art62CorrectionAndSanctionForEnumeratedViolations.expected .established .established .undetermined = .undetermined := by decide

theorem art62_correction_and_sanction_for_enumerated_violations_established_iff (agencyCommitsOneOfStatutoryEnumeratedViolations : FactStatus) (higherAgencyOrDepartmentShallOrderCorrection : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art62CorrectionAndSanctionForEnumeratedViolations.expected agencyCommitsOneOfStatutoryEnumeratedViolations higherAgencyOrDepartmentShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw = .established ↔ (agencyCommitsOneOfStatutoryEnumeratedViolations = .established ∧ (higherAgencyOrDepartmentShallOrderCorrection = .established ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .established)) := by
  cases agencyCommitsOneOfStatutoryEnumeratedViolations <;> cases higherAgencyOrDepartmentShallOrderCorrection <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art62_correction_and_sanction_for_enumerated_violations_negated_iff (agencyCommitsOneOfStatutoryEnumeratedViolations : FactStatus) (higherAgencyOrDepartmentShallOrderCorrection : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art62CorrectionAndSanctionForEnumeratedViolations.expected agencyCommitsOneOfStatutoryEnumeratedViolations higherAgencyOrDepartmentShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw = .negated ↔ (agencyCommitsOneOfStatutoryEnumeratedViolations = .established ∧ (higherAgencyOrDepartmentShallOrderCorrection = .negated ∨ responsiblePersonsShallBeSanctionedAccordingToLaw = .negated)) := by
  cases agencyCommitsOneOfStatutoryEnumeratedViolations <;> cases higherAgencyOrDepartmentShallOrderCorrection <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art62_correction_and_sanction_for_enumerated_violations_gate_undetermined_witness :
    art62CorrectionAndSanctionForEnumeratedViolations.expected .undetermined .established .established = .undetermined := by decide

theorem art62_correction_and_sanction_for_enumerated_violations_provision_article : art62CorrectionAndSanctionForEnumeratedViolations.provision.article = .ordinary 62 := by decide

theorem art63_recovery_and_sanction_for_interception_of_seized_property_states :
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .established .established .established .established .established = .established ∧
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .established .established .established .established .negated = .negated ∧
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art63_recovery_and_sanction_for_interception_of_seized_property_gate_undetermined_witness :
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .established .established .undetermined .established .established = .established ∧
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .undetermined .established .established .established .established = .established ∧
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .established .undetermined .established .established .established = .established ∧
    art63RecoveryAndSanctionForInterceptionOfSeizedProperty.expected .undetermined .undetermined .undetermined .established .established = .undetermined := by decide

theorem art63_recovery_and_sanction_for_interception_of_seized_property_provision_article : art63RecoveryAndSanctionForInterceptionOfSeizedProperty.provision.article = .ordinary 63 := by decide

theorem art63_appropriation_of_seized_property_by_staff_states :
    art63AppropriationOfSeizedPropertyByStaff.expected .established .established .established .established = .established ∧
    art63AppropriationOfSeizedPropertyByStaff.expected .established .established .established .negated = .negated ∧
    art63AppropriationOfSeizedPropertyByStaff.expected .established .established .established .undetermined = .undetermined := by decide

theorem art63_appropriation_of_seized_property_by_staff_established_iff (staffUsesOfficialPosition : FactStatus) (appropriatesSeizedPremisesFacilitiesOrProperty : FactStatus) (higherAgencyOrDepartmentShallOrderCorrection : FactStatus) (shallReceiveStatutoryDisciplinarySanction : FactStatus) :
    art63AppropriationOfSeizedPropertyByStaff.expected staffUsesOfficialPosition appropriatesSeizedPremisesFacilitiesOrProperty higherAgencyOrDepartmentShallOrderCorrection shallReceiveStatutoryDisciplinarySanction = .established ↔ ((staffUsesOfficialPosition = .established ∧ appropriatesSeizedPremisesFacilitiesOrProperty = .established) ∧ (higherAgencyOrDepartmentShallOrderCorrection = .established ∧ shallReceiveStatutoryDisciplinarySanction = .established)) := by
  cases staffUsesOfficialPosition <;> cases appropriatesSeizedPremisesFacilitiesOrProperty <;> cases higherAgencyOrDepartmentShallOrderCorrection <;> cases shallReceiveStatutoryDisciplinarySanction <;> decide

theorem art63_appropriation_of_seized_property_by_staff_gate_undetermined_witness :
    art63AppropriationOfSeizedPropertyByStaff.expected .established .undetermined .established .established = .undetermined ∧
    art63AppropriationOfSeizedPropertyByStaff.expected .undetermined .established .established .established = .undetermined ∧
    art63AppropriationOfSeizedPropertyByStaff.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art63_appropriation_of_seized_property_by_staff_provision_article : art63AppropriationOfSeizedPropertyByStaff.provision.article = .ordinary 63 := by decide

theorem art64_sanction_for_seeking_gain_by_coercion_power_states :
    art64SanctionForSeekingGainByCoercionPower.expected .established .established .established = .established ∧
    art64SanctionForSeekingGainByCoercionPower.expected .established .established .negated = .negated ∧
    art64SanctionForSeekingGainByCoercionPower.expected .established .established .undetermined = .undetermined := by decide

theorem art64_sanction_for_seeking_gain_by_coercion_power_established_iff (agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual : FactStatus) (higherAgencyOrDepartmentShallOrderCorrection : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art64SanctionForSeekingGainByCoercionPower.expected agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual higherAgencyOrDepartmentShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw = .established ↔ (agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual = .established ∧ (higherAgencyOrDepartmentShallOrderCorrection = .established ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .established)) := by
  cases agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual <;> cases higherAgencyOrDepartmentShallOrderCorrection <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art64_sanction_for_seeking_gain_by_coercion_power_negated_iff (agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual : FactStatus) (higherAgencyOrDepartmentShallOrderCorrection : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art64SanctionForSeekingGainByCoercionPower.expected agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual higherAgencyOrDepartmentShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw = .negated ↔ (agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual = .established ∧ (higherAgencyOrDepartmentShallOrderCorrection = .negated ∨ responsiblePersonsShallBeSanctionedAccordingToLaw = .negated)) := by
  cases agencyOrStaffUsesCoercionPowerForGainOfUnitOrIndividual <;> cases higherAgencyOrDepartmentShallOrderCorrection <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art64_sanction_for_seeking_gain_by_coercion_power_gate_undetermined_witness :
    art64SanctionForSeekingGainByCoercionPower.expected .undetermined .established .established = .undetermined := by decide

theorem art64_sanction_for_seeking_gain_by_coercion_power_provision_article : art64SanctionForSeekingGainByCoercionPower.provision.article = .ordinary 64 := by decide

theorem art65_financial_institution_violations_sanction_states :
    art65FinancialInstitutionViolationsSanction.expected .established .established .established = .established ∧
    art65FinancialInstitutionViolationsSanction.expected .established .established .negated = .negated ∧
    art65FinancialInstitutionViolationsSanction.expected .established .established .undetermined = .undetermined := by decide

theorem art65_financial_institution_violations_sanction_established_iff (financialInstitutionCommitsOneOfStatutoryEnumeratedViolations : FactStatus) (financialRegulatorShallOrderCorrection : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art65FinancialInstitutionViolationsSanction.expected financialInstitutionCommitsOneOfStatutoryEnumeratedViolations financialRegulatorShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw = .established ↔ (financialInstitutionCommitsOneOfStatutoryEnumeratedViolations = .established ∧ (financialRegulatorShallOrderCorrection = .established ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .established)) := by
  cases financialInstitutionCommitsOneOfStatutoryEnumeratedViolations <;> cases financialRegulatorShallOrderCorrection <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art65_financial_institution_violations_sanction_negated_iff (financialInstitutionCommitsOneOfStatutoryEnumeratedViolations : FactStatus) (financialRegulatorShallOrderCorrection : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art65FinancialInstitutionViolationsSanction.expected financialInstitutionCommitsOneOfStatutoryEnumeratedViolations financialRegulatorShallOrderCorrection responsiblePersonsShallBeSanctionedAccordingToLaw = .negated ↔ (financialInstitutionCommitsOneOfStatutoryEnumeratedViolations = .established ∧ (financialRegulatorShallOrderCorrection = .negated ∨ responsiblePersonsShallBeSanctionedAccordingToLaw = .negated)) := by
  cases financialInstitutionCommitsOneOfStatutoryEnumeratedViolations <;> cases financialRegulatorShallOrderCorrection <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art65_financial_institution_violations_sanction_gate_undetermined_witness :
    art65FinancialInstitutionViolationsSanction.expected .undetermined .established .established = .undetermined := by decide

theorem art65_financial_institution_violations_sanction_provision_article : art65FinancialInstitutionViolationsSanction.provision.article = .ordinary 65 := by decide

theorem art66_wrong_account_transfer_double_fine_and_sanction_states :
    art66WrongAccountTransferDoubleFineAndSanction.expected .established .established .established .established = .established ∧
    art66WrongAccountTransferDoubleFineAndSanction.expected .established .established .established .negated = .negated ∧
    art66WrongAccountTransferDoubleFineAndSanction.expected .established .established .established .undetermined = .undetermined := by decide

theorem art66_wrong_account_transfer_double_fine_and_sanction_established_iff (financialInstitutionTransfersFundsIntoOtherAccount : FactStatus) (regulatorShallOrderCorrection : FactStatus) (shallImposeFineTwiceTheUnlawfullyTransferredAmount : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art66WrongAccountTransferDoubleFineAndSanction.expected financialInstitutionTransfersFundsIntoOtherAccount regulatorShallOrderCorrection shallImposeFineTwiceTheUnlawfullyTransferredAmount responsiblePersonsShallBeSanctionedAccordingToLaw = .established ↔ (financialInstitutionTransfersFundsIntoOtherAccount = .established ∧ ((regulatorShallOrderCorrection = .established ∧ shallImposeFineTwiceTheUnlawfullyTransferredAmount = .established) ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .established)) := by
  cases financialInstitutionTransfersFundsIntoOtherAccount <;> cases regulatorShallOrderCorrection <;> cases shallImposeFineTwiceTheUnlawfullyTransferredAmount <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art66_wrong_account_transfer_double_fine_and_sanction_gate_undetermined_witness :
    art66WrongAccountTransferDoubleFineAndSanction.expected .undetermined .established .established .established = .undetermined := by decide

theorem art66_wrong_account_transfer_double_fine_and_sanction_provision_article : art66WrongAccountTransferDoubleFineAndSanction.provision.article = .ordinary 66 := by decide

theorem art66_instruction_to_wrong_account_sanction_states :
    art66InstructionToWrongAccountSanction.expected .established .established = .established ∧
    art66InstructionToWrongAccountSanction.expected .established .negated = .negated ∧
    art66InstructionToWrongAccountSanction.expected .established .undetermined = .undetermined := by decide

theorem art66_instruction_to_wrong_account_sanction_established_iff (agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art66InstructionToWrongAccountSanction.expected agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount responsiblePersonsShallBeSanctionedAccordingToLaw = .established ↔ (agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount = .established ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .established) := by
  cases agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art66_instruction_to_wrong_account_sanction_negated_iff (agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art66InstructionToWrongAccountSanction.expected agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount responsiblePersonsShallBeSanctionedAccordingToLaw = .negated ↔ (agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount = .established ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .negated) := by
  cases agencyOrCourtInstructsFinancialInstitutionToTransferIntoOtherAccount <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art66_instruction_to_wrong_account_sanction_gate_undetermined_witness :
    art66InstructionToWrongAccountSanction.expected .undetermined .established = .undetermined := by decide

theorem art66_instruction_to_wrong_account_sanction_provision_article : art66InstructionToWrongAccountSanction.provision.article = .ordinary 66 := by decide

theorem art67_court_illegal_enforcement_or_expanded_scope_sanction_states :
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected .established .established .established = .established ∧
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected .established .established .negated = .negated ∧
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected .established .established .undetermined = .undetermined := by decide

theorem art67_court_illegal_enforcement_or_expanded_scope_sanction_established_iff (courtOrStaffCommitsIllegalActInEnforcement : FactStatus) (courtExpandsEnforcementScope : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected courtOrStaffCommitsIllegalActInEnforcement courtExpandsEnforcementScope responsiblePersonsShallBeSanctionedAccordingToLaw = .established ↔ ((courtOrStaffCommitsIllegalActInEnforcement = .established ∨ courtExpandsEnforcementScope = .established) ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .established) := by
  cases courtOrStaffCommitsIllegalActInEnforcement <;> cases courtExpandsEnforcementScope <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art67_court_illegal_enforcement_or_expanded_scope_sanction_negated_iff (courtOrStaffCommitsIllegalActInEnforcement : FactStatus) (courtExpandsEnforcementScope : FactStatus) (responsiblePersonsShallBeSanctionedAccordingToLaw : FactStatus) :
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected courtOrStaffCommitsIllegalActInEnforcement courtExpandsEnforcementScope responsiblePersonsShallBeSanctionedAccordingToLaw = .negated ↔ ((courtOrStaffCommitsIllegalActInEnforcement = .established ∨ courtExpandsEnforcementScope = .established) ∧ responsiblePersonsShallBeSanctionedAccordingToLaw = .negated) := by
  cases courtOrStaffCommitsIllegalActInEnforcement <;> cases courtExpandsEnforcementScope <;> cases responsiblePersonsShallBeSanctionedAccordingToLaw <;> decide

theorem art67_court_illegal_enforcement_or_expanded_scope_sanction_gate_undetermined_witness :
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected .established .undetermined .established = .established ∧
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected .undetermined .established .established = .established ∧
    art67CourtIllegalEnforcementOrExpandedScopeSanction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art67_court_illegal_enforcement_or_expanded_scope_sanction_provision_article : art67CourtIllegalEnforcementOrExpandedScopeSanction.provision.article = .ordinary 67 := by decide

theorem art68_compensation_for_loss_states :
    art68CompensationForLoss.expected .established .established = .established ∧
    art68CompensationForLoss.expected .established .negated = .negated ∧
    art68CompensationForLoss.expected .established .undetermined = .undetermined := by decide

theorem art68_compensation_for_loss_established_iff (violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation : FactStatus) (shallCompensateAccordingToLaw : FactStatus) :
    art68CompensationForLoss.expected violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation shallCompensateAccordingToLaw = .established ↔ (violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation = .established ∧ shallCompensateAccordingToLaw = .established) := by
  cases violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation <;> cases shallCompensateAccordingToLaw <;> decide

theorem art68_compensation_for_loss_negated_iff (violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation : FactStatus) (shallCompensateAccordingToLaw : FactStatus) :
    art68CompensationForLoss.expected violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation shallCompensateAccordingToLaw = .negated ↔ (violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation = .established ∧ shallCompensateAccordingToLaw = .negated) := by
  cases violationOfThisLawCausesLossToCitizenLegalPersonOrOtherOrganisation <;> cases shallCompensateAccordingToLaw <;> decide

theorem art68_compensation_for_loss_gate_undetermined_witness :
    art68CompensationForLoss.expected .undetermined .established = .undetermined := by decide

theorem art68_compensation_for_loss_provision_article : art68CompensationForLoss.provision.article = .ordinary 68 := by decide

theorem art68_criminal_liability_states :
    art68CriminalLiability.expected .established .established = .established ∧
    art68CriminalLiability.expected .established .negated = .negated ∧
    art68CriminalLiability.expected .established .undetermined = .undetermined := by decide

theorem art68_criminal_liability_established_iff (violationOfThisLawConstitutesCrime : FactStatus) (shallInvestigateCriminalLiabilityAccordingToLaw : FactStatus) :
    art68CriminalLiability.expected violationOfThisLawConstitutesCrime shallInvestigateCriminalLiabilityAccordingToLaw = .established ↔ (violationOfThisLawConstitutesCrime = .established ∧ shallInvestigateCriminalLiabilityAccordingToLaw = .established) := by
  cases violationOfThisLawConstitutesCrime <;> cases shallInvestigateCriminalLiabilityAccordingToLaw <;> decide

theorem art68_criminal_liability_negated_iff (violationOfThisLawConstitutesCrime : FactStatus) (shallInvestigateCriminalLiabilityAccordingToLaw : FactStatus) :
    art68CriminalLiability.expected violationOfThisLawConstitutesCrime shallInvestigateCriminalLiabilityAccordingToLaw = .negated ↔ (violationOfThisLawConstitutesCrime = .established ∧ shallInvestigateCriminalLiabilityAccordingToLaw = .negated) := by
  cases violationOfThisLawConstitutesCrime <;> cases shallInvestigateCriminalLiabilityAccordingToLaw <;> decide

theorem art68_criminal_liability_gate_undetermined_witness :
    art68CriminalLiability.expected .undetermined .established = .undetermined := by decide

theorem art68_criminal_liability_provision_article : art68CriminalLiability.provision.article = .ordinary 68 := by decide

theorem art69_working_day_definition_for_short_periods_states :
    art69WorkingDayDefinitionForShortPeriods.expected .established .established .established = .established ∧
    art69WorkingDayDefinitionForShortPeriods.expected .established .established .negated = .negated ∧
    art69WorkingDayDefinitionForShortPeriods.expected .established .established .undetermined = .undetermined := by decide

theorem art69_working_day_definition_for_short_periods_established_iff (periodOfTenDaysOrLessUnderThisLaw : FactStatus) (periodMeansWorkingDays : FactStatus) (statutoryHolidaysExcluded : FactStatus) :
    art69WorkingDayDefinitionForShortPeriods.expected periodOfTenDaysOrLessUnderThisLaw periodMeansWorkingDays statutoryHolidaysExcluded = .established ↔ (periodOfTenDaysOrLessUnderThisLaw = .established ∧ (periodMeansWorkingDays = .established ∧ statutoryHolidaysExcluded = .established)) := by
  cases periodOfTenDaysOrLessUnderThisLaw <;> cases periodMeansWorkingDays <;> cases statutoryHolidaysExcluded <;> decide

theorem art69_working_day_definition_for_short_periods_negated_iff (periodOfTenDaysOrLessUnderThisLaw : FactStatus) (periodMeansWorkingDays : FactStatus) (statutoryHolidaysExcluded : FactStatus) :
    art69WorkingDayDefinitionForShortPeriods.expected periodOfTenDaysOrLessUnderThisLaw periodMeansWorkingDays statutoryHolidaysExcluded = .negated ↔ (periodOfTenDaysOrLessUnderThisLaw = .established ∧ (periodMeansWorkingDays = .negated ∨ statutoryHolidaysExcluded = .negated)) := by
  cases periodOfTenDaysOrLessUnderThisLaw <;> cases periodMeansWorkingDays <;> cases statutoryHolidaysExcluded <;> decide

theorem art69_working_day_definition_for_short_periods_gate_undetermined_witness :
    art69WorkingDayDefinitionForShortPeriods.expected .undetermined .established .established = .undetermined := by decide

theorem art69_working_day_definition_for_short_periods_provision_article : art69WorkingDayDefinitionForShortPeriods.provision.article = .ordinary 69 := by decide

theorem art70_authorised_organisation_application_of_agency_provisions_states :
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .established .established .established .established .established = .established ∧
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .established .established .established .established .negated = .negated ∧
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art70_authorised_organisation_application_of_agency_provisions_gate_undetermined_witness :
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .established .undetermined .established .established .established = .undetermined ∧
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .established .established .established .undetermined .established = .undetermined ∧
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .undetermined .established .established .established .established = .undetermined ∧
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .established .established .undetermined .established .established = .undetermined ∧
    art70AuthorisedOrganisationApplicationOfAgencyProvisions.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art70_authorised_organisation_application_of_agency_provisions_provision_article : art70AuthorisedOrganisationApplicationOfAgencyProvisions.provision.article = .ordinary 70 := by decide

end CnLaw.Semantics.Administrative.Enforcement.CourtEnforcementAndLiability
