import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政复议法》第55—69条 · 附带审查的处理与行政复议决定
2023-09-01 第十四届全国人民代表大会常务委员会第五次会议修订通过，2024-01-01 施行，共 7 章 90 条。
版别键取修订通过日 2023-09-01，与 corpus/national/cn_04_036/source.json
（edition 2023-09-01、effective 2024-01-01、kind consolidated_edition、
mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；1999 年通过、2009/2017 年修正的
旧版条号体系已被 2023 修订整体重排，本专题一律用 2023 修订版条号，旧版条号陷阱已排除。
官方法条全文（国家法律法规数据库 flk.npc.gov.cn 现行有效文本、中国人大网公布文本）与仓库固定镜像
CnLawNational.N.Administrative.S036（Part001/Part002，i_104—i_125 对应 s_55—s_69，
28 条目标逐字引文）及 corpus/national/cn_04_036/articles 逐条语料三方双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Reconsideration，覆盖第55—69条共15条：
简易程序转普通程序、规范性文件与依据附带审查的有权处理与无权转送、书面通知与答复、当面说明理由、
条款合法与违法的分别处理、接受转送后的回复、复议决定的作出程序与听证、咨询意见、普通程序与简易程序期限、
变更与禁止不利变更、撤销与责令重作及禁止同一行为、不撤销但确认违法、责令履行、确认无效、维持与驳回请求。
同法既有登记分片覆盖第20、21、30、39、41、48、54、70、73、74、78条，本专题区间与之零重叠；
在审专题仅主张第1—19条与第30、32条；已合并旧架构专题正文未见第55—69条条款主张。

第63条第1款、第64条第1款、第65条第1款与第2款的镜像引文止于引导句冒号，列举项文字在逐条语料、
externalFacts 与双语映射披露，不虚构镜像不存在的引文字句，也不把列举项建成有限枚举。
第63条第2款禁止不利变更、第64条第2款禁止同一行为与第62条、第64条第1款、第65条第1款的但书与
裁量授权均按二分量逐分量锁死，但书作独立门控或独立分量，不以 .not 倒置、不否定一般规则。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼三值表达：合取由 negated
主导、析取由 established 主导，未核实事实保持 undetermined。「可以」裁量授权与「应当」羁束义务
分列；禁止与排除性定义不以取反倒置含义，排除以失败关闭门控表达；法定例外与但书作独立门控、不否定一般规则；
授权、批准、受理、中止与必要条作失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；
开放列举与兜底由外部事实核定，不臆断穷尽；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
有权处理、认为必要、重大且明显违法情形、同一事实和理由、相同或者基本相同、五项维持认定、
受理前已履行等开放列举、开放概念与转致内容均由外部核定；
本模块不硬编码天数、金额或比例，不以裸 Nat 表达日期；期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核。

信源状态：官方现行全文 + 仓库固定镜像 CnLawNational.N.Administrative.S036 +
corpus/national/cn_04_036/articles 逐条语料三方双向逐字核定；法大大睿契法律检索工具在本轮
运行前探测未检出可用连接，故未使用；gov.cn/npc.gov.cn 旧公报链跳转首页时回退固定镜像与逐条
语料并在此披露；未使用任何案号识别工具认定案号真实性；仅引法定原文，未复制受版权保护的释义或评注。
-/

namespace CnLaw.Semantics.Administrative.Reconsideration.IncidentalReviewAndDecisions
open CnLaw CnLaw.Organization

/-- 适用简易程序审理的行政复议案件，行政复议机构认为不宜适用简易程序的，经行政复议机构的负责人批准，可以转为普通程序审理 -/
@[legal_model] def art55ConversionFromSummaryToOrdinaryProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 55) "1"
       "适用简易程序审理的行政复议案件，行政复议机构认为不宜适用简易程序的，经行政复议机构的负责人批准，可以转为普通程序审理。"
     methods := [.literal, .systematic]
     conclusion := "适用简易程序审理的行政复议案件，行政复议机构认为不宜适用简易程序的，经行政复议机构的负责人批准，可以转为普通程序审理"
     scopeNote := "「可以转为普通程序审理」为裁量授权而非羁束义务，以适用简易程序、复议机构认为不宜适用与经负责人批准三项合取作失败关闭门控；批准为必要条件，未获批准或待核时返回未定，不编码为「不得转换」或自动转换。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["适用简易程序审理的行政复议案件", "行政复议机构认为不宜适用简易程序", "经行政复议机构的负责人批准", "可以转为普通程序审理"] },
   fun caseUnderSummaryProcedure officeConsidersSummaryInappropriate approvedByOfficeHead mayConvertToOrdinaryProcedure => if ((caseUnderSummaryProcedure).and (officeConsidersSummaryInappropriate)).and (approvedByOfficeHead) = .established then mayConvertToOrdinaryProcedure else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 申请人依照本法第十三条的规定提出对有关规范性文件的附带审查申请，行政复议机关有权处理的，应当在三十日内依法处理 -/
@[legal_model] def art56AgencyWithAuthorityHandlesWithinThirtyDays : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 56) "1"
       "申请人依照本法第十三条的规定提出对有关规范性文件的附带审查申请，行政复议机关有权处理的，应当在三十日内依法处理；"
     methods := [.literal, .systematic]
     conclusion := "申请人依照本法第十三条的规定提出对有关规范性文件的附带审查申请，行政复议机关有权处理的，应当在三十日内依法处理"
     scopeNote := "「应当在三十日内依法处理」为羁束义务，以依照第13条提出附带审查申请与复议机关有权处理两项合取作失败关闭门控；有权处理与三十日期限起算为开放概念与期限数值由外部核定，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照本法第十三条的规定提出对有关规范性文件的附带审查申请", "行政复议机关有权处理", "应当在三十日内依法处理"] },
   fun incidentalReviewApplicationUnderArt13 agencyHasAuthorityToHandle shallHandleWithinThirtyDays => if (incidentalReviewApplicationUnderArt13).and (agencyHasAuthorityToHandle) = .established then shallHandleWithinThirtyDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 无权处理的，应当在七日内转送有权处理的行政机关依法处理 -/
@[legal_model] def art56AgencyWithoutAuthorityTransfersWithinSevenDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 56) "1"
       "无权处理的，应当在七日内转送有权处理的行政机关依法处理。"
     methods := [.literal, .systematic]
     conclusion := "无权处理的，应当在七日内转送有权处理的行政机关依法处理"
     scopeNote := "「无权处理的，应当在七日内转送」为羁束义务，以无权处理这一必要条失败关闭门控；转送去向为有权处理的行政机关，七日与「依法处理」为期限数值与转致由外部核定，不臆造受送机关清单，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["无权处理", "应当在七日内转送有权处理的行政机关依法处理"] },
   fun agencyHasNoAuthorityToHandle shallTransferWithinSevenDaysToCompetentAdminAgency => if agencyHasNoAuthorityToHandle = .established then shallTransferWithinSevenDaysToCompetentAdminAgency else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 行政复议机关在对被申请人作出的行政行为进行审查时，认为其依据不合法，本机关有权处理的，应当在三十日内依法处理 -/
@[legal_model] def art57AgencyWithAuthorityHandlesBasisWithinThirtyDays : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 57) "1"
       "行政复议机关在对被申请人作出的行政行为进行审查时，认为其依据不合法，本机关有权处理的，应当在三十日内依法处理；"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关在对被申请人作出的行政行为进行审查时，认为其依据不合法，本机关有权处理的，应当在三十日内依法处理"
     scopeNote := "第57条依职权审查依据不合法与第56条依申请附带审查分列：以审查被申请人行政行为、认为依据不合法、本机关有权处理三项合取作失败关闭门控，「应当在三十日内依法处理」为羁束义务；「依据」「不合法」为开放概念由外部核定，两条不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对被申请人作出的行政行为进行审查", "认为其依据不合法", "本机关有权处理", "应当在三十日内依法处理"] },
   fun reviewingAdministrativeActOfRespondent considersBasisUnlawful agencyHasAuthorityToHandle shallHandleWithinThirtyDays => if ((reviewingAdministrativeActOfRespondent).and (considersBasisUnlawful)).and (agencyHasAuthorityToHandle) = .established then shallHandleWithinThirtyDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 无权处理的，应当在七日内转送有权处理的国家机关依法处理 -/
@[legal_model] def art57AgencyWithoutAuthorityTransfersWithinSevenDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 57) "1"
       "无权处理的，应当在七日内转送有权处理的国家机关依法处理。"
     methods := [.literal, .systematic]
     conclusion := "无权处理的，应当在七日内转送有权处理的国家机关依法处理"
     scopeNote := "与第56条无权处理转送的分列规范：转送去向为有权处理的国家机关而非行政机关，主体差异忠实保留；无权处理为必要条失败关闭门控，七日与转送程序为期限数值与转致由外部核定，不臆造机关清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["无权处理", "应当在七日内转送有权处理的国家机关依法处理"] },
   fun agencyHasNoAuthorityToHandle shallTransferWithinSevenDaysToCompetentStateAgency => if agencyHasNoAuthorityToHandle = .established then shallTransferWithinSevenDaysToCompetentStateAgency else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 行政复议机关依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据的，行政复议机构应当自行政复议中止之日起三日内，书面通知规范性文件或者依据的制定机关就相关条款的合法性提出书面答复 -/
@[legal_model] def art58OfficeNotifiesFormulatingBodyWithinThreeDays : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 58) "1"
       "行政复议机关依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据的，行政复议机构应当自行政复议中止之日起三日内，书面通知规范性文件或者依据的制定机关就相关条款的合法性提出书面答复。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据的，行政复议机构应当自行政复议中止之日起三日内，书面通知规范性文件或者依据的制定机关就相关条款的合法性提出书面答复"
     scopeNote := "以依照第56、57条有权处理有关规范性文件或者依据、且行政复议中止两项合取作失败关闭门控；「自行政复议中止之日起三日内」「书面通知」「就相关条款合法性提出书面答复」为羁束义务与期限数值由外部核定，中止未成立时返回未定不越级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据", "自行政复议中止之日起三日内", "书面通知规范性文件或者依据的制定机关就相关条款的合法性提出书面答复"] },
   fun agencyHasAuthorityUnderArt56Or57 reconsiderationSuspended shallNotifyFormulatingBodyWithinThreeDays => if (agencyHasAuthorityUnderArt56Or57).and (reconsiderationSuspended) = .established then shallNotifyFormulatingBodyWithinThreeDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 制定机关应当自收到书面通知之日起十日内提交书面答复及相关材料 -/
@[legal_model] def art58FormulatingBodySubmitsReplyWithinTenDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 58) "1"
       "制定机关应当自收到书面通知之日起十日内提交书面答复及相关材料。"
     methods := [.literal, .systematic]
     conclusion := "制定机关应当自收到书面通知之日起十日内提交书面答复及相关材料"
     scopeNote := "「应当自收到书面通知之日起十日内提交书面答复及相关材料」为羁束义务，以制定机关收到书面通知为必要条失败关闭门控；十日与「相关材料」为期限数值与开放列举由外部核定，不臆造材料清单或逾期后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["制定机关应当自收到书面通知之日起十日内", "提交书面答复及相关材料"] },
   fun formulatingBodyReceivedWrittenNotice shallSubmitWrittenReplyWithinTenDays => if formulatingBodyReceivedWrittenNotice = .established then shallSubmitWrittenReplyWithinTenDays else .undetermined⟩

/-- 行政复议机构认为必要时，可以要求规范性文件或者依据的制定机关当面说明理由 -/
@[legal_model] def art58OfficeMayRequireOralExplanation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 58) "2"
       "行政复议机构认为必要时，可以要求规范性文件或者依据的制定机关当面说明理由，"
     methods := [.literal, .systematic]
     conclusion := "行政复议机构认为必要时，可以要求规范性文件或者依据的制定机关当面说明理由"
     scopeNote := "「可以要求……当面说明理由」为裁量授权而非羁束义务，以行政复议机构认为必要为必要条失败关闭门控；「必要」为开放概念由外部核定，授权不编码为义务，不外推说明理由的程序、形式或后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机构认为必要时", "可以要求规范性文件或者依据的制定机关当面说明理由"] },
   fun officeConsidersNecessary mayRequireFormulatingBodyToExplainInPerson => if officeConsidersNecessary = .established then mayRequireFormulatingBodyToExplainInPerson else .undetermined⟩

/-- 制定机关应当配合 -/
@[legal_model] def art58FormulatingBodyShallCooperate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 58) "2"
       "制定机关应当配合。"
     methods := [.literal, .systematic]
     conclusion := "制定机关应当配合"
     scopeNote := "「制定机关应当配合」为羁束义务，以复议机构已要求当面说明理由为必要条失败关闭门控；与前句裁量授权分列，不把羁束义务弱化为可以，配合方式与范围为开放概念由外部核定，不臆造不配合的制裁。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["制定机关应当配合"] },
   fun officeRequiresOralExplanation formulatingBodyShallCooperate => if officeRequiresOralExplanation = .established then formulatingBodyShallCooperate else .undetermined⟩

/-- 行政复议机关依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据，认为相关条款合法的，在行政复议决定书中一并告知 -/
@[legal_model] def art59LawfulClauseStatedInDecision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 59) "1"
       "行政复议机关依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据，认为相关条款合法的，在行政复议决定书中一并告知；"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关依照本法第五十六条、第五十七条的规定有权处理有关规范性文件或者依据，认为相关条款合法的，在行政复议决定书中一并告知"
     scopeNote := "以依照第56、57条有权处理与认为相关条款合法两项合取作失败关闭门控，「在行政复议决定书中一并告知」为羁束义务；合法认定与一并告知的形式为开放概念由外部核定，不臆造告知对象或效力。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有权处理有关规范性文件或者依据", "认为相关条款合法", "在行政复议决定书中一并告知"] },
   fun agencyHasAuthorityUnderArt56Or57 considersClauseLawful shallStateInReconsiderationDecision => if (agencyHasAuthorityUnderArt56Or57).and (considersClauseLawful) = .established then shallStateInReconsiderationDecision else .undetermined⟩

/-- 认为相关条款超越权限或者违反上位法的，决定停止该条款的执行，并责令制定机关予以纠正 -/
@[legal_model] def art59UnlawfulClauseStopsExecutionAndOrdersCorrection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 59) "1"
       "认为相关条款超越权限或者违反上位法的，决定停止该条款的执行，并责令制定机关予以纠正。"
     methods := [.literal, .systematic]
     conclusion := "认为相关条款超越权限或者违反上位法的，决定停止该条款的执行，并责令制定机关予以纠正"
     scopeNote := "「认为相关条款超越权限或者违反上位法的」为择一析取的开放条件作失败关闭门控，触发决定停止该条款执行与责令制定机关纠正两项并列合取、由 negated 主导；不以 .not 倒置，不外推为条款无效或撤销规范性文件，超越权限与违反上位法由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["认为相关条款超越权限或者违反上位法", "决定停止该条款的执行", "并责令制定机关予以纠正"] },
   fun clauseExceedsAuthorityOrViolatesHigherLaw decidesToStopClauseExecution ordersFormulatingBodyToCorrect => if clauseExceedsAuthorityOrViolatesHigherLaw = .established then (decidesToStopClauseExecution).and (ordersFormulatingBodyToCorrect) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 依照本法第五十六条、第五十七条的规定接受转送的行政机关、国家机关应当自收到转送之日起六十日内，将处理意见回复转送的行政复议机关 -/
@[legal_model] def art60TransfereeRepliesWithinSixtyDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 60) "1"
       "依照本法第五十六条、第五十七条的规定接受转送的行政机关、国家机关应当自收到转送之日起六十日内，将处理意见回复转送的行政复议机关。"
     methods := [.literal, .systematic]
     conclusion := "依照本法第五十六条、第五十七条的规定接受转送的行政机关、国家机关应当自收到转送之日起六十日内，将处理意见回复转送的行政复议机关"
     scopeNote := "以依照第56、57条接受转送为必要条失败关闭门控，「应当自收到转送之日起六十日内将处理意见回复转送的行政复议机关」为羁束义务；六十日为期限数值由外部核定，主体兼及行政机关与国家机关，不臆造逾期后果或处理意见效力。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照本法第五十六条、第五十七条的规定接受转送的行政机关、国家机关", "自收到转送之日起六十日内", "将处理意见回复转送的行政复议机关"] },
   fun receivedTransferUnderArt56Or57 shallReplyWithinSixtyDaysToTransferringAgency => if receivedTransferUnderArt56Or57 = .established then shallReplyWithinSixtyDaysToTransferringAgency else .undetermined⟩

/-- 行政复议机关依照本法审理行政复议案件，由行政复议机构对行政行为进行审查，提出意见，经行政复议机关的负责人同意或者集体讨论通过后，以行政复议机关的名义作出行政复议决定 -/
@[legal_model] def art61DecisionMakingProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 61) "1"
       "行政复议机关依照本法审理行政复议案件，由行政复议机构对行政行为进行审查，提出意见，经行政复议机关的负责人同意或者集体讨论通过后，以行政复议机关的名义作出行政复议决定。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关依照本法审理行政复议案件，由行政复议机构对行政行为进行审查，提出意见，经行政复议机关的负责人同意或者集体讨论通过后，以行政复议机关的名义作出行政复议决定"
     scopeNote := "程序性规范以复议机构审查行政行为并提出意见、且经负责人同意或者集体讨论通过作 established 主导择一析取的合取门控，得出以行政复议机关名义作出决定；不臆造表决比例、意见形式或决定内容，程序环节由外部核定，门控未获确证时返回未定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["由行政复议机构对行政行为进行审查，提出意见", "经行政复议机关的负责人同意", "集体讨论通过", "以行政复议机关的名义作出行政复议决定"] },
   fun officeReviewsActAndGivesOpinion headOfAgencyAgrees collectiveDiscussionPassed decisionInNameOfReconsiderationAgency => if (officeReviewsActAndGivesOpinion).and ((headOfAgencyAgrees).or (collectiveDiscussionPassed)) = .established then decisionInNameOfReconsiderationAgency else .undetermined⟩

/-- 经过听证的行政复议案件，行政复议机关应当根据听证笔录、审查认定的事实和证据，依照本法作出行政复议决定 -/
@[legal_model] def art61DecisionAfterHearing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 61) "2"
       "经过听证的行政复议案件，行政复议机关应当根据听证笔录、审查认定的事实和证据，依照本法作出行政复议决定。"
     methods := [.literal, .systematic]
     conclusion := "经过听证的行政复议案件，行政复议机关应当根据听证笔录、审查认定的事实和证据，依照本法作出行政复议决定"
     scopeNote := "以经过听证为必要条失败关闭门控，触发根据听证笔录、审查认定的事实和证据与依照本法作出决定两项并列合取、由 negated 主导；不臆造听证笔录效力优先次序或证据规则，「依照本法」为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["经过听证的行政复议案件", "根据听证笔录、审查认定的事实和证据", "依照本法作出行政复议决定"] },
   fun caseWentThroughHearing decisionBasedOnHearingRecordAndFoundFacts decisionAccordingToLaw => if caseWentThroughHearing = .established then (decisionBasedOnHearingRecordAndFoundFacts).and (decisionAccordingToLaw) else .undetermined⟩

/-- 提请行政复议委员会提出咨询意见的行政复议案件，行政复议机关应当将咨询意见作为作出行政复议决定的重要参考依据 -/
@[legal_model] def art61AdvisoryOpinionAsImportantReference : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 61) "3"
       "提请行政复议委员会提出咨询意见的行政复议案件，行政复议机关应当将咨询意见作为作出行政复议决定的重要参考依据。"
     methods := [.literal, .systematic]
     conclusion := "提请行政复议委员会提出咨询意见的行政复议案件，行政复议机关应当将咨询意见作为作出行政复议决定的重要参考依据"
     scopeNote := "以提请行政复议委员会提出咨询意见为必要条失败关闭门控，「应当将咨询意见作为作出行政复议决定的重要参考依据」为羁束义务；重要参考依据不编码为必须采纳或拘束力，不臆造咨询程序或委员会组成，门控未获确证时返回未定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["提请行政复议委员会提出咨询意见的行政复议案件", "应当将咨询意见作为作出行政复议决定的重要参考依据"] },
   fun advisoryOpinionRequestedFromCommittee shallTreatAsImportantReference => if advisoryOpinionRequestedFromCommittee = .established then shallTreatAsImportantReference else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 适用普通程序审理的行政复议案件，行政复议机关应当自受理申请之日起六十日内作出行政复议决定；但是法律规定的行政复议期限少于六十日的除外 -/
@[legal_model] def art62OrdinaryProcedureSixtyDaysAndException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 62) "1"
       "适用普通程序审理的行政复议案件，行政复议机关应当自受理申请之日起六十日内作出行政复议决定；但是法律规定的行政复议期限少于六十日的除外。"
     methods := [.literal, .systematic]
     conclusion := "适用普通程序审理的行政复议案件，行政复议机关应当自受理申请之日起六十日内作出行政复议决定；但是法律规定的行政复议期限少于六十日的除外"
     scopeNote := "按二分量逐分量锁死：第一分量以适用普通程序为必要条失败关闭门控，「应当自受理申请之日起六十日内作出行政复议决定」为羁束义务；第二分量「但是法律规定的行政复议期限少于六十日的除外」为法定例外独立恒等映射，不以 .not 倒置、不否定第一分量一般规则。两个分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["适用普通程序审理的行政复议案件", "应当自受理申请之日起六十日内作出行政复议决定", "但是法律规定的行政复议期限少于六十日的除外"] },
   fun caseUnderOrdinaryProcedure shallDecideWithinSixtyDays lawProvidesShorterPeriodException => (if caseUnderOrdinaryProcedure = .established then shallDecideWithinSixtyDays else .undetermined, lawProvidesShorterPeriodException)⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 情况复杂，不能在规定期限内作出行政复议决定的，经行政复议机构的负责人批准，可以适当延长，并书面告知当事人；但是延长期限最多不得超过三十日 -/
@[legal_model] def art62ExtensionAndThirtyDayCap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 62) "1"
       "情况复杂，不能在规定期限内作出行政复议决定的，经行政复议机构的负责人批准，可以适当延长，并书面告知当事人；但是延长期限最多不得超过三十日。"
     methods := [.literal, .systematic]
     conclusion := "情况复杂，不能在规定期限内作出行政复议决定的，经行政复议机构的负责人批准，可以适当延长，并书面告知当事人；但是延长期限最多不得超过三十日"
     scopeNote := "按二分量逐分量锁死：第一分量以情况复杂不能在规定期限内作出决定与经复议机构负责人批准两项合取作失败关闭门控，「可以适当延长，并书面告知当事人」为裁量授权而非羁束义务；第二分量「但是延长期限最多不得超过三十日」为上限但书独立恒等映射，不以 .not 倒置、不否定授权。三十日为期限数值由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["情况复杂，不能在规定期限内作出行政复议决定", "经行政复议机构的负责人批准", "可以适当延长，并书面告知当事人", "但是延长期限最多不得超过三十日"] },
   fun complexCaseCannotDecideInPeriod approvedByOfficeHead mayExtendAndNotifyInWriting extensionNotExceedThirtyDays => (if (complexCaseCannotDecideInPeriod).and (approvedByOfficeHead) = .established then mayExtendAndNotifyInWriting else .undetermined, extensionNotExceedThirtyDays)⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、处理方式与决定类型的未定边界，日数不作定性判断也不折算为月年近似
/-- 适用简易程序审理的行政复议案件，行政复议机关应当自受理申请之日起三十日内作出行政复议决定 -/
@[legal_model] def art62SummaryProcedureThirtyDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 62) "2"
       "适用简易程序审理的行政复议案件，行政复议机关应当自受理申请之日起三十日内作出行政复议决定。"
     methods := [.literal, .systematic]
     conclusion := "适用简易程序审理的行政复议案件，行政复议机关应当自受理申请之日起三十日内作出行政复议决定"
     scopeNote := "第2款简易程序三十日与第1款普通程序六十日分列，以适用简易程序为必要条失败关闭门控，「应当自受理申请之日起三十日内作出行政复议决定」为羁束义务；不把两款期限互推或合并为单一期间，三十日为期限数值由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["适用简易程序审理的行政复议案件", "应当自受理申请之日起三十日内作出行政复议决定"] },
   fun caseUnderSummaryProcedure shallDecideWithinThirtyDays => if caseUnderSummaryProcedure = .established then shallDecideWithinThirtyDays else .undetermined⟩

/-- 行政行为有下列情形之一的，行政复议机关决定变更该行政行为 -/
@[legal_model] def art63AlterationDecisionOnStatutoryCircumstances : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 63) "1"
       "行政行为有下列情形之一的，行政复议机关决定变更该行政行为："
     methods := [.literal, .systematic]
     conclusion := "行政行为有下列情形之一的，行政复议机关决定变更该行政行为"
     scopeNote := "镜像引文止于「行政行为有下列情形之一的」引导句冒号，列举项文字在逐条语料与模块 externalFacts 披露、不虚构镜像不存在的引文字句；以法定情形之一成立为必要条失败关闭门控，触发「决定变更该行政行为」的权力性规范，情形清单作开放列举由外部核定、不建有限枚举或臆断穷尽。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政行为有下列情形之一", "行政复议机关决定变更该行政行为", "第63条第1款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun oneOfStatutoryCircumstancesForAlteration decidesToAlterAdministrativeAct => if oneOfStatutoryCircumstancesForAlteration = .established then decidesToAlterAdministrativeAct else .undetermined⟩

/-- 行政复议机关不得作出对申请人更为不利的变更决定，但是第三人提出相反请求的除外 -/
@[legal_model] def art63NoMoreDisadvantageousAlterationAndException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 63) "2"
       "行政复议机关不得作出对申请人更为不利的变更决定，但是第三人提出相反请求的除外。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关不得作出对申请人更为不利的变更决定，但是第三人提出相反请求的除外"
     scopeNote := "按二分量逐分量锁死：第一分量「不得作出对申请人更为不利的变更决定」为禁止规范，以对申请人更为不利的变更决定这一被禁止事实成立为必要条失败关闭门控，不以 .not 倒置含义、不外推为变更决定无效；第二分量「但是第三人提出相反请求的除外」以第三人提出相反请求为必要条失败关闭门控，作法定例外独立表达、不否定一般禁止。两个分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["不得作出对申请人更为不利的变更决定", "但是第三人提出相反请求的除外"] },
   fun alterationMoreDisadvantageousToApplicant prohibitionOnAdverseAlteration thirdPartyRaisesOppositeClaim exceptionFromProhibition => (if alterationMoreDisadvantageousToApplicant = .established then prohibitionOnAdverseAlteration else .undetermined, if thirdPartyRaisesOppositeClaim = .established then exceptionFromProhibition else .undetermined)⟩

/-- 行政行为有下列情形之一的，行政复议机关决定撤销或者部分撤销该行政行为，并可以责令被申请人在一定期限内重新作出行政行为 -/
@[legal_model] def art64RevocationAndDiscretionToOrderNewAct : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 64) "1"
       "行政行为有下列情形之一的，行政复议机关决定撤销或者部分撤销该行政行为，并可以责令被申请人在一定期限内重新作出行政行为："
     methods := [.literal, .systematic]
     conclusion := "行政行为有下列情形之一的，行政复议机关决定撤销或者部分撤销该行政行为，并可以责令被申请人在一定期限内重新作出行政行为"
     scopeNote := "镜像引文止于引导句冒号，列举项文字在逐条语料与 externalFacts 披露、不虚构；按二分量逐分量锁死：第一分量以法定情形之一为必要条门控，触发「决定撤销或者部分撤销」的权力性规范；第二分量「并可以责令被申请人在一定期限内重新作出行政行为」为裁量授权，作独立恒等映射不编码为义务。两个分量不互推，情形清单与期限由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政行为有下列情形之一", "行政复议机关决定撤销或者部分撤销该行政行为", "并可以责令被申请人在一定期限内重新作出行政行为", "第64条第1款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun oneOfStatutoryCircumstancesForRevocation decidesToRevokeOrPartiallyRevoke mayOrderRespondentToMakeNewActWithinPeriod => (if oneOfStatutoryCircumstancesForRevocation = .established then decidesToRevokeOrPartiallyRevoke else .undetermined, mayOrderRespondentToMakeNewActWithinPeriod)⟩

/-- 行政复议机关责令被申请人重新作出行政行为的，被申请人不得以同一事实和理由作出与被申请行政复议的行政行为相同或者基本相同的行政行为，但是行政复议机关以违反法定程序为由决定撤销或者部分撤销的除外 -/
@[legal_model] def art64NoIdenticalNewActAndProcedureException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 64) "2"
       "行政复议机关责令被申请人重新作出行政行为的，被申请人不得以同一事实和理由作出与被申请行政复议的行政行为相同或者基本相同的行政行为，但是行政复议机关以违反法定程序为由决定撤销或者部分撤销的除外。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关责令被申请人重新作出行政行为的，被申请人不得以同一事实和理由作出与被申请行政复议的行政行为相同或者基本相同的行政行为，但是行政复议机关以违反法定程序为由决定撤销或者部分撤销的除外"
     scopeNote := "按二分量逐分量锁死：第一分量以已责令重新作出行政行为为必要条门控，「不得以同一事实和理由作出相同或者基本相同的行政行为」为禁止规范，不以 .not 倒置；第二分量「但是……以违反法定程序为由决定撤销或者部分撤销的除外」以该撤销事由为必要条失败关闭门控，作法定例外独立表达、不否定一般禁止。同一事实和理由、相同或者基本相同由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机关责令被申请人重新作出行政行为", "被申请人不得以同一事实和理由作出与被申请行政复议的行政行为相同或者基本相同的行政行为", "但是行政复议机关以违反法定程序为由决定撤销或者部分撤销的除外"] },
   fun orderedToMakeNewAdministrativeAct prohibitionOnSameOrBasicallySameAct revocationDueToProcedureViolation exceptionFromProhibition => (if orderedToMakeNewAdministrativeAct = .established then prohibitionOnSameOrBasicallySameAct else .undetermined, if revocationDueToProcedureViolation = .established then exceptionFromProhibition else .undetermined)⟩

/-- 行政行为有下列情形之一的，行政复议机关不撤销该行政行为，但是确认该行政行为违法 -/
@[legal_model] def art65ConfirmUnlawfulWithoutRevocation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 65) "1"
       "行政行为有下列情形之一的，行政复议机关不撤销该行政行为，但是确认该行政行为违法："
     methods := [.literal, .systematic]
     conclusion := "行政行为有下列情形之一的，行政复议机关不撤销该行政行为，但是确认该行政行为违法"
     scopeNote := "镜像引文止于引导句冒号，列举项文字在逐条语料与 externalFacts 披露、不虚构；按二分量逐分量锁死，两分量共享「行政行为有下列情形之一」必要条但各自独立门控：第一分量为「不撤销该行政行为」，第二分量为「确认该行政行为违法」，不撤销不以 .not 倒置为撤销、不外推为维持或合法确认，两个分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政行为有下列情形之一", "行政复议机关不撤销该行政行为", "但是确认该行政行为违法", "第65条第1款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun oneOfStatutoryCircumstancesForConfirmation doesNotRevokeAdministrativeAct confirmsAdministrativeActUnlawful => (if oneOfStatutoryCircumstancesForConfirmation = .established then doesNotRevokeAdministrativeAct else .undetermined, if oneOfStatutoryCircumstancesForConfirmation = .established then confirmsAdministrativeActUnlawful else .undetermined)⟩

/-- 行政行为有下列情形之一，不需要撤销或者责令履行的，行政复议机关确认该行政行为违法 -/
@[legal_model] def art65ConfirmUnlawfulWithoutRevocationOrPerformance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 65) "2"
       "行政行为有下列情形之一，不需要撤销或者责令履行的，行政复议机关确认该行政行为违法："
     methods := [.literal, .systematic]
     conclusion := "行政行为有下列情形之一，不需要撤销或者责令履行的，行政复议机关确认该行政行为违法"
     scopeNote := "第2款与第1款分列：镜像引文止于引导句冒号，列举项文字在逐条语料与 externalFacts 披露、不虚构；以法定情形之一成立与不需要撤销或者责令履行两项合取作失败关闭门控，触发「确认该行政行为违法」，不臆造「不需要」的判断标准或程序，两款不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政行为有下列情形之一", "不需要撤销或者责令履行", "行政复议机关确认该行政行为违法", "第65条第2款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun oneOfStatutoryCircumstances noNeedToRevokeOrOrderPerformance confirmsAdministrativeActUnlawful => if (oneOfStatutoryCircumstances).and (noNeedToRevokeOrOrderPerformance) = .established then confirmsAdministrativeActUnlawful else .undetermined⟩

/-- 被申请人不履行法定职责的，行政复议机关决定被申请人在一定期限内履行 -/
@[legal_model] def art66OrderPerformanceWithinPeriod : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 66) "1"
       "被申请人不履行法定职责的，行政复议机关决定被申请人在一定期限内履行。"
     methods := [.literal, .systematic]
     conclusion := "被申请人不履行法定职责的，行政复议机关决定被申请人在一定期限内履行"
     scopeNote := "以被申请人不履行法定职责为必要条失败关闭门控，触发「决定被申请人在一定期限内履行」的权力性规范；法定职责内容与「一定期限」为转致与期限数值由外部核定，不臆造履责方式或期限天数，门控未获确证时返回未定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["被申请人不履行法定职责", "行政复议机关决定被申请人在一定期限内履行"] },
   fun respondentFailsToPerformStatutoryDuty decidesPerformanceWithinPeriod => if respondentFailsToPerformStatutoryDuty = .established then decidesPerformanceWithinPeriod else .undetermined⟩

/-- 行政行为有实施主体不具有行政主体资格或者没有依据等重大且明显违法情形，申请人申请确认行政行为无效的，行政复议机关确认该行政行为无效 -/
@[legal_model] def art67ConfirmVoidOnApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 67) "1"
       "行政行为有实施主体不具有行政主体资格或者没有依据等重大且明显违法情形，申请人申请确认行政行为无效的，行政复议机关确认该行政行为无效。"
     methods := [.literal, .systematic]
     conclusion := "行政行为有实施主体不具有行政主体资格或者没有依据等重大且明显违法情形，申请人申请确认行政行为无效的，行政复议机关确认该行政行为无效"
     scopeNote := "以行政行为有实施主体不具有行政主体资格或者没有依据等重大且明显违法情形、且申请人申请确认无效两项合取作失败关闭门控；「等」为开放列举由外部核定、不建有限枚举，申请确认无效为申请要件不可省略，不外推为依职权确认无效或确认违法，门控未获确证时返回未定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["实施主体不具有行政主体资格或者没有依据等重大且明显违法情形", "申请人申请确认行政行为无效", "行政复议机关确认该行政行为无效"] },
   fun majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis applicantAppliesToConfirmInvalidity confirmsAdministrativeActVoid => if (majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis).and (applicantAppliesToConfirmInvalidity) = .established then confirmsAdministrativeActVoid else .undetermined⟩

/-- 行政行为认定事实清楚，证据确凿，适用依据正确，程序合法，内容适当的，行政复议机关决定维持该行政行为 -/
@[legal_model] def art68UpholdOnFiveCumulativeFindings : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 68) "1"
       "行政行为认定事实清楚，证据确凿，适用依据正确，程序合法，内容适当的，行政复议机关决定维持该行政行为。"
     methods := [.literal, .systematic]
     conclusion := "行政行为认定事实清楚，证据确凿，适用依据正确，程序合法，内容适当的，行政复议机关决定维持该行政行为"
     scopeNote := "认定事实清楚、证据确凿、适用依据正确、程序合法、内容适当五项并列事实作合取失败关闭门控，触发「决定维持该行政行为」；五项均由 negated 主导，任一明确否定即主导整体，任一待核时返回未定不越级；五项为开放概念由外部核定，不臆造证据标准或程序清单，与其他决定类型分列不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["认定事实清楚", "证据确凿", "适用依据正确", "程序合法", "内容适当", "行政复议机关决定维持该行政行为"] },
   fun factsClearlyEstablished evidenceConclusive correctApplicationOfBasis procedureLawful contentAppropriate decidesToUpholdAdministrativeAct => if ((((factsClearlyEstablished).and (evidenceConclusive)).and (correctApplicationOfBasis)).and (procedureLawful)).and (contentAppropriate) = .established then decidesToUpholdAdministrativeAct else .undetermined⟩

/-- 行政复议机关受理申请人认为被申请人不履行法定职责的行政复议申请后，发现被申请人没有相应法定职责或者在受理前已经履行法定职责的，决定驳回申请人的行政复议请求 -/
@[legal_model] def art69RejectRequestOnNoDutyOrPriorPerformance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 69) "1"
       "行政复议机关受理申请人认为被申请人不履行法定职责的行政复议申请后，发现被申请人没有相应法定职责或者在受理前已经履行法定职责的，决定驳回申请人的行政复议请求。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关受理申请人认为被申请人不履行法定职责的行政复议申请后，发现被申请人没有相应法定职责或者在受理前已经履行法定职责的，决定驳回申请人的行政复议请求"
     scopeNote := "以受理申请人认为被申请人不履行法定职责的申请、且发现被申请人没有相应法定职责或者在受理前已经履行法定职责作 established 主导择一析取的合取失败关闭门控，触发「决定驳回申请人的行政复议请求」；驳回请求与撤销、变更、确认违法、维持等决定类型分列不互推，受理前已履行的时点认定由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["受理申请人认为被申请人不履行法定职责的行政复议申请后", "发现被申请人没有相应法定职责", "或者在受理前已经履行法定职责", "决定驳回申请人的行政复议请求"] },
   fun acceptedApplicationAllegingNonPerformance respondentHasNoCorrespondingStatutoryDuty respondentPerformedBeforeAcceptance decidesToRejectReconsiderationRequest => if (acceptedApplicationAllegingNonPerformance).and ((respondentHasNoCorrespondingStatutoryDuty).or (respondentPerformedBeforeAcceptance)) = .established then decidesToRejectReconsiderationRequest else .undetermined⟩

theorem art55_conversion_from_summary_to_ordinary_procedure_states :
    art55ConversionFromSummaryToOrdinaryProcedure.expected .established .established .established .established = .established ∧
    art55ConversionFromSummaryToOrdinaryProcedure.expected .established .established .established .negated = .negated ∧
    art55ConversionFromSummaryToOrdinaryProcedure.expected .established .established .established .undetermined = .undetermined := by decide

theorem art55_conversion_from_summary_to_ordinary_procedure_established_iff (caseUnderSummaryProcedure : FactStatus) (officeConsidersSummaryInappropriate : FactStatus) (approvedByOfficeHead : FactStatus) (mayConvertToOrdinaryProcedure : FactStatus) :
    art55ConversionFromSummaryToOrdinaryProcedure.expected caseUnderSummaryProcedure officeConsidersSummaryInappropriate approvedByOfficeHead mayConvertToOrdinaryProcedure = .established ↔ (((caseUnderSummaryProcedure = .established ∧ officeConsidersSummaryInappropriate = .established) ∧ approvedByOfficeHead = .established) ∧ mayConvertToOrdinaryProcedure = .established) := by
  cases caseUnderSummaryProcedure <;> cases officeConsidersSummaryInappropriate <;> cases approvedByOfficeHead <;> cases mayConvertToOrdinaryProcedure <;> decide

theorem art55_conversion_from_summary_to_ordinary_procedure_gate_undetermined_witness :
    art55ConversionFromSummaryToOrdinaryProcedure.expected .established .established .undetermined .established = .undetermined ∧
    art55ConversionFromSummaryToOrdinaryProcedure.expected .undetermined .established .established .established = .undetermined ∧
    art55ConversionFromSummaryToOrdinaryProcedure.expected .established .undetermined .established .established = .undetermined ∧
    art55ConversionFromSummaryToOrdinaryProcedure.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art55_conversion_from_summary_to_ordinary_procedure_provision_article : art55ConversionFromSummaryToOrdinaryProcedure.provision.article = .ordinary 55 := by decide

theorem art56_agency_with_authority_handles_within_thirty_days_states :
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected .established .established .established = .established ∧
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected .established .established .negated = .negated ∧
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected .established .established .undetermined = .undetermined := by decide

theorem art56_agency_with_authority_handles_within_thirty_days_established_iff (incidentalReviewApplicationUnderArt13 : FactStatus) (agencyHasAuthorityToHandle : FactStatus) (shallHandleWithinThirtyDays : FactStatus) :
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected incidentalReviewApplicationUnderArt13 agencyHasAuthorityToHandle shallHandleWithinThirtyDays = .established ↔ ((incidentalReviewApplicationUnderArt13 = .established ∧ agencyHasAuthorityToHandle = .established) ∧ shallHandleWithinThirtyDays = .established) := by
  cases incidentalReviewApplicationUnderArt13 <;> cases agencyHasAuthorityToHandle <;> cases shallHandleWithinThirtyDays <;> decide

theorem art56_agency_with_authority_handles_within_thirty_days_negated_iff (incidentalReviewApplicationUnderArt13 : FactStatus) (agencyHasAuthorityToHandle : FactStatus) (shallHandleWithinThirtyDays : FactStatus) :
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected incidentalReviewApplicationUnderArt13 agencyHasAuthorityToHandle shallHandleWithinThirtyDays = .negated ↔ ((incidentalReviewApplicationUnderArt13 = .established ∧ agencyHasAuthorityToHandle = .established) ∧ shallHandleWithinThirtyDays = .negated) := by
  cases incidentalReviewApplicationUnderArt13 <;> cases agencyHasAuthorityToHandle <;> cases shallHandleWithinThirtyDays <;> decide

theorem art56_agency_with_authority_handles_within_thirty_days_gate_undetermined_witness :
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected .established .undetermined .established = .undetermined ∧
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected .undetermined .established .established = .undetermined ∧
    art56AgencyWithAuthorityHandlesWithinThirtyDays.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art56_agency_with_authority_handles_within_thirty_days_provision_article : art56AgencyWithAuthorityHandlesWithinThirtyDays.provision.article = .ordinary 56 := by decide

theorem art56_agency_without_authority_transfers_within_seven_days_states :
    art56AgencyWithoutAuthorityTransfersWithinSevenDays.expected .established .established = .established ∧
    art56AgencyWithoutAuthorityTransfersWithinSevenDays.expected .established .negated = .negated ∧
    art56AgencyWithoutAuthorityTransfersWithinSevenDays.expected .established .undetermined = .undetermined := by decide

theorem art56_agency_without_authority_transfers_within_seven_days_established_iff (agencyHasNoAuthorityToHandle : FactStatus) (shallTransferWithinSevenDaysToCompetentAdminAgency : FactStatus) :
    art56AgencyWithoutAuthorityTransfersWithinSevenDays.expected agencyHasNoAuthorityToHandle shallTransferWithinSevenDaysToCompetentAdminAgency = .established ↔ (agencyHasNoAuthorityToHandle = .established ∧ shallTransferWithinSevenDaysToCompetentAdminAgency = .established) := by
  cases agencyHasNoAuthorityToHandle <;> cases shallTransferWithinSevenDaysToCompetentAdminAgency <;> decide

theorem art56_agency_without_authority_transfers_within_seven_days_negated_iff (agencyHasNoAuthorityToHandle : FactStatus) (shallTransferWithinSevenDaysToCompetentAdminAgency : FactStatus) :
    art56AgencyWithoutAuthorityTransfersWithinSevenDays.expected agencyHasNoAuthorityToHandle shallTransferWithinSevenDaysToCompetentAdminAgency = .negated ↔ (agencyHasNoAuthorityToHandle = .established ∧ shallTransferWithinSevenDaysToCompetentAdminAgency = .negated) := by
  cases agencyHasNoAuthorityToHandle <;> cases shallTransferWithinSevenDaysToCompetentAdminAgency <;> decide

theorem art56_agency_without_authority_transfers_within_seven_days_gate_undetermined_witness :
    art56AgencyWithoutAuthorityTransfersWithinSevenDays.expected .undetermined .established = .undetermined := by decide

theorem art56_agency_without_authority_transfers_within_seven_days_provision_article : art56AgencyWithoutAuthorityTransfersWithinSevenDays.provision.article = .ordinary 56 := by decide

theorem art57_agency_with_authority_handles_basis_within_thirty_days_states :
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .established .established .established .established = .established ∧
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .established .established .established .negated = .negated ∧
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .established .established .established .undetermined = .undetermined := by decide

theorem art57_agency_with_authority_handles_basis_within_thirty_days_established_iff (reviewingAdministrativeActOfRespondent : FactStatus) (considersBasisUnlawful : FactStatus) (agencyHasAuthorityToHandle : FactStatus) (shallHandleWithinThirtyDays : FactStatus) :
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected reviewingAdministrativeActOfRespondent considersBasisUnlawful agencyHasAuthorityToHandle shallHandleWithinThirtyDays = .established ↔ (((reviewingAdministrativeActOfRespondent = .established ∧ considersBasisUnlawful = .established) ∧ agencyHasAuthorityToHandle = .established) ∧ shallHandleWithinThirtyDays = .established) := by
  cases reviewingAdministrativeActOfRespondent <;> cases considersBasisUnlawful <;> cases agencyHasAuthorityToHandle <;> cases shallHandleWithinThirtyDays <;> decide

theorem art57_agency_with_authority_handles_basis_within_thirty_days_gate_undetermined_witness :
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .established .established .undetermined .established = .undetermined ∧
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .established .undetermined .established .established = .undetermined ∧
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .undetermined .established .established .established = .undetermined ∧
    art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art57_agency_with_authority_handles_basis_within_thirty_days_provision_article : art57AgencyWithAuthorityHandlesBasisWithinThirtyDays.provision.article = .ordinary 57 := by decide

theorem art57_agency_without_authority_transfers_within_seven_days_states :
    art57AgencyWithoutAuthorityTransfersWithinSevenDays.expected .established .established = .established ∧
    art57AgencyWithoutAuthorityTransfersWithinSevenDays.expected .established .negated = .negated ∧
    art57AgencyWithoutAuthorityTransfersWithinSevenDays.expected .established .undetermined = .undetermined := by decide

theorem art57_agency_without_authority_transfers_within_seven_days_established_iff (agencyHasNoAuthorityToHandle : FactStatus) (shallTransferWithinSevenDaysToCompetentStateAgency : FactStatus) :
    art57AgencyWithoutAuthorityTransfersWithinSevenDays.expected agencyHasNoAuthorityToHandle shallTransferWithinSevenDaysToCompetentStateAgency = .established ↔ (agencyHasNoAuthorityToHandle = .established ∧ shallTransferWithinSevenDaysToCompetentStateAgency = .established) := by
  cases agencyHasNoAuthorityToHandle <;> cases shallTransferWithinSevenDaysToCompetentStateAgency <;> decide

theorem art57_agency_without_authority_transfers_within_seven_days_negated_iff (agencyHasNoAuthorityToHandle : FactStatus) (shallTransferWithinSevenDaysToCompetentStateAgency : FactStatus) :
    art57AgencyWithoutAuthorityTransfersWithinSevenDays.expected agencyHasNoAuthorityToHandle shallTransferWithinSevenDaysToCompetentStateAgency = .negated ↔ (agencyHasNoAuthorityToHandle = .established ∧ shallTransferWithinSevenDaysToCompetentStateAgency = .negated) := by
  cases agencyHasNoAuthorityToHandle <;> cases shallTransferWithinSevenDaysToCompetentStateAgency <;> decide

theorem art57_agency_without_authority_transfers_within_seven_days_gate_undetermined_witness :
    art57AgencyWithoutAuthorityTransfersWithinSevenDays.expected .undetermined .established = .undetermined := by decide

theorem art57_agency_without_authority_transfers_within_seven_days_provision_article : art57AgencyWithoutAuthorityTransfersWithinSevenDays.provision.article = .ordinary 57 := by decide

theorem art58_office_notifies_formulating_body_within_three_days_states :
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected .established .established .established = .established ∧
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected .established .established .negated = .negated ∧
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected .established .established .undetermined = .undetermined := by decide

theorem art58_office_notifies_formulating_body_within_three_days_established_iff (agencyHasAuthorityUnderArt56Or57 : FactStatus) (reconsiderationSuspended : FactStatus) (shallNotifyFormulatingBodyWithinThreeDays : FactStatus) :
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected agencyHasAuthorityUnderArt56Or57 reconsiderationSuspended shallNotifyFormulatingBodyWithinThreeDays = .established ↔ ((agencyHasAuthorityUnderArt56Or57 = .established ∧ reconsiderationSuspended = .established) ∧ shallNotifyFormulatingBodyWithinThreeDays = .established) := by
  cases agencyHasAuthorityUnderArt56Or57 <;> cases reconsiderationSuspended <;> cases shallNotifyFormulatingBodyWithinThreeDays <;> decide

theorem art58_office_notifies_formulating_body_within_three_days_negated_iff (agencyHasAuthorityUnderArt56Or57 : FactStatus) (reconsiderationSuspended : FactStatus) (shallNotifyFormulatingBodyWithinThreeDays : FactStatus) :
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected agencyHasAuthorityUnderArt56Or57 reconsiderationSuspended shallNotifyFormulatingBodyWithinThreeDays = .negated ↔ ((agencyHasAuthorityUnderArt56Or57 = .established ∧ reconsiderationSuspended = .established) ∧ shallNotifyFormulatingBodyWithinThreeDays = .negated) := by
  cases agencyHasAuthorityUnderArt56Or57 <;> cases reconsiderationSuspended <;> cases shallNotifyFormulatingBodyWithinThreeDays <;> decide

theorem art58_office_notifies_formulating_body_within_three_days_gate_undetermined_witness :
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected .undetermined .established .established = .undetermined ∧
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected .established .undetermined .established = .undetermined ∧
    art58OfficeNotifiesFormulatingBodyWithinThreeDays.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art58_office_notifies_formulating_body_within_three_days_provision_article : art58OfficeNotifiesFormulatingBodyWithinThreeDays.provision.article = .ordinary 58 := by decide

theorem art58_formulating_body_submits_reply_within_ten_days_states :
    art58FormulatingBodySubmitsReplyWithinTenDays.expected .established .established = .established ∧
    art58FormulatingBodySubmitsReplyWithinTenDays.expected .established .negated = .negated ∧
    art58FormulatingBodySubmitsReplyWithinTenDays.expected .established .undetermined = .undetermined := by decide

theorem art58_formulating_body_submits_reply_within_ten_days_established_iff (formulatingBodyReceivedWrittenNotice : FactStatus) (shallSubmitWrittenReplyWithinTenDays : FactStatus) :
    art58FormulatingBodySubmitsReplyWithinTenDays.expected formulatingBodyReceivedWrittenNotice shallSubmitWrittenReplyWithinTenDays = .established ↔ (formulatingBodyReceivedWrittenNotice = .established ∧ shallSubmitWrittenReplyWithinTenDays = .established) := by
  cases formulatingBodyReceivedWrittenNotice <;> cases shallSubmitWrittenReplyWithinTenDays <;> decide

theorem art58_formulating_body_submits_reply_within_ten_days_negated_iff (formulatingBodyReceivedWrittenNotice : FactStatus) (shallSubmitWrittenReplyWithinTenDays : FactStatus) :
    art58FormulatingBodySubmitsReplyWithinTenDays.expected formulatingBodyReceivedWrittenNotice shallSubmitWrittenReplyWithinTenDays = .negated ↔ (formulatingBodyReceivedWrittenNotice = .established ∧ shallSubmitWrittenReplyWithinTenDays = .negated) := by
  cases formulatingBodyReceivedWrittenNotice <;> cases shallSubmitWrittenReplyWithinTenDays <;> decide

theorem art58_formulating_body_submits_reply_within_ten_days_gate_undetermined_witness :
    art58FormulatingBodySubmitsReplyWithinTenDays.expected .undetermined .established = .undetermined := by decide

theorem art58_formulating_body_submits_reply_within_ten_days_provision_article : art58FormulatingBodySubmitsReplyWithinTenDays.provision.article = .ordinary 58 := by decide

theorem art58_office_may_require_oral_explanation_states :
    art58OfficeMayRequireOralExplanation.expected .established .established = .established ∧
    art58OfficeMayRequireOralExplanation.expected .established .negated = .negated ∧
    art58OfficeMayRequireOralExplanation.expected .established .undetermined = .undetermined := by decide

theorem art58_office_may_require_oral_explanation_established_iff (officeConsidersNecessary : FactStatus) (mayRequireFormulatingBodyToExplainInPerson : FactStatus) :
    art58OfficeMayRequireOralExplanation.expected officeConsidersNecessary mayRequireFormulatingBodyToExplainInPerson = .established ↔ (officeConsidersNecessary = .established ∧ mayRequireFormulatingBodyToExplainInPerson = .established) := by
  cases officeConsidersNecessary <;> cases mayRequireFormulatingBodyToExplainInPerson <;> decide

theorem art58_office_may_require_oral_explanation_negated_iff (officeConsidersNecessary : FactStatus) (mayRequireFormulatingBodyToExplainInPerson : FactStatus) :
    art58OfficeMayRequireOralExplanation.expected officeConsidersNecessary mayRequireFormulatingBodyToExplainInPerson = .negated ↔ (officeConsidersNecessary = .established ∧ mayRequireFormulatingBodyToExplainInPerson = .negated) := by
  cases officeConsidersNecessary <;> cases mayRequireFormulatingBodyToExplainInPerson <;> decide

theorem art58_office_may_require_oral_explanation_gate_undetermined_witness :
    art58OfficeMayRequireOralExplanation.expected .undetermined .established = .undetermined := by decide

theorem art58_office_may_require_oral_explanation_provision_article : art58OfficeMayRequireOralExplanation.provision.article = .ordinary 58 := by decide

theorem art58_formulating_body_shall_cooperate_states :
    art58FormulatingBodyShallCooperate.expected .established .established = .established ∧
    art58FormulatingBodyShallCooperate.expected .established .negated = .negated ∧
    art58FormulatingBodyShallCooperate.expected .established .undetermined = .undetermined := by decide

theorem art58_formulating_body_shall_cooperate_established_iff (officeRequiresOralExplanation : FactStatus) (formulatingBodyShallCooperate : FactStatus) :
    art58FormulatingBodyShallCooperate.expected officeRequiresOralExplanation formulatingBodyShallCooperate = .established ↔ (officeRequiresOralExplanation = .established ∧ formulatingBodyShallCooperate = .established) := by
  cases officeRequiresOralExplanation <;> cases formulatingBodyShallCooperate <;> decide

theorem art58_formulating_body_shall_cooperate_negated_iff (officeRequiresOralExplanation : FactStatus) (formulatingBodyShallCooperate : FactStatus) :
    art58FormulatingBodyShallCooperate.expected officeRequiresOralExplanation formulatingBodyShallCooperate = .negated ↔ (officeRequiresOralExplanation = .established ∧ formulatingBodyShallCooperate = .negated) := by
  cases officeRequiresOralExplanation <;> cases formulatingBodyShallCooperate <;> decide

theorem art58_formulating_body_shall_cooperate_gate_undetermined_witness :
    art58FormulatingBodyShallCooperate.expected .undetermined .established = .undetermined := by decide

theorem art58_formulating_body_shall_cooperate_provision_article : art58FormulatingBodyShallCooperate.provision.article = .ordinary 58 := by decide

theorem art59_lawful_clause_stated_in_decision_states :
    art59LawfulClauseStatedInDecision.expected .established .established .established = .established ∧
    art59LawfulClauseStatedInDecision.expected .established .established .negated = .negated ∧
    art59LawfulClauseStatedInDecision.expected .established .established .undetermined = .undetermined := by decide

theorem art59_lawful_clause_stated_in_decision_established_iff (agencyHasAuthorityUnderArt56Or57 : FactStatus) (considersClauseLawful : FactStatus) (shallStateInReconsiderationDecision : FactStatus) :
    art59LawfulClauseStatedInDecision.expected agencyHasAuthorityUnderArt56Or57 considersClauseLawful shallStateInReconsiderationDecision = .established ↔ ((agencyHasAuthorityUnderArt56Or57 = .established ∧ considersClauseLawful = .established) ∧ shallStateInReconsiderationDecision = .established) := by
  cases agencyHasAuthorityUnderArt56Or57 <;> cases considersClauseLawful <;> cases shallStateInReconsiderationDecision <;> decide

theorem art59_lawful_clause_stated_in_decision_negated_iff (agencyHasAuthorityUnderArt56Or57 : FactStatus) (considersClauseLawful : FactStatus) (shallStateInReconsiderationDecision : FactStatus) :
    art59LawfulClauseStatedInDecision.expected agencyHasAuthorityUnderArt56Or57 considersClauseLawful shallStateInReconsiderationDecision = .negated ↔ ((agencyHasAuthorityUnderArt56Or57 = .established ∧ considersClauseLawful = .established) ∧ shallStateInReconsiderationDecision = .negated) := by
  cases agencyHasAuthorityUnderArt56Or57 <;> cases considersClauseLawful <;> cases shallStateInReconsiderationDecision <;> decide

theorem art59_lawful_clause_stated_in_decision_gate_undetermined_witness :
    art59LawfulClauseStatedInDecision.expected .undetermined .established .established = .undetermined ∧
    art59LawfulClauseStatedInDecision.expected .established .undetermined .established = .undetermined ∧
    art59LawfulClauseStatedInDecision.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art59_lawful_clause_stated_in_decision_provision_article : art59LawfulClauseStatedInDecision.provision.article = .ordinary 59 := by decide

theorem art59_unlawful_clause_stops_execution_and_orders_correction_states :
    art59UnlawfulClauseStopsExecutionAndOrdersCorrection.expected .established .established .established = .established ∧
    art59UnlawfulClauseStopsExecutionAndOrdersCorrection.expected .established .established .negated = .negated ∧
    art59UnlawfulClauseStopsExecutionAndOrdersCorrection.expected .established .established .undetermined = .undetermined := by decide

theorem art59_unlawful_clause_stops_execution_and_orders_correction_established_iff (clauseExceedsAuthorityOrViolatesHigherLaw : FactStatus) (decidesToStopClauseExecution : FactStatus) (ordersFormulatingBodyToCorrect : FactStatus) :
    art59UnlawfulClauseStopsExecutionAndOrdersCorrection.expected clauseExceedsAuthorityOrViolatesHigherLaw decidesToStopClauseExecution ordersFormulatingBodyToCorrect = .established ↔ (clauseExceedsAuthorityOrViolatesHigherLaw = .established ∧ (decidesToStopClauseExecution = .established ∧ ordersFormulatingBodyToCorrect = .established)) := by
  cases clauseExceedsAuthorityOrViolatesHigherLaw <;> cases decidesToStopClauseExecution <;> cases ordersFormulatingBodyToCorrect <;> decide

theorem art59_unlawful_clause_stops_execution_and_orders_correction_negated_iff (clauseExceedsAuthorityOrViolatesHigherLaw : FactStatus) (decidesToStopClauseExecution : FactStatus) (ordersFormulatingBodyToCorrect : FactStatus) :
    art59UnlawfulClauseStopsExecutionAndOrdersCorrection.expected clauseExceedsAuthorityOrViolatesHigherLaw decidesToStopClauseExecution ordersFormulatingBodyToCorrect = .negated ↔ (clauseExceedsAuthorityOrViolatesHigherLaw = .established ∧ (decidesToStopClauseExecution = .negated ∨ ordersFormulatingBodyToCorrect = .negated)) := by
  cases clauseExceedsAuthorityOrViolatesHigherLaw <;> cases decidesToStopClauseExecution <;> cases ordersFormulatingBodyToCorrect <;> decide

theorem art59_unlawful_clause_stops_execution_and_orders_correction_gate_undetermined_witness :
    art59UnlawfulClauseStopsExecutionAndOrdersCorrection.expected .undetermined .established .established = .undetermined := by decide

theorem art59_unlawful_clause_stops_execution_and_orders_correction_provision_article : art59UnlawfulClauseStopsExecutionAndOrdersCorrection.provision.article = .ordinary 59 := by decide

theorem art60_transferee_replies_within_sixty_days_states :
    art60TransfereeRepliesWithinSixtyDays.expected .established .established = .established ∧
    art60TransfereeRepliesWithinSixtyDays.expected .established .negated = .negated ∧
    art60TransfereeRepliesWithinSixtyDays.expected .established .undetermined = .undetermined := by decide

theorem art60_transferee_replies_within_sixty_days_established_iff (receivedTransferUnderArt56Or57 : FactStatus) (shallReplyWithinSixtyDaysToTransferringAgency : FactStatus) :
    art60TransfereeRepliesWithinSixtyDays.expected receivedTransferUnderArt56Or57 shallReplyWithinSixtyDaysToTransferringAgency = .established ↔ (receivedTransferUnderArt56Or57 = .established ∧ shallReplyWithinSixtyDaysToTransferringAgency = .established) := by
  cases receivedTransferUnderArt56Or57 <;> cases shallReplyWithinSixtyDaysToTransferringAgency <;> decide

theorem art60_transferee_replies_within_sixty_days_negated_iff (receivedTransferUnderArt56Or57 : FactStatus) (shallReplyWithinSixtyDaysToTransferringAgency : FactStatus) :
    art60TransfereeRepliesWithinSixtyDays.expected receivedTransferUnderArt56Or57 shallReplyWithinSixtyDaysToTransferringAgency = .negated ↔ (receivedTransferUnderArt56Or57 = .established ∧ shallReplyWithinSixtyDaysToTransferringAgency = .negated) := by
  cases receivedTransferUnderArt56Or57 <;> cases shallReplyWithinSixtyDaysToTransferringAgency <;> decide

theorem art60_transferee_replies_within_sixty_days_gate_undetermined_witness :
    art60TransfereeRepliesWithinSixtyDays.expected .undetermined .established = .undetermined := by decide

theorem art60_transferee_replies_within_sixty_days_provision_article : art60TransfereeRepliesWithinSixtyDays.provision.article = .ordinary 60 := by decide

theorem art61_decision_making_procedure_states :
    art61DecisionMakingProcedure.expected .established .established .established .established = .established ∧
    art61DecisionMakingProcedure.expected .established .established .established .negated = .negated ∧
    art61DecisionMakingProcedure.expected .established .established .established .undetermined = .undetermined := by decide

theorem art61_decision_making_procedure_established_iff (officeReviewsActAndGivesOpinion : FactStatus) (headOfAgencyAgrees : FactStatus) (collectiveDiscussionPassed : FactStatus) (decisionInNameOfReconsiderationAgency : FactStatus) :
    art61DecisionMakingProcedure.expected officeReviewsActAndGivesOpinion headOfAgencyAgrees collectiveDiscussionPassed decisionInNameOfReconsiderationAgency = .established ↔ ((officeReviewsActAndGivesOpinion = .established ∧ (headOfAgencyAgrees = .established ∨ collectiveDiscussionPassed = .established)) ∧ decisionInNameOfReconsiderationAgency = .established) := by
  cases officeReviewsActAndGivesOpinion <;> cases headOfAgencyAgrees <;> cases collectiveDiscussionPassed <;> cases decisionInNameOfReconsiderationAgency <;> decide

theorem art61_decision_making_procedure_gate_undetermined_witness :
    art61DecisionMakingProcedure.expected .established .established .undetermined .established = .established ∧
    art61DecisionMakingProcedure.expected .established .undetermined .established .established = .established ∧
    art61DecisionMakingProcedure.expected .undetermined .established .established .established = .undetermined ∧
    art61DecisionMakingProcedure.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art61_decision_making_procedure_provision_article : art61DecisionMakingProcedure.provision.article = .ordinary 61 := by decide

theorem art61_decision_after_hearing_states :
    art61DecisionAfterHearing.expected .established .established .established = .established ∧
    art61DecisionAfterHearing.expected .established .established .negated = .negated ∧
    art61DecisionAfterHearing.expected .established .established .undetermined = .undetermined := by decide

theorem art61_decision_after_hearing_established_iff (caseWentThroughHearing : FactStatus) (decisionBasedOnHearingRecordAndFoundFacts : FactStatus) (decisionAccordingToLaw : FactStatus) :
    art61DecisionAfterHearing.expected caseWentThroughHearing decisionBasedOnHearingRecordAndFoundFacts decisionAccordingToLaw = .established ↔ (caseWentThroughHearing = .established ∧ (decisionBasedOnHearingRecordAndFoundFacts = .established ∧ decisionAccordingToLaw = .established)) := by
  cases caseWentThroughHearing <;> cases decisionBasedOnHearingRecordAndFoundFacts <;> cases decisionAccordingToLaw <;> decide

theorem art61_decision_after_hearing_negated_iff (caseWentThroughHearing : FactStatus) (decisionBasedOnHearingRecordAndFoundFacts : FactStatus) (decisionAccordingToLaw : FactStatus) :
    art61DecisionAfterHearing.expected caseWentThroughHearing decisionBasedOnHearingRecordAndFoundFacts decisionAccordingToLaw = .negated ↔ (caseWentThroughHearing = .established ∧ (decisionBasedOnHearingRecordAndFoundFacts = .negated ∨ decisionAccordingToLaw = .negated)) := by
  cases caseWentThroughHearing <;> cases decisionBasedOnHearingRecordAndFoundFacts <;> cases decisionAccordingToLaw <;> decide

theorem art61_decision_after_hearing_gate_undetermined_witness :
    art61DecisionAfterHearing.expected .undetermined .established .established = .undetermined := by decide

theorem art61_decision_after_hearing_provision_article : art61DecisionAfterHearing.provision.article = .ordinary 61 := by decide

theorem art61_advisory_opinion_as_important_reference_states :
    art61AdvisoryOpinionAsImportantReference.expected .established .established = .established ∧
    art61AdvisoryOpinionAsImportantReference.expected .established .negated = .negated ∧
    art61AdvisoryOpinionAsImportantReference.expected .established .undetermined = .undetermined := by decide

theorem art61_advisory_opinion_as_important_reference_established_iff (advisoryOpinionRequestedFromCommittee : FactStatus) (shallTreatAsImportantReference : FactStatus) :
    art61AdvisoryOpinionAsImportantReference.expected advisoryOpinionRequestedFromCommittee shallTreatAsImportantReference = .established ↔ (advisoryOpinionRequestedFromCommittee = .established ∧ shallTreatAsImportantReference = .established) := by
  cases advisoryOpinionRequestedFromCommittee <;> cases shallTreatAsImportantReference <;> decide

theorem art61_advisory_opinion_as_important_reference_negated_iff (advisoryOpinionRequestedFromCommittee : FactStatus) (shallTreatAsImportantReference : FactStatus) :
    art61AdvisoryOpinionAsImportantReference.expected advisoryOpinionRequestedFromCommittee shallTreatAsImportantReference = .negated ↔ (advisoryOpinionRequestedFromCommittee = .established ∧ shallTreatAsImportantReference = .negated) := by
  cases advisoryOpinionRequestedFromCommittee <;> cases shallTreatAsImportantReference <;> decide

theorem art61_advisory_opinion_as_important_reference_gate_undetermined_witness :
    art61AdvisoryOpinionAsImportantReference.expected .undetermined .established = .undetermined := by decide

theorem art61_advisory_opinion_as_important_reference_provision_article : art61AdvisoryOpinionAsImportantReference.provision.article = .ordinary 61 := by decide

theorem art62_ordinary_procedure_sixty_days_and_exception_states :
    (art62OrdinaryProcedureSixtyDaysAndException.expected .established .established .established).1 = .established ∧ (art62OrdinaryProcedureSixtyDaysAndException.expected .established .established .established).2 = .established ∧
    (art62OrdinaryProcedureSixtyDaysAndException.expected .established .negated .established).1 = .negated ∧ (art62OrdinaryProcedureSixtyDaysAndException.expected .established .negated .established).2 = .established ∧
    (art62OrdinaryProcedureSixtyDaysAndException.expected .established .undetermined .established).1 = .undetermined ∧ (art62OrdinaryProcedureSixtyDaysAndException.expected .established .undetermined .established).2 = .established ∧
    (art62OrdinaryProcedureSixtyDaysAndException.expected .established .established .undetermined).1 = .established ∧ (art62OrdinaryProcedureSixtyDaysAndException.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art62_ordinary_procedure_sixty_days_and_exception_components_distinct :
    (art62OrdinaryProcedureSixtyDaysAndException.expected .established .established .negated).1 = .established ∧ (art62OrdinaryProcedureSixtyDaysAndException.expected .established .established .negated).2 = .negated := by decide

theorem art62_ordinary_procedure_sixty_days_and_exception_gate_undetermined_witness :
    (art62OrdinaryProcedureSixtyDaysAndException.expected .undetermined .established .established).1 = .undetermined ∧ (art62OrdinaryProcedureSixtyDaysAndException.expected .undetermined .established .established).2 = .established := by decide

theorem art62_ordinary_procedure_sixty_days_and_exception_provision_article : art62OrdinaryProcedureSixtyDaysAndException.provision.article = .ordinary 62 := by decide

theorem art62_extension_and_thirty_day_cap_states :
    (art62ExtensionAndThirtyDayCap.expected .established .established .established .established).1 = .established ∧ (art62ExtensionAndThirtyDayCap.expected .established .established .established .established).2 = .established ∧
    (art62ExtensionAndThirtyDayCap.expected .established .established .negated .established).1 = .negated ∧ (art62ExtensionAndThirtyDayCap.expected .established .established .negated .established).2 = .established ∧
    (art62ExtensionAndThirtyDayCap.expected .established .established .undetermined .established).1 = .undetermined ∧ (art62ExtensionAndThirtyDayCap.expected .established .established .undetermined .established).2 = .established ∧
    (art62ExtensionAndThirtyDayCap.expected .established .established .established .undetermined).1 = .established ∧ (art62ExtensionAndThirtyDayCap.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art62_extension_and_thirty_day_cap_components_distinct :
    (art62ExtensionAndThirtyDayCap.expected .established .established .established .negated).1 = .established ∧ (art62ExtensionAndThirtyDayCap.expected .established .established .established .negated).2 = .negated := by decide

theorem art62_extension_and_thirty_day_cap_gate_undetermined_witness :
    (art62ExtensionAndThirtyDayCap.expected .established .undetermined .established .established).1 = .undetermined ∧ (art62ExtensionAndThirtyDayCap.expected .established .undetermined .established .established).2 = .established ∧
    (art62ExtensionAndThirtyDayCap.expected .undetermined .established .established .established).1 = .undetermined ∧ (art62ExtensionAndThirtyDayCap.expected .undetermined .established .established .established).2 = .established ∧
    (art62ExtensionAndThirtyDayCap.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art62ExtensionAndThirtyDayCap.expected .undetermined .undetermined .established .established).2 = .established := by decide

theorem art62_extension_and_thirty_day_cap_provision_article : art62ExtensionAndThirtyDayCap.provision.article = .ordinary 62 := by decide

theorem art62_summary_procedure_thirty_days_states :
    art62SummaryProcedureThirtyDays.expected .established .established = .established ∧
    art62SummaryProcedureThirtyDays.expected .established .negated = .negated ∧
    art62SummaryProcedureThirtyDays.expected .established .undetermined = .undetermined := by decide

theorem art62_summary_procedure_thirty_days_established_iff (caseUnderSummaryProcedure : FactStatus) (shallDecideWithinThirtyDays : FactStatus) :
    art62SummaryProcedureThirtyDays.expected caseUnderSummaryProcedure shallDecideWithinThirtyDays = .established ↔ (caseUnderSummaryProcedure = .established ∧ shallDecideWithinThirtyDays = .established) := by
  cases caseUnderSummaryProcedure <;> cases shallDecideWithinThirtyDays <;> decide

theorem art62_summary_procedure_thirty_days_negated_iff (caseUnderSummaryProcedure : FactStatus) (shallDecideWithinThirtyDays : FactStatus) :
    art62SummaryProcedureThirtyDays.expected caseUnderSummaryProcedure shallDecideWithinThirtyDays = .negated ↔ (caseUnderSummaryProcedure = .established ∧ shallDecideWithinThirtyDays = .negated) := by
  cases caseUnderSummaryProcedure <;> cases shallDecideWithinThirtyDays <;> decide

theorem art62_summary_procedure_thirty_days_gate_undetermined_witness :
    art62SummaryProcedureThirtyDays.expected .undetermined .established = .undetermined := by decide

theorem art62_summary_procedure_thirty_days_provision_article : art62SummaryProcedureThirtyDays.provision.article = .ordinary 62 := by decide

theorem art63_alteration_decision_on_statutory_circumstances_states :
    art63AlterationDecisionOnStatutoryCircumstances.expected .established .established = .established ∧
    art63AlterationDecisionOnStatutoryCircumstances.expected .established .negated = .negated ∧
    art63AlterationDecisionOnStatutoryCircumstances.expected .established .undetermined = .undetermined := by decide

theorem art63_alteration_decision_on_statutory_circumstances_established_iff (oneOfStatutoryCircumstancesForAlteration : FactStatus) (decidesToAlterAdministrativeAct : FactStatus) :
    art63AlterationDecisionOnStatutoryCircumstances.expected oneOfStatutoryCircumstancesForAlteration decidesToAlterAdministrativeAct = .established ↔ (oneOfStatutoryCircumstancesForAlteration = .established ∧ decidesToAlterAdministrativeAct = .established) := by
  cases oneOfStatutoryCircumstancesForAlteration <;> cases decidesToAlterAdministrativeAct <;> decide

theorem art63_alteration_decision_on_statutory_circumstances_negated_iff (oneOfStatutoryCircumstancesForAlteration : FactStatus) (decidesToAlterAdministrativeAct : FactStatus) :
    art63AlterationDecisionOnStatutoryCircumstances.expected oneOfStatutoryCircumstancesForAlteration decidesToAlterAdministrativeAct = .negated ↔ (oneOfStatutoryCircumstancesForAlteration = .established ∧ decidesToAlterAdministrativeAct = .negated) := by
  cases oneOfStatutoryCircumstancesForAlteration <;> cases decidesToAlterAdministrativeAct <;> decide

theorem art63_alteration_decision_on_statutory_circumstances_gate_undetermined_witness :
    art63AlterationDecisionOnStatutoryCircumstances.expected .undetermined .established = .undetermined := by decide

theorem art63_alteration_decision_on_statutory_circumstances_provision_article : art63AlterationDecisionOnStatutoryCircumstances.provision.article = .ordinary 63 := by decide

theorem art63_no_more_disadvantageous_alteration_and_exception_states :
    (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .established .established).1 = .established ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .established .established).2 = .established ∧
    (art63NoMoreDisadvantageousAlterationAndException.expected .established .negated .established .established).1 = .negated ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .established .negated .established .established).2 = .established ∧
    (art63NoMoreDisadvantageousAlterationAndException.expected .established .undetermined .established .established).1 = .undetermined ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .established .undetermined .established .established).2 = .established ∧
    (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .established .undetermined).1 = .established ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art63_no_more_disadvantageous_alteration_and_exception_components_distinct :
    (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .established .negated).1 = .established ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .established .negated).2 = .negated := by decide

theorem art63_no_more_disadvantageous_alteration_and_exception_gate_undetermined_witness :
    (art63NoMoreDisadvantageousAlterationAndException.expected .undetermined .established .established .established).1 = .undetermined ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .undetermined .established .established .established).2 = .established ∧
    (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .undetermined .established).1 = .established ∧ (art63NoMoreDisadvantageousAlterationAndException.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art63_no_more_disadvantageous_alteration_and_exception_provision_article : art63NoMoreDisadvantageousAlterationAndException.provision.article = .ordinary 63 := by decide

theorem art64_revocation_and_discretion_to_order_new_act_states :
    (art64RevocationAndDiscretionToOrderNewAct.expected .established .established .established).1 = .established ∧ (art64RevocationAndDiscretionToOrderNewAct.expected .established .established .established).2 = .established ∧
    (art64RevocationAndDiscretionToOrderNewAct.expected .established .negated .established).1 = .negated ∧ (art64RevocationAndDiscretionToOrderNewAct.expected .established .negated .established).2 = .established ∧
    (art64RevocationAndDiscretionToOrderNewAct.expected .established .undetermined .established).1 = .undetermined ∧ (art64RevocationAndDiscretionToOrderNewAct.expected .established .undetermined .established).2 = .established ∧
    (art64RevocationAndDiscretionToOrderNewAct.expected .established .established .undetermined).1 = .established ∧ (art64RevocationAndDiscretionToOrderNewAct.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art64_revocation_and_discretion_to_order_new_act_components_distinct :
    (art64RevocationAndDiscretionToOrderNewAct.expected .established .established .negated).1 = .established ∧ (art64RevocationAndDiscretionToOrderNewAct.expected .established .established .negated).2 = .negated := by decide

theorem art64_revocation_and_discretion_to_order_new_act_gate_undetermined_witness :
    (art64RevocationAndDiscretionToOrderNewAct.expected .undetermined .established .established).1 = .undetermined ∧ (art64RevocationAndDiscretionToOrderNewAct.expected .undetermined .established .established).2 = .established := by decide

theorem art64_revocation_and_discretion_to_order_new_act_provision_article : art64RevocationAndDiscretionToOrderNewAct.provision.article = .ordinary 64 := by decide

theorem art64_no_identical_new_act_and_procedure_exception_states :
    (art64NoIdenticalNewActAndProcedureException.expected .established .established .established .established).1 = .established ∧ (art64NoIdenticalNewActAndProcedureException.expected .established .established .established .established).2 = .established ∧
    (art64NoIdenticalNewActAndProcedureException.expected .established .negated .established .established).1 = .negated ∧ (art64NoIdenticalNewActAndProcedureException.expected .established .negated .established .established).2 = .established ∧
    (art64NoIdenticalNewActAndProcedureException.expected .established .undetermined .established .established).1 = .undetermined ∧ (art64NoIdenticalNewActAndProcedureException.expected .established .undetermined .established .established).2 = .established ∧
    (art64NoIdenticalNewActAndProcedureException.expected .established .established .established .undetermined).1 = .established ∧ (art64NoIdenticalNewActAndProcedureException.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art64_no_identical_new_act_and_procedure_exception_components_distinct :
    (art64NoIdenticalNewActAndProcedureException.expected .established .established .established .negated).1 = .established ∧ (art64NoIdenticalNewActAndProcedureException.expected .established .established .established .negated).2 = .negated := by decide

theorem art64_no_identical_new_act_and_procedure_exception_gate_undetermined_witness :
    (art64NoIdenticalNewActAndProcedureException.expected .undetermined .established .established .established).1 = .undetermined ∧ (art64NoIdenticalNewActAndProcedureException.expected .undetermined .established .established .established).2 = .established ∧
    (art64NoIdenticalNewActAndProcedureException.expected .established .established .undetermined .established).1 = .established ∧ (art64NoIdenticalNewActAndProcedureException.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art64_no_identical_new_act_and_procedure_exception_provision_article : art64NoIdenticalNewActAndProcedureException.provision.article = .ordinary 64 := by decide

theorem art65_confirm_unlawful_without_revocation_states :
    (art65ConfirmUnlawfulWithoutRevocation.expected .established .established .established).1 = .established ∧ (art65ConfirmUnlawfulWithoutRevocation.expected .established .established .established).2 = .established ∧
    (art65ConfirmUnlawfulWithoutRevocation.expected .established .negated .established).1 = .negated ∧ (art65ConfirmUnlawfulWithoutRevocation.expected .established .negated .established).2 = .established ∧
    (art65ConfirmUnlawfulWithoutRevocation.expected .established .undetermined .established).1 = .undetermined ∧ (art65ConfirmUnlawfulWithoutRevocation.expected .established .undetermined .established).2 = .established ∧
    (art65ConfirmUnlawfulWithoutRevocation.expected .established .established .undetermined).1 = .established ∧ (art65ConfirmUnlawfulWithoutRevocation.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art65_confirm_unlawful_without_revocation_components_distinct :
    (art65ConfirmUnlawfulWithoutRevocation.expected .established .established .negated).1 = .established ∧ (art65ConfirmUnlawfulWithoutRevocation.expected .established .established .negated).2 = .negated := by decide

theorem art65_confirm_unlawful_without_revocation_gate_undetermined_witness :
    (art65ConfirmUnlawfulWithoutRevocation.expected .undetermined .established .established).1 = .undetermined ∧ (art65ConfirmUnlawfulWithoutRevocation.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art65_confirm_unlawful_without_revocation_provision_article : art65ConfirmUnlawfulWithoutRevocation.provision.article = .ordinary 65 := by decide

theorem art65_confirm_unlawful_without_revocation_or_performance_states :
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected .established .established .established = .established ∧
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected .established .established .negated = .negated ∧
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected .established .established .undetermined = .undetermined := by decide

theorem art65_confirm_unlawful_without_revocation_or_performance_established_iff (oneOfStatutoryCircumstances : FactStatus) (noNeedToRevokeOrOrderPerformance : FactStatus) (confirmsAdministrativeActUnlawful : FactStatus) :
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected oneOfStatutoryCircumstances noNeedToRevokeOrOrderPerformance confirmsAdministrativeActUnlawful = .established ↔ ((oneOfStatutoryCircumstances = .established ∧ noNeedToRevokeOrOrderPerformance = .established) ∧ confirmsAdministrativeActUnlawful = .established) := by
  cases oneOfStatutoryCircumstances <;> cases noNeedToRevokeOrOrderPerformance <;> cases confirmsAdministrativeActUnlawful <;> decide

theorem art65_confirm_unlawful_without_revocation_or_performance_negated_iff (oneOfStatutoryCircumstances : FactStatus) (noNeedToRevokeOrOrderPerformance : FactStatus) (confirmsAdministrativeActUnlawful : FactStatus) :
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected oneOfStatutoryCircumstances noNeedToRevokeOrOrderPerformance confirmsAdministrativeActUnlawful = .negated ↔ ((oneOfStatutoryCircumstances = .established ∧ noNeedToRevokeOrOrderPerformance = .established) ∧ confirmsAdministrativeActUnlawful = .negated) := by
  cases oneOfStatutoryCircumstances <;> cases noNeedToRevokeOrOrderPerformance <;> cases confirmsAdministrativeActUnlawful <;> decide

theorem art65_confirm_unlawful_without_revocation_or_performance_gate_undetermined_witness :
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected .established .undetermined .established = .undetermined ∧
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected .undetermined .established .established = .undetermined ∧
    art65ConfirmUnlawfulWithoutRevocationOrPerformance.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art65_confirm_unlawful_without_revocation_or_performance_provision_article : art65ConfirmUnlawfulWithoutRevocationOrPerformance.provision.article = .ordinary 65 := by decide

theorem art66_order_performance_within_period_states :
    art66OrderPerformanceWithinPeriod.expected .established .established = .established ∧
    art66OrderPerformanceWithinPeriod.expected .established .negated = .negated ∧
    art66OrderPerformanceWithinPeriod.expected .established .undetermined = .undetermined := by decide

theorem art66_order_performance_within_period_established_iff (respondentFailsToPerformStatutoryDuty : FactStatus) (decidesPerformanceWithinPeriod : FactStatus) :
    art66OrderPerformanceWithinPeriod.expected respondentFailsToPerformStatutoryDuty decidesPerformanceWithinPeriod = .established ↔ (respondentFailsToPerformStatutoryDuty = .established ∧ decidesPerformanceWithinPeriod = .established) := by
  cases respondentFailsToPerformStatutoryDuty <;> cases decidesPerformanceWithinPeriod <;> decide

theorem art66_order_performance_within_period_negated_iff (respondentFailsToPerformStatutoryDuty : FactStatus) (decidesPerformanceWithinPeriod : FactStatus) :
    art66OrderPerformanceWithinPeriod.expected respondentFailsToPerformStatutoryDuty decidesPerformanceWithinPeriod = .negated ↔ (respondentFailsToPerformStatutoryDuty = .established ∧ decidesPerformanceWithinPeriod = .negated) := by
  cases respondentFailsToPerformStatutoryDuty <;> cases decidesPerformanceWithinPeriod <;> decide

theorem art66_order_performance_within_period_gate_undetermined_witness :
    art66OrderPerformanceWithinPeriod.expected .undetermined .established = .undetermined := by decide

theorem art66_order_performance_within_period_provision_article : art66OrderPerformanceWithinPeriod.provision.article = .ordinary 66 := by decide

theorem art67_confirm_void_on_application_states :
    art67ConfirmVoidOnApplication.expected .established .established .established = .established ∧
    art67ConfirmVoidOnApplication.expected .established .established .negated = .negated ∧
    art67ConfirmVoidOnApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art67_confirm_void_on_application_established_iff (majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis : FactStatus) (applicantAppliesToConfirmInvalidity : FactStatus) (confirmsAdministrativeActVoid : FactStatus) :
    art67ConfirmVoidOnApplication.expected majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis applicantAppliesToConfirmInvalidity confirmsAdministrativeActVoid = .established ↔ ((majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis = .established ∧ applicantAppliesToConfirmInvalidity = .established) ∧ confirmsAdministrativeActVoid = .established) := by
  cases majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis <;> cases applicantAppliesToConfirmInvalidity <;> cases confirmsAdministrativeActVoid <;> decide

theorem art67_confirm_void_on_application_negated_iff (majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis : FactStatus) (applicantAppliesToConfirmInvalidity : FactStatus) (confirmsAdministrativeActVoid : FactStatus) :
    art67ConfirmVoidOnApplication.expected majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis applicantAppliesToConfirmInvalidity confirmsAdministrativeActVoid = .negated ↔ ((majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis = .established ∧ applicantAppliesToConfirmInvalidity = .established) ∧ confirmsAdministrativeActVoid = .negated) := by
  cases majorAndObviousUnlawfulnessSuchAsNoQualificationOrNoBasis <;> cases applicantAppliesToConfirmInvalidity <;> cases confirmsAdministrativeActVoid <;> decide

theorem art67_confirm_void_on_application_gate_undetermined_witness :
    art67ConfirmVoidOnApplication.expected .established .undetermined .established = .undetermined ∧
    art67ConfirmVoidOnApplication.expected .undetermined .established .established = .undetermined ∧
    art67ConfirmVoidOnApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art67_confirm_void_on_application_provision_article : art67ConfirmVoidOnApplication.provision.article = .ordinary 67 := by decide

theorem art68_uphold_on_five_cumulative_findings_states :
    art68UpholdOnFiveCumulativeFindings.expected .established .established .established .established .established .established = .established ∧
    art68UpholdOnFiveCumulativeFindings.expected .established .established .established .established .established .negated = .negated ∧
    art68UpholdOnFiveCumulativeFindings.expected .established .established .established .established .established .undetermined = .undetermined := by decide

theorem art68_uphold_on_five_cumulative_findings_gate_undetermined_witness :
    art68UpholdOnFiveCumulativeFindings.expected .established .established .established .established .undetermined .established = .undetermined ∧
    art68UpholdOnFiveCumulativeFindings.expected .established .established .undetermined .established .established .established = .undetermined ∧
    art68UpholdOnFiveCumulativeFindings.expected .established .undetermined .established .established .established .established = .undetermined ∧
    art68UpholdOnFiveCumulativeFindings.expected .undetermined .established .established .established .established .established = .undetermined ∧
    art68UpholdOnFiveCumulativeFindings.expected .established .established .established .undetermined .established .established = .undetermined ∧
    art68UpholdOnFiveCumulativeFindings.expected .undetermined .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art68_uphold_on_five_cumulative_findings_provision_article : art68UpholdOnFiveCumulativeFindings.provision.article = .ordinary 68 := by decide

theorem art69_reject_request_on_no_duty_or_prior_performance_states :
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .established .established .established .established = .established ∧
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .established .established .established .negated = .negated ∧
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .established .established .established .undetermined = .undetermined := by decide

theorem art69_reject_request_on_no_duty_or_prior_performance_established_iff (acceptedApplicationAllegingNonPerformance : FactStatus) (respondentHasNoCorrespondingStatutoryDuty : FactStatus) (respondentPerformedBeforeAcceptance : FactStatus) (decidesToRejectReconsiderationRequest : FactStatus) :
    art69RejectRequestOnNoDutyOrPriorPerformance.expected acceptedApplicationAllegingNonPerformance respondentHasNoCorrespondingStatutoryDuty respondentPerformedBeforeAcceptance decidesToRejectReconsiderationRequest = .established ↔ ((acceptedApplicationAllegingNonPerformance = .established ∧ (respondentHasNoCorrespondingStatutoryDuty = .established ∨ respondentPerformedBeforeAcceptance = .established)) ∧ decidesToRejectReconsiderationRequest = .established) := by
  cases acceptedApplicationAllegingNonPerformance <;> cases respondentHasNoCorrespondingStatutoryDuty <;> cases respondentPerformedBeforeAcceptance <;> cases decidesToRejectReconsiderationRequest <;> decide

theorem art69_reject_request_on_no_duty_or_prior_performance_gate_undetermined_witness :
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .undetermined .established .established .established = .undetermined ∧
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .established .undetermined .established .established = .established ∧
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .established .established .undetermined .established = .established ∧
    art69RejectRequestOnNoDutyOrPriorPerformance.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art69_reject_request_on_no_duty_or_prior_performance_provision_article : art69RejectRequestOnNoDutyOrPriorPerformance.provision.article = .ordinary 69 := by decide

end CnLaw.Semantics.Administrative.Reconsideration.IncidentalReviewAndDecisions
