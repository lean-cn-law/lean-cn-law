import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政复议法》第22—29、31、33—38条 · 申请方式、管辖、受理补正与审理程序启动
2023-09-01 第十四届全国人民代表大会常务委员会第五次会议修订通过，2024-01-01 施行，共 7 章 90 条。
版别键取修订通过日 2023-09-01，与 corpus/national/cn_04_036/source.json
（edition 2023-09-01、effective 2024-01-01、kind consolidated_edition、
mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；1999 年通过、2009/2017 年修正的
旧版条号体系已被 2023 修订整体重排，本专题一律用 2023 修订版条号，旧版条号陷阱已排除。
官方法条全文（国家法律法规数据库 flk.npc.gov.cn 现行有效文本、中国人大网公布文本）与仓库固定镜像
CnLawNational.N.Administrative.S036（Part001/Part002，i_40—i_72 对应 s_22—s_38，
31 条目标逐字引文）及 corpus/national/cn_04_036/articles 逐条语料三方双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Reconsideration，覆盖第22—29、31、33—38条共15条：
书面与口头申请、提交渠道与互联网申请渠道、当场记录与分别申请、复议前置与告知义务、地方政府与国务院部门管辖、
派出机关与派出机构管辖、向国务院申请裁决、垂直领导机关管辖、选择管辖、受理与诉讼的相互排斥、补正通知与
视为放弃、转致第30条、受理后驳回、起诉期限、上级监督与直接受理、普通程序与简易程序选择、保密义务、
审理依据与自治条例单行条例、上级提审与下级报请决定。
同法既有登记分片覆盖第20、21、30、39、41、48、54、70、73、74、78条；第30条已登记、第32条在审 #2664，
两条均从本专题剔除；在审专题仅主张第1—19条（#4134）与第55—69条（#4143）；
CLOSED 未合并 #3629（第20、30、31、62条）不构成在审或已合并冲突，本专题区间零重叠。

第23条第1款、第24条第1款、第25条第1款的镜像引文止于引导句冒号，第35条第1款止于前段
「申请人有权向上级行政机关反映」；列举项与前段情形在逐条语料、externalFacts 与双语映射披露，
不虚构镜像不存在的引文字句，也不把列举项建成有限枚举。
第22、23、24、26、28、36条的二分量输出逐分量锁死；第29条两款禁止规范以被禁止事实成立为触发作恒等映射、
不以 .not 倒置；第24条第4款、第26条与第28条的择一授权作独立分量、不否定一般规则。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼三值表达：合取由 negated
主导、析取由 established 主导，未核实事实保持 undetermined。「可以」裁量授权与「应当」羁束义务
分列；禁止与排除性定义不以取反倒置含义，排除以失败关闭门控表达；法定例外与但书作独立门控、不否定一般规则；
授权、受理与必要条作失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；
开放列举与兜底由外部事实核定，不臆断穷尽；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
书面困难、法定情形与管辖列举项、派出机构设立、垂直领导机关、补正事项与正当理由、必要时、
程序适用条件、法定依据与自治条例单行条例等开放列举、开放概念与转致内容均由外部核定；
本模块不硬编码天数、金额或比例，不以裸 Nat 表达日期；期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核。

信源状态：官方现行全文 + 仓库固定镜像 CnLawNational.N.Administrative.S036 +
corpus/national/cn_04_036/articles 逐条语料三方双向逐字核定；法大大睿契法律检索工具在本轮
运行前探测未检出可用连接，故未使用；gov.cn/npc.gov.cn 旧公报链跳转首页时回退固定镜像与逐条
语料并在此披露；未使用任何案号识别工具认定案号真实性；仅引法定原文，未复制受版权保护的释义或评注。
-/

namespace CnLaw.Semantics.Administrative.Reconsideration.ApplicationJurisdictionAndAcceptance
open CnLaw CnLaw.Organization

/-- 申请人申请行政复议，可以书面申请；书面申请有困难的，也可以口头申请 -/
@[legal_model] def art22WrittenAndOralApplicationAuthorisations : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 22) "1"
       "申请人申请行政复议，可以书面申请；书面申请有困难的，也可以口头申请。"
     methods := [.literal, .systematic]
     conclusion := "申请人申请行政复议，可以书面申请；书面申请有困难的，也可以口头申请"
     scopeNote := "按二分量逐分量锁死：第一分量「可以书面申请」为裁量授权，以提出行政复议申请为必要条失败关闭门控；第二分量「书面申请有困难的，也可以口头申请」以提出申请与书面申请有困难两项合取作失败关闭门控，为独立裁量授权。两个分量不互推，授权均不编码为羁束义务，书面困难为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["申请人申请行政复议", "可以书面申请", "书面申请有困难的", "也可以口头申请"] },
   fun appliesForReconsideration mayApplyInWriting difficultyWithWrittenApplication mayApplyOrally => (if appliesForReconsideration = .established then mayApplyInWriting else .undetermined, if (appliesForReconsideration).and (difficultyWithWrittenApplication) = .established then mayApplyOrally else .undetermined)⟩

/-- 书面申请的，可以通过邮寄或者行政复议机关指定的互联网渠道等方式提交行政复议申请书，也可以当面提交行政复议申请书。行政机关通过互联网渠道送达行政行为决定书的，应当同时提供提交行政复议申请书的互联网渠道 -/
@[legal_model] def art22SubmissionChannelsAndInternetProvision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 22) "2"
       "书面申请的，可以通过邮寄或者行政复议机关指定的互联网渠道等方式提交行政复议申请书，也可以当面提交行政复议申请书。行政机关通过互联网渠道送达行政行为决定书的，应当同时提供提交行政复议申请书的互联网渠道。"
     methods := [.literal, .systematic]
     conclusion := "书面申请的，可以通过邮寄或者行政复议机关指定的互联网渠道等方式提交行政复议申请书，也可以当面提交行政复议申请书。行政机关通过互联网渠道送达行政行为决定书的，应当同时提供提交行政复议申请书的互联网渠道"
     scopeNote := "按二分量逐分量锁死：第一分量以书面申请为必要条门控，触发邮寄、复议机关指定的互联网渠道等方式或者当面提交申请书作 established 主导择一析取的裁量授权，「等」为开放列举由外部核定、不建有限枚举；第二分量为独立羁束义务，以行政机关通过互联网渠道送达决定书为必要条门控，触发应当同时提供提交申请书的互联网渠道。两个分量不互推，羁束义务不弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["书面申请的", "可以通过邮寄或者行政复议机关指定的互联网渠道等方式提交行政复议申请书", "也可以当面提交行政复议申请书", "行政机关通过互联网渠道送达行政行为决定书的", "应当同时提供提交行政复议申请书的互联网渠道"] },
   fun applicationInWriting maySubmitByPostOrDesignatedInternetChannel maySubmitInPerson decisionServedViaInternet shallProvideInternetApplicationChannel => (if applicationInWriting = .established then (maySubmitByPostOrDesignatedInternetChannel).or (maySubmitInPerson) else .undetermined, if decisionServedViaInternet = .established then shallProvideInternetApplicationChannel else .undetermined)⟩

/-- 口头申请的，行政复议机关应当当场记录申请人的基本情况、行政复议请求、申请行政复议的主要事实、理由和时间 -/
@[legal_model] def art22OralApplicationOnSiteRecordDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 22) "3"
       "口头申请的，行政复议机关应当当场记录申请人的基本情况、行政复议请求、申请行政复议的主要事实、理由和时间。"
     methods := [.literal, .systematic]
     conclusion := "口头申请的，行政复议机关应当当场记录申请人的基本情况、行政复议请求、申请行政复议的主要事实、理由和时间"
     scopeNote := "「口头申请的，行政复议机关应当当场记录」为羁束义务，以口头申请为必要条失败关闭门控，触发当场记录与记录事项两项并列合取、由 negated 主导；基本情况、复议请求、主要事实、理由和时间为法条列举的记录事项，不臆造记录形式或逾期后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["口头申请的", "行政复议机关应当当场记录", "申请人的基本情况、行政复议请求、申请行政复议的主要事实、理由和时间"] },
   fun oralApplication shallRecordOnSite recordCoversBasicInfoClaimFactsReasonsAndTime => if oralApplication = .established then (shallRecordOnSite).and (recordCoversBasicInfoClaimFactsReasonsAndTime) else .undetermined⟩

/-- 申请人对两个以上行政行为不服的，应当分别申请行政复议 -/
@[legal_model] def art22SeparateApplicationsForMultipleActs : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 22) "4"
       "申请人对两个以上行政行为不服的，应当分别申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "申请人对两个以上行政行为不服的，应当分别申请行政复议"
     scopeNote := "「申请人对两个以上行政行为不服的，应当分别申请行政复议」为羁束义务，以对两个以上行政行为不服为必要条失败关闭门控；不把羁束义务弱化为可以，不外推为合并审理或分别受理的后果，两个以上的计数由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["申请人对两个以上行政行为不服的", "应当分别申请行政复议"] },
   fun dissatisfiedWithTwoOrMoreAdministrativeActs shallApplySeparately => if dissatisfiedWithTwoOrMoreAdministrativeActs = .established then shallApplySeparately else .undetermined⟩

/-- 有下列情形之一的，申请人应当先向行政复议机关申请行政复议，对行政复议决定不服的，可以再依法向人民法院提起行政诉讼 -/
@[legal_model] def art23ReconsiderationPrerequisiteAndSubsequentLitigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 23) "1"
       "有下列情形之一的，申请人应当先向行政复议机关申请行政复议，对行政复议决定不服的，可以再依法向人民法院提起行政诉讼："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，申请人应当先向行政复议机关申请行政复议，对行政复议决定不服的，可以再依法向人民法院提起行政诉讼"
     scopeNote := "镜像引文止于「有下列情形之一的」引导句冒号，列举项文字在逐条语料与 externalFacts 披露、不虚构；按二分量逐分量锁死：第一分量以法定情形之一为必要条失败关闭门控，触发「应当先向行政复议机关申请行政复议」的羁束义务；第二分量以法定情形之一成立且对复议决定不服两项合取作门控，触发「可以再依法向人民法院提起行政诉讼」的裁量授权。情形清单作开放列举由外部核定、不建有限枚举，两个分量不互推，羁束义务与裁量授权不混同。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有下列情形之一的", "申请人应当先向行政复议机关申请行政复议", "对行政复议决定不服的", "可以再依法向人民法院提起行政诉讼", "第23条第1款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun oneOfStatutoryPrerequisiteCircumstances shallFirstApplyForReconsideration dissatisfiedWithReconsiderationDecision mayThenBringAdministrativeLitigation => (if oneOfStatutoryPrerequisiteCircumstances = .established then shallFirstApplyForReconsideration else .undetermined, if (oneOfStatutoryPrerequisiteCircumstances).and (dissatisfiedWithReconsiderationDecision) = .established then mayThenBringAdministrativeLitigation else .undetermined)⟩

/-- 对前款规定的情形，行政机关在作出行政行为时应当告知公民、法人或者其他组织先向行政复议机关申请行政复议 -/
@[legal_model] def art23DutyToInformReconsiderationPrerequisite : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 23) "2"
       "对前款规定的情形，行政机关在作出行政行为时应当告知公民、法人或者其他组织先向行政复议机关申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "对前款规定的情形，行政机关在作出行政行为时应当告知公民、法人或者其他组织先向行政复议机关申请行政复议"
     scopeNote := "「行政机关在作出行政行为时应当告知……先向行政复议机关申请行政复议」为羁束义务，以属于前款规定的情形与行政机关作出行政行为两项合取作失败关闭门控；告知对象为公民、法人或者其他组织，告知时点、形式与未告知的后果为转致与开放概念由外部核定，不臆造。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对前款规定的情形", "行政机关在作出行政行为时", "应当告知公民、法人或者其他组织先向行政复议机关申请行政复议"] },
   fun caseFallsUnderPrecedingParagraph agencyMakesAdministrativeAct shallInformOfReconsiderationPrerequisite => if (caseFallsUnderPrecedingParagraph).and (agencyMakesAdministrativeAct) = .established then shallInformOfReconsiderationPrerequisite else .undetermined⟩

/-- 县级以上地方各级人民政府管辖下列行政复议案件 -/
@[legal_model] def art24LocalGovernmentJurisdictionEnumeration : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 24) "1"
       "县级以上地方各级人民政府管辖下列行政复议案件："
     methods := [.literal, .systematic]
     conclusion := "县级以上地方各级人民政府管辖下列行政复议案件"
     scopeNote := "镜像引文止于「县级以上地方各级人民政府管辖下列行政复议案件」引导句冒号，列举项文字在逐条语料与 externalFacts 披露、不虚构；以法定列举案件之一成立为必要条失败关闭门控，触发县级以上地方各级人民政府的管辖，列举项作开放列举由外部核定、不建有限枚举或臆断穷尽。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方各级人民政府管辖下列行政复议案件", "第24条第1款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun caseAmongStatutorilyEnumeratedJurisdictionCases countyLevelOrAboveLocalGovernmentHasJurisdiction => if caseAmongStatutorilyEnumeratedJurisdictionCases = .established then countyLevelOrAboveLocalGovernmentHasJurisdiction else .undetermined⟩

/-- 除前款规定外，省、自治区、直辖市人民政府同时管辖对本机关作出的行政行为不服的行政复议案件 -/
@[legal_model] def art24ProvincialGovernmentSelfReview : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 24) "2"
       "除前款规定外，省、自治区、直辖市人民政府同时管辖对本机关作出的行政行为不服的行政复议案件。"
     methods := [.literal, .systematic]
     conclusion := "除前款规定外，省、自治区、直辖市人民政府同时管辖对本机关作出的行政行为不服的行政复议案件"
     scopeNote := "「除前款规定外，省、自治区、直辖市人民政府同时管辖对本机关作出的行政行为不服的行政复议案件」为与第1款并列的独立管辖规范，以对本机关作出的行政行为不服为必要条失败关闭门控；「同时管辖」不否定第1款一般管辖，两款不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["除前款规定外", "省、自治区、直辖市人民政府同时管辖对本机关作出的行政行为不服的行政复议案件"] },
   fun dissatisfiedWithActOfProvincialLevelGovernment sameProvincialLevelGovernmentAlsoHasJurisdiction => if dissatisfiedWithActOfProvincialLevelGovernment = .established then sameProvincialLevelGovernmentAlsoHasJurisdiction else .undetermined⟩

/-- 省、自治区人民政府依法设立的派出机关参照设区的市级人民政府的职责权限，管辖相关行政复议案件 -/
@[legal_model] def art24DelegatedOfficeReferenceJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 24) "3"
       "省、自治区人民政府依法设立的派出机关参照设区的市级人民政府的职责权限，管辖相关行政复议案件。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区人民政府依法设立的派出机关参照设区的市级人民政府的职责权限，管辖相关行政复议案件"
     scopeNote := "以省、自治区人民政府依法设立的派出机关与参照设区的市级人民政府的职责权限两项合取作失败关闭门控，触发管辖相关行政复议案件；「参照」「相关」与职责权限范围为开放概念与转致由外部核定，不臆造具体案件清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["省、自治区人民政府依法设立的派出机关", "参照设区的市级人民政府的职责权限", "管辖相关行政复议案件"] },
   fun officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw referenceToMunicipalGovernmentAuthority hasJurisdictionOverRelatedCases => if (officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw).and (referenceToMunicipalGovernmentAuthority) = .established then hasJurisdictionOverRelatedCases else .undetermined⟩

/-- 对县级以上地方各级人民政府工作部门依法设立的派出机构依照法律、法规、规章规定，以派出机构的名义作出的行政行为不服的行政复议案件，由本级人民政府管辖；其中，对直辖市、设区的市人民政府工作部门按照行政区划设立的派出机构作出的行政行为不服的，也可以由其所在地的人民政府管辖 -/
@[legal_model] def art24DelegatedAgencyJurisdictionAndAlternative : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 24) "4"
       "对县级以上地方各级人民政府工作部门依法设立的派出机构依照法律、法规、规章规定，以派出机构的名义作出的行政行为不服的行政复议案件，由本级人民政府管辖；其中，对直辖市、设区的市人民政府工作部门按照行政区划设立的派出机构作出的行政行为不服的，也可以由其所在地的人民政府管辖。"
     methods := [.literal, .systematic]
     conclusion := "对县级以上地方各级人民政府工作部门依法设立的派出机构依照法律、法规、规章规定，以派出机构的名义作出的行政行为不服的行政复议案件，由本级人民政府管辖；其中，对直辖市、设区的市人民政府工作部门按照行政区划设立的派出机构作出的行政行为不服的，也可以由其所在地的人民政府管辖"
     scopeNote := "按二分量逐分量锁死：第一分量以对工作部门依法设立的派出机构以派出机构名义作出的行政行为不服为必要条门控，固定「由本级人民政府管辖」；第二分量以直辖市、设区的市人民政府工作部门按照行政区划设立的派出机构为必要条失败关闭门控，独立表达「也可以由其所在地的人民政府管辖」的择一授权，不以 .not 倒置、不否定第一分量一般管辖。依照法律、法规、规章规定与按照行政区划设立为转致与开放概念由外部核定，两个分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对县级以上地方各级人民政府工作部门依法设立的派出机构依照法律、法规、规章规定，以派出机构的名义作出的行政行为不服的行政复议案件", "由本级人民政府管辖", "对直辖市、设区的市人民政府工作部门按照行政区划设立的派出机构作出的行政行为不服的", "也可以由其所在地的人民政府管辖"] },
   fun dissatisfiedWithActOfDelegatedAgencyInItsOwnName governmentAtSameLevelHasJurisdiction agencyEstablishedByMunicipalLevelDepartmentAccordingToAdministrativeDivision mayAlsoBeUnderJurisdictionOfLocalGovernment => (if dissatisfiedWithActOfDelegatedAgencyInItsOwnName = .established then governmentAtSameLevelHasJurisdiction else .undetermined, if agencyEstablishedByMunicipalLevelDepartmentAccordingToAdministrativeDivision = .established then mayAlsoBeUnderJurisdictionOfLocalGovernment else .undetermined)⟩

/-- 国务院部门管辖下列行政复议案件 -/
@[legal_model] def art25StateCouncilDepartmentJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 25) "1"
       "国务院部门管辖下列行政复议案件："
     methods := [.literal, .systematic]
     conclusion := "国务院部门管辖下列行政复议案件"
     scopeNote := "镜像引文止于「国务院部门管辖下列行政复议案件」引导句冒号，列举项文字在逐条语料与 externalFacts 披露、不虚构；以法定列举案件之一成立为必要条失败关闭门控，触发国务院部门的管辖，与第24条地方政府管辖分列不互推，列举项作开放列举由外部核定、不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院部门管辖下列行政复议案件", "第25条第1款列举项见逐条语料，镜像引文截断故不逐字录入"] },
   fun caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases stateCouncilDepartmentHasJurisdiction => if caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases = .established then stateCouncilDepartmentHasJurisdiction else .undetermined⟩

/-- 可以向人民法院提起行政诉讼；也可以向国务院申请裁决，国务院依照本法的规定作出最终裁决 -/
@[legal_model] def art26LitigationOrFinalStateCouncilRuling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 26) "1"
       "可以向人民法院提起行政诉讼；也可以向国务院申请裁决，国务院依照本法的规定作出最终裁决。"
     methods := [.literal, .systematic]
     conclusion := "可以向人民法院提起行政诉讼；也可以向国务院申请裁决，国务院依照本法的规定作出最终裁决"
     scopeNote := "按二分量逐分量锁死：第一分量以属于国务院部门管辖的案件为必要条门控，独立表达「可以向人民法院提起行政诉讼」的裁量授权；第二分量以该管辖事实与向国务院申请裁决两项合取作失败关闭门控，触发「国务院依照本法的规定作出最终裁决」的羁束性权力规范。两条救济途径择一并非互斥穷尽，二分量独立表达不互推、不以 .not 倒置，最终裁决的效力与「依照本法规定」为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["可以向人民法院提起行政诉讼", "也可以向国务院申请裁决", "国务院依照本法的规定作出最终裁决"] },
   fun caseUnderStateCouncilDepartmentJurisdiction mayBringAdministrativeLitigation mayApplyToStateCouncilForRuling stateCouncilMakesFinalRulingAccordingToLaw => (if caseUnderStateCouncilDepartmentJurisdiction = .established then mayBringAdministrativeLitigation else .undetermined, if (caseUnderStateCouncilDepartmentJurisdiction).and (mayApplyToStateCouncilForRuling) = .established then stateCouncilMakesFinalRulingAccordingToLaw else .undetermined)⟩

/-- 对海关、金融、外汇管理等实行垂直领导的行政机关、税务和国家安全机关的行政行为不服的，向上一级主管部门申请行政复议 -/
@[legal_model] def art27VerticalLeadershipAgencyJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 27) "1"
       "对海关、金融、外汇管理等实行垂直领导的行政机关、税务和国家安全机关的行政行为不服的，向上一级主管部门申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "对海关、金融、外汇管理等实行垂直领导的行政机关、税务和国家安全机关的行政行为不服的，向上一级主管部门申请行政复议"
     scopeNote := "以对海关、金融、外汇管理等实行垂直领导的行政机关、税务和国家安全机关的行政行为不服为必要条失败关闭门控，固定「向上一级主管部门申请行政复议」的管辖规则；「等」为开放列举由外部核定、不建有限枚举，与第24、25条的一般管辖分列不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对海关、金融、外汇管理等实行垂直领导的行政机关、税务和国家安全机关的行政行为不服的", "向上一级主管部门申请行政复议"] },
   fun dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency nextHigherCompetentDepartmentHasJurisdiction => if dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency = .established then nextHigherCompetentDepartmentHasJurisdiction else .undetermined⟩

/-- 可以向本级人民政府申请行政复议，也可以向上一级司法行政部门申请行政复议 -/
@[legal_model] def art28ChoiceBetweenLocalGovernmentAndJudicialAdmin : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 28) "1"
       "可以向本级人民政府申请行政复议，也可以向上一级司法行政部门申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "可以向本级人民政府申请行政复议，也可以向上一级司法行政部门申请行政复议"
     scopeNote := "按二分量逐分量锁死：以适用本条选择管辖的案件为共同必要条失败关闭门控，分别独立表达「可以向本级人民政府申请行政复议」与「也可以向上一级司法行政部门申请行政复议」两项裁量授权；择一关系不以 .not 倒置为禁止另一途径、不臆断穷尽或排他，两个分量不互推，授权不编码为义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["可以向本级人民政府申请行政复议", "也可以向上一级司法行政部门申请行政复议"] },
   fun caseWhereChoiceApplies mayApplyToGovernmentAtSameLevel mayApplyToNextHigherJudicialAdministrativeDepartment => (if caseWhereChoiceApplies = .established then mayApplyToGovernmentAtSameLevel else .undetermined, if caseWhereChoiceApplies = .established then mayApplyToNextHigherJudicialAdministrativeDepartment else .undetermined)⟩

/-- 在行政复议期间不得向人民法院提起行政诉讼 -/
@[legal_model] def art29NoLitigationDuringReconsideration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 29) "1"
       "在行政复议期间不得向人民法院提起行政诉讼。"
     methods := [.literal, .systematic]
     conclusion := "在行政复议期间不得向人民法院提起行政诉讼"
     scopeNote := "「在行政复议期间不得向人民法院提起行政诉讼」为禁止规范，以申请行政复议且复议机关已经依法受理两项合取作失败关闭门控，以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；不外推为已受理诉讼无效或中止，复议期间为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["公民、法人或者其他组织申请行政复议", "行政复议机关已经依法受理的", "在行政复议期间不得向人民法院提起行政诉讼"] },
   fun applicationForReconsideration lawfullyAcceptedByReconsiderationAgency prohibitionOnLitigationDuringReconsideration => if (applicationForReconsideration).and (lawfullyAcceptedByReconsiderationAgency) = .established then prohibitionOnLitigationDuringReconsideration else .undetermined⟩

/-- 不得申请行政复议 -/
@[legal_model] def art29NoReconsiderationAfterCourtAcceptance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 29) "2"
       "不得申请行政复议。"
     methods := [.literal, .systematic]
     conclusion := "不得申请行政复议"
     scopeNote := "「不得申请行政复议」为禁止规范，以向人民法院提起行政诉讼且人民法院已经依法受理两项合取作失败关闭门控，以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；与前款方向相反的两项禁止按主体与时点分列、不互推，不外推为已受理复议无效。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["公民、法人或者其他组织向人民法院提起行政诉讼", "人民法院已经依法受理的", "不得申请行政复议"] },
   fun administrativeLitigationBroughtToCourt lawfullyAcceptedByCourt prohibitionOnApplyingForReconsideration => if (administrativeLitigationBroughtToCourt).and (lawfullyAcceptedByCourt) = .established then prohibitionOnApplyingForReconsideration else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列及处理方式的未定边界，日数不作定性判断也不折算为月年近似
/-- 行政复议机关应当自收到申请之日起五日内书面通知申请人补正。补正通知应当一次性载明需要补正的事项 -/
@[legal_model] def art31NoticeToCorrectWithinFiveDays : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 31) "1"
       "行政复议机关应当自收到申请之日起五日内书面通知申请人补正。补正通知应当一次性载明需要补正的事项。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关应当自收到申请之日起五日内书面通知申请人补正。补正通知应当一次性载明需要补正的事项"
     scopeNote := "以申请材料不齐全或者表述不清楚且无法判断是否符合第30条第1款规定两项合取作失败关闭门控，触发「应当自收到申请之日起五日内书面通知申请人补正」与「补正通知应当一次性载明需要补正的事项」两项并列羁束义务、由 negated 主导；五日与收到申请之日为期限数值与起算锚点由外部核定，不臆造补正事项清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议申请材料不齐全或者表述不清楚", "无法判断行政复议申请是否符合本法第三十条第一款规定的", "行政复议机关应当自收到申请之日起五日内书面通知申请人补正", "补正通知应当一次性载明需要补正的事项"] },
   fun applicationMaterialsIncompleteOrUnclear cannotJudgeConformityWithArticle30Paragraph1 shallNotifyApplicantInWritingWithinFiveDays noticeShallStateAllMattersToBeCorrectedAtOnce => if (applicationMaterialsIncompleteOrUnclear).and (cannotJudgeConformityWithArticle30Paragraph1) = .established then (shallNotifyApplicantInWritingWithinFiveDays).and (noticeShallStateAllMattersToBeCorrectedAtOnce) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列及处理方式的未定边界，日数不作定性判断也不折算为月年近似
/-- 申请人应当自收到补正通知之日起十日内提交补正材料 -/
@[legal_model] def art31ApplicantSubmitsCorrectionWithinTenDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 31) "2"
       "申请人应当自收到补正通知之日起十日内提交补正材料。"
     methods := [.literal, .systematic]
     conclusion := "申请人应当自收到补正通知之日起十日内提交补正材料"
     scopeNote := "「申请人应当自收到补正通知之日起十日内提交补正材料」为羁束义务，以收到补正通知为必要条失败关闭门控；十日与收到补正通知之日为期限数值与起算锚点由外部核定，不把羁束义务弱化为可以，第31条第2款有正当理由延长的裁量规范另作外部事实披露、不在本模型内互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["申请人应当自收到补正通知之日起十日内提交补正材料", "有正当理由不能按期补正的，行政复议机关可以延长合理的补正期限"] },
   fun applicantReceivedCorrectionNotice shallSubmitCorrectionMaterialsWithinTenDays => if applicantReceivedCorrectionNotice = .established then shallSubmitCorrectionMaterialsWithinTenDays else .undetermined⟩

/-- 无正当理由逾期不补正的，视为申请人放弃行政复议申请，并记录在案 -/
@[legal_model] def art31DeemedWithdrawalWithoutJustifiedReason : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 31) "2"
       "无正当理由逾期不补正的，视为申请人放弃行政复议申请，并记录在案。"
     methods := [.literal, .systematic]
     conclusion := "无正当理由逾期不补正的，视为申请人放弃行政复议申请，并记录在案"
     scopeNote := "以无正当理由与逾期不补正两项合取作失败关闭门控，触发「视为申请人放弃行政复议申请」的法定拟制与「并记录在案」的羁束义务两项并列合取、由 negated 主导；正当理由与逾期为开放概念与期限起算由外部核定，不外推为实体权利消灭或不得再申请。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["无正当理由逾期不补正的", "视为申请人放弃行政复议申请", "并记录在案"] },
   fun noJustifiedReason failsToCorrectWithinPeriod deemedToHaveAbandonedReconsiderationApplication shallBeRecordedInFile => if (noJustifiedReason).and (failsToCorrectWithinPeriod) = .established then (deemedToHaveAbandonedReconsiderationApplication).and (shallBeRecordedInFile) else .undetermined⟩

/-- 行政复议机关收到补正材料后，依照本法第三十条的规定处理 -/
@[legal_model] def art31ReferralToArticle30AfterCorrection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 31) "3"
       "行政复议机关收到补正材料后，依照本法第三十条的规定处理。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关收到补正材料后，依照本法第三十条的规定处理"
     scopeNote := "「行政复议机关收到补正材料后，依照本法第三十条的规定处理」为转致规范，以收到补正材料为必要条失败关闭门控，触发依第30条处理的羁束义务；第30条审查期限与受理拟制的内容属转致由外部核定，本模型不臆造审查结论或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机关收到补正材料后", "依照本法第三十条的规定处理"] },
   fun reconsiderationAgencyReceivedCorrectionMaterials shallHandleAccordingToArticle30 => if reconsiderationAgencyReceivedCorrectionMaterials = .established then shallHandleAccordingToArticle30 else .undetermined⟩

/-- 行政复议机关受理行政复议申请后，发现该行政复议申请不符合本法第三十条第一款规定的，应当决定驳回申请并说明理由 -/
@[legal_model] def art33DismissalAfterAcceptanceOnNonConformity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 33) "1"
       "行政复议机关受理行政复议申请后，发现该行政复议申请不符合本法第三十条第一款规定的，应当决定驳回申请并说明理由。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关受理行政复议申请后，发现该行政复议申请不符合本法第三十条第一款规定的，应当决定驳回申请并说明理由"
     scopeNote := "以受理行政复议申请后与发现该申请不符合第30条第1款规定两项合取作失败关闭门控，触发「应当决定驳回申请」与「并说明理由」两项并列羁束义务、由 negated 主导；不符合第30条第1款规定的认定为转致由外部核定，不外推为对实体争议的裁断或与第31条补正程序互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机关受理行政复议申请后", "发现该行政复议申请不符合本法第三十条第一款规定的", "应当决定驳回申请并说明理由"] },
   fun applicationAcceptedByReconsiderationAgency foundNotConformingToArticle30Paragraph1 shallDecideToDismissApplication shallStateReasons => if (applicationAcceptedByReconsiderationAgency).and (foundNotConformingToArticle30Paragraph1) = .established then (shallDecideToDismissApplication).and (shallStateReasons) else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日起算期限数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列及处理方式的未定边界，日数不作定性判断也不折算为月年近似
/-- 公民、法人或者其他组织可以自收到决定书之日起或者行政复议期限届满之日起十五日内，依法向人民法院提起行政诉讼 -/
@[legal_model] def art34LitigationWithinFifteenDays : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 34) "1"
       "公民、法人或者其他组织可以自收到决定书之日起或者行政复议期限届满之日起十五日内，依法向人民法院提起行政诉讼。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织可以自收到决定书之日起或者行政复议期限届满之日起十五日内，依法向人民法院提起行政诉讼"
     scopeNote := "「可以自收到决定书之日起或者行政复议期限届满之日起十五日内，依法向人民法院提起行政诉讼」为裁量授权，以收到决定书之日或者复议期限届满之日两个起算锚点作 established 主导择一析取的失败关闭门控；十五日为期限数值由外部核定，起算锚点不合并为单一时点，授权不编码为义务，「依法」为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["公民、法人或者其他组织", "自收到决定书之日起或者行政复议期限届满之日起十五日内", "依法向人民法院提起行政诉讼"] },
   fun receivedDecisionDocument reconsiderationPeriodExpired mayBringAdministrativeLitigationWithinFifteenDays => if (receivedDecisionDocument).or (reconsiderationPeriodExpired) = .established then mayBringAdministrativeLitigationWithinFifteenDays else .undetermined⟩

/-- 申请人有权向上级行政机关反映 -/
@[legal_model] def art35RightToReportToHigherAgency : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 35) "1"
       "申请人有权向上级行政机关反映"
     methods := [.literal, .systematic]
     conclusion := "申请人有权向上级行政机关反映"
     scopeNote := "镜像引文为第35条前段「申请人有权向上级行政机关反映」，其触发情形在逐条语料与 externalFacts 披露、不虚构镜像不存在的引文字句；以复议机关无正当理由不依法受理或答复等情形为必要条失败关闭门控，触发向上级行政机关反映的权利性规范，权利不编码为义务、不臆造反映形式或受理后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["申请人有权向上级行政机关反映", "第35条前段触发情形见逐条语料，镜像引文截断故不逐字录入"] },
   fun agencyFailsToAcceptOrReplyWithoutJustifiedReason applicantHasRightToReportToHigherAgency => if agencyFailsToAcceptOrReplyWithoutJustifiedReason = .established then applicantHasRightToReportToHigherAgency else .undetermined⟩

/-- 上级行政机关应当责令其纠正 -/
@[legal_model] def art35HigherAgencyShallOrderCorrection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 35) "1"
       "上级行政机关应当责令其纠正"
     methods := [.literal, .systematic]
     conclusion := "上级行政机关应当责令其纠正"
     scopeNote := "「上级行政机关应当责令其纠正」为羁束义务，以上级行政机关查明复议机关不依法受理或答复为必要条失败关闭门控；责令纠正的对象、方式与期限由外部核定，不把羁束义务弱化为可以，不臆造拒不纠正的制裁。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["上级行政机关应当责令其纠正"] },
   fun higherAgencyFindsFailureToAcceptOrReply shallOrderReconsiderationAgencyToCorrect => if higherAgencyFindsFailureToAcceptOrReply = .established then shallOrderReconsiderationAgencyToCorrect else .undetermined⟩

/-- 必要时，上级行政复议机关可以直接受理 -/
@[legal_model] def art35HigherAgencyMayDirectlyAcceptWhenNecessary : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 35) "1"
       "必要时，上级行政复议机关可以直接受理。"
     methods := [.literal, .systematic]
     conclusion := "必要时，上级行政复议机关可以直接受理"
     scopeNote := "「必要时，上级行政复议机关可以直接受理」为裁量授权而非羁束义务，以必要时这一开放概念为必要条失败关闭门控；必要性由外部核定，授权不编码为义务，不外推为管辖移转或原机关程序失效。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["必要时", "上级行政复议机关可以直接受理"] },
   fun higherAgencyConsidersNecessary mayDirectlyAcceptReconsiderationApplication => if higherAgencyConsidersNecessary = .established then mayDirectlyAcceptReconsiderationApplication else .undetermined⟩

/-- 行政复议机关受理行政复议申请后，依照本法适用普通程序或者简易程序进行审理。行政复议机构应当指定行政复议人员负责办理行政复议案件 -/
@[legal_model] def art36OrdinaryOrSummaryProcedureAndCaseAssignment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 36) "1"
       "行政复议机关受理行政复议申请后，依照本法适用普通程序或者简易程序进行审理。行政复议机构应当指定行政复议人员负责办理行政复议案件。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关受理行政复议申请后，依照本法适用普通程序或者简易程序进行审理。行政复议机构应当指定行政复议人员负责办理行政复议案件"
     scopeNote := "按二分量逐分量锁死：第一分量以受理行政复议申请为必要条门控，触发「依照本法适用普通程序或者简易程序进行审理」作 established 主导择一析取，程序适用条件为转致由外部核定、不建有限枚举；第二分量为独立羁束义务，以受理为必要条门控，触发行政复议机构指定行政复议人员负责办理案件。两个分量不互推，程序选择不编码为义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机关受理行政复议申请后", "依照本法适用普通程序或者简易程序进行审理", "行政复议机构应当指定行政复议人员负责办理行政复议案件"] },
   fun applicationAccepted ordinaryProcedureApplies summaryProcedureApplies shallDesignateReconsiderationStaff => (if applicationAccepted = .established then (ordinaryProcedureApplies).or (summaryProcedureApplies) else .undetermined, if applicationAccepted = .established then shallDesignateReconsiderationStaff else .undetermined)⟩

/-- 行政复议人员对办理行政复议案件过程中知悉的国家秘密、商业秘密和个人隐私，应当予以保密 -/
@[legal_model] def art36ConfidentialityDutyOfStaff : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 36) "2"
       "行政复议人员对办理行政复议案件过程中知悉的国家秘密、商业秘密和个人隐私，应当予以保密。"
     methods := [.literal, .systematic]
     conclusion := "行政复议人员对办理行政复议案件过程中知悉的国家秘密、商业秘密和个人隐私，应当予以保密"
     scopeNote := "「行政复议人员对办理行政复议案件过程中知悉的国家秘密、商业秘密和个人隐私，应当予以保密」为羁束义务，以办案过程中知悉三类秘密为必要条失败关闭门控；三类秘密的认定为开放概念由外部核定，不臆造保密期限、例外或违反义务的后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议人员对办理行政复议案件过程中知悉的国家秘密、商业秘密和个人隐私", "应当予以保密"] },
   fun staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling shallKeepConfidential => if staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling = .established then shallKeepConfidential else .undetermined⟩

/-- 行政复议机关依照法律、法规、规章审理行政复议案件 -/
@[legal_model] def art37AdjudicationAccordingToLawsRegulationsAndRules : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 37) "1"
       "行政复议机关依照法律、法规、规章审理行政复议案件。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关依照法律、法规、规章审理行政复议案件"
     scopeNote := "「行政复议机关依照法律、法规、规章审理行政复议案件」为羁束义务，以审理行政复议案件为必要条失败关闭门控；法律、法规、规章的位阶与范围为法定依据由外部核定，不臆造规范性文件的效力位阶或与第37条第2款自治条例单行条例互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机关依照法律、法规、规章审理行政复议案件"] },
   fun reconsiderationAgencyHearsCase shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules => if reconsiderationAgencyHearsCase = .established then shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules else .undetermined⟩

/-- 行政复议机关审理民族自治地方的行政复议案件，同时依照该民族自治地方的自治条例和单行条例 -/
@[legal_model] def art37AutonomyRegulationsInEthnicAutonomousAreas : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 37) "2"
       "行政复议机关审理民族自治地方的行政复议案件，同时依照该民族自治地方的自治条例和单行条例。"
     methods := [.literal, .systematic]
     conclusion := "行政复议机关审理民族自治地方的行政复议案件，同时依照该民族自治地方的自治条例和单行条例"
     scopeNote := "「行政复议机关审理民族自治地方的行政复议案件，同时依照该民族自治地方的自治条例和单行条例」为与第1款并列的独立羁束规范，以审理民族自治地方的复议案件为必要条失败关闭门控；「同时依照」不否定第1款一般依据，两款不互推，自治条例与单行条例的内容由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政复议机关审理民族自治地方的行政复议案件", "同时依照该民族自治地方的自治条例和单行条例"] },
   fun caseInEthnicAutonomousArea shallAlsoApplyAutonomyRegulationsAndSeparateRegulations => if caseInEthnicAutonomousArea = .established then shallAlsoApplyAutonomyRegulationsAndSeparateRegulations else .undetermined⟩

/-- 上级行政复议机关根据需要，可以审理下级行政复议机关管辖的行政复议案件 -/
@[legal_model] def art38HigherAgencyMayHearLowerAgencyCase : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 38) "1"
       "上级行政复议机关根据需要，可以审理下级行政复议机关管辖的行政复议案件。"
     methods := [.literal, .systematic]
     conclusion := "上级行政复议机关根据需要，可以审理下级行政复议机关管辖的行政复议案件"
     scopeNote := "「上级行政复议机关根据需要，可以审理下级行政复议机关管辖的行政复议案件」为裁量授权而非羁束义务，以案件属下级复议机关管辖与上级机关认为需要两项合取作失败关闭门控；需要为开放概念由外部核定，授权不编码为义务，不外推为当然的管辖移转或下级机关程序失效。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["上级行政复议机关根据需要", "可以审理下级行政复议机关管辖的行政复议案件"] },
   fun caseUnderJurisdictionOfLowerReconsiderationAgency higherAgencyConsidersNecessary mayHearCase => if (caseUnderJurisdictionOfLowerReconsiderationAgency).and (higherAgencyConsidersNecessary) = .established then mayHearCase else .undetermined⟩

/-- 下级行政复议机关对其管辖的行政复议案件，认为需要由上级行政复议机关审理的，可以报请上级行政复议机关决定 -/
@[legal_model] def art38LowerAgencyMayRequestTransferDecision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_036", "2023-09-01"⟩ (.ordinary 38) "2"
       "下级行政复议机关对其管辖的行政复议案件，认为需要由上级行政复议机关审理的，可以报请上级行政复议机关决定。"
     methods := [.literal, .systematic]
     conclusion := "下级行政复议机关对其管辖的行政复议案件，认为需要由上级行政复议机关审理的，可以报请上级行政复议机关决定"
     scopeNote := "「下级行政复议机关对其管辖的行政复议案件，认为需要由上级行政复议机关审理的，可以报请上级行政复议机关决定」为裁量授权，以案件属本机关管辖与认为需要由上级审理两项合取作失败关闭门控；报请决定与第1款上级依职权审理分列、不互推，授权不编码为义务，不臆造上级决定的期限或形式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["下级行政复议机关对其管辖的行政复议案件", "认为需要由上级行政复议机关审理的", "可以报请上级行政复议机关决定"] },
   fun caseUnderLowerAgencyJurisdiction lowerAgencyConsidersHigherAgencyHearingNecessary mayRequestHigherAgencyToDecide => if (caseUnderLowerAgencyJurisdiction).and (lowerAgencyConsidersHigherAgencyHearingNecessary) = .established then mayRequestHigherAgencyToDecide else .undetermined⟩

theorem art22_written_and_oral_application_authorisations_states :
    (art22WrittenAndOralApplicationAuthorisations.expected .established .established .established .established).1 = .established ∧ (art22WrittenAndOralApplicationAuthorisations.expected .established .established .established .established).2 = .established ∧
    (art22WrittenAndOralApplicationAuthorisations.expected .established .negated .established .established).1 = .negated ∧ (art22WrittenAndOralApplicationAuthorisations.expected .established .negated .established .established).2 = .established ∧
    (art22WrittenAndOralApplicationAuthorisations.expected .established .undetermined .established .established).1 = .undetermined ∧ (art22WrittenAndOralApplicationAuthorisations.expected .established .undetermined .established .established).2 = .established ∧
    (art22WrittenAndOralApplicationAuthorisations.expected .established .established .established .undetermined).1 = .established ∧ (art22WrittenAndOralApplicationAuthorisations.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art22_written_and_oral_application_authorisations_components_distinct :
    (art22WrittenAndOralApplicationAuthorisations.expected .established .established .established .negated).1 = .established ∧ (art22WrittenAndOralApplicationAuthorisations.expected .established .established .established .negated).2 = .negated := by decide

theorem art22_written_and_oral_application_authorisations_gate_undetermined_witness :
    (art22WrittenAndOralApplicationAuthorisations.expected .undetermined .established .established .established).1 = .undetermined ∧ (art22WrittenAndOralApplicationAuthorisations.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art22WrittenAndOralApplicationAuthorisations.expected .established .established .undetermined .established).1 = .established ∧ (art22WrittenAndOralApplicationAuthorisations.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art22WrittenAndOralApplicationAuthorisations.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art22WrittenAndOralApplicationAuthorisations.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art22_written_and_oral_application_authorisations_provision_article : art22WrittenAndOralApplicationAuthorisations.provision.article = .ordinary 22 := by decide

theorem art22_submission_channels_and_internet_provision_states :
    (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .established .established).1 = .established ∧ (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .established .established).2 = .established ∧
    (art22SubmissionChannelsAndInternetProvision.expected .established .negated .negated .established .established).1 = .negated ∧ (art22SubmissionChannelsAndInternetProvision.expected .established .negated .negated .established .established).2 = .established ∧
    (art22SubmissionChannelsAndInternetProvision.expected .established .negated .undetermined .established .established).1 = .undetermined ∧ (art22SubmissionChannelsAndInternetProvision.expected .established .negated .undetermined .established .established).2 = .established ∧
    (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .established .undetermined).1 = .established ∧ (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art22_submission_channels_and_internet_provision_components_distinct :
    (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .established .negated).1 = .established ∧ (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art22_submission_channels_and_internet_provision_gate_undetermined_witness :
    (art22SubmissionChannelsAndInternetProvision.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art22SubmissionChannelsAndInternetProvision.expected .undetermined .established .established .established .established).2 = .established ∧
    (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .undetermined .established).1 = .established ∧ (art22SubmissionChannelsAndInternetProvision.expected .established .established .established .undetermined .established).2 = .undetermined := by decide

theorem art22_submission_channels_and_internet_provision_provision_article : art22SubmissionChannelsAndInternetProvision.provision.article = .ordinary 22 := by decide

theorem art22_oral_application_on_site_record_duty_states :
    art22OralApplicationOnSiteRecordDuty.expected .established .established .established = .established ∧
    art22OralApplicationOnSiteRecordDuty.expected .established .established .negated = .negated ∧
    art22OralApplicationOnSiteRecordDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art22_oral_application_on_site_record_duty_established_iff (oralApplication : FactStatus) (shallRecordOnSite : FactStatus) (recordCoversBasicInfoClaimFactsReasonsAndTime : FactStatus) :
    art22OralApplicationOnSiteRecordDuty.expected oralApplication shallRecordOnSite recordCoversBasicInfoClaimFactsReasonsAndTime = .established ↔ (oralApplication = .established ∧ (shallRecordOnSite = .established ∧ recordCoversBasicInfoClaimFactsReasonsAndTime = .established)) := by
  cases oralApplication <;> cases shallRecordOnSite <;> cases recordCoversBasicInfoClaimFactsReasonsAndTime <;> decide

theorem art22_oral_application_on_site_record_duty_negated_iff (oralApplication : FactStatus) (shallRecordOnSite : FactStatus) (recordCoversBasicInfoClaimFactsReasonsAndTime : FactStatus) :
    art22OralApplicationOnSiteRecordDuty.expected oralApplication shallRecordOnSite recordCoversBasicInfoClaimFactsReasonsAndTime = .negated ↔ (oralApplication = .established ∧ (shallRecordOnSite = .negated ∨ recordCoversBasicInfoClaimFactsReasonsAndTime = .negated)) := by
  cases oralApplication <;> cases shallRecordOnSite <;> cases recordCoversBasicInfoClaimFactsReasonsAndTime <;> decide

theorem art22_oral_application_on_site_record_duty_gate_undetermined_witness :
    art22OralApplicationOnSiteRecordDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art22_oral_application_on_site_record_duty_provision_article : art22OralApplicationOnSiteRecordDuty.provision.article = .ordinary 22 := by decide

theorem art22_separate_applications_for_multiple_acts_states :
    art22SeparateApplicationsForMultipleActs.expected .established .established = .established ∧
    art22SeparateApplicationsForMultipleActs.expected .established .negated = .negated ∧
    art22SeparateApplicationsForMultipleActs.expected .established .undetermined = .undetermined := by decide

theorem art22_separate_applications_for_multiple_acts_established_iff (dissatisfiedWithTwoOrMoreAdministrativeActs : FactStatus) (shallApplySeparately : FactStatus) :
    art22SeparateApplicationsForMultipleActs.expected dissatisfiedWithTwoOrMoreAdministrativeActs shallApplySeparately = .established ↔ (dissatisfiedWithTwoOrMoreAdministrativeActs = .established ∧ shallApplySeparately = .established) := by
  cases dissatisfiedWithTwoOrMoreAdministrativeActs <;> cases shallApplySeparately <;> decide

theorem art22_separate_applications_for_multiple_acts_negated_iff (dissatisfiedWithTwoOrMoreAdministrativeActs : FactStatus) (shallApplySeparately : FactStatus) :
    art22SeparateApplicationsForMultipleActs.expected dissatisfiedWithTwoOrMoreAdministrativeActs shallApplySeparately = .negated ↔ (dissatisfiedWithTwoOrMoreAdministrativeActs = .established ∧ shallApplySeparately = .negated) := by
  cases dissatisfiedWithTwoOrMoreAdministrativeActs <;> cases shallApplySeparately <;> decide

theorem art22_separate_applications_for_multiple_acts_gate_undetermined_witness :
    art22SeparateApplicationsForMultipleActs.expected .undetermined .established = .undetermined := by decide

theorem art22_separate_applications_for_multiple_acts_provision_article : art22SeparateApplicationsForMultipleActs.provision.article = .ordinary 22 := by decide

theorem art23_reconsideration_prerequisite_and_subsequent_litigation_states :
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .established .established).1 = .established ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .established .established).2 = .established ∧
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .negated .established .established).1 = .negated ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .negated .established .established).2 = .established ∧
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .undetermined .established .established).2 = .established ∧
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .established .undetermined).1 = .established ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art23_reconsideration_prerequisite_and_subsequent_litigation_components_distinct :
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .established .negated).1 = .established ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .established .negated).2 = .negated := by decide

theorem art23_reconsideration_prerequisite_and_subsequent_litigation_gate_undetermined_witness :
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .undetermined .established).1 = .established ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art23ReconsiderationPrerequisiteAndSubsequentLitigation.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art23_reconsideration_prerequisite_and_subsequent_litigation_provision_article : art23ReconsiderationPrerequisiteAndSubsequentLitigation.provision.article = .ordinary 23 := by decide

theorem art23_duty_to_inform_reconsideration_prerequisite_states :
    art23DutyToInformReconsiderationPrerequisite.expected .established .established .established = .established ∧
    art23DutyToInformReconsiderationPrerequisite.expected .established .established .negated = .negated ∧
    art23DutyToInformReconsiderationPrerequisite.expected .established .established .undetermined = .undetermined := by decide

theorem art23_duty_to_inform_reconsideration_prerequisite_established_iff (caseFallsUnderPrecedingParagraph : FactStatus) (agencyMakesAdministrativeAct : FactStatus) (shallInformOfReconsiderationPrerequisite : FactStatus) :
    art23DutyToInformReconsiderationPrerequisite.expected caseFallsUnderPrecedingParagraph agencyMakesAdministrativeAct shallInformOfReconsiderationPrerequisite = .established ↔ ((caseFallsUnderPrecedingParagraph = .established ∧ agencyMakesAdministrativeAct = .established) ∧ shallInformOfReconsiderationPrerequisite = .established) := by
  cases caseFallsUnderPrecedingParagraph <;> cases agencyMakesAdministrativeAct <;> cases shallInformOfReconsiderationPrerequisite <;> decide

theorem art23_duty_to_inform_reconsideration_prerequisite_negated_iff (caseFallsUnderPrecedingParagraph : FactStatus) (agencyMakesAdministrativeAct : FactStatus) (shallInformOfReconsiderationPrerequisite : FactStatus) :
    art23DutyToInformReconsiderationPrerequisite.expected caseFallsUnderPrecedingParagraph agencyMakesAdministrativeAct shallInformOfReconsiderationPrerequisite = .negated ↔ ((caseFallsUnderPrecedingParagraph = .established ∧ agencyMakesAdministrativeAct = .established) ∧ shallInformOfReconsiderationPrerequisite = .negated) := by
  cases caseFallsUnderPrecedingParagraph <;> cases agencyMakesAdministrativeAct <;> cases shallInformOfReconsiderationPrerequisite <;> decide

theorem art23_duty_to_inform_reconsideration_prerequisite_gate_undetermined_witness :
    art23DutyToInformReconsiderationPrerequisite.expected .established .undetermined .established = .undetermined ∧
    art23DutyToInformReconsiderationPrerequisite.expected .undetermined .established .established = .undetermined ∧
    art23DutyToInformReconsiderationPrerequisite.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art23_duty_to_inform_reconsideration_prerequisite_provision_article : art23DutyToInformReconsiderationPrerequisite.provision.article = .ordinary 23 := by decide

theorem art24_local_government_jurisdiction_enumeration_states :
    art24LocalGovernmentJurisdictionEnumeration.expected .established .established = .established ∧
    art24LocalGovernmentJurisdictionEnumeration.expected .established .negated = .negated ∧
    art24LocalGovernmentJurisdictionEnumeration.expected .established .undetermined = .undetermined := by decide

theorem art24_local_government_jurisdiction_enumeration_established_iff (caseAmongStatutorilyEnumeratedJurisdictionCases : FactStatus) (countyLevelOrAboveLocalGovernmentHasJurisdiction : FactStatus) :
    art24LocalGovernmentJurisdictionEnumeration.expected caseAmongStatutorilyEnumeratedJurisdictionCases countyLevelOrAboveLocalGovernmentHasJurisdiction = .established ↔ (caseAmongStatutorilyEnumeratedJurisdictionCases = .established ∧ countyLevelOrAboveLocalGovernmentHasJurisdiction = .established) := by
  cases caseAmongStatutorilyEnumeratedJurisdictionCases <;> cases countyLevelOrAboveLocalGovernmentHasJurisdiction <;> decide

theorem art24_local_government_jurisdiction_enumeration_negated_iff (caseAmongStatutorilyEnumeratedJurisdictionCases : FactStatus) (countyLevelOrAboveLocalGovernmentHasJurisdiction : FactStatus) :
    art24LocalGovernmentJurisdictionEnumeration.expected caseAmongStatutorilyEnumeratedJurisdictionCases countyLevelOrAboveLocalGovernmentHasJurisdiction = .negated ↔ (caseAmongStatutorilyEnumeratedJurisdictionCases = .established ∧ countyLevelOrAboveLocalGovernmentHasJurisdiction = .negated) := by
  cases caseAmongStatutorilyEnumeratedJurisdictionCases <;> cases countyLevelOrAboveLocalGovernmentHasJurisdiction <;> decide

theorem art24_local_government_jurisdiction_enumeration_gate_undetermined_witness :
    art24LocalGovernmentJurisdictionEnumeration.expected .undetermined .established = .undetermined := by decide

theorem art24_local_government_jurisdiction_enumeration_provision_article : art24LocalGovernmentJurisdictionEnumeration.provision.article = .ordinary 24 := by decide

theorem art24_provincial_government_self_review_states :
    art24ProvincialGovernmentSelfReview.expected .established .established = .established ∧
    art24ProvincialGovernmentSelfReview.expected .established .negated = .negated ∧
    art24ProvincialGovernmentSelfReview.expected .established .undetermined = .undetermined := by decide

theorem art24_provincial_government_self_review_established_iff (dissatisfiedWithActOfProvincialLevelGovernment : FactStatus) (sameProvincialLevelGovernmentAlsoHasJurisdiction : FactStatus) :
    art24ProvincialGovernmentSelfReview.expected dissatisfiedWithActOfProvincialLevelGovernment sameProvincialLevelGovernmentAlsoHasJurisdiction = .established ↔ (dissatisfiedWithActOfProvincialLevelGovernment = .established ∧ sameProvincialLevelGovernmentAlsoHasJurisdiction = .established) := by
  cases dissatisfiedWithActOfProvincialLevelGovernment <;> cases sameProvincialLevelGovernmentAlsoHasJurisdiction <;> decide

theorem art24_provincial_government_self_review_negated_iff (dissatisfiedWithActOfProvincialLevelGovernment : FactStatus) (sameProvincialLevelGovernmentAlsoHasJurisdiction : FactStatus) :
    art24ProvincialGovernmentSelfReview.expected dissatisfiedWithActOfProvincialLevelGovernment sameProvincialLevelGovernmentAlsoHasJurisdiction = .negated ↔ (dissatisfiedWithActOfProvincialLevelGovernment = .established ∧ sameProvincialLevelGovernmentAlsoHasJurisdiction = .negated) := by
  cases dissatisfiedWithActOfProvincialLevelGovernment <;> cases sameProvincialLevelGovernmentAlsoHasJurisdiction <;> decide

theorem art24_provincial_government_self_review_gate_undetermined_witness :
    art24ProvincialGovernmentSelfReview.expected .undetermined .established = .undetermined := by decide

theorem art24_provincial_government_self_review_provision_article : art24ProvincialGovernmentSelfReview.provision.article = .ordinary 24 := by decide

theorem art24_delegated_office_reference_jurisdiction_states :
    art24DelegatedOfficeReferenceJurisdiction.expected .established .established .established = .established ∧
    art24DelegatedOfficeReferenceJurisdiction.expected .established .established .negated = .negated ∧
    art24DelegatedOfficeReferenceJurisdiction.expected .established .established .undetermined = .undetermined := by decide

theorem art24_delegated_office_reference_jurisdiction_established_iff (officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw : FactStatus) (referenceToMunicipalGovernmentAuthority : FactStatus) (hasJurisdictionOverRelatedCases : FactStatus) :
    art24DelegatedOfficeReferenceJurisdiction.expected officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw referenceToMunicipalGovernmentAuthority hasJurisdictionOverRelatedCases = .established ↔ ((officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw = .established ∧ referenceToMunicipalGovernmentAuthority = .established) ∧ hasJurisdictionOverRelatedCases = .established) := by
  cases officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw <;> cases referenceToMunicipalGovernmentAuthority <;> cases hasJurisdictionOverRelatedCases <;> decide

theorem art24_delegated_office_reference_jurisdiction_negated_iff (officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw : FactStatus) (referenceToMunicipalGovernmentAuthority : FactStatus) (hasJurisdictionOverRelatedCases : FactStatus) :
    art24DelegatedOfficeReferenceJurisdiction.expected officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw referenceToMunicipalGovernmentAuthority hasJurisdictionOverRelatedCases = .negated ↔ ((officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw = .established ∧ referenceToMunicipalGovernmentAuthority = .established) ∧ hasJurisdictionOverRelatedCases = .negated) := by
  cases officeEstablishedByProvincialOrAutonomousRegionGovernmentAccordingToLaw <;> cases referenceToMunicipalGovernmentAuthority <;> cases hasJurisdictionOverRelatedCases <;> decide

theorem art24_delegated_office_reference_jurisdiction_gate_undetermined_witness :
    art24DelegatedOfficeReferenceJurisdiction.expected .undetermined .established .established = .undetermined ∧
    art24DelegatedOfficeReferenceJurisdiction.expected .established .undetermined .established = .undetermined ∧
    art24DelegatedOfficeReferenceJurisdiction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art24_delegated_office_reference_jurisdiction_provision_article : art24DelegatedOfficeReferenceJurisdiction.provision.article = .ordinary 24 := by decide

theorem art24_delegated_agency_jurisdiction_and_alternative_states :
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .established .established).1 = .established ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .established .established).2 = .established ∧
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .negated .established .established).1 = .negated ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .negated .established .established).2 = .established ∧
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .undetermined .established .established).1 = .undetermined ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .undetermined .established .established).2 = .established ∧
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .established .undetermined).1 = .established ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art24_delegated_agency_jurisdiction_and_alternative_components_distinct :
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .established .negated).1 = .established ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .established .negated).2 = .negated := by decide

theorem art24_delegated_agency_jurisdiction_and_alternative_gate_undetermined_witness :
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .undetermined .established .established .established).1 = .undetermined ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .undetermined .established .established .established).2 = .established ∧
    (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .undetermined .established).1 = .established ∧ (art24DelegatedAgencyJurisdictionAndAlternative.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art24_delegated_agency_jurisdiction_and_alternative_provision_article : art24DelegatedAgencyJurisdictionAndAlternative.provision.article = .ordinary 24 := by decide

theorem art25_state_council_department_jurisdiction_states :
    art25StateCouncilDepartmentJurisdiction.expected .established .established = .established ∧
    art25StateCouncilDepartmentJurisdiction.expected .established .negated = .negated ∧
    art25StateCouncilDepartmentJurisdiction.expected .established .undetermined = .undetermined := by decide

theorem art25_state_council_department_jurisdiction_established_iff (caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases : FactStatus) (stateCouncilDepartmentHasJurisdiction : FactStatus) :
    art25StateCouncilDepartmentJurisdiction.expected caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases stateCouncilDepartmentHasJurisdiction = .established ↔ (caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases = .established ∧ stateCouncilDepartmentHasJurisdiction = .established) := by
  cases caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases <;> cases stateCouncilDepartmentHasJurisdiction <;> decide

theorem art25_state_council_department_jurisdiction_negated_iff (caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases : FactStatus) (stateCouncilDepartmentHasJurisdiction : FactStatus) :
    art25StateCouncilDepartmentJurisdiction.expected caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases stateCouncilDepartmentHasJurisdiction = .negated ↔ (caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases = .established ∧ stateCouncilDepartmentHasJurisdiction = .negated) := by
  cases caseAmongStatutorilyEnumeratedStateCouncilDepartmentCases <;> cases stateCouncilDepartmentHasJurisdiction <;> decide

theorem art25_state_council_department_jurisdiction_gate_undetermined_witness :
    art25StateCouncilDepartmentJurisdiction.expected .undetermined .established = .undetermined := by decide

theorem art25_state_council_department_jurisdiction_provision_article : art25StateCouncilDepartmentJurisdiction.provision.article = .ordinary 25 := by decide

theorem art26_litigation_or_final_state_council_ruling_states :
    (art26LitigationOrFinalStateCouncilRuling.expected .established .established .established .established).1 = .established ∧ (art26LitigationOrFinalStateCouncilRuling.expected .established .established .established .established).2 = .established ∧
    (art26LitigationOrFinalStateCouncilRuling.expected .established .negated .established .established).1 = .negated ∧ (art26LitigationOrFinalStateCouncilRuling.expected .established .negated .established .established).2 = .established ∧
    (art26LitigationOrFinalStateCouncilRuling.expected .established .undetermined .established .established).1 = .undetermined ∧ (art26LitigationOrFinalStateCouncilRuling.expected .established .undetermined .established .established).2 = .established ∧
    (art26LitigationOrFinalStateCouncilRuling.expected .established .established .established .undetermined).1 = .established ∧ (art26LitigationOrFinalStateCouncilRuling.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art26_litigation_or_final_state_council_ruling_components_distinct :
    (art26LitigationOrFinalStateCouncilRuling.expected .established .established .established .negated).1 = .established ∧ (art26LitigationOrFinalStateCouncilRuling.expected .established .established .established .negated).2 = .negated := by decide

theorem art26_litigation_or_final_state_council_ruling_gate_undetermined_witness :
    (art26LitigationOrFinalStateCouncilRuling.expected .undetermined .established .established .established).1 = .undetermined ∧ (art26LitigationOrFinalStateCouncilRuling.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art26LitigationOrFinalStateCouncilRuling.expected .established .established .undetermined .established).1 = .established ∧ (art26LitigationOrFinalStateCouncilRuling.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art26LitigationOrFinalStateCouncilRuling.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art26LitigationOrFinalStateCouncilRuling.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art26_litigation_or_final_state_council_ruling_provision_article : art26LitigationOrFinalStateCouncilRuling.provision.article = .ordinary 26 := by decide

theorem art27_vertical_leadership_agency_jurisdiction_states :
    art27VerticalLeadershipAgencyJurisdiction.expected .established .established = .established ∧
    art27VerticalLeadershipAgencyJurisdiction.expected .established .negated = .negated ∧
    art27VerticalLeadershipAgencyJurisdiction.expected .established .undetermined = .undetermined := by decide

theorem art27_vertical_leadership_agency_jurisdiction_established_iff (dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency : FactStatus) (nextHigherCompetentDepartmentHasJurisdiction : FactStatus) :
    art27VerticalLeadershipAgencyJurisdiction.expected dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency nextHigherCompetentDepartmentHasJurisdiction = .established ↔ (dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency = .established ∧ nextHigherCompetentDepartmentHasJurisdiction = .established) := by
  cases dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency <;> cases nextHigherCompetentDepartmentHasJurisdiction <;> decide

theorem art27_vertical_leadership_agency_jurisdiction_negated_iff (dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency : FactStatus) (nextHigherCompetentDepartmentHasJurisdiction : FactStatus) :
    art27VerticalLeadershipAgencyJurisdiction.expected dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency nextHigherCompetentDepartmentHasJurisdiction = .negated ↔ (dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency = .established ∧ nextHigherCompetentDepartmentHasJurisdiction = .negated) := by
  cases dissatisfiedWithActOfVerticallyLedOrTaxOrStateSecurityAgency <;> cases nextHigherCompetentDepartmentHasJurisdiction <;> decide

theorem art27_vertical_leadership_agency_jurisdiction_gate_undetermined_witness :
    art27VerticalLeadershipAgencyJurisdiction.expected .undetermined .established = .undetermined := by decide

theorem art27_vertical_leadership_agency_jurisdiction_provision_article : art27VerticalLeadershipAgencyJurisdiction.provision.article = .ordinary 27 := by decide

theorem art28_choice_between_local_government_and_judicial_admin_states :
    (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .established .established).1 = .established ∧ (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .established .established).2 = .established ∧
    (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .negated .established).1 = .negated ∧ (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .negated .established).2 = .established ∧
    (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .undetermined .established).1 = .undetermined ∧ (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .undetermined .established).2 = .established ∧
    (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .established .undetermined).1 = .established ∧ (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art28_choice_between_local_government_and_judicial_admin_components_distinct :
    (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .established .negated).1 = .established ∧ (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .established .established .negated).2 = .negated := by decide

theorem art28_choice_between_local_government_and_judicial_admin_gate_undetermined_witness :
    (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .undetermined .established .established).1 = .undetermined ∧ (art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art28_choice_between_local_government_and_judicial_admin_provision_article : art28ChoiceBetweenLocalGovernmentAndJudicialAdmin.provision.article = .ordinary 28 := by decide

theorem art29_no_litigation_during_reconsideration_states :
    art29NoLitigationDuringReconsideration.expected .established .established .established = .established ∧
    art29NoLitigationDuringReconsideration.expected .established .established .negated = .negated ∧
    art29NoLitigationDuringReconsideration.expected .established .established .undetermined = .undetermined := by decide

theorem art29_no_litigation_during_reconsideration_established_iff (applicationForReconsideration : FactStatus) (lawfullyAcceptedByReconsiderationAgency : FactStatus) (prohibitionOnLitigationDuringReconsideration : FactStatus) :
    art29NoLitigationDuringReconsideration.expected applicationForReconsideration lawfullyAcceptedByReconsiderationAgency prohibitionOnLitigationDuringReconsideration = .established ↔ ((applicationForReconsideration = .established ∧ lawfullyAcceptedByReconsiderationAgency = .established) ∧ prohibitionOnLitigationDuringReconsideration = .established) := by
  cases applicationForReconsideration <;> cases lawfullyAcceptedByReconsiderationAgency <;> cases prohibitionOnLitigationDuringReconsideration <;> decide

theorem art29_no_litigation_during_reconsideration_negated_iff (applicationForReconsideration : FactStatus) (lawfullyAcceptedByReconsiderationAgency : FactStatus) (prohibitionOnLitigationDuringReconsideration : FactStatus) :
    art29NoLitigationDuringReconsideration.expected applicationForReconsideration lawfullyAcceptedByReconsiderationAgency prohibitionOnLitigationDuringReconsideration = .negated ↔ ((applicationForReconsideration = .established ∧ lawfullyAcceptedByReconsiderationAgency = .established) ∧ prohibitionOnLitigationDuringReconsideration = .negated) := by
  cases applicationForReconsideration <;> cases lawfullyAcceptedByReconsiderationAgency <;> cases prohibitionOnLitigationDuringReconsideration <;> decide

theorem art29_no_litigation_during_reconsideration_gate_undetermined_witness :
    art29NoLitigationDuringReconsideration.expected .undetermined .established .established = .undetermined ∧
    art29NoLitigationDuringReconsideration.expected .established .undetermined .established = .undetermined ∧
    art29NoLitigationDuringReconsideration.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_no_litigation_during_reconsideration_provision_article : art29NoLitigationDuringReconsideration.provision.article = .ordinary 29 := by decide

theorem art29_no_reconsideration_after_court_acceptance_states :
    art29NoReconsiderationAfterCourtAcceptance.expected .established .established .established = .established ∧
    art29NoReconsiderationAfterCourtAcceptance.expected .established .established .negated = .negated ∧
    art29NoReconsiderationAfterCourtAcceptance.expected .established .established .undetermined = .undetermined := by decide

theorem art29_no_reconsideration_after_court_acceptance_established_iff (administrativeLitigationBroughtToCourt : FactStatus) (lawfullyAcceptedByCourt : FactStatus) (prohibitionOnApplyingForReconsideration : FactStatus) :
    art29NoReconsiderationAfterCourtAcceptance.expected administrativeLitigationBroughtToCourt lawfullyAcceptedByCourt prohibitionOnApplyingForReconsideration = .established ↔ ((administrativeLitigationBroughtToCourt = .established ∧ lawfullyAcceptedByCourt = .established) ∧ prohibitionOnApplyingForReconsideration = .established) := by
  cases administrativeLitigationBroughtToCourt <;> cases lawfullyAcceptedByCourt <;> cases prohibitionOnApplyingForReconsideration <;> decide

theorem art29_no_reconsideration_after_court_acceptance_negated_iff (administrativeLitigationBroughtToCourt : FactStatus) (lawfullyAcceptedByCourt : FactStatus) (prohibitionOnApplyingForReconsideration : FactStatus) :
    art29NoReconsiderationAfterCourtAcceptance.expected administrativeLitigationBroughtToCourt lawfullyAcceptedByCourt prohibitionOnApplyingForReconsideration = .negated ↔ ((administrativeLitigationBroughtToCourt = .established ∧ lawfullyAcceptedByCourt = .established) ∧ prohibitionOnApplyingForReconsideration = .negated) := by
  cases administrativeLitigationBroughtToCourt <;> cases lawfullyAcceptedByCourt <;> cases prohibitionOnApplyingForReconsideration <;> decide

theorem art29_no_reconsideration_after_court_acceptance_gate_undetermined_witness :
    art29NoReconsiderationAfterCourtAcceptance.expected .undetermined .established .established = .undetermined ∧
    art29NoReconsiderationAfterCourtAcceptance.expected .established .undetermined .established = .undetermined ∧
    art29NoReconsiderationAfterCourtAcceptance.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_no_reconsideration_after_court_acceptance_provision_article : art29NoReconsiderationAfterCourtAcceptance.provision.article = .ordinary 29 := by decide

theorem art31_notice_to_correct_within_five_days_states :
    art31NoticeToCorrectWithinFiveDays.expected .established .established .established .established = .established ∧
    art31NoticeToCorrectWithinFiveDays.expected .established .established .established .negated = .negated ∧
    art31NoticeToCorrectWithinFiveDays.expected .established .established .established .undetermined = .undetermined := by decide

theorem art31_notice_to_correct_within_five_days_established_iff (applicationMaterialsIncompleteOrUnclear : FactStatus) (cannotJudgeConformityWithArticle30Paragraph1 : FactStatus) (shallNotifyApplicantInWritingWithinFiveDays : FactStatus) (noticeShallStateAllMattersToBeCorrectedAtOnce : FactStatus) :
    art31NoticeToCorrectWithinFiveDays.expected applicationMaterialsIncompleteOrUnclear cannotJudgeConformityWithArticle30Paragraph1 shallNotifyApplicantInWritingWithinFiveDays noticeShallStateAllMattersToBeCorrectedAtOnce = .established ↔ ((applicationMaterialsIncompleteOrUnclear = .established ∧ cannotJudgeConformityWithArticle30Paragraph1 = .established) ∧ (shallNotifyApplicantInWritingWithinFiveDays = .established ∧ noticeShallStateAllMattersToBeCorrectedAtOnce = .established)) := by
  cases applicationMaterialsIncompleteOrUnclear <;> cases cannotJudgeConformityWithArticle30Paragraph1 <;> cases shallNotifyApplicantInWritingWithinFiveDays <;> cases noticeShallStateAllMattersToBeCorrectedAtOnce <;> decide

theorem art31_notice_to_correct_within_five_days_gate_undetermined_witness :
    art31NoticeToCorrectWithinFiveDays.expected .undetermined .established .established .established = .undetermined ∧
    art31NoticeToCorrectWithinFiveDays.expected .established .undetermined .established .established = .undetermined ∧
    art31NoticeToCorrectWithinFiveDays.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art31_notice_to_correct_within_five_days_provision_article : art31NoticeToCorrectWithinFiveDays.provision.article = .ordinary 31 := by decide

theorem art31_applicant_submits_correction_within_ten_days_states :
    art31ApplicantSubmitsCorrectionWithinTenDays.expected .established .established = .established ∧
    art31ApplicantSubmitsCorrectionWithinTenDays.expected .established .negated = .negated ∧
    art31ApplicantSubmitsCorrectionWithinTenDays.expected .established .undetermined = .undetermined := by decide

theorem art31_applicant_submits_correction_within_ten_days_established_iff (applicantReceivedCorrectionNotice : FactStatus) (shallSubmitCorrectionMaterialsWithinTenDays : FactStatus) :
    art31ApplicantSubmitsCorrectionWithinTenDays.expected applicantReceivedCorrectionNotice shallSubmitCorrectionMaterialsWithinTenDays = .established ↔ (applicantReceivedCorrectionNotice = .established ∧ shallSubmitCorrectionMaterialsWithinTenDays = .established) := by
  cases applicantReceivedCorrectionNotice <;> cases shallSubmitCorrectionMaterialsWithinTenDays <;> decide

theorem art31_applicant_submits_correction_within_ten_days_negated_iff (applicantReceivedCorrectionNotice : FactStatus) (shallSubmitCorrectionMaterialsWithinTenDays : FactStatus) :
    art31ApplicantSubmitsCorrectionWithinTenDays.expected applicantReceivedCorrectionNotice shallSubmitCorrectionMaterialsWithinTenDays = .negated ↔ (applicantReceivedCorrectionNotice = .established ∧ shallSubmitCorrectionMaterialsWithinTenDays = .negated) := by
  cases applicantReceivedCorrectionNotice <;> cases shallSubmitCorrectionMaterialsWithinTenDays <;> decide

theorem art31_applicant_submits_correction_within_ten_days_gate_undetermined_witness :
    art31ApplicantSubmitsCorrectionWithinTenDays.expected .undetermined .established = .undetermined := by decide

theorem art31_applicant_submits_correction_within_ten_days_provision_article : art31ApplicantSubmitsCorrectionWithinTenDays.provision.article = .ordinary 31 := by decide

theorem art31_deemed_withdrawal_without_justified_reason_states :
    art31DeemedWithdrawalWithoutJustifiedReason.expected .established .established .established .established = .established ∧
    art31DeemedWithdrawalWithoutJustifiedReason.expected .established .established .established .negated = .negated ∧
    art31DeemedWithdrawalWithoutJustifiedReason.expected .established .established .established .undetermined = .undetermined := by decide

theorem art31_deemed_withdrawal_without_justified_reason_established_iff (noJustifiedReason : FactStatus) (failsToCorrectWithinPeriod : FactStatus) (deemedToHaveAbandonedReconsiderationApplication : FactStatus) (shallBeRecordedInFile : FactStatus) :
    art31DeemedWithdrawalWithoutJustifiedReason.expected noJustifiedReason failsToCorrectWithinPeriod deemedToHaveAbandonedReconsiderationApplication shallBeRecordedInFile = .established ↔ ((noJustifiedReason = .established ∧ failsToCorrectWithinPeriod = .established) ∧ (deemedToHaveAbandonedReconsiderationApplication = .established ∧ shallBeRecordedInFile = .established)) := by
  cases noJustifiedReason <;> cases failsToCorrectWithinPeriod <;> cases deemedToHaveAbandonedReconsiderationApplication <;> cases shallBeRecordedInFile <;> decide

theorem art31_deemed_withdrawal_without_justified_reason_gate_undetermined_witness :
    art31DeemedWithdrawalWithoutJustifiedReason.expected .established .undetermined .established .established = .undetermined ∧
    art31DeemedWithdrawalWithoutJustifiedReason.expected .undetermined .established .established .established = .undetermined ∧
    art31DeemedWithdrawalWithoutJustifiedReason.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art31_deemed_withdrawal_without_justified_reason_provision_article : art31DeemedWithdrawalWithoutJustifiedReason.provision.article = .ordinary 31 := by decide

theorem art31_referral_to_article30_after_correction_states :
    art31ReferralToArticle30AfterCorrection.expected .established .established = .established ∧
    art31ReferralToArticle30AfterCorrection.expected .established .negated = .negated ∧
    art31ReferralToArticle30AfterCorrection.expected .established .undetermined = .undetermined := by decide

theorem art31_referral_to_article30_after_correction_established_iff (reconsiderationAgencyReceivedCorrectionMaterials : FactStatus) (shallHandleAccordingToArticle30 : FactStatus) :
    art31ReferralToArticle30AfterCorrection.expected reconsiderationAgencyReceivedCorrectionMaterials shallHandleAccordingToArticle30 = .established ↔ (reconsiderationAgencyReceivedCorrectionMaterials = .established ∧ shallHandleAccordingToArticle30 = .established) := by
  cases reconsiderationAgencyReceivedCorrectionMaterials <;> cases shallHandleAccordingToArticle30 <;> decide

theorem art31_referral_to_article30_after_correction_negated_iff (reconsiderationAgencyReceivedCorrectionMaterials : FactStatus) (shallHandleAccordingToArticle30 : FactStatus) :
    art31ReferralToArticle30AfterCorrection.expected reconsiderationAgencyReceivedCorrectionMaterials shallHandleAccordingToArticle30 = .negated ↔ (reconsiderationAgencyReceivedCorrectionMaterials = .established ∧ shallHandleAccordingToArticle30 = .negated) := by
  cases reconsiderationAgencyReceivedCorrectionMaterials <;> cases shallHandleAccordingToArticle30 <;> decide

theorem art31_referral_to_article30_after_correction_gate_undetermined_witness :
    art31ReferralToArticle30AfterCorrection.expected .undetermined .established = .undetermined := by decide

theorem art31_referral_to_article30_after_correction_provision_article : art31ReferralToArticle30AfterCorrection.provision.article = .ordinary 31 := by decide

theorem art33_dismissal_after_acceptance_on_non_conformity_states :
    art33DismissalAfterAcceptanceOnNonConformity.expected .established .established .established .established = .established ∧
    art33DismissalAfterAcceptanceOnNonConformity.expected .established .established .established .negated = .negated ∧
    art33DismissalAfterAcceptanceOnNonConformity.expected .established .established .established .undetermined = .undetermined := by decide

theorem art33_dismissal_after_acceptance_on_non_conformity_established_iff (applicationAcceptedByReconsiderationAgency : FactStatus) (foundNotConformingToArticle30Paragraph1 : FactStatus) (shallDecideToDismissApplication : FactStatus) (shallStateReasons : FactStatus) :
    art33DismissalAfterAcceptanceOnNonConformity.expected applicationAcceptedByReconsiderationAgency foundNotConformingToArticle30Paragraph1 shallDecideToDismissApplication shallStateReasons = .established ↔ ((applicationAcceptedByReconsiderationAgency = .established ∧ foundNotConformingToArticle30Paragraph1 = .established) ∧ (shallDecideToDismissApplication = .established ∧ shallStateReasons = .established)) := by
  cases applicationAcceptedByReconsiderationAgency <;> cases foundNotConformingToArticle30Paragraph1 <;> cases shallDecideToDismissApplication <;> cases shallStateReasons <;> decide

theorem art33_dismissal_after_acceptance_on_non_conformity_gate_undetermined_witness :
    art33DismissalAfterAcceptanceOnNonConformity.expected .undetermined .established .established .established = .undetermined ∧
    art33DismissalAfterAcceptanceOnNonConformity.expected .established .undetermined .established .established = .undetermined ∧
    art33DismissalAfterAcceptanceOnNonConformity.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art33_dismissal_after_acceptance_on_non_conformity_provision_article : art33DismissalAfterAcceptanceOnNonConformity.provision.article = .ordinary 33 := by decide

theorem art34_litigation_within_fifteen_days_states :
    art34LitigationWithinFifteenDays.expected .established .established .established = .established ∧
    art34LitigationWithinFifteenDays.expected .established .established .negated = .negated ∧
    art34LitigationWithinFifteenDays.expected .established .established .undetermined = .undetermined := by decide

theorem art34_litigation_within_fifteen_days_established_iff (receivedDecisionDocument : FactStatus) (reconsiderationPeriodExpired : FactStatus) (mayBringAdministrativeLitigationWithinFifteenDays : FactStatus) :
    art34LitigationWithinFifteenDays.expected receivedDecisionDocument reconsiderationPeriodExpired mayBringAdministrativeLitigationWithinFifteenDays = .established ↔ ((receivedDecisionDocument = .established ∨ reconsiderationPeriodExpired = .established) ∧ mayBringAdministrativeLitigationWithinFifteenDays = .established) := by
  cases receivedDecisionDocument <;> cases reconsiderationPeriodExpired <;> cases mayBringAdministrativeLitigationWithinFifteenDays <;> decide

theorem art34_litigation_within_fifteen_days_negated_iff (receivedDecisionDocument : FactStatus) (reconsiderationPeriodExpired : FactStatus) (mayBringAdministrativeLitigationWithinFifteenDays : FactStatus) :
    art34LitigationWithinFifteenDays.expected receivedDecisionDocument reconsiderationPeriodExpired mayBringAdministrativeLitigationWithinFifteenDays = .negated ↔ ((receivedDecisionDocument = .established ∨ reconsiderationPeriodExpired = .established) ∧ mayBringAdministrativeLitigationWithinFifteenDays = .negated) := by
  cases receivedDecisionDocument <;> cases reconsiderationPeriodExpired <;> cases mayBringAdministrativeLitigationWithinFifteenDays <;> decide

theorem art34_litigation_within_fifteen_days_gate_undetermined_witness :
    art34LitigationWithinFifteenDays.expected .undetermined .established .established = .established ∧
    art34LitigationWithinFifteenDays.expected .established .undetermined .established = .established ∧
    art34LitigationWithinFifteenDays.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art34_litigation_within_fifteen_days_provision_article : art34LitigationWithinFifteenDays.provision.article = .ordinary 34 := by decide

theorem art35_right_to_report_to_higher_agency_states :
    art35RightToReportToHigherAgency.expected .established .established = .established ∧
    art35RightToReportToHigherAgency.expected .established .negated = .negated ∧
    art35RightToReportToHigherAgency.expected .established .undetermined = .undetermined := by decide

theorem art35_right_to_report_to_higher_agency_established_iff (agencyFailsToAcceptOrReplyWithoutJustifiedReason : FactStatus) (applicantHasRightToReportToHigherAgency : FactStatus) :
    art35RightToReportToHigherAgency.expected agencyFailsToAcceptOrReplyWithoutJustifiedReason applicantHasRightToReportToHigherAgency = .established ↔ (agencyFailsToAcceptOrReplyWithoutJustifiedReason = .established ∧ applicantHasRightToReportToHigherAgency = .established) := by
  cases agencyFailsToAcceptOrReplyWithoutJustifiedReason <;> cases applicantHasRightToReportToHigherAgency <;> decide

theorem art35_right_to_report_to_higher_agency_negated_iff (agencyFailsToAcceptOrReplyWithoutJustifiedReason : FactStatus) (applicantHasRightToReportToHigherAgency : FactStatus) :
    art35RightToReportToHigherAgency.expected agencyFailsToAcceptOrReplyWithoutJustifiedReason applicantHasRightToReportToHigherAgency = .negated ↔ (agencyFailsToAcceptOrReplyWithoutJustifiedReason = .established ∧ applicantHasRightToReportToHigherAgency = .negated) := by
  cases agencyFailsToAcceptOrReplyWithoutJustifiedReason <;> cases applicantHasRightToReportToHigherAgency <;> decide

theorem art35_right_to_report_to_higher_agency_gate_undetermined_witness :
    art35RightToReportToHigherAgency.expected .undetermined .established = .undetermined := by decide

theorem art35_right_to_report_to_higher_agency_provision_article : art35RightToReportToHigherAgency.provision.article = .ordinary 35 := by decide

theorem art35_higher_agency_shall_order_correction_states :
    art35HigherAgencyShallOrderCorrection.expected .established .established = .established ∧
    art35HigherAgencyShallOrderCorrection.expected .established .negated = .negated ∧
    art35HigherAgencyShallOrderCorrection.expected .established .undetermined = .undetermined := by decide

theorem art35_higher_agency_shall_order_correction_established_iff (higherAgencyFindsFailureToAcceptOrReply : FactStatus) (shallOrderReconsiderationAgencyToCorrect : FactStatus) :
    art35HigherAgencyShallOrderCorrection.expected higherAgencyFindsFailureToAcceptOrReply shallOrderReconsiderationAgencyToCorrect = .established ↔ (higherAgencyFindsFailureToAcceptOrReply = .established ∧ shallOrderReconsiderationAgencyToCorrect = .established) := by
  cases higherAgencyFindsFailureToAcceptOrReply <;> cases shallOrderReconsiderationAgencyToCorrect <;> decide

theorem art35_higher_agency_shall_order_correction_negated_iff (higherAgencyFindsFailureToAcceptOrReply : FactStatus) (shallOrderReconsiderationAgencyToCorrect : FactStatus) :
    art35HigherAgencyShallOrderCorrection.expected higherAgencyFindsFailureToAcceptOrReply shallOrderReconsiderationAgencyToCorrect = .negated ↔ (higherAgencyFindsFailureToAcceptOrReply = .established ∧ shallOrderReconsiderationAgencyToCorrect = .negated) := by
  cases higherAgencyFindsFailureToAcceptOrReply <;> cases shallOrderReconsiderationAgencyToCorrect <;> decide

theorem art35_higher_agency_shall_order_correction_gate_undetermined_witness :
    art35HigherAgencyShallOrderCorrection.expected .undetermined .established = .undetermined := by decide

theorem art35_higher_agency_shall_order_correction_provision_article : art35HigherAgencyShallOrderCorrection.provision.article = .ordinary 35 := by decide

theorem art35_higher_agency_may_directly_accept_when_necessary_states :
    art35HigherAgencyMayDirectlyAcceptWhenNecessary.expected .established .established = .established ∧
    art35HigherAgencyMayDirectlyAcceptWhenNecessary.expected .established .negated = .negated ∧
    art35HigherAgencyMayDirectlyAcceptWhenNecessary.expected .established .undetermined = .undetermined := by decide

theorem art35_higher_agency_may_directly_accept_when_necessary_established_iff (higherAgencyConsidersNecessary : FactStatus) (mayDirectlyAcceptReconsiderationApplication : FactStatus) :
    art35HigherAgencyMayDirectlyAcceptWhenNecessary.expected higherAgencyConsidersNecessary mayDirectlyAcceptReconsiderationApplication = .established ↔ (higherAgencyConsidersNecessary = .established ∧ mayDirectlyAcceptReconsiderationApplication = .established) := by
  cases higherAgencyConsidersNecessary <;> cases mayDirectlyAcceptReconsiderationApplication <;> decide

theorem art35_higher_agency_may_directly_accept_when_necessary_negated_iff (higherAgencyConsidersNecessary : FactStatus) (mayDirectlyAcceptReconsiderationApplication : FactStatus) :
    art35HigherAgencyMayDirectlyAcceptWhenNecessary.expected higherAgencyConsidersNecessary mayDirectlyAcceptReconsiderationApplication = .negated ↔ (higherAgencyConsidersNecessary = .established ∧ mayDirectlyAcceptReconsiderationApplication = .negated) := by
  cases higherAgencyConsidersNecessary <;> cases mayDirectlyAcceptReconsiderationApplication <;> decide

theorem art35_higher_agency_may_directly_accept_when_necessary_gate_undetermined_witness :
    art35HigherAgencyMayDirectlyAcceptWhenNecessary.expected .undetermined .established = .undetermined := by decide

theorem art35_higher_agency_may_directly_accept_when_necessary_provision_article : art35HigherAgencyMayDirectlyAcceptWhenNecessary.provision.article = .ordinary 35 := by decide

theorem art36_ordinary_or_summary_procedure_and_case_assignment_states :
    (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .established .established .established).1 = .established ∧ (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .established .established .established).2 = .established ∧
    (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .negated .negated .established).1 = .negated ∧ (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .negated .negated .established).2 = .established ∧
    (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .negated .undetermined .established).1 = .undetermined ∧ (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .negated .undetermined .established).2 = .established ∧
    (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .established .established .undetermined).1 = .established ∧ (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art36_ordinary_or_summary_procedure_and_case_assignment_components_distinct :
    (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .established .established .negated).1 = .established ∧ (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .established .established .established .negated).2 = .negated := by decide

theorem art36_ordinary_or_summary_procedure_and_case_assignment_gate_undetermined_witness :
    (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .undetermined .established .established .established).1 = .undetermined ∧ (art36OrdinaryOrSummaryProcedureAndCaseAssignment.expected .undetermined .established .established .established).2 = .undetermined := by decide

theorem art36_ordinary_or_summary_procedure_and_case_assignment_provision_article : art36OrdinaryOrSummaryProcedureAndCaseAssignment.provision.article = .ordinary 36 := by decide

theorem art36_confidentiality_duty_of_staff_states :
    art36ConfidentialityDutyOfStaff.expected .established .established = .established ∧
    art36ConfidentialityDutyOfStaff.expected .established .negated = .negated ∧
    art36ConfidentialityDutyOfStaff.expected .established .undetermined = .undetermined := by decide

theorem art36_confidentiality_duty_of_staff_established_iff (staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling : FactStatus) (shallKeepConfidential : FactStatus) :
    art36ConfidentialityDutyOfStaff.expected staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling shallKeepConfidential = .established ↔ (staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling = .established ∧ shallKeepConfidential = .established) := by
  cases staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling <;> cases shallKeepConfidential <;> decide

theorem art36_confidentiality_duty_of_staff_negated_iff (staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling : FactStatus) (shallKeepConfidential : FactStatus) :
    art36ConfidentialityDutyOfStaff.expected staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling shallKeepConfidential = .negated ↔ (staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling = .established ∧ shallKeepConfidential = .negated) := by
  cases staffLearnsStateCommercialOrPersonalSecretsDuringCaseHandling <;> cases shallKeepConfidential <;> decide

theorem art36_confidentiality_duty_of_staff_gate_undetermined_witness :
    art36ConfidentialityDutyOfStaff.expected .undetermined .established = .undetermined := by decide

theorem art36_confidentiality_duty_of_staff_provision_article : art36ConfidentialityDutyOfStaff.provision.article = .ordinary 36 := by decide

theorem art37_adjudication_according_to_laws_regulations_and_rules_states :
    art37AdjudicationAccordingToLawsRegulationsAndRules.expected .established .established = .established ∧
    art37AdjudicationAccordingToLawsRegulationsAndRules.expected .established .negated = .negated ∧
    art37AdjudicationAccordingToLawsRegulationsAndRules.expected .established .undetermined = .undetermined := by decide

theorem art37_adjudication_according_to_laws_regulations_and_rules_established_iff (reconsiderationAgencyHearsCase : FactStatus) (shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules : FactStatus) :
    art37AdjudicationAccordingToLawsRegulationsAndRules.expected reconsiderationAgencyHearsCase shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules = .established ↔ (reconsiderationAgencyHearsCase = .established ∧ shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules = .established) := by
  cases reconsiderationAgencyHearsCase <;> cases shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules <;> decide

theorem art37_adjudication_according_to_laws_regulations_and_rules_negated_iff (reconsiderationAgencyHearsCase : FactStatus) (shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules : FactStatus) :
    art37AdjudicationAccordingToLawsRegulationsAndRules.expected reconsiderationAgencyHearsCase shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules = .negated ↔ (reconsiderationAgencyHearsCase = .established ∧ shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules = .negated) := by
  cases reconsiderationAgencyHearsCase <;> cases shallAdjudicateAccordingToLawsAdministrativeRegulationsAndRules <;> decide

theorem art37_adjudication_according_to_laws_regulations_and_rules_gate_undetermined_witness :
    art37AdjudicationAccordingToLawsRegulationsAndRules.expected .undetermined .established = .undetermined := by decide

theorem art37_adjudication_according_to_laws_regulations_and_rules_provision_article : art37AdjudicationAccordingToLawsRegulationsAndRules.provision.article = .ordinary 37 := by decide

theorem art37_autonomy_regulations_in_ethnic_autonomous_areas_states :
    art37AutonomyRegulationsInEthnicAutonomousAreas.expected .established .established = .established ∧
    art37AutonomyRegulationsInEthnicAutonomousAreas.expected .established .negated = .negated ∧
    art37AutonomyRegulationsInEthnicAutonomousAreas.expected .established .undetermined = .undetermined := by decide

theorem art37_autonomy_regulations_in_ethnic_autonomous_areas_established_iff (caseInEthnicAutonomousArea : FactStatus) (shallAlsoApplyAutonomyRegulationsAndSeparateRegulations : FactStatus) :
    art37AutonomyRegulationsInEthnicAutonomousAreas.expected caseInEthnicAutonomousArea shallAlsoApplyAutonomyRegulationsAndSeparateRegulations = .established ↔ (caseInEthnicAutonomousArea = .established ∧ shallAlsoApplyAutonomyRegulationsAndSeparateRegulations = .established) := by
  cases caseInEthnicAutonomousArea <;> cases shallAlsoApplyAutonomyRegulationsAndSeparateRegulations <;> decide

theorem art37_autonomy_regulations_in_ethnic_autonomous_areas_negated_iff (caseInEthnicAutonomousArea : FactStatus) (shallAlsoApplyAutonomyRegulationsAndSeparateRegulations : FactStatus) :
    art37AutonomyRegulationsInEthnicAutonomousAreas.expected caseInEthnicAutonomousArea shallAlsoApplyAutonomyRegulationsAndSeparateRegulations = .negated ↔ (caseInEthnicAutonomousArea = .established ∧ shallAlsoApplyAutonomyRegulationsAndSeparateRegulations = .negated) := by
  cases caseInEthnicAutonomousArea <;> cases shallAlsoApplyAutonomyRegulationsAndSeparateRegulations <;> decide

theorem art37_autonomy_regulations_in_ethnic_autonomous_areas_gate_undetermined_witness :
    art37AutonomyRegulationsInEthnicAutonomousAreas.expected .undetermined .established = .undetermined := by decide

theorem art37_autonomy_regulations_in_ethnic_autonomous_areas_provision_article : art37AutonomyRegulationsInEthnicAutonomousAreas.provision.article = .ordinary 37 := by decide

theorem art38_higher_agency_may_hear_lower_agency_case_states :
    art38HigherAgencyMayHearLowerAgencyCase.expected .established .established .established = .established ∧
    art38HigherAgencyMayHearLowerAgencyCase.expected .established .established .negated = .negated ∧
    art38HigherAgencyMayHearLowerAgencyCase.expected .established .established .undetermined = .undetermined := by decide

theorem art38_higher_agency_may_hear_lower_agency_case_established_iff (caseUnderJurisdictionOfLowerReconsiderationAgency : FactStatus) (higherAgencyConsidersNecessary : FactStatus) (mayHearCase : FactStatus) :
    art38HigherAgencyMayHearLowerAgencyCase.expected caseUnderJurisdictionOfLowerReconsiderationAgency higherAgencyConsidersNecessary mayHearCase = .established ↔ ((caseUnderJurisdictionOfLowerReconsiderationAgency = .established ∧ higherAgencyConsidersNecessary = .established) ∧ mayHearCase = .established) := by
  cases caseUnderJurisdictionOfLowerReconsiderationAgency <;> cases higherAgencyConsidersNecessary <;> cases mayHearCase <;> decide

theorem art38_higher_agency_may_hear_lower_agency_case_negated_iff (caseUnderJurisdictionOfLowerReconsiderationAgency : FactStatus) (higherAgencyConsidersNecessary : FactStatus) (mayHearCase : FactStatus) :
    art38HigherAgencyMayHearLowerAgencyCase.expected caseUnderJurisdictionOfLowerReconsiderationAgency higherAgencyConsidersNecessary mayHearCase = .negated ↔ ((caseUnderJurisdictionOfLowerReconsiderationAgency = .established ∧ higherAgencyConsidersNecessary = .established) ∧ mayHearCase = .negated) := by
  cases caseUnderJurisdictionOfLowerReconsiderationAgency <;> cases higherAgencyConsidersNecessary <;> cases mayHearCase <;> decide

theorem art38_higher_agency_may_hear_lower_agency_case_gate_undetermined_witness :
    art38HigherAgencyMayHearLowerAgencyCase.expected .undetermined .established .established = .undetermined ∧
    art38HigherAgencyMayHearLowerAgencyCase.expected .established .undetermined .established = .undetermined ∧
    art38HigherAgencyMayHearLowerAgencyCase.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art38_higher_agency_may_hear_lower_agency_case_provision_article : art38HigherAgencyMayHearLowerAgencyCase.provision.article = .ordinary 38 := by decide

theorem art38_lower_agency_may_request_transfer_decision_states :
    art38LowerAgencyMayRequestTransferDecision.expected .established .established .established = .established ∧
    art38LowerAgencyMayRequestTransferDecision.expected .established .established .negated = .negated ∧
    art38LowerAgencyMayRequestTransferDecision.expected .established .established .undetermined = .undetermined := by decide

theorem art38_lower_agency_may_request_transfer_decision_established_iff (caseUnderLowerAgencyJurisdiction : FactStatus) (lowerAgencyConsidersHigherAgencyHearingNecessary : FactStatus) (mayRequestHigherAgencyToDecide : FactStatus) :
    art38LowerAgencyMayRequestTransferDecision.expected caseUnderLowerAgencyJurisdiction lowerAgencyConsidersHigherAgencyHearingNecessary mayRequestHigherAgencyToDecide = .established ↔ ((caseUnderLowerAgencyJurisdiction = .established ∧ lowerAgencyConsidersHigherAgencyHearingNecessary = .established) ∧ mayRequestHigherAgencyToDecide = .established) := by
  cases caseUnderLowerAgencyJurisdiction <;> cases lowerAgencyConsidersHigherAgencyHearingNecessary <;> cases mayRequestHigherAgencyToDecide <;> decide

theorem art38_lower_agency_may_request_transfer_decision_negated_iff (caseUnderLowerAgencyJurisdiction : FactStatus) (lowerAgencyConsidersHigherAgencyHearingNecessary : FactStatus) (mayRequestHigherAgencyToDecide : FactStatus) :
    art38LowerAgencyMayRequestTransferDecision.expected caseUnderLowerAgencyJurisdiction lowerAgencyConsidersHigherAgencyHearingNecessary mayRequestHigherAgencyToDecide = .negated ↔ ((caseUnderLowerAgencyJurisdiction = .established ∧ lowerAgencyConsidersHigherAgencyHearingNecessary = .established) ∧ mayRequestHigherAgencyToDecide = .negated) := by
  cases caseUnderLowerAgencyJurisdiction <;> cases lowerAgencyConsidersHigherAgencyHearingNecessary <;> cases mayRequestHigherAgencyToDecide <;> decide

theorem art38_lower_agency_may_request_transfer_decision_gate_undetermined_witness :
    art38LowerAgencyMayRequestTransferDecision.expected .undetermined .established .established = .undetermined ∧
    art38LowerAgencyMayRequestTransferDecision.expected .established .undetermined .established = .undetermined ∧
    art38LowerAgencyMayRequestTransferDecision.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art38_lower_agency_may_request_transfer_decision_provision_article : art38LowerAgencyMayRequestTransferDecision.provision.article = .ordinary 38 := by decide

end CnLaw.Semantics.Administrative.Reconsideration.ApplicationJurisdictionAndAcceptance
