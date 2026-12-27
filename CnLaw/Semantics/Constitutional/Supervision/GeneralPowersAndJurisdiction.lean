import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国监察法》总则、监察机关职责与管辖前段（第1—22条）

2018年3月20日第十三届全国人民代表大会第一次会议通过，
根据2024年12月25日第十四届全国人民代表大会常务委员会第十三次会议《关于修改〈中华人民共和国监察法〉的决定》修正
（中华人民共和国主席令第四十二号公布，重新公布全文），自2025年6月1日起施行；现行修正版共78条，旧版69条条号整体重排的版本陷阱已排除。
官方现行全文（中国人大网、国家法律法规数据库、中央纪委国家监委网站公开文本）
与仓库固定镜像、逐条语料三方逐字核对。
本专题为第1—22条共22条，覆盖第一章总则、第二章监察机关及其职责前段与
第三章监察范围和管辖前段的相邻制度合批（One-Shot 甜点粒度）。
全国库宪法相关法 S043（138款规范节点／194条霍菲尔德规范），
逐字引文取自该固定镜像 i_0—i_39（对应 s_1—s_22 目标区间，
40个规范节点／41条逐字引文），
并与 corpus/national/cn_02_043/articles 逐条语料、官方现行全文三方核对。
版别键取施行日 2025-06-01，与 source.json 的 effective 一致；
本法无集中 legal_edition_family 登记（Constitutional 下家族登记均属他法），
沿用字面 .inEdition（版别家族双向判读），
并以严格 check_semantics_conformance.py --base 0 issue 前置验证。
article_dedup_index --lookup cn_02_043 返回唯一权威目录
CnLaw/Semantics/Constitutional/Supervision，故语义模块落入该目录、
不新造同名专题目录、不触发规范主目录棘轮。
三层查重：远程1134登记分片（300法／26034绑定）中本法仅8条已登记
（第23、24、25、46、47、48、50、56条），本区间零覆盖；
3292个全量 PR 标题与111个 OPEN PR body 中同法在审#3589覆盖第23—50条、
#3834修正八处引文、#2193为已关闭未合并的调查措施专题，
均不触及第1—22条；工作区无同名结论文件。
本专题覆盖第1—22条此前无实质语义建模的条文，属该法首次总则与管辖前段建模。

纯立法目的、指导思想、工作原则与工作方针条款（第1、2、5、6条）及
监察官制度宣示性条款（第14条）不立语义模型，其条文身份在双语映射与
专题记录逐条披露，不据立法目的、政策表述或制度宣示推断具体权利义务；
含「等」「若干人」「重大、复杂」「必要时」「其他依法履行公职的人员」的
开放列举、兜底与转致止于镜像引文，列举项文字只在 externalFacts、
双语映射与范围边界披露，不虚构镜像不存在的引文字句，也不建有限枚举。
第11条与第15条镜像引文止于引导句，三类职责与六类监察对象列举
按逐条语料与 externalFacts 披露。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；羁束义务、程序规范、
权限规范、裁量授权、定义规范与禁止规范分列，权限不编码为羁束义务、
裁量授权不升格为应当、权利不编码为义务、许可不升格为应当；
第10条以二分量逐分量锁死国家监察委员会对地方各级的领导关系与
上级对下级的领导关系两类独立结论，互不推导、不越级；
第12条第3款、第16条第2款、第17条第1款与第18条第3款
以 established 主导的「或者」择一析取表达，项外未定保持未定、不编码为禁止；
许可/审批、授权与管理权限作失败关闭必要条件（第12条第2、3款、
第13条、第21条），必要条未获确证时返回未定、不越级；
法定例外与兜底条款开放列举，不否定一般规则；
第18条第3款禁止成立以被禁止事实成立为触发的恒等映射，
禁止与排除性定义不以 .not 倒置含义，本模块代码层零 .not 取反；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，
不臆造天数、届数、人数、金额、比例、机关清单或期限数值，
期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域——
第3条公职人员简称、第15条公职人员和有关人员、第8条与第9条
中央与地方层级、第16条管辖、第17条指定管辖、第20条谈话与讯问、
第22条询问证人等人员各自分列，不合并为单一全局谓词。
缺陷台账中第25、33、34、54、56、69条线索均在本区间之外，
模型未触及亦未擦除该边界。
本专题不作立法技术瑕疵、解释空白或有意留白的定性，
也不据授权转致、条文指代或位阶差异推断规范冲突。
-/

namespace CnLaw.Semantics.Constitutional.Supervision.GeneralPowersAndJurisdiction
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级监察委员会是行使国家监察职能的专责机关，依照本法对所有行使公权力的公职人员（以下称公职人员）进行监察，调查职务违法和职务犯罪，开展廉政建设和反腐败工作，维护宪法和法律的尊严 -/
@[legal_model] def art3SupervisoryFunctionDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 3) "1"
       "各级监察委员会是行使国家监察职能的专责机关，依照本法对所有行使公权力的公职人员（以下称公职人员）进行监察，调查职务违法和职务犯罪，开展廉政建设和反腐败工作，维护宪法和法律的尊严。"
     methods := [.literal, .systematic]
     conclusion := "各级监察委员会是行使国家监察职能的专责机关，依照本法对所有行使公权力的公职人员（以下称公职人员）进行监察，调查职务违法和职务犯罪，开展廉政建设和反腐败工作，维护宪法和法律的尊严"
     scopeNote := "第3条为定义规范：以各级监察委员会为行使国家监察职能的专责机关、以依照本法对所有行使公权力的公职人员进行监察两项合取作失败关闭门控，锁定调查职务违法和职务犯罪以及开展廉政建设和反腐败工作的法定职能；公职人员为本条明文简称为本法术语，按本条限定作用域，不与第十五条监察对象六类列举混同；维护宪法和法律的尊严属立法目的表述，不据此推断具体处罚或处分义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级监察委员会与行使国家监察职能的专责机关", "依照本法对所有行使公权力的公职人员进行监察，调查职务违法和职务犯罪，开展廉政建设和反腐败工作"] },
   fun commissionIsSpecialisedOrgan supervisesAllPublicPowerExercisers investigatesUnlawfulAndCriminalDuty => if (commissionIsSpecialisedOrgan).and (supervisesAllPublicPowerExercisers) = .established then investigatesUnlawfulAndCriminalDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察委员会依照法律规定独立行使监察权，不受行政机关、社会团体和个人的干涉 -/
@[legal_model] def art4IndependentSupervisoryPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 4) "1"
       "监察委员会依照法律规定独立行使监察权，不受行政机关、社会团体和个人的干涉。"
     methods := [.literal, .systematic]
     conclusion := "监察委员会依照法律规定独立行使监察权，不受行政机关、社会团体和个人的干涉"
     scopeNote := "第4条第1款为权限规范：以依照法律规定与不受行政机关、社会团体和个人的干涉两项合取作失败关闭门控，锁定独立行使监察权的权限；不受干涉是排除性表述，禁止与排除性定义不以 .not 倒置，权限不编码为羁束义务，不据本款推断具体监察措施或排除其他法定监督。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照法律规定", "不受行政机关、社会团体和个人的干涉"] },
   fun accordingToLaw noInterferenceByAdministrativeOrgans independentSupervisoryPower => if (accordingToLaw).and (noInterferenceByAdministrativeOrgans) = .established then independentSupervisoryPower else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约 -/
@[legal_model] def art4CaseCooperationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 4) "2"
       "监察机关办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约。"
     methods := [.literal, .systematic]
     conclusion := "监察机关办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约"
     scopeNote := "第4条第2款为羁束义务：以办理职务违法和职务犯罪案件为必要条作失败关闭门控，锁定与审判机关、检察机关、执法部门互相配合、互相制约的义务；应当属羁束义务而非裁量授权，主体与第3款协助义务分列、术语相对性按本款限定，不臆造案件移送或程序衔接规则。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["办理职务违法和职务犯罪案件", "与审判机关、检察机关、执法部门互相配合，互相制约"] },
   fun handlingDutyRelatedOrCriminalCase mutualCooperationAndChecksDuty => if handlingDutyRelatedOrCriminalCase = .established then mutualCooperationAndChecksDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关在工作中需要协助的，有关机关和单位应当根据监察机关的要求依法予以协助 -/
@[legal_model] def art4AssistanceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 4) "3"
       "监察机关在工作中需要协助的，有关机关和单位应当根据监察机关的要求依法予以协助。"
     methods := [.literal, .systematic]
     conclusion := "监察机关在工作中需要协助的，有关机关和单位应当根据监察机关的要求依法予以协助"
     scopeNote := "第4条第3款为羁束义务：以监察机关在工作中需要协助与根据监察机关的要求两项合取作失败关闭门控，锁定有关机关和单位依法予以协助的义务；应当属羁束义务、依法为法定条件由外部核定，与第2款互相配合分列，不把协助义务升格为具体强制措施或臆造协助方式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监察机关在工作中需要协助", "有关机关和单位应当根据监察机关的要求依法予以协助"] },
   fun supervisoryOrganNeedsAssistance accordingToSupervisoryOrganRequest lawfulAssistanceDuty => if (supervisoryOrganNeedsAssistance).and (accordingToSupervisoryOrganRequest) = .established then lawfulAssistanceDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 中华人民共和国国家监察委员会是最高监察机关 -/
@[legal_model] def art7HighestSupervisoryOrgan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 7) "1"
       "中华人民共和国国家监察委员会是最高监察机关。"
     methods := [.literal, .systematic]
     conclusion := "中华人民共和国国家监察委员会是最高监察机关"
     scopeNote := "第7条第1款为定义规范：以中华人民共和国国家监察委员会为门控，锁定最高监察机关的法定地位；与第2款地方各级监察委员会设立分列、术语相对性按款限定，不据最高地位推断具体管辖优先级或排他权力。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["中华人民共和国国家监察委员会", "最高监察机关"] },
   fun nationalSupervisoryCommission highestSupervisoryOrganStatus => if nationalSupervisoryCommission = .established then highestSupervisoryOrganStatus else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 省、自治区、直辖市、自治州、县、自治县、市、市辖区设立监察委员会 -/
@[legal_model] def art7LocalCommissionEstablishment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 7) "2"
       "省、自治区、直辖市、自治州、县、自治县、市、市辖区设立监察委员会。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区、直辖市、自治州、县、自治县、市、市辖区设立监察委员会"
     scopeNote := "第7条第2款为程序规范：以省、自治区、直辖市、自治州、县、自治县、市、市辖区为门控，锁定设立监察委员会的法定行政区划范围；该清单为法条明文列举，由外部事实核定、不臆断穷尽，亦不把设立程序升格为具体组织细则或任免规则，与第9条地方监委产生方式分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["省、自治区、直辖市、自治州、县、自治县、市、市辖区", "设立监察委员会"] },
   fun statutoryLocalAdministrativeDivisions establishLocalCommissionProcedure => if statutoryLocalAdministrativeDivisions = .established then establishLocalCommissionProcedure else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家监察委员会由全国人民代表大会产生，负责全国监察工作 -/
@[legal_model] def art8NationalCommissionElection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 8) "1"
       "国家监察委员会由全国人民代表大会产生，负责全国监察工作。"
     methods := [.literal, .systematic]
     conclusion := "国家监察委员会由全国人民代表大会产生，负责全国监察工作"
     scopeNote := "第8条第1款为程序规范：以国家监察委员会由全国人民代表大会产生为必要条作失败关闭门控，锁定负责全国监察工作的法定职责范围；产生方式属组织法程序事实由外部核定，负责全国监察工作不编码为对具体案件的排他管辖，与第9条地方各级由本级人大产生分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家监察委员会由全国人民代表大会产生", "负责全国监察工作"] },
   fun electedByNationalPeoplesCongress nationwideSupervisoryWorkRemit => if electedByNationalPeoplesCongress = .established then nationwideSupervisoryWorkRemit else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家监察委员会由主任、副主任若干人、委员若干人组成，主任由全国人民代表大会选举，副主任、委员由国家监察委员会主任提请全国人民代表大会常务委员会任免 -/
@[legal_model] def art8NationalCommissionComposition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 8) "2"
       "国家监察委员会由主任、副主任若干人、委员若干人组成，主任由全国人民代表大会选举，副主任、委员由国家监察委员会主任提请全国人民代表大会常务委员会任免。"
     methods := [.literal, .systematic]
     conclusion := "国家监察委员会由主任、副主任若干人、委员若干人组成，主任由全国人民代表大会选举，副主任、委员由国家监察委员会主任提请全国人民代表大会常务委员会任免"
     scopeNote := "第8条第2款为程序规范：以主任、副主任若干人、委员若干人组成与主任由全国人民代表大会选举、副主任及委员由主任提请全国人大常委会任免两项合取作失败关闭门控，锁定组成与任免的法定程序；若干人为法条明文开放数量由外部核定、不臆造人数，与第9条第2款地方组成任免分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["主任、副主任若干人、委员若干人组成", "主任由全国人民代表大会选举，副主任、委员由国家监察委员会主任提请全国人民代表大会常务委员会任免"] },
   fun directorDeputiesAndMembersComposition electionAndAppointmentProcedure compositionAndAppointmentBasis => if (directorDeputiesAndMembersComposition).and (electionAndAppointmentProcedure) = .established then compositionAndAppointmentBasis else .undetermined⟩

-- anti-false-negative-ok: 本条以任期同全国人大每届任期相同与连续任职不得超过两届分别作合取失败关闭门控，锁定组织法任期基础，并非把法定届数阈值全盘外包；届数计算与任期起止属宪法性组织法事实与配套规范核定事项，按 docs/tooling/anti-false-negative.md 以具体理由透明豁免，不硬编码天数或届数档位，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核。
/-- 国家监察委员会主任每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届 -/
@[legal_model] def art8NationalDirectorTerm : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 8) "3"
       "国家监察委员会主任每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
     methods := [.literal, .systematic]
     conclusion := "国家监察委员会主任每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届"
     scopeNote := "第8条第3款为程序规范：以主任每届任期同全国人民代表大会每届任期相同与连续任职不得超过两届两项合取作失败关闭门控，锁定任期与连任限制的组织法基础；两届为法条明文届数限制由外部组织法事实核定、不折算天数或硬编码届数档位模型，本款不以裸 Nat 表达日期、期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核；与第9条第3款地方主任任期分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家监察委员会主任每届任期同全国人民代表大会每届任期相同", "连续任职不得超过两届"] },
   fun termMatchesCongressTerm consecutiveTermLimit termAndLimitBasis => if (termMatchesCongressTerm).and (consecutiveTermLimit) = .established then termAndLimitBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家监察委员会对全国人民代表大会及其常务委员会负责，并接受其监督 -/
@[legal_model] def art8NationalAccountability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 8) "4"
       "国家监察委员会对全国人民代表大会及其常务委员会负责，并接受其监督。"
     methods := [.literal, .systematic]
     conclusion := "国家监察委员会对全国人民代表大会及其常务委员会负责，并接受其监督"
     scopeNote := "第8条第4款为羁束义务：以对全国人民代表大会及其常务委员会负责为门控，锁定并接受其监督的法定关系；与第9条第4款地方对两主体负责并接受监督分列、术语相对性按本条限定，不臆造报告频次、质询程序或责任后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家监察委员会对全国人民代表大会及其常务委员会负责", "并接受其监督"] },
   fun accountableToNpcAndStandingCommittee subjectToTheirSupervisionDuty => if accountableToNpcAndStandingCommittee = .established then subjectToTheirSupervisionDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地方各级监察委员会由本级人民代表大会产生，负责本行政区域内的监察工作 -/
@[legal_model] def art9LocalCommissionElection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 9) "1"
       "地方各级监察委员会由本级人民代表大会产生，负责本行政区域内的监察工作。"
     methods := [.literal, .systematic]
     conclusion := "地方各级监察委员会由本级人民代表大会产生，负责本行政区域内的监察工作"
     scopeNote := "第9条第1款为程序规范：以地方各级监察委员会由本级人民代表大会产生为必要条作失败关闭门控，锁定负责本行政区域内的监察工作的职责范围；产生方式由外部组织法事实核定，本行政区域与第8条全国监察工作分列，不据本款推断跨区域管辖。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地方各级监察委员会由本级人民代表大会产生", "负责本行政区域内的监察工作"] },
   fun electedByLocalPeoplesCongress localSupervisoryWorkRemit => if electedByLocalPeoplesCongress = .established then localSupervisoryWorkRemit else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地方各级监察委员会由主任、副主任若干人、委员若干人组成，主任由本级人民代表大会选举，副主任、委员由监察委员会主任提请本级人民代表大会常务委员会任免 -/
@[legal_model] def art9LocalCommissionComposition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 9) "2"
       "地方各级监察委员会由主任、副主任若干人、委员若干人组成，主任由本级人民代表大会选举，副主任、委员由监察委员会主任提请本级人民代表大会常务委员会任免。"
     methods := [.literal, .systematic]
     conclusion := "地方各级监察委员会由主任、副主任若干人、委员若干人组成，主任由本级人民代表大会选举，副主任、委员由监察委员会主任提请本级人民代表大会常务委员会任免"
     scopeNote := "第9条第2款为程序规范：以主任、副主任若干人、委员若干人组成与主任由本级人民代表大会选举、副主任及委员由监察委员会主任提请本级人大常委会任免两项合取作失败关闭门控，锁定地方组成与任免的法定程序；若干人为法条明文开放数量由外部核定，本级与第8条第2款全国人大层级分列、术语相对性按本款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地方各级监察委员会由主任、副主任若干人、委员若干人组成", "主任由本级人民代表大会选举，副主任、委员由监察委员会主任提请本级人民代表大会常务委员会任免"] },
   fun localDirectorDeputiesAndMembers localElectionAndAppointmentProcedure localCompositionBasis => if (localDirectorDeputiesAndMembers).and (localElectionAndAppointmentProcedure) = .established then localCompositionBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地方各级监察委员会主任每届任期同本级人民代表大会每届任期相同 -/
@[legal_model] def art9LocalDirectorTerm : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 9) "3"
       "地方各级监察委员会主任每届任期同本级人民代表大会每届任期相同。"
     methods := [.literal, .systematic]
     conclusion := "地方各级监察委员会主任每届任期同本级人民代表大会每届任期相同"
     scopeNote := "第9条第3款为程序规范：以地方各级监察委员会主任每届任期同本级人民代表大会每届任期相同为门控，锁定期限衔接的组织法基础；本级与第8条第3款全国人大层级及连续任职不得超过两届的限制分列，不把两届限制移植到本款，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核、不以裸 Nat 表达日期。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地方各级监察委员会主任每届任期同本级人民代表大会每届任期相同", "本级人民代表大会每届任期"] },
   fun localTermMatchesLocalCongressTerm localTermBasis => if localTermMatchesLocalCongressTerm = .established then localTermBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地方各级监察委员会对本级人民代表大会及其常务委员会和上一级监察委员会负责，并接受其监督 -/
@[legal_model] def art9LocalAccountability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 9) "4"
       "地方各级监察委员会对本级人民代表大会及其常务委员会和上一级监察委员会负责，并接受其监督。"
     methods := [.literal, .systematic]
     conclusion := "地方各级监察委员会对本级人民代表大会及其常务委员会和上一级监察委员会负责，并接受其监督"
     scopeNote := "第9条第4款为羁束义务：以对本级人民代表大会及其常务委员会负责与对上一级监察委员会负责两项合取作失败关闭门控，锁定并接受其监督的双重负责关系；和第8条第4款全国层级的单一对全国人大及其常委会负责分列、术语相对性按本款限定，不臆造报告程序或监督措施。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对本级人民代表大会及其常务委员会负责", "对上一级监察委员会负责，并接受其监督"] },
   fun accountableToLocalCongressAndStandingCommittee accountableToSuperiorCommission localDualAccountabilityBasis => if (accountableToLocalCongressAndStandingCommittee).and (accountableToSuperiorCommission) = .established then localDualAccountabilityBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家监察委员会领导地方各级监察委员会的工作，上级监察委员会领导下级监察委员会的工作 -/
@[legal_model] def art10HierarchicalLeadership : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 10) "1"
       "国家监察委员会领导地方各级监察委员会的工作，上级监察委员会领导下级监察委员会的工作。"
     methods := [.literal, .systematic]
     conclusion := "国家监察委员会领导地方各级监察委员会的工作，上级监察委员会领导下级监察委员会的工作"
     scopeNote := "第10条为权限规范并采用二分量逐分量锁死：第一分量以国家监察委员会领导地方各级监察委员会的工作为必要条，独立锁定中央对地方的领导关系；第二分量以上级监察委员会领导下级监察委员会的工作为必要条，独立锁定层级领导关系，两分量互不推导、不越级，与第9条第4款双重负责、第16条管辖规则分列、术语相对性按本条限定，不臆造领导方式或指令程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家监察委员会领导地方各级监察委员会的工作", "上级监察委员会领导下级监察委员会的工作"] },
   fun nationalCommissionLeadsLocalCommissions superiorLeadsSubordinateCommissions nationalLeadershipBasis superiorLeadershipBasis => (if nationalCommissionLeadsLocalCommissions = .established then nationalLeadershipBasis else .undetermined, if superiorLeadsSubordinateCommissions = .established then superiorLeadershipBasis else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察委员会依照本法和有关法律规定履行监督、调查、处置职责 -/
@[legal_model] def art11ThreeStatutoryDuties : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 11) "1"
       "监察委员会依照本法和有关法律规定履行监督、调查、处置职责："
     methods := [.literal, .systematic]
     conclusion := "监察委员会依照本法和有关法律规定履行监督、调查、处置职责"
     scopeNote := "第11条为权限规范：以依照本法和有关法律规定为必要条作失败关闭门控，锁定履行监督、调查、处置职责的法定基础；镜像引文止于引导句，三类职责各自列举项及第（一）（二）（三）项细目只在 externalFacts、双语映射与范围边界披露，不虚构镜像不存在的引文字句，也不把列举项建成有限枚举；有关法律规定为法条明文转致由外部核定、不臆造规范清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照本法和有关法律规定", "履行监督、调查、处置职责以及各项列举细目"] },
   fun accordingToThisLawAndRelatedLaws supervisionInvestigationDisposalDutiesBasis => if accordingToThisLawAndRelatedLaws = .established then supervisionInvestigationDisposalDutiesBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级监察委员会可以向本级中国共产党机关、国家机关、中国人民政治协商会议委员会机关、法律法规授权或者委托管理公共事务的组织和单位以及辖区内特定区域、国有企业、事业单位等派驻或者派出监察机构、监察专员 -/
@[legal_model] def art12DispatchAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 12) "1"
       "各级监察委员会可以向本级中国共产党机关、国家机关、中国人民政治协商会议委员会机关、法律法规授权或者委托管理公共事务的组织和单位以及辖区内特定区域、国有企业、事业单位等派驻或者派出监察机构、监察专员。"
     methods := [.literal, .systematic]
     conclusion := "各级监察委员会可以向本级中国共产党机关、国家机关、中国人民政治协商会议委员会机关、法律法规授权或者委托管理公共事务的组织和单位以及辖区内特定区域、国有企业、事业单位等派驻或者派出监察机构、监察专员"
     scopeNote := "第12条第1款为裁量授权规范：以向本级中国共产党机关、国家机关、政协委员会机关、法律法规授权或者委托管理公共事务的组织和单位以及辖区内特定区域、国有企业、事业单位等法定对象范围与派驻或者派出择一两项合取作失败关闭门控，锁定派驻或者派出监察机构、监察专员的裁量授权；可以为裁量授权不升格为羁束义务，等为法条明文开放列举由外部核定、不臆断穷尽，派驻或者派出择一由 established 主导、项外未定保持未定、不编码为禁止。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["本级中国共产党机关、国家机关、法律法规授权或者委托管理公共事务的组织和单位以及所辖区内特定区域、国有企业、事业单位等", "派驻或者派出监察机构、监察专员"] },
   fun statutoryDispatchTargets stationOrDispatchAlternative dispatchAuthorityBasis => if (statutoryDispatchTargets).and (stationOrDispatchAlternative) = .established then dispatchAuthorityBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 经国家监察委员会批准，国家监察委员会派驻本级实行垂直管理或者双重领导并以上级单位领导为主的单位、国有企业的监察机构、监察专员，可以向驻在单位的下一级单位再派出 -/
@[legal_model] def art12RedispatchVerticalApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 12) "2"
       "经国家监察委员会批准，国家监察委员会派驻本级实行垂直管理或者双重领导并以上级单位领导为主的单位、国有企业的监察机构、监察专员，可以向驻在单位的下一级单位再派出。"
     methods := [.literal, .systematic]
     conclusion := "经国家监察委员会批准，国家监察委员会派驻本级实行垂直管理或者双重领导并以上级单位领导为主的单位、国有企业的监察机构、监察专员，可以向驻在单位的下一级单位再派出"
     scopeNote := "第12条第2款为裁量授权规范：以经国家监察委员会批准与国家监察委员会派驻本级实行垂直管理或者双重领导并以上级单位领导为主的单位、国有企业的监察机构、监察专员两项合取作失败关闭门控，锁定可以向驻在单位的下一级单位再派出的裁量授权；许可/审批作必要条件失败关闭，批准未获确证（未定或明确否定）时返回未定、不越级；可以为裁量授权不编码为应当，双重领导以上级单位领导为主的认定由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["经国家监察委员会批准", "派驻本级实行垂直管理或者双重领导并以上级单位领导为主的单位、国有企业的监察机构、监察专员"] },
   fun approvedByNationalCommission verticalOrDualLeadershipUnits redispatchToNextLevelBasis => if (approvedByNationalCommission).and (verticalOrDualLeadershipUnits) = .established then redispatchToNextLevelBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 经国家监察委员会批准，国家监察委员会派驻监察机构、监察专员，可以向驻在单位管理领导班子的普通高等学校再派出；国家监察委员会派驻国务院国有资产监督管理机构的监察机构，可以向驻在单位管理领导班子的国有企业再派出 -/
@[legal_model] def art12RedispatchUniversityAndSoe : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 12) "3"
       "经国家监察委员会批准，国家监察委员会派驻监察机构、监察专员，可以向驻在单位管理领导班子的普通高等学校再派出；国家监察委员会派驻国务院国有资产监督管理机构的监察机构，可以向驻在单位管理领导班子的国有企业再派出。"
     methods := [.literal, .systematic]
     conclusion := "经国家监察委员会批准，国家监察委员会派驻监察机构、监察专员，可以向驻在单位管理领导班子的普通高等学校再派出；国家监察委员会派驻国务院国有资产监督管理机构的监察机构，可以向驻在单位管理领导班子的国有企业再派出"
     scopeNote := "第12条第3款为裁量授权规范：以经国家监察委员会批准为必要条件，与向驻在单位管理领导班子的普通高等学校再派出、国家监察委员会派驻国务院国有资产监督管理机构的监察机构向驻在单位管理领导班子的国有企业再派出两个法定情形的 established 主导择一析取作失败关闭门控，锁定再派出范围的裁量授权；许可/审批作必要条件失败关闭，可以为裁量授权不升格为羁束义务，择一项外未定保持未定、不编码为禁止，管理领导班子与国有资产监督管理机构属法定开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["经国家监察委员会批准", "向驻在单位管理领导班子的普通高等学校再派出与向驻在单位管理领导班子的国有企业再派出两类情形"] },
   fun approvedByNationalCommission universityRedispatch soeRedispatch redispatchScopeBasis => if (approvedByNationalCommission).and ((universityRedispatch).or (soeRedispatch)) = .established then redispatchScopeBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机构、监察专员对派驻或者派出它的监察委员会或者监察机构、监察专员负责 -/
@[legal_model] def art12DispatchAccountability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 12) "4"
       "监察机构、监察专员对派驻或者派出它的监察委员会或者监察机构、监察专员负责。"
     methods := [.literal, .systematic]
     conclusion := "监察机构、监察专员对派驻或者派出它的监察委员会或者监察机构、监察专员负责"
     scopeNote := "第12条第4款为羁束义务：以对派驻或者派出它的监察委员会或者监察机构、监察专员负责为门控，锁定派驻派出机构与专员的负责关系；或者为法条明文择一、由外部事实核定具体派出主体，不臆造报告程序或责任后果，与第9条第4款地方监察委员会双重负责分列、术语相对性按本款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["派驻或者派出它的监察委员会或者监察机构、监察专员", "监察机构、监察专员对派驻或者派出它的机关负责"] },
   fun accountableToDispatchingCommissionOrOfficer dispatchAccountabilityBasis => if accountableToDispatchingCommissionOrOfficer = .established then dispatchAccountabilityBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 派驻或者派出的监察机构、监察专员根据授权，按照管理权限依法对公职人员进行监督，提出监察建议，依法对公职人员进行调查、处置 -/
@[legal_model] def art13AuthorisedDispatchPowers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 13) "1"
       "派驻或者派出的监察机构、监察专员根据授权，按照管理权限依法对公职人员进行监督，提出监察建议，依法对公职人员进行调查、处置。"
     methods := [.literal, .systematic]
     conclusion := "派驻或者派出的监察机构、监察专员根据授权，按照管理权限依法对公职人员进行监督，提出监察建议，依法对公职人员进行调查、处置"
     scopeNote := "第13条为权限规范：以根据授权与按照管理权限两项合取作失败关闭门控，锁定依法对公职人员进行监督、提出监察建议、依法对公职人员进行调查、处置的权限；授权与管理权限作必要条件失败关闭，许可未获确证时返回未定、不越级；依法为法定条件由外部核定，权限不编码为羁束义务，与第11条三类职责分列、术语相对性按本条限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["根据授权，按照管理权限", "依法对公职人员进行监督，提出监察建议，依法对公职人员进行调查、处置"] },
   fun accordingToAuthorisation accordingToManagementAuthority dispatchSuperviseSuggestInvestigateDisposePower => if (accordingToAuthorisation).and (accordingToManagementAuthority) = .established then dispatchSuperviseSuggestInvestigateDisposePower else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关对下列公职人员和有关人员进行监察 -/
@[legal_model] def art15SupervisedPersonsScope : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 15) "1"
       "监察机关对下列公职人员和有关人员进行监察："
     methods := [.literal, .systematic]
     conclusion := "监察机关对下列公职人员和有关人员进行监察"
     scopeNote := "第15条为定义规范：以监察机关与对下列公职人员和有关人员进行监察两项合取作失败关闭门控，锁定监察对象范围的法定基础；镜像引文止于引导句，六类人员列举（含第六项其他依法履行公职的人员兜底）只在 externalFacts、双语映射与范围边界披露，不虚构镜像不存在的引文字句、也不把列举建成有限枚举；公职人员和有关人员为本条术语，与第3条公职人员简称分列、术语相对性按本条限定，参照公务员法管理的人员为明文转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监察机关", "下列公职人员和有关人员六类列举以及参照公务员法管理的人员等转致内容"] },
   fun supervisoryOrganScope sixCategoriesOfPersons supervisionTargetBasis => if (supervisoryOrganScope).and (sixCategoriesOfPersons) = .established then supervisionTargetBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级监察机关按照管理权限管辖本辖区内本法第十五条规定的人员所涉监察事项 -/
@[legal_model] def art16JurisdictionByAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 16) "1"
       "各级监察机关按照管理权限管辖本辖区内本法第十五条规定的人员所涉监察事项。"
     methods := [.literal, .systematic]
     conclusion := "各级监察机关按照管理权限管辖本辖区内本法第十五条规定的人员所涉监察事项"
     scopeNote := "第16条第1款为程序规范：以按照管理权限与本辖区内本法第十五条规定的人员所涉监察事项两项合取作失败关闭门控，锁定管辖规则；本法第十五条规定的人员为法条明文转致由外部核定、不臆造名单，本辖区内与管理权限的对应关系由外部事实核定，与第2款上级办理、第3款争议确定分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["按照管理权限", "本辖区内本法第十五条规定的人员所涉监察事项"] },
   fun accordingToManagementAuthority mattersInvolvingArt15Persons territorialJurisdictionBasis => if (accordingToManagementAuthority).and (mattersInvolvingArt15Persons) = .established then territorialJurisdictionBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 上级监察机关可以办理下一级监察机关管辖范围内的监察事项，必要时也可以办理所辖各级监察机关管辖范围内的监察事项 -/
@[legal_model] def art16SuperiorJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 16) "2"
       "上级监察机关可以办理下一级监察机关管辖范围内的监察事项，必要时也可以办理所辖各级监察机关管辖范围内的监察事项。"
     methods := [.literal, .systematic]
     conclusion := "上级监察机关可以办理下一级监察机关管辖范围内的监察事项，必要时也可以办理所辖各级监察机关管辖范围内的监察事项"
     scopeNote := "第16条第2款为裁量授权规范：以上级监察机关为必要条件，与办理下一级监察机关管辖范围内的监察事项、必要时也可以办理所辖各级监察机关管辖范围内的监察事项两类情形 established 主导择一析取作失败关闭门控，锁定可以办理的裁量授权；可以为裁量授权不升格为羁束义务，必要时为法条明文开放概念由外部核定、不臆造认定标准，择一项外未定保持未定、不编码为禁止，与第17条指定管辖分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["上级监察机关", "办理下一级监察机关管辖范围内的监察事项与必要时办理所辖各级监察机关管辖范围内的监察事项"] },
   fun superiorSupervisoryOrgan nextLevelJurisdictionMatter allLevelsJurisdictionIfNecessary superiorHandlingAuthority => if (superiorSupervisoryOrgan).and ((nextLevelJurisdictionMatter).or (allLevelsJurisdictionIfNecessary)) = .established then superiorHandlingAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关之间对监察事项的管辖有争议的，由其共同的上级监察机关确定 -/
@[legal_model] def art16JurisdictionDisputeDetermination : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 16) "3"
       "监察机关之间对监察事项的管辖有争议的，由其共同的上级监察机关确定。"
     methods := [.literal, .systematic]
     conclusion := "监察机关之间对监察事项的管辖有争议的，由其共同的上级监察机关确定"
     scopeNote := "第16条第3款为程序规范：以监察机关之间对监察事项的管辖有争议与由其共同的上级监察机关两项合取作失败关闭门控，锁定由共同上级确定的程序规则；共同的上级为法定关系由外部组织法事实核定，不与第17条第2款报请上级管辖混淆，不臆造争议解决期限或程序形式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监察机关之间对监察事项的管辖有争议", "由其共同的上级监察机关确定"] },
   fun jurisdictionDisputeBetweenOrgans commonSuperiorOrgan disputeDeterminationBasis => if (jurisdictionDisputeBetweenOrgans).and (commonSuperiorOrgan) = .established then disputeDeterminationBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 上级监察机关可以将其所管辖的监察事项指定下级监察机关管辖，也可以将下级监察机关有管辖权的监察事项指定给其他监察机关管辖 -/
@[legal_model] def art17DesignatedJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 17) "1"
       "上级监察机关可以将其所管辖的监察事项指定下级监察机关管辖，也可以将下级监察机关有管辖权的监察事项指定给其他监察机关管辖。"
     methods := [.literal, .systematic]
     conclusion := "上级监察机关可以将其所管辖的监察事项指定下级监察机关管辖，也可以将下级监察机关有管辖权的监察事项指定给其他监察机关管辖"
     scopeNote := "第17条第1款为裁量授权规范：以上级监察机关为必要条件，与将其所管辖的监察事项指定下级监察机关管辖、将下级监察机关有管辖权的监察事项指定给其他监察机关管辖两类情形 established 主导择一析取作失败关闭门控，锁定指定管辖的裁量授权；可以...也可以为法条明文择一，不升格为羁束义务，择一项外未定保持未定、不编码为禁止，与第16条第2款上级直接办理、第2款报请上级管辖分列、术语相对性按本款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["上级监察机关", "指定下级监察机关管辖与指定给其他监察机关管辖两类情形"] },
   fun superiorSupervisoryOrgan designateToSubordinate designateToOtherOrgan designatedJurisdictionAuthority => if (superiorSupervisoryOrgan).and ((designateToSubordinate).or (designateToOtherOrgan)) = .established then designatedJurisdictionAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关认为所管辖的监察事项重大、复杂，需要由上级监察机关管辖的，可以报请上级监察机关管辖 -/
@[legal_model] def art17RequestSuperiorJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 17) "2"
       "监察机关认为所管辖的监察事项重大、复杂，需要由上级监察机关管辖的，可以报请上级监察机关管辖。"
     methods := [.literal, .systematic]
     conclusion := "监察机关认为所管辖的监察事项重大、复杂，需要由上级监察机关管辖的，可以报请上级监察机关管辖"
     scopeNote := "第17条第2款为程序性裁量规范：以所管辖的监察事项重大、复杂与需要由上级监察机关管辖两项合取作失败关闭门控，锁定可以报请上级监察机关管辖的程序性裁量；可以为裁量授权不编码为应当报请，重大、复杂为法条明文开放概念由外部核定、不臆造认定标准或期限，与第1款上级主动指定管辖分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监察机关认为所管辖的监察事项重大、复杂", "需要由上级监察机关管辖，可以报请上级监察机关管辖"] },
   fun majorAndComplexMatter needsSuperiorOrganJurisdiction requestSuperiorJurisdictionBasis => if (majorAndComplexMatter).and (needsSuperiorOrganJurisdiction) = .established then requestSuperiorJurisdictionBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关行使监督、调查职权，有权依法向有关单位和个人了解情况，收集、调取证据 -/
@[legal_model] def art18EvidenceCollectionPower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 18) "1"
       "监察机关行使监督、调查职权，有权依法向有关单位和个人了解情况，收集、调取证据。"
     methods := [.literal, .systematic]
     conclusion := "监察机关行使监督、调查职权，有权依法向有关单位和个人了解情况，收集、调取证据"
     scopeNote := "第18条第1款前段为权限规范：以监察机关行使监督、调查职权为门控，锁定有权依法向有关单位和个人了解情况、收集、调取证据的权限；有权为权限不编码为羁束义务、不升格为强制措施，依法为法定条件由外部核定，与同款后段有关单位和个人如实提供的羁束义务分列、主体相对性按本款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监察机关行使监督、调查职权", "有权依法向有关单位和个人了解情况，收集、调取证据"] },
   fun exercisingSupervisionAndInvestigationPower lawfulEvidenceCollectionPower => if exercisingSupervisionAndInvestigationPower = .established then lawfulEvidenceCollectionPower else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 有关单位和个人应当如实提供 -/
@[legal_model] def art18TruthfulProvisionDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 18) "1"
       "有关单位和个人应当如实提供。"
     methods := [.literal, .systematic]
     conclusion := "有关单位和个人应当如实提供"
     scopeNote := "第18条第1款后段为羁束义务：以有关单位和个人为门控，锁定应当如实提供证据的羁束义务；应当属羁束义务而非裁量授权，与同款前段监察机关取证权限分列，不臆造提供形式、拒绝后果或强制手段，如实标准由外部事实核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有关单位和个人", "应当如实提供"] },
   fun relevantUnitsAndIndividuals truthfulProvisionDuty => if relevantUnitsAndIndividuals = .established then truthfulProvisionDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关及其工作人员对监督、调查过程中知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息，应当保密 -/
@[legal_model] def art18ConfidentialityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 18) "2"
       "监察机关及其工作人员对监督、调查过程中知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息，应当保密。"
     methods := [.literal, .systematic]
     conclusion := "监察机关及其工作人员对监督、调查过程中知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息，应当保密"
     scopeNote := "第18条第2款为羁束义务：以监察机关及其工作人员对监督、调查过程中知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息为门控，锁定应当保密的羁束义务；五类信息为法条明文开放列举由外部核定、不臆断穷尽，应当属羁束义务，与第3款禁止伪造隐匿毁灭证据分列、术语相对性按本款限定，不臆造密级或保密期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监督、调查过程中知悉的国家秘密、工作秘密、商业秘密、个人隐私和个人信息", "应当保密"] },
   fun secretsLearntInSupervisionInvestigation confidentialityDuty => if secretsLearntInSupervisionInvestigation = .established then confidentialityDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 任何单位和个人不得伪造、隐匿或者毁灭证据 -/
@[legal_model] def art18EvidenceProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 18) "3"
       "任何单位和个人不得伪造、隐匿或者毁灭证据。"
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人不得伪造、隐匿或者毁灭证据"
     scopeNote := "第18条第3款为禁止规范：以任何单位和个人与伪造、隐匿或者毁灭证据三类被禁止情形的择一事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射；禁止与排除性定义不以 .not 倒置，不出现无禁止事实反而禁止成立的语义倒置；或者为法条明文择一由 established 主导、项外未定保持未定、不编码为准许，不臆造罚则或处分档次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["任何单位和个人", "不得伪造、隐匿或者毁灭证据"] },
   fun anyUnitOrIndividual forgingConcealingOrDestroyingEvidence evidenceProhibitionEstablished => if (anyUnitOrIndividual).and (forgingConcealingOrDestroyingEvidence) = .established then evidenceProhibitionEstablished else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对可能发生职务违法的监察对象，监察机关按照管理权限，可以直接或者委托有关机关、人员进行谈话，或者进行函询，要求说明情况 -/
@[legal_model] def art19TalkAndInquiry : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 19) "1"
       "对可能发生职务违法的监察对象，监察机关按照管理权限，可以直接或者委托有关机关、人员进行谈话，或者进行函询，要求说明情况。"
     methods := [.literal, .systematic]
     conclusion := "对可能发生职务违法的监察对象，监察机关按照管理权限，可以直接或者委托有关机关、人员进行谈话，或者进行函询，要求说明情况"
     scopeNote := "第19条为裁量授权规范：以对可能发生职务违法的监察对象、按照管理权限与直接或者委托有关机关、人员进行谈话、或者进行函询要求说明情况两类方式 established 主导择一三项合取作失败关闭门控，锁定可以采取措施的裁量授权；可以为裁量授权不升格为羁束义务，可能发生属法条明文开放概念由外部核定、不臆造认定标准，择一项外未定保持未定、不编码为禁止，与第20条涉嫌职务违法谈话分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对可能发生职务违法的监察对象，按照管理权限", "直接或者委托有关机关、人员进行谈话，或者进行函询，要求说明情况"] },
   fun possibleDutyRelatedViolationTarget accordingToManagementAuthority talkOrWrittenInquiryAlternative talkAndInquiryAuthority => if ((possibleDutyRelatedViolationTarget).and (accordingToManagementAuthority)).and (talkOrWrittenInquiryAlternative) = .established then talkAndInquiryAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 在调查过程中，对涉嫌职务违法的被调查人，监察机关可以进行谈话，要求其就涉嫌违法行为作出陈述，必要时向被调查人出具书面通知 -/
@[legal_model] def art20TalkWithSuspect : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 20) "1"
       "在调查过程中，对涉嫌职务违法的被调查人，监察机关可以进行谈话，要求其就涉嫌违法行为作出陈述，必要时向被调查人出具书面通知。"
     methods := [.literal, .systematic]
     conclusion := "在调查过程中，对涉嫌职务违法的被调查人，监察机关可以进行谈话，要求其就涉嫌违法行为作出陈述，必要时向被调查人出具书面通知"
     scopeNote := "第20条第1款为裁量授权规范：以在调查过程中与对涉嫌职务违法的被调查人两项合取作失败关闭门控，锁定可以进行谈话、要求其就涉嫌违法行为作出陈述、必要时向被调查人出具书面通知的裁量授权；可以为裁量授权不升格为羁束义务，必要时为法条明文开放概念由外部核定、不臆造认定标准或期限，与第2款涉嫌职务犯罪讯问分列、术语相对性按款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在调查过程中，对涉嫌职务违法的被调查人", "可以进行谈话，要求其就涉嫌违法行为作出陈述，必要时向被调查人出具书面通知"] },
   fun duringInvestigation suspectedDutyRelatedViolationPerson talkAndWrittenNoticeAuthority => if (duringInvestigation).and (suspectedDutyRelatedViolationPerson) = .established then talkAndWrittenNoticeAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人，监察机关可以进行讯问，要求其如实供述涉嫌犯罪的情况 -/
@[legal_model] def art20InterrogationOfCrimeSuspect : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 20) "2"
       "对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人，监察机关可以进行讯问，要求其如实供述涉嫌犯罪的情况。"
     methods := [.literal, .systematic]
     conclusion := "对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人，监察机关可以进行讯问，要求其如实供述涉嫌犯罪的情况"
     scopeNote := "第20条第2款为裁量授权规范：以对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人为门控，锁定可以进行讯问、要求其如实供述涉嫌犯罪的情况的裁量授权；可以为裁量授权不升格为羁束义务，等为法条明文开放列举由外部核定、不臆断穷尽，如实供述标准由外部事实核定，与第1款职务违法谈话、第22条询问证人等人员分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对涉嫌贪污贿赂、失职渎职等职务犯罪的被调查人", "可以进行讯问，要求其如实供述涉嫌犯罪的情况"] },
   fun suspectedDutyRelatedCrimePerson interrogationAuthority => if suspectedDutyRelatedCrimePerson = .established then interrogationAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关根据案件情况，经依法审批，可以强制涉嫌严重职务违法或者职务犯罪的被调查人到案接受调查 -/
@[legal_model] def art21CompelledAppearance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 21) "1"
       "监察机关根据案件情况，经依法审批，可以强制涉嫌严重职务违法或者职务犯罪的被调查人到案接受调查。"
     methods := [.literal, .systematic]
     conclusion := "监察机关根据案件情况，经依法审批，可以强制涉嫌严重职务违法或者职务犯罪的被调查人到案接受调查"
     scopeNote := "第21条为裁量授权规范：以根据案件情况、经依法审批与强制涉嫌严重职务违法或者职务犯罪的被调查人三项合取作失败关闭门控，锁定可以强制到案接受调查的裁量授权；许可/审批作必要条件失败关闭，审批未获确证（未定或明确否定）时返回未定、不越级；可以为裁量授权不编码为应当，严重为法条明文开放概念由外部核定、不臆造认定标准或到案程序时长，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["根据案件情况，经依法审批", "强制涉嫌严重职务违法或者职务犯罪的被调查人到案接受调查"] },
   fun accordingToCaseCircumstances lawfulApprovalGranted seriousViolationOrCrimeSuspect compelledAppearanceAuthority => if ((accordingToCaseCircumstances).and (lawfulApprovalGranted)).and (seriousViolationOrCrimeSuspect) = .established then compelledAppearanceAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 在调查过程中，监察机关可以询问证人等人员 -/
@[legal_model] def art22WitnessQuestioning : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_043", "2025-06-01"⟩ (.ordinary 22) "1"
       "在调查过程中，监察机关可以询问证人等人员。"
     methods := [.literal, .systematic]
     conclusion := "在调查过程中，监察机关可以询问证人等人员"
     scopeNote := "第22条为裁量授权规范：以在调查过程中为门控，锁定可以询问证人等人员的裁量授权；可以为裁量授权不升格为羁束义务，等为法条明文开放列举由外部核定、不臆断穷尽，与第20条第2款讯问被调查人分列、术语相对性按本条限定，不臆造询问程序或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在调查过程中", "可以询问证人等人员"] },
   fun duringInvestigation questionWitnessesAndOtherPersonsAuthority => if duringInvestigation = .established then questionWitnessesAndOtherPersonsAuthority else .undetermined⟩

theorem art3_supervisory_function_definition_states :
    art3SupervisoryFunctionDefinition.expected .established .established .established = .established ∧
    art3SupervisoryFunctionDefinition.expected .established .established .negated = .negated ∧
    art3SupervisoryFunctionDefinition.expected .established .established .undetermined = .undetermined := by decide

theorem art3_supervisory_function_definition_established_iff (commissionIsSpecialisedOrgan : FactStatus) (supervisesAllPublicPowerExercisers : FactStatus) (investigatesUnlawfulAndCriminalDuty : FactStatus) :
    art3SupervisoryFunctionDefinition.expected commissionIsSpecialisedOrgan supervisesAllPublicPowerExercisers investigatesUnlawfulAndCriminalDuty = .established ↔ ((commissionIsSpecialisedOrgan = .established ∧ supervisesAllPublicPowerExercisers = .established) ∧ investigatesUnlawfulAndCriminalDuty = .established) := by
  cases commissionIsSpecialisedOrgan <;> cases supervisesAllPublicPowerExercisers <;> cases investigatesUnlawfulAndCriminalDuty <;> decide

theorem art3_supervisory_function_definition_negated_iff (commissionIsSpecialisedOrgan : FactStatus) (supervisesAllPublicPowerExercisers : FactStatus) (investigatesUnlawfulAndCriminalDuty : FactStatus) :
    art3SupervisoryFunctionDefinition.expected commissionIsSpecialisedOrgan supervisesAllPublicPowerExercisers investigatesUnlawfulAndCriminalDuty = .negated ↔ ((commissionIsSpecialisedOrgan = .established ∧ supervisesAllPublicPowerExercisers = .established) ∧ investigatesUnlawfulAndCriminalDuty = .negated) := by
  cases commissionIsSpecialisedOrgan <;> cases supervisesAllPublicPowerExercisers <;> cases investigatesUnlawfulAndCriminalDuty <;> decide

theorem art3_supervisory_function_definition_gate_undetermined_witness :
    art3SupervisoryFunctionDefinition.expected .undetermined .established .established = .undetermined ∧
    art3SupervisoryFunctionDefinition.expected .established .undetermined .established = .undetermined ∧
    art3SupervisoryFunctionDefinition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art3_supervisory_function_definition_provision_article : art3SupervisoryFunctionDefinition.provision.article = .ordinary 3 := by decide

theorem art4_independent_supervisory_power_states :
    art4IndependentSupervisoryPower.expected .established .established .established = .established ∧
    art4IndependentSupervisoryPower.expected .established .established .negated = .negated ∧
    art4IndependentSupervisoryPower.expected .established .established .undetermined = .undetermined := by decide

theorem art4_independent_supervisory_power_established_iff (accordingToLaw : FactStatus) (noInterferenceByAdministrativeOrgans : FactStatus) (independentSupervisoryPower : FactStatus) :
    art4IndependentSupervisoryPower.expected accordingToLaw noInterferenceByAdministrativeOrgans independentSupervisoryPower = .established ↔ ((accordingToLaw = .established ∧ noInterferenceByAdministrativeOrgans = .established) ∧ independentSupervisoryPower = .established) := by
  cases accordingToLaw <;> cases noInterferenceByAdministrativeOrgans <;> cases independentSupervisoryPower <;> decide

theorem art4_independent_supervisory_power_negated_iff (accordingToLaw : FactStatus) (noInterferenceByAdministrativeOrgans : FactStatus) (independentSupervisoryPower : FactStatus) :
    art4IndependentSupervisoryPower.expected accordingToLaw noInterferenceByAdministrativeOrgans independentSupervisoryPower = .negated ↔ ((accordingToLaw = .established ∧ noInterferenceByAdministrativeOrgans = .established) ∧ independentSupervisoryPower = .negated) := by
  cases accordingToLaw <;> cases noInterferenceByAdministrativeOrgans <;> cases independentSupervisoryPower <;> decide

theorem art4_independent_supervisory_power_gate_undetermined_witness :
    art4IndependentSupervisoryPower.expected .undetermined .established .established = .undetermined ∧
    art4IndependentSupervisoryPower.expected .established .undetermined .established = .undetermined ∧
    art4IndependentSupervisoryPower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art4_independent_supervisory_power_provision_article : art4IndependentSupervisoryPower.provision.article = .ordinary 4 := by decide

theorem art4_case_cooperation_duty_states :
    art4CaseCooperationDuty.expected .established .established = .established ∧
    art4CaseCooperationDuty.expected .established .negated = .negated ∧
    art4CaseCooperationDuty.expected .established .undetermined = .undetermined := by decide

theorem art4_case_cooperation_duty_established_iff (handlingDutyRelatedOrCriminalCase : FactStatus) (mutualCooperationAndChecksDuty : FactStatus) :
    art4CaseCooperationDuty.expected handlingDutyRelatedOrCriminalCase mutualCooperationAndChecksDuty = .established ↔ (handlingDutyRelatedOrCriminalCase = .established ∧ mutualCooperationAndChecksDuty = .established) := by
  cases handlingDutyRelatedOrCriminalCase <;> cases mutualCooperationAndChecksDuty <;> decide

theorem art4_case_cooperation_duty_negated_iff (handlingDutyRelatedOrCriminalCase : FactStatus) (mutualCooperationAndChecksDuty : FactStatus) :
    art4CaseCooperationDuty.expected handlingDutyRelatedOrCriminalCase mutualCooperationAndChecksDuty = .negated ↔ (handlingDutyRelatedOrCriminalCase = .established ∧ mutualCooperationAndChecksDuty = .negated) := by
  cases handlingDutyRelatedOrCriminalCase <;> cases mutualCooperationAndChecksDuty <;> decide

theorem art4_case_cooperation_duty_gate_undetermined_witness :
    art4CaseCooperationDuty.expected .undetermined .established = .undetermined := by decide

theorem art4_case_cooperation_duty_provision_article : art4CaseCooperationDuty.provision.article = .ordinary 4 := by decide

theorem art4_assistance_duty_states :
    art4AssistanceDuty.expected .established .established .established = .established ∧
    art4AssistanceDuty.expected .established .established .negated = .negated ∧
    art4AssistanceDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art4_assistance_duty_established_iff (supervisoryOrganNeedsAssistance : FactStatus) (accordingToSupervisoryOrganRequest : FactStatus) (lawfulAssistanceDuty : FactStatus) :
    art4AssistanceDuty.expected supervisoryOrganNeedsAssistance accordingToSupervisoryOrganRequest lawfulAssistanceDuty = .established ↔ ((supervisoryOrganNeedsAssistance = .established ∧ accordingToSupervisoryOrganRequest = .established) ∧ lawfulAssistanceDuty = .established) := by
  cases supervisoryOrganNeedsAssistance <;> cases accordingToSupervisoryOrganRequest <;> cases lawfulAssistanceDuty <;> decide

theorem art4_assistance_duty_negated_iff (supervisoryOrganNeedsAssistance : FactStatus) (accordingToSupervisoryOrganRequest : FactStatus) (lawfulAssistanceDuty : FactStatus) :
    art4AssistanceDuty.expected supervisoryOrganNeedsAssistance accordingToSupervisoryOrganRequest lawfulAssistanceDuty = .negated ↔ ((supervisoryOrganNeedsAssistance = .established ∧ accordingToSupervisoryOrganRequest = .established) ∧ lawfulAssistanceDuty = .negated) := by
  cases supervisoryOrganNeedsAssistance <;> cases accordingToSupervisoryOrganRequest <;> cases lawfulAssistanceDuty <;> decide

theorem art4_assistance_duty_gate_undetermined_witness :
    art4AssistanceDuty.expected .established .undetermined .established = .undetermined ∧
    art4AssistanceDuty.expected .undetermined .established .established = .undetermined ∧
    art4AssistanceDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art4_assistance_duty_provision_article : art4AssistanceDuty.provision.article = .ordinary 4 := by decide

theorem art7_highest_supervisory_organ_states :
    art7HighestSupervisoryOrgan.expected .established .established = .established ∧
    art7HighestSupervisoryOrgan.expected .established .negated = .negated ∧
    art7HighestSupervisoryOrgan.expected .established .undetermined = .undetermined := by decide

theorem art7_highest_supervisory_organ_established_iff (nationalSupervisoryCommission : FactStatus) (highestSupervisoryOrganStatus : FactStatus) :
    art7HighestSupervisoryOrgan.expected nationalSupervisoryCommission highestSupervisoryOrganStatus = .established ↔ (nationalSupervisoryCommission = .established ∧ highestSupervisoryOrganStatus = .established) := by
  cases nationalSupervisoryCommission <;> cases highestSupervisoryOrganStatus <;> decide

theorem art7_highest_supervisory_organ_negated_iff (nationalSupervisoryCommission : FactStatus) (highestSupervisoryOrganStatus : FactStatus) :
    art7HighestSupervisoryOrgan.expected nationalSupervisoryCommission highestSupervisoryOrganStatus = .negated ↔ (nationalSupervisoryCommission = .established ∧ highestSupervisoryOrganStatus = .negated) := by
  cases nationalSupervisoryCommission <;> cases highestSupervisoryOrganStatus <;> decide

theorem art7_highest_supervisory_organ_gate_undetermined_witness :
    art7HighestSupervisoryOrgan.expected .undetermined .established = .undetermined := by decide

theorem art7_highest_supervisory_organ_provision_article : art7HighestSupervisoryOrgan.provision.article = .ordinary 7 := by decide

theorem art7_local_commission_establishment_states :
    art7LocalCommissionEstablishment.expected .established .established = .established ∧
    art7LocalCommissionEstablishment.expected .established .negated = .negated ∧
    art7LocalCommissionEstablishment.expected .established .undetermined = .undetermined := by decide

theorem art7_local_commission_establishment_established_iff (statutoryLocalAdministrativeDivisions : FactStatus) (establishLocalCommissionProcedure : FactStatus) :
    art7LocalCommissionEstablishment.expected statutoryLocalAdministrativeDivisions establishLocalCommissionProcedure = .established ↔ (statutoryLocalAdministrativeDivisions = .established ∧ establishLocalCommissionProcedure = .established) := by
  cases statutoryLocalAdministrativeDivisions <;> cases establishLocalCommissionProcedure <;> decide

theorem art7_local_commission_establishment_negated_iff (statutoryLocalAdministrativeDivisions : FactStatus) (establishLocalCommissionProcedure : FactStatus) :
    art7LocalCommissionEstablishment.expected statutoryLocalAdministrativeDivisions establishLocalCommissionProcedure = .negated ↔ (statutoryLocalAdministrativeDivisions = .established ∧ establishLocalCommissionProcedure = .negated) := by
  cases statutoryLocalAdministrativeDivisions <;> cases establishLocalCommissionProcedure <;> decide

theorem art7_local_commission_establishment_gate_undetermined_witness :
    art7LocalCommissionEstablishment.expected .undetermined .established = .undetermined := by decide

theorem art7_local_commission_establishment_provision_article : art7LocalCommissionEstablishment.provision.article = .ordinary 7 := by decide

theorem art8_national_commission_election_states :
    art8NationalCommissionElection.expected .established .established = .established ∧
    art8NationalCommissionElection.expected .established .negated = .negated ∧
    art8NationalCommissionElection.expected .established .undetermined = .undetermined := by decide

theorem art8_national_commission_election_established_iff (electedByNationalPeoplesCongress : FactStatus) (nationwideSupervisoryWorkRemit : FactStatus) :
    art8NationalCommissionElection.expected electedByNationalPeoplesCongress nationwideSupervisoryWorkRemit = .established ↔ (electedByNationalPeoplesCongress = .established ∧ nationwideSupervisoryWorkRemit = .established) := by
  cases electedByNationalPeoplesCongress <;> cases nationwideSupervisoryWorkRemit <;> decide

theorem art8_national_commission_election_negated_iff (electedByNationalPeoplesCongress : FactStatus) (nationwideSupervisoryWorkRemit : FactStatus) :
    art8NationalCommissionElection.expected electedByNationalPeoplesCongress nationwideSupervisoryWorkRemit = .negated ↔ (electedByNationalPeoplesCongress = .established ∧ nationwideSupervisoryWorkRemit = .negated) := by
  cases electedByNationalPeoplesCongress <;> cases nationwideSupervisoryWorkRemit <;> decide

theorem art8_national_commission_election_gate_undetermined_witness :
    art8NationalCommissionElection.expected .undetermined .established = .undetermined := by decide

theorem art8_national_commission_election_provision_article : art8NationalCommissionElection.provision.article = .ordinary 8 := by decide

theorem art8_national_commission_composition_states :
    art8NationalCommissionComposition.expected .established .established .established = .established ∧
    art8NationalCommissionComposition.expected .established .established .negated = .negated ∧
    art8NationalCommissionComposition.expected .established .established .undetermined = .undetermined := by decide

theorem art8_national_commission_composition_established_iff (directorDeputiesAndMembersComposition : FactStatus) (electionAndAppointmentProcedure : FactStatus) (compositionAndAppointmentBasis : FactStatus) :
    art8NationalCommissionComposition.expected directorDeputiesAndMembersComposition electionAndAppointmentProcedure compositionAndAppointmentBasis = .established ↔ ((directorDeputiesAndMembersComposition = .established ∧ electionAndAppointmentProcedure = .established) ∧ compositionAndAppointmentBasis = .established) := by
  cases directorDeputiesAndMembersComposition <;> cases electionAndAppointmentProcedure <;> cases compositionAndAppointmentBasis <;> decide

theorem art8_national_commission_composition_negated_iff (directorDeputiesAndMembersComposition : FactStatus) (electionAndAppointmentProcedure : FactStatus) (compositionAndAppointmentBasis : FactStatus) :
    art8NationalCommissionComposition.expected directorDeputiesAndMembersComposition electionAndAppointmentProcedure compositionAndAppointmentBasis = .negated ↔ ((directorDeputiesAndMembersComposition = .established ∧ electionAndAppointmentProcedure = .established) ∧ compositionAndAppointmentBasis = .negated) := by
  cases directorDeputiesAndMembersComposition <;> cases electionAndAppointmentProcedure <;> cases compositionAndAppointmentBasis <;> decide

theorem art8_national_commission_composition_gate_undetermined_witness :
    art8NationalCommissionComposition.expected .undetermined .established .established = .undetermined ∧
    art8NationalCommissionComposition.expected .established .undetermined .established = .undetermined ∧
    art8NationalCommissionComposition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art8_national_commission_composition_provision_article : art8NationalCommissionComposition.provision.article = .ordinary 8 := by decide

theorem art8_national_director_term_states :
    art8NationalDirectorTerm.expected .established .established .established = .established ∧
    art8NationalDirectorTerm.expected .established .established .negated = .negated ∧
    art8NationalDirectorTerm.expected .established .established .undetermined = .undetermined := by decide

theorem art8_national_director_term_established_iff (termMatchesCongressTerm : FactStatus) (consecutiveTermLimit : FactStatus) (termAndLimitBasis : FactStatus) :
    art8NationalDirectorTerm.expected termMatchesCongressTerm consecutiveTermLimit termAndLimitBasis = .established ↔ ((termMatchesCongressTerm = .established ∧ consecutiveTermLimit = .established) ∧ termAndLimitBasis = .established) := by
  cases termMatchesCongressTerm <;> cases consecutiveTermLimit <;> cases termAndLimitBasis <;> decide

theorem art8_national_director_term_negated_iff (termMatchesCongressTerm : FactStatus) (consecutiveTermLimit : FactStatus) (termAndLimitBasis : FactStatus) :
    art8NationalDirectorTerm.expected termMatchesCongressTerm consecutiveTermLimit termAndLimitBasis = .negated ↔ ((termMatchesCongressTerm = .established ∧ consecutiveTermLimit = .established) ∧ termAndLimitBasis = .negated) := by
  cases termMatchesCongressTerm <;> cases consecutiveTermLimit <;> cases termAndLimitBasis <;> decide

theorem art8_national_director_term_gate_undetermined_witness :
    art8NationalDirectorTerm.expected .established .undetermined .established = .undetermined ∧
    art8NationalDirectorTerm.expected .undetermined .established .established = .undetermined ∧
    art8NationalDirectorTerm.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art8_national_director_term_provision_article : art8NationalDirectorTerm.provision.article = .ordinary 8 := by decide

theorem art8_national_accountability_states :
    art8NationalAccountability.expected .established .established = .established ∧
    art8NationalAccountability.expected .established .negated = .negated ∧
    art8NationalAccountability.expected .established .undetermined = .undetermined := by decide

theorem art8_national_accountability_established_iff (accountableToNpcAndStandingCommittee : FactStatus) (subjectToTheirSupervisionDuty : FactStatus) :
    art8NationalAccountability.expected accountableToNpcAndStandingCommittee subjectToTheirSupervisionDuty = .established ↔ (accountableToNpcAndStandingCommittee = .established ∧ subjectToTheirSupervisionDuty = .established) := by
  cases accountableToNpcAndStandingCommittee <;> cases subjectToTheirSupervisionDuty <;> decide

theorem art8_national_accountability_negated_iff (accountableToNpcAndStandingCommittee : FactStatus) (subjectToTheirSupervisionDuty : FactStatus) :
    art8NationalAccountability.expected accountableToNpcAndStandingCommittee subjectToTheirSupervisionDuty = .negated ↔ (accountableToNpcAndStandingCommittee = .established ∧ subjectToTheirSupervisionDuty = .negated) := by
  cases accountableToNpcAndStandingCommittee <;> cases subjectToTheirSupervisionDuty <;> decide

theorem art8_national_accountability_gate_undetermined_witness :
    art8NationalAccountability.expected .undetermined .established = .undetermined := by decide

theorem art8_national_accountability_provision_article : art8NationalAccountability.provision.article = .ordinary 8 := by decide

theorem art9_local_commission_election_states :
    art9LocalCommissionElection.expected .established .established = .established ∧
    art9LocalCommissionElection.expected .established .negated = .negated ∧
    art9LocalCommissionElection.expected .established .undetermined = .undetermined := by decide

theorem art9_local_commission_election_established_iff (electedByLocalPeoplesCongress : FactStatus) (localSupervisoryWorkRemit : FactStatus) :
    art9LocalCommissionElection.expected electedByLocalPeoplesCongress localSupervisoryWorkRemit = .established ↔ (electedByLocalPeoplesCongress = .established ∧ localSupervisoryWorkRemit = .established) := by
  cases electedByLocalPeoplesCongress <;> cases localSupervisoryWorkRemit <;> decide

theorem art9_local_commission_election_negated_iff (electedByLocalPeoplesCongress : FactStatus) (localSupervisoryWorkRemit : FactStatus) :
    art9LocalCommissionElection.expected electedByLocalPeoplesCongress localSupervisoryWorkRemit = .negated ↔ (electedByLocalPeoplesCongress = .established ∧ localSupervisoryWorkRemit = .negated) := by
  cases electedByLocalPeoplesCongress <;> cases localSupervisoryWorkRemit <;> decide

theorem art9_local_commission_election_gate_undetermined_witness :
    art9LocalCommissionElection.expected .undetermined .established = .undetermined := by decide

theorem art9_local_commission_election_provision_article : art9LocalCommissionElection.provision.article = .ordinary 9 := by decide

theorem art9_local_commission_composition_states :
    art9LocalCommissionComposition.expected .established .established .established = .established ∧
    art9LocalCommissionComposition.expected .established .established .negated = .negated ∧
    art9LocalCommissionComposition.expected .established .established .undetermined = .undetermined := by decide

theorem art9_local_commission_composition_established_iff (localDirectorDeputiesAndMembers : FactStatus) (localElectionAndAppointmentProcedure : FactStatus) (localCompositionBasis : FactStatus) :
    art9LocalCommissionComposition.expected localDirectorDeputiesAndMembers localElectionAndAppointmentProcedure localCompositionBasis = .established ↔ ((localDirectorDeputiesAndMembers = .established ∧ localElectionAndAppointmentProcedure = .established) ∧ localCompositionBasis = .established) := by
  cases localDirectorDeputiesAndMembers <;> cases localElectionAndAppointmentProcedure <;> cases localCompositionBasis <;> decide

theorem art9_local_commission_composition_negated_iff (localDirectorDeputiesAndMembers : FactStatus) (localElectionAndAppointmentProcedure : FactStatus) (localCompositionBasis : FactStatus) :
    art9LocalCommissionComposition.expected localDirectorDeputiesAndMembers localElectionAndAppointmentProcedure localCompositionBasis = .negated ↔ ((localDirectorDeputiesAndMembers = .established ∧ localElectionAndAppointmentProcedure = .established) ∧ localCompositionBasis = .negated) := by
  cases localDirectorDeputiesAndMembers <;> cases localElectionAndAppointmentProcedure <;> cases localCompositionBasis <;> decide

theorem art9_local_commission_composition_gate_undetermined_witness :
    art9LocalCommissionComposition.expected .undetermined .established .established = .undetermined ∧
    art9LocalCommissionComposition.expected .established .undetermined .established = .undetermined ∧
    art9LocalCommissionComposition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_local_commission_composition_provision_article : art9LocalCommissionComposition.provision.article = .ordinary 9 := by decide

theorem art9_local_director_term_states :
    art9LocalDirectorTerm.expected .established .established = .established ∧
    art9LocalDirectorTerm.expected .established .negated = .negated ∧
    art9LocalDirectorTerm.expected .established .undetermined = .undetermined := by decide

theorem art9_local_director_term_established_iff (localTermMatchesLocalCongressTerm : FactStatus) (localTermBasis : FactStatus) :
    art9LocalDirectorTerm.expected localTermMatchesLocalCongressTerm localTermBasis = .established ↔ (localTermMatchesLocalCongressTerm = .established ∧ localTermBasis = .established) := by
  cases localTermMatchesLocalCongressTerm <;> cases localTermBasis <;> decide

theorem art9_local_director_term_negated_iff (localTermMatchesLocalCongressTerm : FactStatus) (localTermBasis : FactStatus) :
    art9LocalDirectorTerm.expected localTermMatchesLocalCongressTerm localTermBasis = .negated ↔ (localTermMatchesLocalCongressTerm = .established ∧ localTermBasis = .negated) := by
  cases localTermMatchesLocalCongressTerm <;> cases localTermBasis <;> decide

theorem art9_local_director_term_gate_undetermined_witness :
    art9LocalDirectorTerm.expected .undetermined .established = .undetermined := by decide

theorem art9_local_director_term_provision_article : art9LocalDirectorTerm.provision.article = .ordinary 9 := by decide

theorem art9_local_accountability_states :
    art9LocalAccountability.expected .established .established .established = .established ∧
    art9LocalAccountability.expected .established .established .negated = .negated ∧
    art9LocalAccountability.expected .established .established .undetermined = .undetermined := by decide

theorem art9_local_accountability_established_iff (accountableToLocalCongressAndStandingCommittee : FactStatus) (accountableToSuperiorCommission : FactStatus) (localDualAccountabilityBasis : FactStatus) :
    art9LocalAccountability.expected accountableToLocalCongressAndStandingCommittee accountableToSuperiorCommission localDualAccountabilityBasis = .established ↔ ((accountableToLocalCongressAndStandingCommittee = .established ∧ accountableToSuperiorCommission = .established) ∧ localDualAccountabilityBasis = .established) := by
  cases accountableToLocalCongressAndStandingCommittee <;> cases accountableToSuperiorCommission <;> cases localDualAccountabilityBasis <;> decide

theorem art9_local_accountability_negated_iff (accountableToLocalCongressAndStandingCommittee : FactStatus) (accountableToSuperiorCommission : FactStatus) (localDualAccountabilityBasis : FactStatus) :
    art9LocalAccountability.expected accountableToLocalCongressAndStandingCommittee accountableToSuperiorCommission localDualAccountabilityBasis = .negated ↔ ((accountableToLocalCongressAndStandingCommittee = .established ∧ accountableToSuperiorCommission = .established) ∧ localDualAccountabilityBasis = .negated) := by
  cases accountableToLocalCongressAndStandingCommittee <;> cases accountableToSuperiorCommission <;> cases localDualAccountabilityBasis <;> decide

theorem art9_local_accountability_gate_undetermined_witness :
    art9LocalAccountability.expected .undetermined .established .established = .undetermined ∧
    art9LocalAccountability.expected .established .undetermined .established = .undetermined ∧
    art9LocalAccountability.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_local_accountability_provision_article : art9LocalAccountability.provision.article = .ordinary 9 := by decide

theorem art10_hierarchical_leadership_states :
    (art10HierarchicalLeadership.expected .established .established .established .established).1 = .established ∧ (art10HierarchicalLeadership.expected .established .established .established .established).2 = .established ∧
    (art10HierarchicalLeadership.expected .established .established .negated .established).1 = .negated ∧ (art10HierarchicalLeadership.expected .established .established .negated .established).2 = .established ∧
    (art10HierarchicalLeadership.expected .established .established .undetermined .established).1 = .undetermined ∧ (art10HierarchicalLeadership.expected .established .established .undetermined .established).2 = .established ∧
    (art10HierarchicalLeadership.expected .established .established .established .undetermined).1 = .established ∧ (art10HierarchicalLeadership.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art10_hierarchical_leadership_components_distinct :
    (art10HierarchicalLeadership.expected .established .established .established .negated).1 = .established ∧ (art10HierarchicalLeadership.expected .established .established .established .negated).2 = .negated := by decide

theorem art10_hierarchical_leadership_gate_undetermined_witness :
    (art10HierarchicalLeadership.expected .undetermined .established .established .established).1 = .undetermined ∧ (art10HierarchicalLeadership.expected .undetermined .established .established .established).2 = .established ∧
    (art10HierarchicalLeadership.expected .established .undetermined .established .established).1 = .established ∧ (art10HierarchicalLeadership.expected .established .undetermined .established .established).2 = .undetermined := by decide

theorem art10_hierarchical_leadership_provision_article : art10HierarchicalLeadership.provision.article = .ordinary 10 := by decide

theorem art11_three_statutory_duties_states :
    art11ThreeStatutoryDuties.expected .established .established = .established ∧
    art11ThreeStatutoryDuties.expected .established .negated = .negated ∧
    art11ThreeStatutoryDuties.expected .established .undetermined = .undetermined := by decide

theorem art11_three_statutory_duties_established_iff (accordingToThisLawAndRelatedLaws : FactStatus) (supervisionInvestigationDisposalDutiesBasis : FactStatus) :
    art11ThreeStatutoryDuties.expected accordingToThisLawAndRelatedLaws supervisionInvestigationDisposalDutiesBasis = .established ↔ (accordingToThisLawAndRelatedLaws = .established ∧ supervisionInvestigationDisposalDutiesBasis = .established) := by
  cases accordingToThisLawAndRelatedLaws <;> cases supervisionInvestigationDisposalDutiesBasis <;> decide

theorem art11_three_statutory_duties_negated_iff (accordingToThisLawAndRelatedLaws : FactStatus) (supervisionInvestigationDisposalDutiesBasis : FactStatus) :
    art11ThreeStatutoryDuties.expected accordingToThisLawAndRelatedLaws supervisionInvestigationDisposalDutiesBasis = .negated ↔ (accordingToThisLawAndRelatedLaws = .established ∧ supervisionInvestigationDisposalDutiesBasis = .negated) := by
  cases accordingToThisLawAndRelatedLaws <;> cases supervisionInvestigationDisposalDutiesBasis <;> decide

theorem art11_three_statutory_duties_gate_undetermined_witness :
    art11ThreeStatutoryDuties.expected .undetermined .established = .undetermined := by decide

theorem art11_three_statutory_duties_provision_article : art11ThreeStatutoryDuties.provision.article = .ordinary 11 := by decide

theorem art12_dispatch_authority_states :
    art12DispatchAuthority.expected .established .established .established = .established ∧
    art12DispatchAuthority.expected .established .established .negated = .negated ∧
    art12DispatchAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art12_dispatch_authority_established_iff (statutoryDispatchTargets : FactStatus) (stationOrDispatchAlternative : FactStatus) (dispatchAuthorityBasis : FactStatus) :
    art12DispatchAuthority.expected statutoryDispatchTargets stationOrDispatchAlternative dispatchAuthorityBasis = .established ↔ ((statutoryDispatchTargets = .established ∧ stationOrDispatchAlternative = .established) ∧ dispatchAuthorityBasis = .established) := by
  cases statutoryDispatchTargets <;> cases stationOrDispatchAlternative <;> cases dispatchAuthorityBasis <;> decide

theorem art12_dispatch_authority_negated_iff (statutoryDispatchTargets : FactStatus) (stationOrDispatchAlternative : FactStatus) (dispatchAuthorityBasis : FactStatus) :
    art12DispatchAuthority.expected statutoryDispatchTargets stationOrDispatchAlternative dispatchAuthorityBasis = .negated ↔ ((statutoryDispatchTargets = .established ∧ stationOrDispatchAlternative = .established) ∧ dispatchAuthorityBasis = .negated) := by
  cases statutoryDispatchTargets <;> cases stationOrDispatchAlternative <;> cases dispatchAuthorityBasis <;> decide

theorem art12_dispatch_authority_gate_undetermined_witness :
    art12DispatchAuthority.expected .established .undetermined .established = .undetermined ∧
    art12DispatchAuthority.expected .undetermined .established .established = .undetermined ∧
    art12DispatchAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_dispatch_authority_provision_article : art12DispatchAuthority.provision.article = .ordinary 12 := by decide

theorem art12_redispatch_vertical_approval_states :
    art12RedispatchVerticalApproval.expected .established .established .established = .established ∧
    art12RedispatchVerticalApproval.expected .established .established .negated = .negated ∧
    art12RedispatchVerticalApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art12_redispatch_vertical_approval_established_iff (approvedByNationalCommission : FactStatus) (verticalOrDualLeadershipUnits : FactStatus) (redispatchToNextLevelBasis : FactStatus) :
    art12RedispatchVerticalApproval.expected approvedByNationalCommission verticalOrDualLeadershipUnits redispatchToNextLevelBasis = .established ↔ ((approvedByNationalCommission = .established ∧ verticalOrDualLeadershipUnits = .established) ∧ redispatchToNextLevelBasis = .established) := by
  cases approvedByNationalCommission <;> cases verticalOrDualLeadershipUnits <;> cases redispatchToNextLevelBasis <;> decide

theorem art12_redispatch_vertical_approval_negated_iff (approvedByNationalCommission : FactStatus) (verticalOrDualLeadershipUnits : FactStatus) (redispatchToNextLevelBasis : FactStatus) :
    art12RedispatchVerticalApproval.expected approvedByNationalCommission verticalOrDualLeadershipUnits redispatchToNextLevelBasis = .negated ↔ ((approvedByNationalCommission = .established ∧ verticalOrDualLeadershipUnits = .established) ∧ redispatchToNextLevelBasis = .negated) := by
  cases approvedByNationalCommission <;> cases verticalOrDualLeadershipUnits <;> cases redispatchToNextLevelBasis <;> decide

theorem art12_redispatch_vertical_approval_gate_undetermined_witness :
    art12RedispatchVerticalApproval.expected .undetermined .established .established = .undetermined ∧
    art12RedispatchVerticalApproval.expected .established .undetermined .established = .undetermined ∧
    art12RedispatchVerticalApproval.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_redispatch_vertical_approval_provision_article : art12RedispatchVerticalApproval.provision.article = .ordinary 12 := by decide

theorem art12_redispatch_university_and_soe_states :
    art12RedispatchUniversityAndSoe.expected .established .established .established .established = .established ∧
    art12RedispatchUniversityAndSoe.expected .established .established .established .negated = .negated ∧
    art12RedispatchUniversityAndSoe.expected .established .established .established .undetermined = .undetermined := by decide

theorem art12_redispatch_university_and_soe_established_iff (approvedByNationalCommission : FactStatus) (universityRedispatch : FactStatus) (soeRedispatch : FactStatus) (redispatchScopeBasis : FactStatus) :
    art12RedispatchUniversityAndSoe.expected approvedByNationalCommission universityRedispatch soeRedispatch redispatchScopeBasis = .established ↔ ((approvedByNationalCommission = .established ∧ (universityRedispatch = .established ∨ soeRedispatch = .established)) ∧ redispatchScopeBasis = .established) := by
  cases approvedByNationalCommission <;> cases universityRedispatch <;> cases soeRedispatch <;> cases redispatchScopeBasis <;> decide

theorem art12_redispatch_university_and_soe_gate_undetermined_witness :
    art12RedispatchUniversityAndSoe.expected .undetermined .established .established .established = .undetermined ∧
    art12RedispatchUniversityAndSoe.expected .established .established .undetermined .established = .established ∧
    art12RedispatchUniversityAndSoe.expected .established .undetermined .established .established = .established ∧
    art12RedispatchUniversityAndSoe.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art12_redispatch_university_and_soe_provision_article : art12RedispatchUniversityAndSoe.provision.article = .ordinary 12 := by decide

theorem art12_dispatch_accountability_states :
    art12DispatchAccountability.expected .established .established = .established ∧
    art12DispatchAccountability.expected .established .negated = .negated ∧
    art12DispatchAccountability.expected .established .undetermined = .undetermined := by decide

theorem art12_dispatch_accountability_established_iff (accountableToDispatchingCommissionOrOfficer : FactStatus) (dispatchAccountabilityBasis : FactStatus) :
    art12DispatchAccountability.expected accountableToDispatchingCommissionOrOfficer dispatchAccountabilityBasis = .established ↔ (accountableToDispatchingCommissionOrOfficer = .established ∧ dispatchAccountabilityBasis = .established) := by
  cases accountableToDispatchingCommissionOrOfficer <;> cases dispatchAccountabilityBasis <;> decide

theorem art12_dispatch_accountability_negated_iff (accountableToDispatchingCommissionOrOfficer : FactStatus) (dispatchAccountabilityBasis : FactStatus) :
    art12DispatchAccountability.expected accountableToDispatchingCommissionOrOfficer dispatchAccountabilityBasis = .negated ↔ (accountableToDispatchingCommissionOrOfficer = .established ∧ dispatchAccountabilityBasis = .negated) := by
  cases accountableToDispatchingCommissionOrOfficer <;> cases dispatchAccountabilityBasis <;> decide

theorem art12_dispatch_accountability_gate_undetermined_witness :
    art12DispatchAccountability.expected .undetermined .established = .undetermined := by decide

theorem art12_dispatch_accountability_provision_article : art12DispatchAccountability.provision.article = .ordinary 12 := by decide

theorem art13_authorised_dispatch_powers_states :
    art13AuthorisedDispatchPowers.expected .established .established .established = .established ∧
    art13AuthorisedDispatchPowers.expected .established .established .negated = .negated ∧
    art13AuthorisedDispatchPowers.expected .established .established .undetermined = .undetermined := by decide

theorem art13_authorised_dispatch_powers_established_iff (accordingToAuthorisation : FactStatus) (accordingToManagementAuthority : FactStatus) (dispatchSuperviseSuggestInvestigateDisposePower : FactStatus) :
    art13AuthorisedDispatchPowers.expected accordingToAuthorisation accordingToManagementAuthority dispatchSuperviseSuggestInvestigateDisposePower = .established ↔ ((accordingToAuthorisation = .established ∧ accordingToManagementAuthority = .established) ∧ dispatchSuperviseSuggestInvestigateDisposePower = .established) := by
  cases accordingToAuthorisation <;> cases accordingToManagementAuthority <;> cases dispatchSuperviseSuggestInvestigateDisposePower <;> decide

theorem art13_authorised_dispatch_powers_negated_iff (accordingToAuthorisation : FactStatus) (accordingToManagementAuthority : FactStatus) (dispatchSuperviseSuggestInvestigateDisposePower : FactStatus) :
    art13AuthorisedDispatchPowers.expected accordingToAuthorisation accordingToManagementAuthority dispatchSuperviseSuggestInvestigateDisposePower = .negated ↔ ((accordingToAuthorisation = .established ∧ accordingToManagementAuthority = .established) ∧ dispatchSuperviseSuggestInvestigateDisposePower = .negated) := by
  cases accordingToAuthorisation <;> cases accordingToManagementAuthority <;> cases dispatchSuperviseSuggestInvestigateDisposePower <;> decide

theorem art13_authorised_dispatch_powers_gate_undetermined_witness :
    art13AuthorisedDispatchPowers.expected .undetermined .established .established = .undetermined ∧
    art13AuthorisedDispatchPowers.expected .established .undetermined .established = .undetermined ∧
    art13AuthorisedDispatchPowers.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art13_authorised_dispatch_powers_provision_article : art13AuthorisedDispatchPowers.provision.article = .ordinary 13 := by decide

theorem art15_supervised_persons_scope_states :
    art15SupervisedPersonsScope.expected .established .established .established = .established ∧
    art15SupervisedPersonsScope.expected .established .established .negated = .negated ∧
    art15SupervisedPersonsScope.expected .established .established .undetermined = .undetermined := by decide

theorem art15_supervised_persons_scope_established_iff (supervisoryOrganScope : FactStatus) (sixCategoriesOfPersons : FactStatus) (supervisionTargetBasis : FactStatus) :
    art15SupervisedPersonsScope.expected supervisoryOrganScope sixCategoriesOfPersons supervisionTargetBasis = .established ↔ ((supervisoryOrganScope = .established ∧ sixCategoriesOfPersons = .established) ∧ supervisionTargetBasis = .established) := by
  cases supervisoryOrganScope <;> cases sixCategoriesOfPersons <;> cases supervisionTargetBasis <;> decide

theorem art15_supervised_persons_scope_negated_iff (supervisoryOrganScope : FactStatus) (sixCategoriesOfPersons : FactStatus) (supervisionTargetBasis : FactStatus) :
    art15SupervisedPersonsScope.expected supervisoryOrganScope sixCategoriesOfPersons supervisionTargetBasis = .negated ↔ ((supervisoryOrganScope = .established ∧ sixCategoriesOfPersons = .established) ∧ supervisionTargetBasis = .negated) := by
  cases supervisoryOrganScope <;> cases sixCategoriesOfPersons <;> cases supervisionTargetBasis <;> decide

theorem art15_supervised_persons_scope_gate_undetermined_witness :
    art15SupervisedPersonsScope.expected .established .undetermined .established = .undetermined ∧
    art15SupervisedPersonsScope.expected .undetermined .established .established = .undetermined ∧
    art15SupervisedPersonsScope.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_supervised_persons_scope_provision_article : art15SupervisedPersonsScope.provision.article = .ordinary 15 := by decide

theorem art16_jurisdiction_by_authority_states :
    art16JurisdictionByAuthority.expected .established .established .established = .established ∧
    art16JurisdictionByAuthority.expected .established .established .negated = .negated ∧
    art16JurisdictionByAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art16_jurisdiction_by_authority_established_iff (accordingToManagementAuthority : FactStatus) (mattersInvolvingArt15Persons : FactStatus) (territorialJurisdictionBasis : FactStatus) :
    art16JurisdictionByAuthority.expected accordingToManagementAuthority mattersInvolvingArt15Persons territorialJurisdictionBasis = .established ↔ ((accordingToManagementAuthority = .established ∧ mattersInvolvingArt15Persons = .established) ∧ territorialJurisdictionBasis = .established) := by
  cases accordingToManagementAuthority <;> cases mattersInvolvingArt15Persons <;> cases territorialJurisdictionBasis <;> decide

theorem art16_jurisdiction_by_authority_negated_iff (accordingToManagementAuthority : FactStatus) (mattersInvolvingArt15Persons : FactStatus) (territorialJurisdictionBasis : FactStatus) :
    art16JurisdictionByAuthority.expected accordingToManagementAuthority mattersInvolvingArt15Persons territorialJurisdictionBasis = .negated ↔ ((accordingToManagementAuthority = .established ∧ mattersInvolvingArt15Persons = .established) ∧ territorialJurisdictionBasis = .negated) := by
  cases accordingToManagementAuthority <;> cases mattersInvolvingArt15Persons <;> cases territorialJurisdictionBasis <;> decide

theorem art16_jurisdiction_by_authority_gate_undetermined_witness :
    art16JurisdictionByAuthority.expected .undetermined .established .established = .undetermined ∧
    art16JurisdictionByAuthority.expected .established .undetermined .established = .undetermined ∧
    art16JurisdictionByAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_jurisdiction_by_authority_provision_article : art16JurisdictionByAuthority.provision.article = .ordinary 16 := by decide

theorem art16_superior_jurisdiction_states :
    art16SuperiorJurisdiction.expected .established .established .established .established = .established ∧
    art16SuperiorJurisdiction.expected .established .established .established .negated = .negated ∧
    art16SuperiorJurisdiction.expected .established .established .established .undetermined = .undetermined := by decide

theorem art16_superior_jurisdiction_established_iff (superiorSupervisoryOrgan : FactStatus) (nextLevelJurisdictionMatter : FactStatus) (allLevelsJurisdictionIfNecessary : FactStatus) (superiorHandlingAuthority : FactStatus) :
    art16SuperiorJurisdiction.expected superiorSupervisoryOrgan nextLevelJurisdictionMatter allLevelsJurisdictionIfNecessary superiorHandlingAuthority = .established ↔ ((superiorSupervisoryOrgan = .established ∧ (nextLevelJurisdictionMatter = .established ∨ allLevelsJurisdictionIfNecessary = .established)) ∧ superiorHandlingAuthority = .established) := by
  cases superiorSupervisoryOrgan <;> cases nextLevelJurisdictionMatter <;> cases allLevelsJurisdictionIfNecessary <;> cases superiorHandlingAuthority <;> decide

theorem art16_superior_jurisdiction_gate_undetermined_witness :
    art16SuperiorJurisdiction.expected .established .established .undetermined .established = .established ∧
    art16SuperiorJurisdiction.expected .established .undetermined .established .established = .established ∧
    art16SuperiorJurisdiction.expected .undetermined .established .established .established = .undetermined ∧
    art16SuperiorJurisdiction.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art16_superior_jurisdiction_provision_article : art16SuperiorJurisdiction.provision.article = .ordinary 16 := by decide

theorem art16_jurisdiction_dispute_determination_states :
    art16JurisdictionDisputeDetermination.expected .established .established .established = .established ∧
    art16JurisdictionDisputeDetermination.expected .established .established .negated = .negated ∧
    art16JurisdictionDisputeDetermination.expected .established .established .undetermined = .undetermined := by decide

theorem art16_jurisdiction_dispute_determination_established_iff (jurisdictionDisputeBetweenOrgans : FactStatus) (commonSuperiorOrgan : FactStatus) (disputeDeterminationBasis : FactStatus) :
    art16JurisdictionDisputeDetermination.expected jurisdictionDisputeBetweenOrgans commonSuperiorOrgan disputeDeterminationBasis = .established ↔ ((jurisdictionDisputeBetweenOrgans = .established ∧ commonSuperiorOrgan = .established) ∧ disputeDeterminationBasis = .established) := by
  cases jurisdictionDisputeBetweenOrgans <;> cases commonSuperiorOrgan <;> cases disputeDeterminationBasis <;> decide

theorem art16_jurisdiction_dispute_determination_negated_iff (jurisdictionDisputeBetweenOrgans : FactStatus) (commonSuperiorOrgan : FactStatus) (disputeDeterminationBasis : FactStatus) :
    art16JurisdictionDisputeDetermination.expected jurisdictionDisputeBetweenOrgans commonSuperiorOrgan disputeDeterminationBasis = .negated ↔ ((jurisdictionDisputeBetweenOrgans = .established ∧ commonSuperiorOrgan = .established) ∧ disputeDeterminationBasis = .negated) := by
  cases jurisdictionDisputeBetweenOrgans <;> cases commonSuperiorOrgan <;> cases disputeDeterminationBasis <;> decide

theorem art16_jurisdiction_dispute_determination_gate_undetermined_witness :
    art16JurisdictionDisputeDetermination.expected .established .undetermined .established = .undetermined ∧
    art16JurisdictionDisputeDetermination.expected .undetermined .established .established = .undetermined ∧
    art16JurisdictionDisputeDetermination.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_jurisdiction_dispute_determination_provision_article : art16JurisdictionDisputeDetermination.provision.article = .ordinary 16 := by decide

theorem art17_designated_jurisdiction_states :
    art17DesignatedJurisdiction.expected .established .established .established .established = .established ∧
    art17DesignatedJurisdiction.expected .established .established .established .negated = .negated ∧
    art17DesignatedJurisdiction.expected .established .established .established .undetermined = .undetermined := by decide

theorem art17_designated_jurisdiction_established_iff (superiorSupervisoryOrgan : FactStatus) (designateToSubordinate : FactStatus) (designateToOtherOrgan : FactStatus) (designatedJurisdictionAuthority : FactStatus) :
    art17DesignatedJurisdiction.expected superiorSupervisoryOrgan designateToSubordinate designateToOtherOrgan designatedJurisdictionAuthority = .established ↔ ((superiorSupervisoryOrgan = .established ∧ (designateToSubordinate = .established ∨ designateToOtherOrgan = .established)) ∧ designatedJurisdictionAuthority = .established) := by
  cases superiorSupervisoryOrgan <;> cases designateToSubordinate <;> cases designateToOtherOrgan <;> cases designatedJurisdictionAuthority <;> decide

theorem art17_designated_jurisdiction_gate_undetermined_witness :
    art17DesignatedJurisdiction.expected .established .established .undetermined .established = .established ∧
    art17DesignatedJurisdiction.expected .established .undetermined .established .established = .established ∧
    art17DesignatedJurisdiction.expected .undetermined .established .established .established = .undetermined ∧
    art17DesignatedJurisdiction.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art17_designated_jurisdiction_provision_article : art17DesignatedJurisdiction.provision.article = .ordinary 17 := by decide

theorem art17_request_superior_jurisdiction_states :
    art17RequestSuperiorJurisdiction.expected .established .established .established = .established ∧
    art17RequestSuperiorJurisdiction.expected .established .established .negated = .negated ∧
    art17RequestSuperiorJurisdiction.expected .established .established .undetermined = .undetermined := by decide

theorem art17_request_superior_jurisdiction_established_iff (majorAndComplexMatter : FactStatus) (needsSuperiorOrganJurisdiction : FactStatus) (requestSuperiorJurisdictionBasis : FactStatus) :
    art17RequestSuperiorJurisdiction.expected majorAndComplexMatter needsSuperiorOrganJurisdiction requestSuperiorJurisdictionBasis = .established ↔ ((majorAndComplexMatter = .established ∧ needsSuperiorOrganJurisdiction = .established) ∧ requestSuperiorJurisdictionBasis = .established) := by
  cases majorAndComplexMatter <;> cases needsSuperiorOrganJurisdiction <;> cases requestSuperiorJurisdictionBasis <;> decide

theorem art17_request_superior_jurisdiction_negated_iff (majorAndComplexMatter : FactStatus) (needsSuperiorOrganJurisdiction : FactStatus) (requestSuperiorJurisdictionBasis : FactStatus) :
    art17RequestSuperiorJurisdiction.expected majorAndComplexMatter needsSuperiorOrganJurisdiction requestSuperiorJurisdictionBasis = .negated ↔ ((majorAndComplexMatter = .established ∧ needsSuperiorOrganJurisdiction = .established) ∧ requestSuperiorJurisdictionBasis = .negated) := by
  cases majorAndComplexMatter <;> cases needsSuperiorOrganJurisdiction <;> cases requestSuperiorJurisdictionBasis <;> decide

theorem art17_request_superior_jurisdiction_gate_undetermined_witness :
    art17RequestSuperiorJurisdiction.expected .undetermined .established .established = .undetermined ∧
    art17RequestSuperiorJurisdiction.expected .established .undetermined .established = .undetermined ∧
    art17RequestSuperiorJurisdiction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_request_superior_jurisdiction_provision_article : art17RequestSuperiorJurisdiction.provision.article = .ordinary 17 := by decide

theorem art18_evidence_collection_power_states :
    art18EvidenceCollectionPower.expected .established .established = .established ∧
    art18EvidenceCollectionPower.expected .established .negated = .negated ∧
    art18EvidenceCollectionPower.expected .established .undetermined = .undetermined := by decide

theorem art18_evidence_collection_power_established_iff (exercisingSupervisionAndInvestigationPower : FactStatus) (lawfulEvidenceCollectionPower : FactStatus) :
    art18EvidenceCollectionPower.expected exercisingSupervisionAndInvestigationPower lawfulEvidenceCollectionPower = .established ↔ (exercisingSupervisionAndInvestigationPower = .established ∧ lawfulEvidenceCollectionPower = .established) := by
  cases exercisingSupervisionAndInvestigationPower <;> cases lawfulEvidenceCollectionPower <;> decide

theorem art18_evidence_collection_power_negated_iff (exercisingSupervisionAndInvestigationPower : FactStatus) (lawfulEvidenceCollectionPower : FactStatus) :
    art18EvidenceCollectionPower.expected exercisingSupervisionAndInvestigationPower lawfulEvidenceCollectionPower = .negated ↔ (exercisingSupervisionAndInvestigationPower = .established ∧ lawfulEvidenceCollectionPower = .negated) := by
  cases exercisingSupervisionAndInvestigationPower <;> cases lawfulEvidenceCollectionPower <;> decide

theorem art18_evidence_collection_power_gate_undetermined_witness :
    art18EvidenceCollectionPower.expected .undetermined .established = .undetermined := by decide

theorem art18_evidence_collection_power_provision_article : art18EvidenceCollectionPower.provision.article = .ordinary 18 := by decide

theorem art18_truthful_provision_duty_states :
    art18TruthfulProvisionDuty.expected .established .established = .established ∧
    art18TruthfulProvisionDuty.expected .established .negated = .negated ∧
    art18TruthfulProvisionDuty.expected .established .undetermined = .undetermined := by decide

theorem art18_truthful_provision_duty_established_iff (relevantUnitsAndIndividuals : FactStatus) (truthfulProvisionDuty : FactStatus) :
    art18TruthfulProvisionDuty.expected relevantUnitsAndIndividuals truthfulProvisionDuty = .established ↔ (relevantUnitsAndIndividuals = .established ∧ truthfulProvisionDuty = .established) := by
  cases relevantUnitsAndIndividuals <;> cases truthfulProvisionDuty <;> decide

theorem art18_truthful_provision_duty_negated_iff (relevantUnitsAndIndividuals : FactStatus) (truthfulProvisionDuty : FactStatus) :
    art18TruthfulProvisionDuty.expected relevantUnitsAndIndividuals truthfulProvisionDuty = .negated ↔ (relevantUnitsAndIndividuals = .established ∧ truthfulProvisionDuty = .negated) := by
  cases relevantUnitsAndIndividuals <;> cases truthfulProvisionDuty <;> decide

theorem art18_truthful_provision_duty_gate_undetermined_witness :
    art18TruthfulProvisionDuty.expected .undetermined .established = .undetermined := by decide

theorem art18_truthful_provision_duty_provision_article : art18TruthfulProvisionDuty.provision.article = .ordinary 18 := by decide

theorem art18_confidentiality_duty_states :
    art18ConfidentialityDuty.expected .established .established = .established ∧
    art18ConfidentialityDuty.expected .established .negated = .negated ∧
    art18ConfidentialityDuty.expected .established .undetermined = .undetermined := by decide

theorem art18_confidentiality_duty_established_iff (secretsLearntInSupervisionInvestigation : FactStatus) (confidentialityDuty : FactStatus) :
    art18ConfidentialityDuty.expected secretsLearntInSupervisionInvestigation confidentialityDuty = .established ↔ (secretsLearntInSupervisionInvestigation = .established ∧ confidentialityDuty = .established) := by
  cases secretsLearntInSupervisionInvestigation <;> cases confidentialityDuty <;> decide

theorem art18_confidentiality_duty_negated_iff (secretsLearntInSupervisionInvestigation : FactStatus) (confidentialityDuty : FactStatus) :
    art18ConfidentialityDuty.expected secretsLearntInSupervisionInvestigation confidentialityDuty = .negated ↔ (secretsLearntInSupervisionInvestigation = .established ∧ confidentialityDuty = .negated) := by
  cases secretsLearntInSupervisionInvestigation <;> cases confidentialityDuty <;> decide

theorem art18_confidentiality_duty_gate_undetermined_witness :
    art18ConfidentialityDuty.expected .undetermined .established = .undetermined := by decide

theorem art18_confidentiality_duty_provision_article : art18ConfidentialityDuty.provision.article = .ordinary 18 := by decide

theorem art18_evidence_prohibition_states :
    art18EvidenceProhibition.expected .established .established .established = .established ∧
    art18EvidenceProhibition.expected .established .established .negated = .negated ∧
    art18EvidenceProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art18_evidence_prohibition_established_iff (anyUnitOrIndividual : FactStatus) (forgingConcealingOrDestroyingEvidence : FactStatus) (evidenceProhibitionEstablished : FactStatus) :
    art18EvidenceProhibition.expected anyUnitOrIndividual forgingConcealingOrDestroyingEvidence evidenceProhibitionEstablished = .established ↔ ((anyUnitOrIndividual = .established ∧ forgingConcealingOrDestroyingEvidence = .established) ∧ evidenceProhibitionEstablished = .established) := by
  cases anyUnitOrIndividual <;> cases forgingConcealingOrDestroyingEvidence <;> cases evidenceProhibitionEstablished <;> decide

theorem art18_evidence_prohibition_negated_iff (anyUnitOrIndividual : FactStatus) (forgingConcealingOrDestroyingEvidence : FactStatus) (evidenceProhibitionEstablished : FactStatus) :
    art18EvidenceProhibition.expected anyUnitOrIndividual forgingConcealingOrDestroyingEvidence evidenceProhibitionEstablished = .negated ↔ ((anyUnitOrIndividual = .established ∧ forgingConcealingOrDestroyingEvidence = .established) ∧ evidenceProhibitionEstablished = .negated) := by
  cases anyUnitOrIndividual <;> cases forgingConcealingOrDestroyingEvidence <;> cases evidenceProhibitionEstablished <;> decide

theorem art18_evidence_prohibition_gate_undetermined_witness :
    art18EvidenceProhibition.expected .undetermined .established .established = .undetermined ∧
    art18EvidenceProhibition.expected .established .undetermined .established = .undetermined ∧
    art18EvidenceProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art18_evidence_prohibition_provision_article : art18EvidenceProhibition.provision.article = .ordinary 18 := by decide

theorem art19_talk_and_inquiry_states :
    art19TalkAndInquiry.expected .established .established .established .established = .established ∧
    art19TalkAndInquiry.expected .established .established .established .negated = .negated ∧
    art19TalkAndInquiry.expected .established .established .established .undetermined = .undetermined := by decide

theorem art19_talk_and_inquiry_established_iff (possibleDutyRelatedViolationTarget : FactStatus) (accordingToManagementAuthority : FactStatus) (talkOrWrittenInquiryAlternative : FactStatus) (talkAndInquiryAuthority : FactStatus) :
    art19TalkAndInquiry.expected possibleDutyRelatedViolationTarget accordingToManagementAuthority talkOrWrittenInquiryAlternative talkAndInquiryAuthority = .established ↔ (((possibleDutyRelatedViolationTarget = .established ∧ accordingToManagementAuthority = .established) ∧ talkOrWrittenInquiryAlternative = .established) ∧ talkAndInquiryAuthority = .established) := by
  cases possibleDutyRelatedViolationTarget <;> cases accordingToManagementAuthority <;> cases talkOrWrittenInquiryAlternative <;> cases talkAndInquiryAuthority <;> decide

theorem art19_talk_and_inquiry_gate_undetermined_witness :
    art19TalkAndInquiry.expected .established .undetermined .established .established = .undetermined ∧
    art19TalkAndInquiry.expected .undetermined .established .established .established = .undetermined ∧
    art19TalkAndInquiry.expected .established .established .undetermined .established = .undetermined ∧
    art19TalkAndInquiry.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art19_talk_and_inquiry_provision_article : art19TalkAndInquiry.provision.article = .ordinary 19 := by decide

theorem art20_talk_with_suspect_states :
    art20TalkWithSuspect.expected .established .established .established = .established ∧
    art20TalkWithSuspect.expected .established .established .negated = .negated ∧
    art20TalkWithSuspect.expected .established .established .undetermined = .undetermined := by decide

theorem art20_talk_with_suspect_established_iff (duringInvestigation : FactStatus) (suspectedDutyRelatedViolationPerson : FactStatus) (talkAndWrittenNoticeAuthority : FactStatus) :
    art20TalkWithSuspect.expected duringInvestigation suspectedDutyRelatedViolationPerson talkAndWrittenNoticeAuthority = .established ↔ ((duringInvestigation = .established ∧ suspectedDutyRelatedViolationPerson = .established) ∧ talkAndWrittenNoticeAuthority = .established) := by
  cases duringInvestigation <;> cases suspectedDutyRelatedViolationPerson <;> cases talkAndWrittenNoticeAuthority <;> decide

theorem art20_talk_with_suspect_negated_iff (duringInvestigation : FactStatus) (suspectedDutyRelatedViolationPerson : FactStatus) (talkAndWrittenNoticeAuthority : FactStatus) :
    art20TalkWithSuspect.expected duringInvestigation suspectedDutyRelatedViolationPerson talkAndWrittenNoticeAuthority = .negated ↔ ((duringInvestigation = .established ∧ suspectedDutyRelatedViolationPerson = .established) ∧ talkAndWrittenNoticeAuthority = .negated) := by
  cases duringInvestigation <;> cases suspectedDutyRelatedViolationPerson <;> cases talkAndWrittenNoticeAuthority <;> decide

theorem art20_talk_with_suspect_gate_undetermined_witness :
    art20TalkWithSuspect.expected .undetermined .established .established = .undetermined ∧
    art20TalkWithSuspect.expected .established .undetermined .established = .undetermined ∧
    art20TalkWithSuspect.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art20_talk_with_suspect_provision_article : art20TalkWithSuspect.provision.article = .ordinary 20 := by decide

theorem art20_interrogation_of_crime_suspect_states :
    art20InterrogationOfCrimeSuspect.expected .established .established = .established ∧
    art20InterrogationOfCrimeSuspect.expected .established .negated = .negated ∧
    art20InterrogationOfCrimeSuspect.expected .established .undetermined = .undetermined := by decide

theorem art20_interrogation_of_crime_suspect_established_iff (suspectedDutyRelatedCrimePerson : FactStatus) (interrogationAuthority : FactStatus) :
    art20InterrogationOfCrimeSuspect.expected suspectedDutyRelatedCrimePerson interrogationAuthority = .established ↔ (suspectedDutyRelatedCrimePerson = .established ∧ interrogationAuthority = .established) := by
  cases suspectedDutyRelatedCrimePerson <;> cases interrogationAuthority <;> decide

theorem art20_interrogation_of_crime_suspect_negated_iff (suspectedDutyRelatedCrimePerson : FactStatus) (interrogationAuthority : FactStatus) :
    art20InterrogationOfCrimeSuspect.expected suspectedDutyRelatedCrimePerson interrogationAuthority = .negated ↔ (suspectedDutyRelatedCrimePerson = .established ∧ interrogationAuthority = .negated) := by
  cases suspectedDutyRelatedCrimePerson <;> cases interrogationAuthority <;> decide

theorem art20_interrogation_of_crime_suspect_gate_undetermined_witness :
    art20InterrogationOfCrimeSuspect.expected .undetermined .established = .undetermined := by decide

theorem art20_interrogation_of_crime_suspect_provision_article : art20InterrogationOfCrimeSuspect.provision.article = .ordinary 20 := by decide

theorem art21_compelled_appearance_states :
    art21CompelledAppearance.expected .established .established .established .established = .established ∧
    art21CompelledAppearance.expected .established .established .established .negated = .negated ∧
    art21CompelledAppearance.expected .established .established .established .undetermined = .undetermined := by decide

theorem art21_compelled_appearance_established_iff (accordingToCaseCircumstances : FactStatus) (lawfulApprovalGranted : FactStatus) (seriousViolationOrCrimeSuspect : FactStatus) (compelledAppearanceAuthority : FactStatus) :
    art21CompelledAppearance.expected accordingToCaseCircumstances lawfulApprovalGranted seriousViolationOrCrimeSuspect compelledAppearanceAuthority = .established ↔ (((accordingToCaseCircumstances = .established ∧ lawfulApprovalGranted = .established) ∧ seriousViolationOrCrimeSuspect = .established) ∧ compelledAppearanceAuthority = .established) := by
  cases accordingToCaseCircumstances <;> cases lawfulApprovalGranted <;> cases seriousViolationOrCrimeSuspect <;> cases compelledAppearanceAuthority <;> decide

theorem art21_compelled_appearance_gate_undetermined_witness :
    art21CompelledAppearance.expected .undetermined .established .established .established = .undetermined ∧
    art21CompelledAppearance.expected .established .undetermined .established .established = .undetermined ∧
    art21CompelledAppearance.expected .established .established .undetermined .established = .undetermined ∧
    art21CompelledAppearance.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art21_compelled_appearance_provision_article : art21CompelledAppearance.provision.article = .ordinary 21 := by decide

theorem art22_witness_questioning_states :
    art22WitnessQuestioning.expected .established .established = .established ∧
    art22WitnessQuestioning.expected .established .negated = .negated ∧
    art22WitnessQuestioning.expected .established .undetermined = .undetermined := by decide

theorem art22_witness_questioning_established_iff (duringInvestigation : FactStatus) (questionWitnessesAndOtherPersonsAuthority : FactStatus) :
    art22WitnessQuestioning.expected duringInvestigation questionWitnessesAndOtherPersonsAuthority = .established ↔ (duringInvestigation = .established ∧ questionWitnessesAndOtherPersonsAuthority = .established) := by
  cases duringInvestigation <;> cases questionWitnessesAndOtherPersonsAuthority <;> decide

theorem art22_witness_questioning_negated_iff (duringInvestigation : FactStatus) (questionWitnessesAndOtherPersonsAuthority : FactStatus) :
    art22WitnessQuestioning.expected duringInvestigation questionWitnessesAndOtherPersonsAuthority = .negated ↔ (duringInvestigation = .established ∧ questionWitnessesAndOtherPersonsAuthority = .negated) := by
  cases duringInvestigation <;> cases questionWitnessesAndOtherPersonsAuthority <;> decide

theorem art22_witness_questioning_gate_undetermined_witness :
    art22WitnessQuestioning.expected .undetermined .established = .undetermined := by decide

theorem art22_witness_questioning_provision_article : art22WitnessQuestioning.provision.article = .ordinary 22 := by decide

end CnLaw.Semantics.Constitutional.Supervision.GeneralPowersAndJurisdiction
