import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国防震减灾法》地震灾后恢复重建后段、监督管理与法律责任前段（第67—84条）

1997年12月29日第八届全国人民代表大会常务委员会第二十九次会议通过，
2008年12月27日第十一届全国人民代表大会常务委员会第六次会议修订通过
（中华人民共和国主席令第七号公布），自2009年5月1日起施行，共9章93条；
现行修订版施行以来未再修正，第67—84条无条号位移，1997年旧版条号整体重排的版本陷阱已排除。
官方现行全文（中国地震局地球物理研究所收录的主席令第七号全文、昌都市地震局与
石嘴山市地震局法定职权依据公开文本、国家法律法规数据库转录）与仓库固定镜像、
逐条语料三方逐字核对。
本专题为第67—84条共18条，覆盖第六章地震灾后过渡性安置和恢复重建后段、
第七章监督管理完整章与第八章法律责任前段的相邻制度合批（One-Shot 甜点粒度）。
全国库行政法 S033（163款规范节点／196条霍菲尔德规范），
逐字引文取自该固定镜像 i_124—i_152（对应 s_67—s_84 目标区间，
29个规范节点／29条逐字引文），
并与 corpus/national/cn_04_033/articles 逐条语料、官方现行全文三方核对。
版别键取施行日 2009-05-01，与 source.json 的 effective 一致；
本法无集中 legal_edition_family 登记（Administrative 下三处家族均属他法），
沿用字面 .inEdition（版别家族双向判读），
并以严格 check_semantics_conformance.py --base 0 issue 前置验证。
article_dedup_index --lookup cn_04_033 返回唯一权威目录
CnLaw/Semantics/Administrative/EarthquakeEmergency，故语义模块落入该目录、
不新造同名专题目录、不触发规范主目录棘轮。
三层查重：远程1134登记分片（300法／26034绑定）中本法仅20条已登记，
本区间零覆盖；3290个全量 PR 标题与109个 OPEN PR body 中同法无任何在审条款主张，
OPEN 同题 PR 零命中，一件 CLOSED 未合并同题 PR 按现行规范重做合批；工作区无同名结论。

纯原则宣示性条款第72条第1款与政策倡导性措辞不立语义模型，
其条文身份在双语映射与专题记录逐条披露，不据立法目的或政策表述推断具体权利义务；
含「等」「等灾害的区域」「其他……行为」的开放列举、兜底与转致止于镜像引文，
列举项文字只在 externalFacts、双语映射与范围边界披露，
不虚构镜像不存在的引文字句，也不建有限枚举。
第67条第2款镜像引文止于引导句与首段列举，后续灾害区域与传染病自然疫源地等
列举项按逐条语料与 externalFacts 披露；第84条第1款镜像引文止于
「依法承担赔偿责任：」，三项违法行为列举与第二款罚款金额档次同样只披露、
不硬编码金额数值或臆断情节严重认定标准（按 docs/tooling/anti-false-negative.md
以具体理由透明豁免）。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；羁束义务、程序规范、权利规范、
国家支持措施规范、禁止规范与法律责任规范分列，权限不编码为羁束义务、
权利不编码为义务、许可不升格为应当；
第83条与第84条第1款以二分量逐分量锁死责令改正/停止与
责任人员处分/损失赔偿两类独立结论，互不推导、不越级；
第82条三类失职情形与第84条第2款单位与个人两类主体
以 established 主导的「或者」择一析取表达，项外未定保持未定、不编码为禁止；
许可/审批、必要条与转致作失败关闭门控，必要条未获确证时返回未定、不越级；
法定例外与兜底条款开放列举，不否定一般规则；
第77条第1款禁止成立以被禁止事实成立为触发的恒等映射，
禁止与排除性定义不以 .not 倒置含义，本模块代码层零 .not 取反；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，
不臆造天数、月数、金额、比例、机关清单、办法内容或期限数值，
期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达；
「及时」「定期」「尽快」「有计划、分步骤」等法条明文期限与程序措辞不折算具体日数；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
第29条跨省短期、临震预报发布主体的缺陷台账线索不在本区间，
模型未触及亦未擦除该边界。
本专题不作立法技术瑕疵、解释空白或有意留白的定性，
也不据授权转致、条文指代或位阶差异推断规范冲突。
-/

namespace CnLaw.Semantics.Administrative.EarthquakeEmergency.RecoverySupervisionAndLiability
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾后恢复重建规划应当根据地质条件和地震活动断层分布以及资源环境承载能力，重点对城镇和乡村的布局、基础设施和公共服务设施的建设、防灾减灾和生态环境以及自然资源和历史文化遗产保护等作出安排 -/
@[legal_model] def art67ReconstructionPlanningBasis : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 67) "1"
       "地震灾后恢复重建规划应当根据地质条件和地震活动断层分布以及资源环境承载能力，重点对城镇和乡村的布局、基础设施和公共服务设施的建设、防灾减灾和生态环境以及自然资源和历史文化遗产保护等作出安排。"
     methods := [.literal, .systematic]
     conclusion := "地震灾后恢复重建规划应当根据地质条件和地震活动断层分布以及资源环境承载能力，重点对城镇和乡村的布局、基础设施和公共服务设施的建设、防灾减灾和生态环境以及自然资源和历史文化遗产保护等作出安排"
     scopeNote := "第67条第1款为羁束义务：以根据地质条件和地震活动断层分布以及资源环境承载能力为规划依据、以城镇和乡村布局、基础设施和公共服务设施建设、防灾减灾和生态环境以及自然资源和历史文化遗产保护等为安排范围，两项合取作失败关闭门控，锁定灾后恢复重建规划应当作出安排的义务；「等」为法条明文开放列举由外部事实核定、不臆断穷尽，不据规划表述推断具体选址结论或审批条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地质条件、地震活动断层分布与资源环境承载能力", "城镇和乡村布局、基础设施和公共服务设施、防灾减灾和生态环境以及自然资源和历史文化遗产保护等安排范围"] },
   fun planningBasisEstablished arrangementScopeOpenEnumeration planningArrangementDuty => if (planningBasisEstablished).and (arrangementScopeOpenEnumeration) = .established then planningArrangementDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区内需要异地新建的城镇和乡村的选址以及地震灾后重建工程的选址，应当符合地震灾后恢复重建规划和抗震设防、防灾减灾要求，避开地震活动断层或者生态脆弱和可能发生洪水、山体滑坡和崩塌、泥石流、地面塌陷等灾害的区域以及传染病自然疫源地 -/
@[legal_model] def art67RelocationSiteSelection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 67) "2"
       "地震灾区内需要异地新建的城镇和乡村的选址以及地震灾后重建工程的选址，应当符合地震灾后恢复重建规划和抗震设防、防灾减灾要求，避开地震活动断层或者生态脆弱和可能发生洪水、山体滑坡和崩塌、泥石流、地面塌陷等灾害的区域以及传染病自然疫源地。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区内需要异地新建的城镇和乡村的选址以及地震灾后重建工程的选址，应当符合地震灾后恢复重建规划和抗震设防、防灾减灾要求，避开地震活动断层或者生态脆弱和可能发生洪水、山体滑坡和崩塌、泥石流、地面塌陷等灾害的区域以及传染病自然疫源地"
     scopeNote := "第67条第2款为羁束义务：以地震灾区内需要异地新建的城镇和乡村的选址以及地震灾后重建工程的选址、符合地震灾后恢复重建规划和抗震设防及防灾减灾要求两项合取作失败关闭门控，锁定避开法定区域与传染病自然疫源地的义务；镜像引文止于引导句与首段列举，后续灾害区域、疫源地等列举项只在 externalFacts 与双语映射披露、不虚构镜像不存在的引文字句，也不把列举建成有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["异地新建城镇和乡村选址与地震灾后重建工程选址", "避开地震活动断层、生态脆弱和洪水、山体滑坡和崩塌、泥石流、地面塌陷等灾害的区域以及传染病自然疫源地"] },
   fun relocationOrReconstructionSite conformsToPlanAndSeismicRequirements avoidanceDuty => if (relocationOrReconstructionSite).and (conformsToPlanAndSeismicRequirements) = .established then avoidanceDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区的地方各级人民政府应当根据地震灾后恢复重建规划和当地经济社会发展水平，有计划、分步骤地组织实施地震灾后恢复重建 -/
@[legal_model] def art68PhasedImplementation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 68) "1"
       "地震灾区的地方各级人民政府应当根据地震灾后恢复重建规划和当地经济社会发展水平，有计划、分步骤地组织实施地震灾后恢复重建。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区的地方各级人民政府应当根据地震灾后恢复重建规划和当地经济社会发展水平，有计划、分步骤地组织实施地震灾后恢复重建"
     scopeNote := "第68条为羁束义务：以根据地震灾后恢复重建规划和当地经济社会发展水平为必要条作失败关闭门控，锁定地震灾区的地方各级人民政府有计划、分步骤组织实施地震灾后恢复重建的义务；「有计划、分步骤」为法条明文程序性措辞，不臆造阶段划分、时序或期限数值。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["根据地震灾后恢复重建规划和当地经济社会发展水平", "有计划、分步骤地组织实施地震灾后恢复重建"] },
   fun basedOnPlanAndDevelopmentLevel phasedImplementationDuty => if basedOnPlanAndDevelopmentLevel = .established then phasedImplementationDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区的县级以上地方人民政府应当组织有关部门和专家，根据地震灾害损失调查评估结果，制定清理保护方案，明确典型地震遗址、遗迹和文物保护单位以及具有历史价值与民族特色的建筑物、构筑物的保护范围和措施 -/
@[legal_model] def art69CleanupProtectionPlan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 69) "1"
       "地震灾区的县级以上地方人民政府应当组织有关部门和专家，根据地震灾害损失调查评估结果，制定清理保护方案，明确典型地震遗址、遗迹和文物保护单位以及具有历史价值与民族特色的建筑物、构筑物的保护范围和措施。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区的县级以上地方人民政府应当组织有关部门和专家，根据地震灾害损失调查评估结果，制定清理保护方案，明确典型地震遗址、遗迹和文物保护单位以及具有历史价值与民族特色的建筑物、构筑物的保护范围和措施"
     scopeNote := "第69条第1款为羁束义务：以根据地震灾害损失调查评估结果为必要条作失败关闭门控，锁定地震灾区县级以上地方人民政府组织有关部门和专家制定清理保护方案、明确典型地震遗址遗迹和文物保护单位以及具有历史价值与民族特色的建筑物构筑物保护范围和措施的义务；主体层级与保护对象相对性按本款限定，不臆造方案内容或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震灾害损失调查评估结果", "明确典型地震遗址、遗迹和文物保护单位以及具有历史价值与民族特色的建筑物、构筑物的保护范围和措施"] },
   fun lossAssessmentResult protectionPlanDuty => if lossAssessmentResult = .established then protectionPlanDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对地震灾害现场的清理，按照清理保护方案分区、分类进行，并依照法律、行政法规和国家有关规定，妥善清理、转运和处置有关放射性物质、危险废物和有毒化学品，开展防疫工作，防止传染病和重大动物疫情的发生 -/
@[legal_model] def art69SiteCleanupProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 69) "2"
       "对地震灾害现场的清理，按照清理保护方案分区、分类进行，并依照法律、行政法规和国家有关规定，妥善清理、转运和处置有关放射性物质、危险废物和有毒化学品，开展防疫工作，防止传染病和重大动物疫情的发生。"
     methods := [.literal, .systematic]
     conclusion := "对地震灾害现场的清理，按照清理保护方案分区、分类进行，并依照法律、行政法规和国家有关规定，妥善清理、转运和处置有关放射性物质、危险废物和有毒化学品，开展防疫工作，防止传染病和重大动物疫情的发生"
     scopeNote := "第69条第2款为程序规范：以按照清理保护方案分区分类进行并依照法律、行政法规和国家有关规定为必要条作失败关闭门控，锁定妥善清理、转运和处置放射性物质、危险废物和有毒化学品、开展防疫工作、防止传染病和重大动物疫情发生的程序要求；转致内容由外部核定，不臆造处置标准、防疫措施清单或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["按照清理保护方案分区、分类进行并依照法律、行政法规和国家有关规定", "妥善清理、转运和处置有关放射性物质、危险废物和有毒化学品，开展防疫工作，防止传染病和重大动物疫情的发生"] },
   fun accordingToPlanAndLaw hazardousMaterialHandlingProcedure => if accordingToPlanAndLaw = .established then hazardousMaterialHandlingProcedure else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾后恢复重建，应当统筹安排交通、铁路、水利、电力、通信、供水、供电等基础设施和市政公用设施，学校、医院、文化、商贸服务、防灾减灾、环境保护等公共服务设施，以及住房和无障碍设施的建设，合理确定建设规模和时序 -/
@[legal_model] def art70CoordinatedInfrastructureArrangement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 70) "1"
       "地震灾后恢复重建，应当统筹安排交通、铁路、水利、电力、通信、供水、供电等基础设施和市政公用设施，学校、医院、文化、商贸服务、防灾减灾、环境保护等公共服务设施，以及住房和无障碍设施的建设，合理确定建设规模和时序。"
     methods := [.literal, .systematic]
     conclusion := "地震灾后恢复重建，应当统筹安排交通、铁路、水利、电力、通信、供水、供电等基础设施和市政公用设施，学校、医院、文化、商贸服务、防灾减灾、环境保护等公共服务设施，以及住房和无障碍设施的建设，合理确定建设规模和时序"
     scopeNote := "第70条第1款为羁束义务：以地震灾后恢复重建与交通、铁路、水利、电力、通信、供水、供电等基础设施和市政公用设施、学校、医院、文化、商贸服务、防灾减灾、环境保护等公共服务设施以及住房和无障碍设施的建设范围两项合取作失败关闭门控，锁定统筹安排与合理确定建设规模和时序的义务；「等」为法条明文开放列举由外部事实核定、不臆断穷尽，不臆造建设规模或时序数值。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["交通、铁路、水利、电力、通信、供水、供电等基础设施和市政公用设施与公共服务设施开放列举", "住房和无障碍设施的建设以及合理确定建设规模和时序"] },
   fun reconstructionUndertaking infrastructureOpenEnumeration coordinatedArrangementDuty => if (reconstructionUndertaking).and (infrastructureOpenEnumeration) = .established then coordinatedArrangementDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 乡村的地震灾后恢复重建，应当尊重村民意愿，发挥村民自治组织的作用，以群众自建为主，政府补助、社会帮扶、对口支援，因地制宜，节约和集约利用土地，保护耕地 -/
@[legal_model] def art70VillageReconstructionPrinciples : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 70) "2"
       "乡村的地震灾后恢复重建，应当尊重村民意愿，发挥村民自治组织的作用，以群众自建为主，政府补助、社会帮扶、对口支援，因地制宜，节约和集约利用土地，保护耕地。"
     methods := [.literal, .systematic]
     conclusion := "乡村的地震灾后恢复重建，应当尊重村民意愿，发挥村民自治组织的作用，以群众自建为主，政府补助、社会帮扶、对口支援，因地制宜，节约和集约利用土地，保护耕地"
     scopeNote := "第70条第2款为羁束义务：以乡村的地震灾后恢复重建与尊重村民意愿、发挥村民自治组织作用、以群众自建为主、政府补助社会帮扶对口支援、因地制宜、节约和集约利用土地、保护耕地等要求两项合取作失败关闭门控；各项要求为并列法定要素，不把政府补助、社会帮扶、对口支援编码为可诉给付义务，不臆造补助标准或土地指标。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["乡村的地震灾后恢复重建", "尊重村民意愿、发挥村民自治组织作用、以群众自建为主及政府补助、社会帮扶、对口支援、节约和集约利用土地、保护耕地"] },
   fun villageReconstruction villagersWillingnessAndSelfBuild villageReconstructionDuty => if (villageReconstruction).and (villagersWillingnessAndSelfBuild) = .established then villageReconstructionDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 少数民族聚居的地方的地震灾后恢复重建，应当尊重当地群众的意愿 -/
@[legal_model] def art70EthnicAreaWillingness : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 70) "3"
       "少数民族聚居的地方的地震灾后恢复重建，应当尊重当地群众的意愿。"
     methods := [.literal, .systematic]
     conclusion := "少数民族聚居的地方的地震灾后恢复重建，应当尊重当地群众的意愿"
     scopeNote := "第70条第3款为羁束义务：以少数民族聚居的地方的地震灾后恢复重建为门控，锁定应当尊重当地群众意愿的义务；与第2款村民意愿分列、术语相对性按本款限定，不互相推导，不臆造少数民族聚居地方认定标准。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["少数民族聚居的地方的地震灾后恢复重建", "尊重当地群众的意愿"] },
   fun ethnicMinorityAreaReconstruction respectLocalWillingnessDuty => if ethnicMinorityAreaReconstruction = .established then respectLocalWillingnessDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区的县级以上地方人民政府应当组织有关部门和单位，抢救、保护与收集整理有关档案、资料，对因地震灾害遗失、毁损的档案、资料，及时补充和恢复 -/
@[legal_model] def art71ArchiveRescueAndRestoration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 71) "1"
       "地震灾区的县级以上地方人民政府应当组织有关部门和单位，抢救、保护与收集整理有关档案、资料，对因地震灾害遗失、毁损的档案、资料，及时补充和恢复。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区的县级以上地方人民政府应当组织有关部门和单位，抢救、保护与收集整理有关档案、资料，对因地震灾害遗失、毁损的档案、资料，及时补充和恢复"
     scopeNote := "第71条为羁束义务：以地震灾区县级以上地方人民政府组织有关部门和单位与因地震灾害遗失、毁损的档案资料两项合取作失败关闭门控，锁定抢救、保护与收集整理有关档案资料并及时补充和恢复的义务；「及时」为法条明文期限措辞、衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不折算具体日数，不臆造档案范围或恢复标准。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震灾区县级以上地方人民政府组织有关部门和单位抢救、保护与收集整理有关档案、资料", "对因地震灾害遗失、毁损的档案、资料及时补充和恢复"] },
   fun quakeAreaArchiveWork archivalLossOrDamage rescueAndRestoreDuty => if (quakeAreaArchiveWork).and (archivalLossOrDamage) = .established then rescueAndRestoreDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区的地方各级人民政府应当组织受灾群众和企业开展生产自救，自力更生、艰苦奋斗、勤俭节约，尽快恢复生产 -/
@[legal_model] def art72ProductionSelfRescue : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 72) "2"
       "地震灾区的地方各级人民政府应当组织受灾群众和企业开展生产自救，自力更生、艰苦奋斗、勤俭节约，尽快恢复生产。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区的地方各级人民政府应当组织受灾群众和企业开展生产自救，自力更生、艰苦奋斗、勤俭节约，尽快恢复生产"
     scopeNote := "第72条第2款为羁束义务：以地震灾区的地方各级人民政府为门控，锁定组织受灾群众和企业开展生产自救、尽快恢复生产的义务；「自力更生、艰苦奋斗、勤俭节约」属政策倡导性表述，不据此编码具体给付或处罚义务，「尽快」不折算具体日数。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震灾区的地方各级人民政府", "组织受灾群众和企业开展生产自救，尽快恢复生产"] },
   fun quakeAreaLocalGovernments organizeProductionSelfRescueDuty => if quakeAreaLocalGovernments = .established then organizeProductionSelfRescueDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家对地震灾后恢复重建给予财政支持、税收优惠和金融扶持，并提供物资、技术和人力等支持 -/
@[legal_model] def art72StateSupportMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 72) "3"
       "国家对地震灾后恢复重建给予财政支持、税收优惠和金融扶持，并提供物资、技术和人力等支持。"
     methods := [.literal, .systematic]
     conclusion := "国家对地震灾后恢复重建给予财政支持、税收优惠和金融扶持，并提供物资、技术和人力等支持"
     scopeNote := "第72条第3款为国家支持措施规范：以国家对地震灾后恢复重建给予支持为门控，锁定财政支持、税收优惠和金融扶持并提供物资、技术和人力等支持的内容；「等」为法条明文开放列举由外部事实核定，不臆造支持金额、税率、优惠条件或扶持对象清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家对地震灾后恢复重建给予支持", "财政支持、税收优惠和金融扶持以及物资、技术和人力等支持开放列举"] },
   fun reconstructionSupportScope fiscalTaxFinancialSupportDuty => if reconstructionSupportScope = .established then fiscalTaxFinancialSupportDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区的地方各级人民政府应当组织做好救助、救治、康复、补偿、抚慰、抚恤、安置、心理援助、法律服务、公共文化服务等工作 -/
@[legal_model] def art73VictimAssistanceServices : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 73) "1"
       "地震灾区的地方各级人民政府应当组织做好救助、救治、康复、补偿、抚慰、抚恤、安置、心理援助、法律服务、公共文化服务等工作。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区的地方各级人民政府应当组织做好救助、救治、康复、补偿、抚慰、抚恤、安置、心理援助、法律服务、公共文化服务等工作"
     scopeNote := "第73条第1款为羁束义务：以地震灾区的地方各级人民政府与救助、救治、康复、补偿、抚慰、抚恤、安置、心理援助、法律服务、公共文化服务等事项两项合取作失败关闭门控，锁定组织做好相关工作的义务；「等」为法条明文开放列举由外部核定，不臆造给付标准、资格条件或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震灾区的地方各级人民政府", "救助、救治、康复、补偿、抚慰、抚恤、安置、心理援助、法律服务、公共文化服务等工作开放列举"] },
   fun quakeAreaLocalGovernments assistanceServiceOpenEnumeration assistanceDuty => if (quakeAreaLocalGovernments).and (assistanceServiceOpenEnumeration) = .established then assistanceDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级人民政府及有关部门应当做好受灾群众的就业工作，鼓励企业、事业单位优先吸纳符合条件的受灾群众就业 -/
@[legal_model] def art73EmploymentSupport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 73) "2"
       "各级人民政府及有关部门应当做好受灾群众的就业工作，鼓励企业、事业单位优先吸纳符合条件的受灾群众就业。"
     methods := [.literal, .systematic]
     conclusion := "各级人民政府及有关部门应当做好受灾群众的就业工作，鼓励企业、事业单位优先吸纳符合条件的受灾群众就业"
     scopeNote := "第73条第2款为羁束义务与倡导性授权分列：以各级人民政府及有关部门做好受灾群众的就业工作为门控，锁定该羁束义务；「鼓励企业、事业单位优先吸纳符合条件的受灾群众就业」为国家鼓励性表述，不升格为企业事业单位的羁束义务，不臆造吸纳比例、补贴或资格条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级人民政府及有关部门应当做好受灾群众的就业工作", "鼓励企业、事业单位优先吸纳符合条件的受灾群众就业（倡导性）"] },
   fun governmentEmploymentWork priorityEmploymentEncouragement employmentDuty => if (governmentEmploymentWork).and (priorityEmploymentEncouragement) = .established then employmentDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对地震灾后恢复重建中需要办理行政审批手续的事项，有审批权的人民政府及有关部门应当按照方便群众、简化手续、提高效率的原则，依法及时予以办理 -/
@[legal_model] def art74AdministrativeApprovalFacilitation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 74) "1"
       "对地震灾后恢复重建中需要办理行政审批手续的事项，有审批权的人民政府及有关部门应当按照方便群众、简化手续、提高效率的原则，依法及时予以办理。"
     methods := [.literal, .systematic]
     conclusion := "对地震灾后恢复重建中需要办理行政审批手续的事项，有审批权的人民政府及有关部门应当按照方便群众、简化手续、提高效率的原则，依法及时予以办理"
     scopeNote := "第74条为羁束义务：以地震灾后恢复重建中需要办理行政审批手续的事项与有审批权的人民政府及有关部门两项合取作失败关闭门控，锁定按照方便群众、简化手续、提高效率的原则依法及时予以办理的义务；许可/审批作必要条件失败关闭，「依法及时」不折算具体日数，不臆造审批结论或材料清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震灾后恢复重建中需要办理行政审批手续的事项", "有审批权的人民政府及有关部门依法及时予以办理"] },
   fun approvalMatterInReconstruction approvalAuthorityCompetence lawfulTimelyHandlingDuty => if (approvalMatterInReconstruction).and (approvalAuthorityCompetence) = .established then lawfulTimelyHandlingDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府依法加强对防震减灾规划和地震应急预案的编制与实施、地震应急避难场所的设置与管理、地震灾害紧急救援队伍的培训、防震减灾知识宣传教育和地震应急救援演练等工作的监督检查 -/
@[legal_model] def art75GovernmentSupervisionScope : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 75) "1"
       "县级以上人民政府依法加强对防震减灾规划和地震应急预案的编制与实施、地震应急避难场所的设置与管理、地震灾害紧急救援队伍的培训、防震减灾知识宣传教育和地震应急救援演练等工作的监督检查。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府依法加强对防震减灾规划和地震应急预案的编制与实施、地震应急避难场所的设置与管理、地震灾害紧急救援队伍的培训、防震减灾知识宣传教育和地震应急救援演练等工作的监督检查"
     scopeNote := "第75条第1款为监督检查羁束义务：以县级以上人民政府与防震减灾规划和地震应急预案的编制与实施、地震应急避难场所的设置与管理、地震灾害紧急救援队伍的培训、防震减灾知识宣传教育和地震应急救援演练等工作两项合取作失败关闭门控；「等」为法条明文开放列举由外部核定、不臆断穷尽，主体层级相对性按本款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府依法加强监督检查", "防震减灾规划和地震应急预案的编制与实施、地震应急避难场所的设置与管理、紧急救援队伍培训、宣传教育和应急救援演练等工作开放列举"] },
   fun countyLevelGovernment supervisionMattersOpenEnumeration supervisionDuty => if (countyLevelGovernment).and (supervisionMattersOpenEnumeration) = .established then supervisionDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府有关部门应当加强对地震应急救援、地震灾后过渡性安置和恢复重建的物资的质量安全的监督检查 -/
@[legal_model] def art75MaterialQualitySupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 75) "2"
       "县级以上人民政府有关部门应当加强对地震应急救援、地震灾后过渡性安置和恢复重建的物资的质量安全的监督检查。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府有关部门应当加强对地震应急救援、地震灾后过渡性安置和恢复重建的物资的质量安全的监督检查"
     scopeNote := "第75条第2款为监督检查羁束义务：以县级以上人民政府有关部门为门控，锁定加强对地震应急救援、地震灾后过渡性安置和恢复重建的物资的质量安全的监督检查的义务；与第1款监督事项分列、不互相推导，不臆造质量标准或检验程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府有关部门", "加强对地震应急救援、地震灾后过渡性安置和恢复重建的物资的质量安全的监督检查"] },
   fun governmentDepartments materialQualitySafetySupervisionDuty => if governmentDepartments = .established then materialQualitySafetySupervisionDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府建设、交通、铁路、水利、电力、地震等有关部门应当按照职责分工，加强对工程建设强制性标准、抗震设防要求执行情况和地震安全性评价工作的监督检查 -/
@[legal_model] def art76DepartmentalDutyDivisionSupervision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 76) "1"
       "县级以上人民政府建设、交通、铁路、水利、电力、地震等有关部门应当按照职责分工，加强对工程建设强制性标准、抗震设防要求执行情况和地震安全性评价工作的监督检查。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府建设、交通、铁路、水利、电力、地震等有关部门应当按照职责分工，加强对工程建设强制性标准、抗震设防要求执行情况和地震安全性评价工作的监督检查"
     scopeNote := "第76条为监督检查羁束义务：以县级以上人民政府建设、交通、铁路、水利、电力、地震等有关部门与按照职责分工两项合取作失败关闭门控，锁定加强对工程建设强制性标准、抗震设防要求执行情况和地震安全性评价工作的监督检查的义务；「等」为法条明文开放列举由外部核定，职责分工相对性按本条限定，不臆造部门清单或检查频次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府建设、交通、铁路、水利、电力、地震等有关部门", "按照职责分工加强对工程建设强制性标准、抗震设防要求执行情况和地震安全性评价工作的监督检查"] },
   fun competentDepartments withinRespectiveDuties standardsAndEvaluationSupervisionDuty => if (competentDepartments).and (withinRespectiveDuties) = .established then standardsAndEvaluationSupervisionDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 禁止侵占、截留、挪用地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资 -/
@[legal_model] def art77MisappropriationProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 77) "1"
       "禁止侵占、截留、挪用地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资。"
     methods := [.literal, .systematic]
     conclusion := "禁止侵占、截留、挪用地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资"
     scopeNote := "第77条第1款为禁止规范：以地震应急救援、地震灾后过渡性安置和恢复重建的资金物资与侵占、截留、挪用的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，禁止与排除性定义不以 .not 倒置含义，不出现「无禁止事实反而禁止成立」的语义倒置；不据此推断具体罚则或处分档次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资", "禁止侵占、截留、挪用上述资金、物资的被禁止事实与相应禁止成立"] },
   fun quakeReliefFundsOrMaterials misappropriationFact prohibitionEstablished => if (quakeReliefFundsOrMaterials).and (misappropriationFact) = .established then prohibitionEstablished else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府有关部门对地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资以及社会捐赠款物的使用情况，依法加强管理和监督，予以公布，并对资金、物资的筹集、分配、拨付、使用情况登记造册，建立健全档案 -/
@[legal_model] def art77FundsManagementAndDisclosure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 77) "2"
       "县级以上人民政府有关部门对地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资以及社会捐赠款物的使用情况，依法加强管理和监督，予以公布，并对资金、物资的筹集、分配、拨付、使用情况登记造册，建立健全档案。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府有关部门对地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资以及社会捐赠款物的使用情况，依法加强管理和监督，予以公布，并对资金、物资的筹集、分配、拨付、使用情况登记造册，建立健全档案"
     scopeNote := "第77条第2款为羁束义务：以县级以上人民政府有关部门对地震应急救援、地震灾后过渡性安置和恢复重建的资金物资以及社会捐赠款物的使用情况为门控，锁定依法加强管理和监督、予以公布、对资金物资的筹集分配拨付使用情况登记造册并建立健全档案的义务；与第1款禁止规范分列，不臆造公布频次或档案格式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["资金、物资以及社会捐赠款物的使用情况", "依法加强管理和监督、予以公布、登记造册并建立健全档案"] },
   fun fundsAndDonationsUsage managementDisclosureAndRecordsDuty => if fundsAndDonationsUsage = .established then managementDisclosureAndRecordsDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 地震灾区的地方人民政府应当定期公布地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资以及社会捐赠款物的来源、数量、发放和使用情况，接受社会监督 -/
@[legal_model] def art78PeriodicDisclosure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 78) "1"
       "地震灾区的地方人民政府应当定期公布地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资以及社会捐赠款物的来源、数量、发放和使用情况，接受社会监督。"
     methods := [.literal, .systematic]
     conclusion := "地震灾区的地方人民政府应当定期公布地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资以及社会捐赠款物的来源、数量、发放和使用情况，接受社会监督"
     scopeNote := "第78条为羁束义务：以地震灾区的地方人民政府为门控，锁定定期公布地震应急救援、地震灾后过渡性安置和恢复重建的资金物资以及社会捐赠款物的来源、数量、发放和使用情况并接受社会监督的义务；「定期」为法条明文公历期间措辞、衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不臆造具体周期天数或公布格式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["地震灾区的地方人民政府", "定期公布资金、物资以及社会捐赠款物的来源、数量、发放和使用情况，接受社会监督"] },
   fun quakeAreaLocalGovernment periodicDisclosureDuty => if quakeAreaLocalGovernment = .established then periodicDisclosureDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 审计机关应当加强对地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资的筹集、分配、拨付、使用的审计，并及时公布审计结果 -/
@[legal_model] def art79AuditAndResultPublication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 79) "1"
       "审计机关应当加强对地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资的筹集、分配、拨付、使用的审计，并及时公布审计结果。"
     methods := [.literal, .systematic]
     conclusion := "审计机关应当加强对地震应急救援、地震灾后过渡性安置和恢复重建的资金、物资的筹集、分配、拨付、使用的审计，并及时公布审计结果"
     scopeNote := "第79条为羁束义务：以审计机关与地震应急救援、地震灾后过渡性安置和恢复重建的资金物资的筹集、分配、拨付、使用两项合取作失败关闭门控，锁定加强审计并及时公布审计结果的义务；「及时」为法条明文期限措辞，不折算具体日数，主体相对性按本条限定、不与第80条监察机关混淆。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["审计机关", "加强对资金、物资的筹集、分配、拨付、使用的审计并及时公布审计结果"] },
   fun auditAuthority fundsAuditScope auditAndPublicationDuty => if (auditAuthority).and (fundsAuditScope) = .established then auditAndPublicationDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 监察机关应当加强对参与防震减灾工作的国家行政机关和法律、法规授权的具有管理公共事务职能的组织及其工作人员的监察 -/
@[legal_model] def art80SupervisoryOrgansMonitoring : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 80) "1"
       "监察机关应当加强对参与防震减灾工作的国家行政机关和法律、法规授权的具有管理公共事务职能的组织及其工作人员的监察。"
     methods := [.literal, .systematic]
     conclusion := "监察机关应当加强对参与防震减灾工作的国家行政机关和法律、法规授权的具有管理公共事务职能的组织及其工作人员的监察"
     scopeNote := "第80条为羁束义务：以监察机关与参与防震减灾工作的国家行政机关和法律、法规授权的具有管理公共事务职能的组织及其工作人员两项合取作失败关闭门控，锁定加强监察的义务；与第79条审计监督分列、术语相对性按本条限定，不臆造监察措施或处分档次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["监察机关", "参与防震减灾工作的国家行政机关和法律、法规授权的具有管理公共事务职能的组织及其工作人员"] },
   fun supervisoryOrgan participatingOrgansAndStaff monitoringDuty => if (supervisoryOrgan).and (participatingOrgansAndStaff) = .established then monitoringDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 任何单位和个人对防震减灾活动中的违法行为，有权进行举报 -/
@[legal_model] def art81ReportingRight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 81) "1"
       "任何单位和个人对防震减灾活动中的违法行为，有权进行举报。"
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人对防震减灾活动中的违法行为，有权进行举报"
     scopeNote := "第81条第1款为权利规范：以任何单位和个人与防震减灾活动中的违法行为两项合取作失败关闭门控，锁定有权进行举报的防御性权利；权利不编码为义务、不升格为举报奖励或受理结论，主体相对性按本款限定，不臆造举报形式或受理期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["任何单位和个人", "对防震减灾活动中的违法行为有权进行举报"] },
   fun anyUnitOrIndividual illegalActInQuakeWork rightToReport => if (anyUnitOrIndividual).and (illegalActInQuakeWork) = .established then rightToReport else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 接到举报的人民政府或者有关部门应当进行调查，依法处理，并为举报人保密 -/
@[legal_model] def art81ReportHandlingAndConfidentiality : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 81) "2"
       "接到举报的人民政府或者有关部门应当进行调查，依法处理，并为举报人保密。"
     methods := [.literal, .systematic]
     conclusion := "接到举报的人民政府或者有关部门应当进行调查，依法处理，并为举报人保密"
     scopeNote := "第81条第2款为羁束义务：以接到举报的人民政府或者有关部门为门控，锁定进行调查、依法处理并为举报人保密的义务；与第1款举报权分列、不把举报权编码为举报义务，「依法处理」的处理结论由外部核定，不臆造调查程序或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["接到举报的人民政府或者有关部门", "进行调查，依法处理，并为举报人保密"] },
   fun reportReceived investigationAndConfidentialityDuty => if reportReceived = .established then investigationAndConfidentialityDuty else .undetermined⟩

-- anti-false-negative-ok: 本条以法定失职情形的择一触发与主体必要条作失败关闭门控，锁定依法给予处分的法定基础，并非把罚则定量阈值全盘外包；处分种类、档次与「其他未依照本法规定履行职责的行为」的开放兜底属法条明文转致与开放概念，由外部事实与配套规范核定，不臆造处分级别、金额或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核。
/-- 不依法作出行政许可或者办理批准文件的，发现违法行为或者接到对违法行为的举报后不予查处的，或者有其他未依照本法规定履行职责的行为的，对直接负责的主管人员和其他直接责任人员，依法给予处分 -/
@[legal_model] def art82FailureToPerformDutySanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 82) "1"
       "不依法作出行政许可或者办理批准文件的，发现违法行为或者接到对违法行为的举报后不予查处的，或者有其他未依照本法规定履行职责的行为的，对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "不依法作出行政许可或者办理批准文件的，发现违法行为或者接到对违法行为的举报后不予查处的，或者有其他未依照本法规定履行职责的行为的，对直接负责的主管人员和其他直接责任人员，依法给予处分"
     scopeNote := "第82条为法律责任规范：以国务院地震工作主管部门、县级以上地方人民政府负责管理地震工作的部门或者机构以及其他依照本法规定行使监督管理权的部门为必要条，与不依法作出行政许可或者办理批准文件、发现违法行为或者接到举报后不予查处、或者有其他未依照本法规定履行职责的行为三类失职情形的择一析取作失败关闭门控，锁定对直接负责的主管人员和其他直接责任人员依法给予处分的法定基础；「或者」为法条明文择一、析取由 established 主导，处分种类与档次由外部核定，不臆造处分级别或金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依法行使监督管理权的部门及其直接负责的主管人员和其他直接责任人员", "不依法作出行政许可或者办理批准文件、发现违法行为或者接到举报后不予查处、或者有其他未依法履行职责的行为"] },
   fun competentSupervisionAuthority failureToLicenseOrApprove failureToInvestigateReport disciplinarySanctionBasis => if (competentSupervisionAuthority).and ((failureToLicenseOrApprove).or (failureToInvestigateReport)) = .established then disciplinarySanctionBasis else .undetermined⟩

-- anti-false-negative-ok: 本条以法定违法构成与责任人员确定分别作两个独立分量的失败关闭门控，锁定责令改正、补救措施与依法给予处分各自的法定基础，并非把罚则定量阈值全盘外包；处分档次、补救措施内容与「国家有关标准」转致由外部事实与配套规范核定，不臆造金额或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核。
/-- 未按照法律、法规和国家有关标准进行地震监测台网建设的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令改正，采取相应的补救措施；对直接负责的主管人员和其他直接责任人员，依法给予处分 -/
@[legal_model] def art83NoncompliantNetworkConstructionSanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 83) "1"
       "未按照法律、法规和国家有关标准进行地震监测台网建设的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令改正，采取相应的补救措施；对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "未按照法律、法规和国家有关标准进行地震监测台网建设的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令改正，采取相应的补救措施；对直接负责的主管人员和其他直接责任人员，依法给予处分"
     scopeNote := "第83条为法律责任规范并采用二分量逐分量锁死：第一分量以未按照法律、法规和国家有关标准进行地震监测台网建设为必要条，锁定责令改正、采取相应补救措施的法定基础；第二分量另以直接负责的主管人员和其他直接责任人员已确定为附加必要条，独立锁定依法给予处分的法定基础，两分量不相互推导、不越级；「法律、法规和国家有关标准」为法条明文转致由外部核定，不臆造标准清单、补救方式或处分档次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["未按照法律、法规和国家有关标准进行地震监测台网建设", "责令改正、采取相应的补救措施与对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun networkConstructionNoncompliance responsiblePersonIdentified correctionOrderAndRemedyBasis responsiblePersonSanctionBasis => (if networkConstructionNoncompliance = .established then correctionOrderAndRemedyBasis else .undetermined, if (networkConstructionNoncompliance).and (responsiblePersonIdentified) = .established then responsiblePersonSanctionBasis else .undetermined)⟩

-- anti-false-negative-ok: 本条以违反本法规定与造成损失分别作两个独立分量的失败关闭门控，锁定责令停止、恢复原状或补救与依法赔偿各自的法定基础，并非把罚则定量阈值全盘外包；三项违法行为列举、补救措施内容与赔偿数额属法条明文开放列举与外部核定事实，由外部事实与配套规范核定，不臆造金额或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核。
/-- 违反本法规定，有下列行为之一的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令停止违法行为，恢复原状或者采取其他补救措施；造成损失的，依法承担赔偿责任 -/
@[legal_model] def art84CessationRestitutionAndCompensation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 84) "1"
       "违反本法规定，有下列行为之一的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令停止违法行为，恢复原状或者采取其他补救措施；造成损失的，依法承担赔偿责任："
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，有下列行为之一的，由国务院地震工作主管部门或者县级以上地方人民政府负责管理地震工作的部门或者机构责令停止违法行为，恢复原状或者采取其他补救措施；造成损失的，依法承担赔偿责任"
     scopeNote := "第84条第1款为法律责任规范并采用二分量逐分量锁死：第一分量以违反本法规定为必要条，锁定责令停止违法行为、恢复原状或者采取其他补救措施的法定基础；第二分量另以造成损失为附加必要条，独立锁定依法承担赔偿责任的法定基础，损失未获确证（未定或明确否定）时第二分量返回未定、不越级；镜像引文止于引导句「有下列行为之一的……依法承担赔偿责任：」，三项违法行为列举只在 externalFacts 与双语映射披露、不虚构镜像不存在的引文字句，也不把列举建成有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["违反本法规定且有下列行为之一", "责令停止违法行为、恢复原状或者采取其他补救措施；造成损失的，依法承担赔偿责任"] },
   fun violationOfThisLaw lossCaused cessationAndRestitutionOrderBasis lossCompensationBasis => (if violationOfThisLaw = .established then cessationAndRestitutionOrderBasis else .undetermined, if (violationOfThisLaw).and (lossCaused) = .established then lossCompensationBasis else .undetermined)⟩

-- anti-false-negative-ok: 本条以单位与个人两类主体的法定情节严重情形择一析取作失败关闭门控，锁定法定罚款档次与治安管理处罚转致的法定基础，并非把罚则定量阈值全盘外包；二万元以上二十万元以下与二千元以下的具体金额、倍数与「情节严重」认定标准属法条明文数值与开放概念，按 docs/tooling/anti-false-negative.md 以具体理由透明豁免并由外部事实与配套规范核定，不硬编码金额数值、不臆造情节认定清单，期限数值衔接 CnLaw.Kernel.TimePeriod 公历期间内核。
/-- 单位有前款所列违法行为，情节严重的，处二万元以上二十万元以下的罚款；个人有前款所列违法行为，情节严重的，处二千元以下的罚款。构成违反治安管理行为的，由公安机关依法给予处罚 -/
@[legal_model] def art84AggravatedFineGrades : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_033", "2009-05-01"⟩ (.ordinary 84) "2"
       "单位有前款所列违法行为，情节严重的，处二万元以上二十万元以下的罚款；个人有前款所列违法行为，情节严重的，处二千元以下的罚款。构成违反治安管理行为的，由公安机关依法给予处罚。"
     methods := [.literal, .systematic]
     conclusion := "单位有前款所列违法行为，情节严重的，处二万元以上二十万元以下的罚款；个人有前款所列违法行为，情节严重的，处二千元以下的罚款。构成违反治安管理行为的，由公安机关依法给予处罚"
     scopeNote := "第84条第2款为法律责任规范：以单位有前款所列违法行为且情节严重与个人有前款所列违法行为且情节严重两类主体的择一析取作失败关闭门控，锁定法定罚款档次与构成违反治安管理行为时由公安机关依法给予处罚的法定基础；「或者」式择一由 established 主导，「情节严重」为法条明文开放概念由外部核定，二万元以上二十万元以下与二千元以下罚款档次以及治安管理处罚转致由外部事实与配套规范核定、不硬编码金额数值或臆断情节认定标准。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["单位有前款所列违法行为且情节严重与个人有前款所列违法行为且情节严重", "二万元以上二十万元以下与二千元以下的罚款档次及构成违反治安管理行为时由公安机关依法给予处罚"] },
   fun unitAggravatedViolation individualAggravatedViolation statutoryFineGradeBasis => if (unitAggravatedViolation).or (individualAggravatedViolation) = .established then statutoryFineGradeBasis else .undetermined⟩

theorem art67_reconstruction_planning_basis_states :
    art67ReconstructionPlanningBasis.expected .established .established .established = .established ∧
    art67ReconstructionPlanningBasis.expected .established .established .negated = .negated ∧
    art67ReconstructionPlanningBasis.expected .established .established .undetermined = .undetermined := by decide

theorem art67_reconstruction_planning_basis_established_iff (planningBasisEstablished : FactStatus) (arrangementScopeOpenEnumeration : FactStatus) (planningArrangementDuty : FactStatus) :
    art67ReconstructionPlanningBasis.expected planningBasisEstablished arrangementScopeOpenEnumeration planningArrangementDuty = .established ↔ ((planningBasisEstablished = .established ∧ arrangementScopeOpenEnumeration = .established) ∧ planningArrangementDuty = .established) := by
  cases planningBasisEstablished <;> cases arrangementScopeOpenEnumeration <;> cases planningArrangementDuty <;> decide

theorem art67_reconstruction_planning_basis_negated_iff (planningBasisEstablished : FactStatus) (arrangementScopeOpenEnumeration : FactStatus) (planningArrangementDuty : FactStatus) :
    art67ReconstructionPlanningBasis.expected planningBasisEstablished arrangementScopeOpenEnumeration planningArrangementDuty = .negated ↔ ((planningBasisEstablished = .established ∧ arrangementScopeOpenEnumeration = .established) ∧ planningArrangementDuty = .negated) := by
  cases planningBasisEstablished <;> cases arrangementScopeOpenEnumeration <;> cases planningArrangementDuty <;> decide

theorem art67_reconstruction_planning_basis_gate_undetermined_witness :
    art67ReconstructionPlanningBasis.expected .established .undetermined .established = .undetermined ∧
    art67ReconstructionPlanningBasis.expected .undetermined .established .established = .undetermined ∧
    art67ReconstructionPlanningBasis.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art67_reconstruction_planning_basis_provision_article : art67ReconstructionPlanningBasis.provision.article = .ordinary 67 := by decide

theorem art67_relocation_site_selection_states :
    art67RelocationSiteSelection.expected .established .established .established = .established ∧
    art67RelocationSiteSelection.expected .established .established .negated = .negated ∧
    art67RelocationSiteSelection.expected .established .established .undetermined = .undetermined := by decide

theorem art67_relocation_site_selection_established_iff (relocationOrReconstructionSite : FactStatus) (conformsToPlanAndSeismicRequirements : FactStatus) (avoidanceDuty : FactStatus) :
    art67RelocationSiteSelection.expected relocationOrReconstructionSite conformsToPlanAndSeismicRequirements avoidanceDuty = .established ↔ ((relocationOrReconstructionSite = .established ∧ conformsToPlanAndSeismicRequirements = .established) ∧ avoidanceDuty = .established) := by
  cases relocationOrReconstructionSite <;> cases conformsToPlanAndSeismicRequirements <;> cases avoidanceDuty <;> decide

theorem art67_relocation_site_selection_negated_iff (relocationOrReconstructionSite : FactStatus) (conformsToPlanAndSeismicRequirements : FactStatus) (avoidanceDuty : FactStatus) :
    art67RelocationSiteSelection.expected relocationOrReconstructionSite conformsToPlanAndSeismicRequirements avoidanceDuty = .negated ↔ ((relocationOrReconstructionSite = .established ∧ conformsToPlanAndSeismicRequirements = .established) ∧ avoidanceDuty = .negated) := by
  cases relocationOrReconstructionSite <;> cases conformsToPlanAndSeismicRequirements <;> cases avoidanceDuty <;> decide

theorem art67_relocation_site_selection_gate_undetermined_witness :
    art67RelocationSiteSelection.expected .established .undetermined .established = .undetermined ∧
    art67RelocationSiteSelection.expected .undetermined .established .established = .undetermined ∧
    art67RelocationSiteSelection.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art67_relocation_site_selection_provision_article : art67RelocationSiteSelection.provision.article = .ordinary 67 := by decide

theorem art68_phased_implementation_states :
    art68PhasedImplementation.expected .established .established = .established ∧
    art68PhasedImplementation.expected .established .negated = .negated ∧
    art68PhasedImplementation.expected .established .undetermined = .undetermined := by decide

theorem art68_phased_implementation_established_iff (basedOnPlanAndDevelopmentLevel : FactStatus) (phasedImplementationDuty : FactStatus) :
    art68PhasedImplementation.expected basedOnPlanAndDevelopmentLevel phasedImplementationDuty = .established ↔ (basedOnPlanAndDevelopmentLevel = .established ∧ phasedImplementationDuty = .established) := by
  cases basedOnPlanAndDevelopmentLevel <;> cases phasedImplementationDuty <;> decide

theorem art68_phased_implementation_negated_iff (basedOnPlanAndDevelopmentLevel : FactStatus) (phasedImplementationDuty : FactStatus) :
    art68PhasedImplementation.expected basedOnPlanAndDevelopmentLevel phasedImplementationDuty = .negated ↔ (basedOnPlanAndDevelopmentLevel = .established ∧ phasedImplementationDuty = .negated) := by
  cases basedOnPlanAndDevelopmentLevel <;> cases phasedImplementationDuty <;> decide

theorem art68_phased_implementation_gate_undetermined_witness :
    art68PhasedImplementation.expected .undetermined .established = .undetermined := by decide

theorem art68_phased_implementation_provision_article : art68PhasedImplementation.provision.article = .ordinary 68 := by decide

theorem art69_cleanup_protection_plan_states :
    art69CleanupProtectionPlan.expected .established .established = .established ∧
    art69CleanupProtectionPlan.expected .established .negated = .negated ∧
    art69CleanupProtectionPlan.expected .established .undetermined = .undetermined := by decide

theorem art69_cleanup_protection_plan_established_iff (lossAssessmentResult : FactStatus) (protectionPlanDuty : FactStatus) :
    art69CleanupProtectionPlan.expected lossAssessmentResult protectionPlanDuty = .established ↔ (lossAssessmentResult = .established ∧ protectionPlanDuty = .established) := by
  cases lossAssessmentResult <;> cases protectionPlanDuty <;> decide

theorem art69_cleanup_protection_plan_negated_iff (lossAssessmentResult : FactStatus) (protectionPlanDuty : FactStatus) :
    art69CleanupProtectionPlan.expected lossAssessmentResult protectionPlanDuty = .negated ↔ (lossAssessmentResult = .established ∧ protectionPlanDuty = .negated) := by
  cases lossAssessmentResult <;> cases protectionPlanDuty <;> decide

theorem art69_cleanup_protection_plan_gate_undetermined_witness :
    art69CleanupProtectionPlan.expected .undetermined .established = .undetermined := by decide

theorem art69_cleanup_protection_plan_provision_article : art69CleanupProtectionPlan.provision.article = .ordinary 69 := by decide

theorem art69_site_cleanup_procedure_states :
    art69SiteCleanupProcedure.expected .established .established = .established ∧
    art69SiteCleanupProcedure.expected .established .negated = .negated ∧
    art69SiteCleanupProcedure.expected .established .undetermined = .undetermined := by decide

theorem art69_site_cleanup_procedure_established_iff (accordingToPlanAndLaw : FactStatus) (hazardousMaterialHandlingProcedure : FactStatus) :
    art69SiteCleanupProcedure.expected accordingToPlanAndLaw hazardousMaterialHandlingProcedure = .established ↔ (accordingToPlanAndLaw = .established ∧ hazardousMaterialHandlingProcedure = .established) := by
  cases accordingToPlanAndLaw <;> cases hazardousMaterialHandlingProcedure <;> decide

theorem art69_site_cleanup_procedure_negated_iff (accordingToPlanAndLaw : FactStatus) (hazardousMaterialHandlingProcedure : FactStatus) :
    art69SiteCleanupProcedure.expected accordingToPlanAndLaw hazardousMaterialHandlingProcedure = .negated ↔ (accordingToPlanAndLaw = .established ∧ hazardousMaterialHandlingProcedure = .negated) := by
  cases accordingToPlanAndLaw <;> cases hazardousMaterialHandlingProcedure <;> decide

theorem art69_site_cleanup_procedure_gate_undetermined_witness :
    art69SiteCleanupProcedure.expected .undetermined .established = .undetermined := by decide

theorem art69_site_cleanup_procedure_provision_article : art69SiteCleanupProcedure.provision.article = .ordinary 69 := by decide

theorem art70_coordinated_infrastructure_arrangement_states :
    art70CoordinatedInfrastructureArrangement.expected .established .established .established = .established ∧
    art70CoordinatedInfrastructureArrangement.expected .established .established .negated = .negated ∧
    art70CoordinatedInfrastructureArrangement.expected .established .established .undetermined = .undetermined := by decide

theorem art70_coordinated_infrastructure_arrangement_established_iff (reconstructionUndertaking : FactStatus) (infrastructureOpenEnumeration : FactStatus) (coordinatedArrangementDuty : FactStatus) :
    art70CoordinatedInfrastructureArrangement.expected reconstructionUndertaking infrastructureOpenEnumeration coordinatedArrangementDuty = .established ↔ ((reconstructionUndertaking = .established ∧ infrastructureOpenEnumeration = .established) ∧ coordinatedArrangementDuty = .established) := by
  cases reconstructionUndertaking <;> cases infrastructureOpenEnumeration <;> cases coordinatedArrangementDuty <;> decide

theorem art70_coordinated_infrastructure_arrangement_negated_iff (reconstructionUndertaking : FactStatus) (infrastructureOpenEnumeration : FactStatus) (coordinatedArrangementDuty : FactStatus) :
    art70CoordinatedInfrastructureArrangement.expected reconstructionUndertaking infrastructureOpenEnumeration coordinatedArrangementDuty = .negated ↔ ((reconstructionUndertaking = .established ∧ infrastructureOpenEnumeration = .established) ∧ coordinatedArrangementDuty = .negated) := by
  cases reconstructionUndertaking <;> cases infrastructureOpenEnumeration <;> cases coordinatedArrangementDuty <;> decide

theorem art70_coordinated_infrastructure_arrangement_gate_undetermined_witness :
    art70CoordinatedInfrastructureArrangement.expected .established .undetermined .established = .undetermined ∧
    art70CoordinatedInfrastructureArrangement.expected .undetermined .established .established = .undetermined ∧
    art70CoordinatedInfrastructureArrangement.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art70_coordinated_infrastructure_arrangement_provision_article : art70CoordinatedInfrastructureArrangement.provision.article = .ordinary 70 := by decide

theorem art70_village_reconstruction_principles_states :
    art70VillageReconstructionPrinciples.expected .established .established .established = .established ∧
    art70VillageReconstructionPrinciples.expected .established .established .negated = .negated ∧
    art70VillageReconstructionPrinciples.expected .established .established .undetermined = .undetermined := by decide

theorem art70_village_reconstruction_principles_established_iff (villageReconstruction : FactStatus) (villagersWillingnessAndSelfBuild : FactStatus) (villageReconstructionDuty : FactStatus) :
    art70VillageReconstructionPrinciples.expected villageReconstruction villagersWillingnessAndSelfBuild villageReconstructionDuty = .established ↔ ((villageReconstruction = .established ∧ villagersWillingnessAndSelfBuild = .established) ∧ villageReconstructionDuty = .established) := by
  cases villageReconstruction <;> cases villagersWillingnessAndSelfBuild <;> cases villageReconstructionDuty <;> decide

theorem art70_village_reconstruction_principles_negated_iff (villageReconstruction : FactStatus) (villagersWillingnessAndSelfBuild : FactStatus) (villageReconstructionDuty : FactStatus) :
    art70VillageReconstructionPrinciples.expected villageReconstruction villagersWillingnessAndSelfBuild villageReconstructionDuty = .negated ↔ ((villageReconstruction = .established ∧ villagersWillingnessAndSelfBuild = .established) ∧ villageReconstructionDuty = .negated) := by
  cases villageReconstruction <;> cases villagersWillingnessAndSelfBuild <;> cases villageReconstructionDuty <;> decide

theorem art70_village_reconstruction_principles_gate_undetermined_witness :
    art70VillageReconstructionPrinciples.expected .undetermined .established .established = .undetermined ∧
    art70VillageReconstructionPrinciples.expected .established .undetermined .established = .undetermined ∧
    art70VillageReconstructionPrinciples.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art70_village_reconstruction_principles_provision_article : art70VillageReconstructionPrinciples.provision.article = .ordinary 70 := by decide

theorem art70_ethnic_area_willingness_states :
    art70EthnicAreaWillingness.expected .established .established = .established ∧
    art70EthnicAreaWillingness.expected .established .negated = .negated ∧
    art70EthnicAreaWillingness.expected .established .undetermined = .undetermined := by decide

theorem art70_ethnic_area_willingness_established_iff (ethnicMinorityAreaReconstruction : FactStatus) (respectLocalWillingnessDuty : FactStatus) :
    art70EthnicAreaWillingness.expected ethnicMinorityAreaReconstruction respectLocalWillingnessDuty = .established ↔ (ethnicMinorityAreaReconstruction = .established ∧ respectLocalWillingnessDuty = .established) := by
  cases ethnicMinorityAreaReconstruction <;> cases respectLocalWillingnessDuty <;> decide

theorem art70_ethnic_area_willingness_negated_iff (ethnicMinorityAreaReconstruction : FactStatus) (respectLocalWillingnessDuty : FactStatus) :
    art70EthnicAreaWillingness.expected ethnicMinorityAreaReconstruction respectLocalWillingnessDuty = .negated ↔ (ethnicMinorityAreaReconstruction = .established ∧ respectLocalWillingnessDuty = .negated) := by
  cases ethnicMinorityAreaReconstruction <;> cases respectLocalWillingnessDuty <;> decide

theorem art70_ethnic_area_willingness_gate_undetermined_witness :
    art70EthnicAreaWillingness.expected .undetermined .established = .undetermined := by decide

theorem art70_ethnic_area_willingness_provision_article : art70EthnicAreaWillingness.provision.article = .ordinary 70 := by decide

theorem art71_archive_rescue_and_restoration_states :
    art71ArchiveRescueAndRestoration.expected .established .established .established = .established ∧
    art71ArchiveRescueAndRestoration.expected .established .established .negated = .negated ∧
    art71ArchiveRescueAndRestoration.expected .established .established .undetermined = .undetermined := by decide

theorem art71_archive_rescue_and_restoration_established_iff (quakeAreaArchiveWork : FactStatus) (archivalLossOrDamage : FactStatus) (rescueAndRestoreDuty : FactStatus) :
    art71ArchiveRescueAndRestoration.expected quakeAreaArchiveWork archivalLossOrDamage rescueAndRestoreDuty = .established ↔ ((quakeAreaArchiveWork = .established ∧ archivalLossOrDamage = .established) ∧ rescueAndRestoreDuty = .established) := by
  cases quakeAreaArchiveWork <;> cases archivalLossOrDamage <;> cases rescueAndRestoreDuty <;> decide

theorem art71_archive_rescue_and_restoration_negated_iff (quakeAreaArchiveWork : FactStatus) (archivalLossOrDamage : FactStatus) (rescueAndRestoreDuty : FactStatus) :
    art71ArchiveRescueAndRestoration.expected quakeAreaArchiveWork archivalLossOrDamage rescueAndRestoreDuty = .negated ↔ ((quakeAreaArchiveWork = .established ∧ archivalLossOrDamage = .established) ∧ rescueAndRestoreDuty = .negated) := by
  cases quakeAreaArchiveWork <;> cases archivalLossOrDamage <;> cases rescueAndRestoreDuty <;> decide

theorem art71_archive_rescue_and_restoration_gate_undetermined_witness :
    art71ArchiveRescueAndRestoration.expected .established .undetermined .established = .undetermined ∧
    art71ArchiveRescueAndRestoration.expected .undetermined .established .established = .undetermined ∧
    art71ArchiveRescueAndRestoration.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art71_archive_rescue_and_restoration_provision_article : art71ArchiveRescueAndRestoration.provision.article = .ordinary 71 := by decide

theorem art72_production_self_rescue_states :
    art72ProductionSelfRescue.expected .established .established = .established ∧
    art72ProductionSelfRescue.expected .established .negated = .negated ∧
    art72ProductionSelfRescue.expected .established .undetermined = .undetermined := by decide

theorem art72_production_self_rescue_established_iff (quakeAreaLocalGovernments : FactStatus) (organizeProductionSelfRescueDuty : FactStatus) :
    art72ProductionSelfRescue.expected quakeAreaLocalGovernments organizeProductionSelfRescueDuty = .established ↔ (quakeAreaLocalGovernments = .established ∧ organizeProductionSelfRescueDuty = .established) := by
  cases quakeAreaLocalGovernments <;> cases organizeProductionSelfRescueDuty <;> decide

theorem art72_production_self_rescue_negated_iff (quakeAreaLocalGovernments : FactStatus) (organizeProductionSelfRescueDuty : FactStatus) :
    art72ProductionSelfRescue.expected quakeAreaLocalGovernments organizeProductionSelfRescueDuty = .negated ↔ (quakeAreaLocalGovernments = .established ∧ organizeProductionSelfRescueDuty = .negated) := by
  cases quakeAreaLocalGovernments <;> cases organizeProductionSelfRescueDuty <;> decide

theorem art72_production_self_rescue_gate_undetermined_witness :
    art72ProductionSelfRescue.expected .undetermined .established = .undetermined := by decide

theorem art72_production_self_rescue_provision_article : art72ProductionSelfRescue.provision.article = .ordinary 72 := by decide

theorem art72_state_support_measures_states :
    art72StateSupportMeasures.expected .established .established = .established ∧
    art72StateSupportMeasures.expected .established .negated = .negated ∧
    art72StateSupportMeasures.expected .established .undetermined = .undetermined := by decide

theorem art72_state_support_measures_established_iff (reconstructionSupportScope : FactStatus) (fiscalTaxFinancialSupportDuty : FactStatus) :
    art72StateSupportMeasures.expected reconstructionSupportScope fiscalTaxFinancialSupportDuty = .established ↔ (reconstructionSupportScope = .established ∧ fiscalTaxFinancialSupportDuty = .established) := by
  cases reconstructionSupportScope <;> cases fiscalTaxFinancialSupportDuty <;> decide

theorem art72_state_support_measures_negated_iff (reconstructionSupportScope : FactStatus) (fiscalTaxFinancialSupportDuty : FactStatus) :
    art72StateSupportMeasures.expected reconstructionSupportScope fiscalTaxFinancialSupportDuty = .negated ↔ (reconstructionSupportScope = .established ∧ fiscalTaxFinancialSupportDuty = .negated) := by
  cases reconstructionSupportScope <;> cases fiscalTaxFinancialSupportDuty <;> decide

theorem art72_state_support_measures_gate_undetermined_witness :
    art72StateSupportMeasures.expected .undetermined .established = .undetermined := by decide

theorem art72_state_support_measures_provision_article : art72StateSupportMeasures.provision.article = .ordinary 72 := by decide

theorem art73_victim_assistance_services_states :
    art73VictimAssistanceServices.expected .established .established .established = .established ∧
    art73VictimAssistanceServices.expected .established .established .negated = .negated ∧
    art73VictimAssistanceServices.expected .established .established .undetermined = .undetermined := by decide

theorem art73_victim_assistance_services_established_iff (quakeAreaLocalGovernments : FactStatus) (assistanceServiceOpenEnumeration : FactStatus) (assistanceDuty : FactStatus) :
    art73VictimAssistanceServices.expected quakeAreaLocalGovernments assistanceServiceOpenEnumeration assistanceDuty = .established ↔ ((quakeAreaLocalGovernments = .established ∧ assistanceServiceOpenEnumeration = .established) ∧ assistanceDuty = .established) := by
  cases quakeAreaLocalGovernments <;> cases assistanceServiceOpenEnumeration <;> cases assistanceDuty <;> decide

theorem art73_victim_assistance_services_negated_iff (quakeAreaLocalGovernments : FactStatus) (assistanceServiceOpenEnumeration : FactStatus) (assistanceDuty : FactStatus) :
    art73VictimAssistanceServices.expected quakeAreaLocalGovernments assistanceServiceOpenEnumeration assistanceDuty = .negated ↔ ((quakeAreaLocalGovernments = .established ∧ assistanceServiceOpenEnumeration = .established) ∧ assistanceDuty = .negated) := by
  cases quakeAreaLocalGovernments <;> cases assistanceServiceOpenEnumeration <;> cases assistanceDuty <;> decide

theorem art73_victim_assistance_services_gate_undetermined_witness :
    art73VictimAssistanceServices.expected .established .undetermined .established = .undetermined ∧
    art73VictimAssistanceServices.expected .undetermined .established .established = .undetermined ∧
    art73VictimAssistanceServices.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art73_victim_assistance_services_provision_article : art73VictimAssistanceServices.provision.article = .ordinary 73 := by decide

theorem art73_employment_support_states :
    art73EmploymentSupport.expected .established .established .established = .established ∧
    art73EmploymentSupport.expected .established .established .negated = .negated ∧
    art73EmploymentSupport.expected .established .established .undetermined = .undetermined := by decide

theorem art73_employment_support_established_iff (governmentEmploymentWork : FactStatus) (priorityEmploymentEncouragement : FactStatus) (employmentDuty : FactStatus) :
    art73EmploymentSupport.expected governmentEmploymentWork priorityEmploymentEncouragement employmentDuty = .established ↔ ((governmentEmploymentWork = .established ∧ priorityEmploymentEncouragement = .established) ∧ employmentDuty = .established) := by
  cases governmentEmploymentWork <;> cases priorityEmploymentEncouragement <;> cases employmentDuty <;> decide

theorem art73_employment_support_negated_iff (governmentEmploymentWork : FactStatus) (priorityEmploymentEncouragement : FactStatus) (employmentDuty : FactStatus) :
    art73EmploymentSupport.expected governmentEmploymentWork priorityEmploymentEncouragement employmentDuty = .negated ↔ ((governmentEmploymentWork = .established ∧ priorityEmploymentEncouragement = .established) ∧ employmentDuty = .negated) := by
  cases governmentEmploymentWork <;> cases priorityEmploymentEncouragement <;> cases employmentDuty <;> decide

theorem art73_employment_support_gate_undetermined_witness :
    art73EmploymentSupport.expected .undetermined .established .established = .undetermined ∧
    art73EmploymentSupport.expected .established .undetermined .established = .undetermined ∧
    art73EmploymentSupport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art73_employment_support_provision_article : art73EmploymentSupport.provision.article = .ordinary 73 := by decide

theorem art74_administrative_approval_facilitation_states :
    art74AdministrativeApprovalFacilitation.expected .established .established .established = .established ∧
    art74AdministrativeApprovalFacilitation.expected .established .established .negated = .negated ∧
    art74AdministrativeApprovalFacilitation.expected .established .established .undetermined = .undetermined := by decide

theorem art74_administrative_approval_facilitation_established_iff (approvalMatterInReconstruction : FactStatus) (approvalAuthorityCompetence : FactStatus) (lawfulTimelyHandlingDuty : FactStatus) :
    art74AdministrativeApprovalFacilitation.expected approvalMatterInReconstruction approvalAuthorityCompetence lawfulTimelyHandlingDuty = .established ↔ ((approvalMatterInReconstruction = .established ∧ approvalAuthorityCompetence = .established) ∧ lawfulTimelyHandlingDuty = .established) := by
  cases approvalMatterInReconstruction <;> cases approvalAuthorityCompetence <;> cases lawfulTimelyHandlingDuty <;> decide

theorem art74_administrative_approval_facilitation_negated_iff (approvalMatterInReconstruction : FactStatus) (approvalAuthorityCompetence : FactStatus) (lawfulTimelyHandlingDuty : FactStatus) :
    art74AdministrativeApprovalFacilitation.expected approvalMatterInReconstruction approvalAuthorityCompetence lawfulTimelyHandlingDuty = .negated ↔ ((approvalMatterInReconstruction = .established ∧ approvalAuthorityCompetence = .established) ∧ lawfulTimelyHandlingDuty = .negated) := by
  cases approvalMatterInReconstruction <;> cases approvalAuthorityCompetence <;> cases lawfulTimelyHandlingDuty <;> decide

theorem art74_administrative_approval_facilitation_gate_undetermined_witness :
    art74AdministrativeApprovalFacilitation.expected .established .undetermined .established = .undetermined ∧
    art74AdministrativeApprovalFacilitation.expected .undetermined .established .established = .undetermined ∧
    art74AdministrativeApprovalFacilitation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art74_administrative_approval_facilitation_provision_article : art74AdministrativeApprovalFacilitation.provision.article = .ordinary 74 := by decide

theorem art75_government_supervision_scope_states :
    art75GovernmentSupervisionScope.expected .established .established .established = .established ∧
    art75GovernmentSupervisionScope.expected .established .established .negated = .negated ∧
    art75GovernmentSupervisionScope.expected .established .established .undetermined = .undetermined := by decide

theorem art75_government_supervision_scope_established_iff (countyLevelGovernment : FactStatus) (supervisionMattersOpenEnumeration : FactStatus) (supervisionDuty : FactStatus) :
    art75GovernmentSupervisionScope.expected countyLevelGovernment supervisionMattersOpenEnumeration supervisionDuty = .established ↔ ((countyLevelGovernment = .established ∧ supervisionMattersOpenEnumeration = .established) ∧ supervisionDuty = .established) := by
  cases countyLevelGovernment <;> cases supervisionMattersOpenEnumeration <;> cases supervisionDuty <;> decide

theorem art75_government_supervision_scope_negated_iff (countyLevelGovernment : FactStatus) (supervisionMattersOpenEnumeration : FactStatus) (supervisionDuty : FactStatus) :
    art75GovernmentSupervisionScope.expected countyLevelGovernment supervisionMattersOpenEnumeration supervisionDuty = .negated ↔ ((countyLevelGovernment = .established ∧ supervisionMattersOpenEnumeration = .established) ∧ supervisionDuty = .negated) := by
  cases countyLevelGovernment <;> cases supervisionMattersOpenEnumeration <;> cases supervisionDuty <;> decide

theorem art75_government_supervision_scope_gate_undetermined_witness :
    art75GovernmentSupervisionScope.expected .undetermined .established .established = .undetermined ∧
    art75GovernmentSupervisionScope.expected .established .undetermined .established = .undetermined ∧
    art75GovernmentSupervisionScope.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art75_government_supervision_scope_provision_article : art75GovernmentSupervisionScope.provision.article = .ordinary 75 := by decide

theorem art75_material_quality_supervision_states :
    art75MaterialQualitySupervision.expected .established .established = .established ∧
    art75MaterialQualitySupervision.expected .established .negated = .negated ∧
    art75MaterialQualitySupervision.expected .established .undetermined = .undetermined := by decide

theorem art75_material_quality_supervision_established_iff (governmentDepartments : FactStatus) (materialQualitySafetySupervisionDuty : FactStatus) :
    art75MaterialQualitySupervision.expected governmentDepartments materialQualitySafetySupervisionDuty = .established ↔ (governmentDepartments = .established ∧ materialQualitySafetySupervisionDuty = .established) := by
  cases governmentDepartments <;> cases materialQualitySafetySupervisionDuty <;> decide

theorem art75_material_quality_supervision_negated_iff (governmentDepartments : FactStatus) (materialQualitySafetySupervisionDuty : FactStatus) :
    art75MaterialQualitySupervision.expected governmentDepartments materialQualitySafetySupervisionDuty = .negated ↔ (governmentDepartments = .established ∧ materialQualitySafetySupervisionDuty = .negated) := by
  cases governmentDepartments <;> cases materialQualitySafetySupervisionDuty <;> decide

theorem art75_material_quality_supervision_gate_undetermined_witness :
    art75MaterialQualitySupervision.expected .undetermined .established = .undetermined := by decide

theorem art75_material_quality_supervision_provision_article : art75MaterialQualitySupervision.provision.article = .ordinary 75 := by decide

theorem art76_departmental_duty_division_supervision_states :
    art76DepartmentalDutyDivisionSupervision.expected .established .established .established = .established ∧
    art76DepartmentalDutyDivisionSupervision.expected .established .established .negated = .negated ∧
    art76DepartmentalDutyDivisionSupervision.expected .established .established .undetermined = .undetermined := by decide

theorem art76_departmental_duty_division_supervision_established_iff (competentDepartments : FactStatus) (withinRespectiveDuties : FactStatus) (standardsAndEvaluationSupervisionDuty : FactStatus) :
    art76DepartmentalDutyDivisionSupervision.expected competentDepartments withinRespectiveDuties standardsAndEvaluationSupervisionDuty = .established ↔ ((competentDepartments = .established ∧ withinRespectiveDuties = .established) ∧ standardsAndEvaluationSupervisionDuty = .established) := by
  cases competentDepartments <;> cases withinRespectiveDuties <;> cases standardsAndEvaluationSupervisionDuty <;> decide

theorem art76_departmental_duty_division_supervision_negated_iff (competentDepartments : FactStatus) (withinRespectiveDuties : FactStatus) (standardsAndEvaluationSupervisionDuty : FactStatus) :
    art76DepartmentalDutyDivisionSupervision.expected competentDepartments withinRespectiveDuties standardsAndEvaluationSupervisionDuty = .negated ↔ ((competentDepartments = .established ∧ withinRespectiveDuties = .established) ∧ standardsAndEvaluationSupervisionDuty = .negated) := by
  cases competentDepartments <;> cases withinRespectiveDuties <;> cases standardsAndEvaluationSupervisionDuty <;> decide

theorem art76_departmental_duty_division_supervision_gate_undetermined_witness :
    art76DepartmentalDutyDivisionSupervision.expected .undetermined .established .established = .undetermined ∧
    art76DepartmentalDutyDivisionSupervision.expected .established .undetermined .established = .undetermined ∧
    art76DepartmentalDutyDivisionSupervision.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art76_departmental_duty_division_supervision_provision_article : art76DepartmentalDutyDivisionSupervision.provision.article = .ordinary 76 := by decide

theorem art77_misappropriation_prohibition_states :
    art77MisappropriationProhibition.expected .established .established .established = .established ∧
    art77MisappropriationProhibition.expected .established .established .negated = .negated ∧
    art77MisappropriationProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art77_misappropriation_prohibition_established_iff (quakeReliefFundsOrMaterials : FactStatus) (misappropriationFact : FactStatus) (prohibitionEstablished : FactStatus) :
    art77MisappropriationProhibition.expected quakeReliefFundsOrMaterials misappropriationFact prohibitionEstablished = .established ↔ ((quakeReliefFundsOrMaterials = .established ∧ misappropriationFact = .established) ∧ prohibitionEstablished = .established) := by
  cases quakeReliefFundsOrMaterials <;> cases misappropriationFact <;> cases prohibitionEstablished <;> decide

theorem art77_misappropriation_prohibition_negated_iff (quakeReliefFundsOrMaterials : FactStatus) (misappropriationFact : FactStatus) (prohibitionEstablished : FactStatus) :
    art77MisappropriationProhibition.expected quakeReliefFundsOrMaterials misappropriationFact prohibitionEstablished = .negated ↔ ((quakeReliefFundsOrMaterials = .established ∧ misappropriationFact = .established) ∧ prohibitionEstablished = .negated) := by
  cases quakeReliefFundsOrMaterials <;> cases misappropriationFact <;> cases prohibitionEstablished <;> decide

theorem art77_misappropriation_prohibition_gate_undetermined_witness :
    art77MisappropriationProhibition.expected .established .undetermined .established = .undetermined ∧
    art77MisappropriationProhibition.expected .undetermined .established .established = .undetermined ∧
    art77MisappropriationProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art77_misappropriation_prohibition_provision_article : art77MisappropriationProhibition.provision.article = .ordinary 77 := by decide

theorem art77_funds_management_and_disclosure_states :
    art77FundsManagementAndDisclosure.expected .established .established = .established ∧
    art77FundsManagementAndDisclosure.expected .established .negated = .negated ∧
    art77FundsManagementAndDisclosure.expected .established .undetermined = .undetermined := by decide

theorem art77_funds_management_and_disclosure_established_iff (fundsAndDonationsUsage : FactStatus) (managementDisclosureAndRecordsDuty : FactStatus) :
    art77FundsManagementAndDisclosure.expected fundsAndDonationsUsage managementDisclosureAndRecordsDuty = .established ↔ (fundsAndDonationsUsage = .established ∧ managementDisclosureAndRecordsDuty = .established) := by
  cases fundsAndDonationsUsage <;> cases managementDisclosureAndRecordsDuty <;> decide

theorem art77_funds_management_and_disclosure_negated_iff (fundsAndDonationsUsage : FactStatus) (managementDisclosureAndRecordsDuty : FactStatus) :
    art77FundsManagementAndDisclosure.expected fundsAndDonationsUsage managementDisclosureAndRecordsDuty = .negated ↔ (fundsAndDonationsUsage = .established ∧ managementDisclosureAndRecordsDuty = .negated) := by
  cases fundsAndDonationsUsage <;> cases managementDisclosureAndRecordsDuty <;> decide

theorem art77_funds_management_and_disclosure_gate_undetermined_witness :
    art77FundsManagementAndDisclosure.expected .undetermined .established = .undetermined := by decide

theorem art77_funds_management_and_disclosure_provision_article : art77FundsManagementAndDisclosure.provision.article = .ordinary 77 := by decide

theorem art78_periodic_disclosure_states :
    art78PeriodicDisclosure.expected .established .established = .established ∧
    art78PeriodicDisclosure.expected .established .negated = .negated ∧
    art78PeriodicDisclosure.expected .established .undetermined = .undetermined := by decide

theorem art78_periodic_disclosure_established_iff (quakeAreaLocalGovernment : FactStatus) (periodicDisclosureDuty : FactStatus) :
    art78PeriodicDisclosure.expected quakeAreaLocalGovernment periodicDisclosureDuty = .established ↔ (quakeAreaLocalGovernment = .established ∧ periodicDisclosureDuty = .established) := by
  cases quakeAreaLocalGovernment <;> cases periodicDisclosureDuty <;> decide

theorem art78_periodic_disclosure_negated_iff (quakeAreaLocalGovernment : FactStatus) (periodicDisclosureDuty : FactStatus) :
    art78PeriodicDisclosure.expected quakeAreaLocalGovernment periodicDisclosureDuty = .negated ↔ (quakeAreaLocalGovernment = .established ∧ periodicDisclosureDuty = .negated) := by
  cases quakeAreaLocalGovernment <;> cases periodicDisclosureDuty <;> decide

theorem art78_periodic_disclosure_gate_undetermined_witness :
    art78PeriodicDisclosure.expected .undetermined .established = .undetermined := by decide

theorem art78_periodic_disclosure_provision_article : art78PeriodicDisclosure.provision.article = .ordinary 78 := by decide

theorem art79_audit_and_result_publication_states :
    art79AuditAndResultPublication.expected .established .established .established = .established ∧
    art79AuditAndResultPublication.expected .established .established .negated = .negated ∧
    art79AuditAndResultPublication.expected .established .established .undetermined = .undetermined := by decide

theorem art79_audit_and_result_publication_established_iff (auditAuthority : FactStatus) (fundsAuditScope : FactStatus) (auditAndPublicationDuty : FactStatus) :
    art79AuditAndResultPublication.expected auditAuthority fundsAuditScope auditAndPublicationDuty = .established ↔ ((auditAuthority = .established ∧ fundsAuditScope = .established) ∧ auditAndPublicationDuty = .established) := by
  cases auditAuthority <;> cases fundsAuditScope <;> cases auditAndPublicationDuty <;> decide

theorem art79_audit_and_result_publication_negated_iff (auditAuthority : FactStatus) (fundsAuditScope : FactStatus) (auditAndPublicationDuty : FactStatus) :
    art79AuditAndResultPublication.expected auditAuthority fundsAuditScope auditAndPublicationDuty = .negated ↔ ((auditAuthority = .established ∧ fundsAuditScope = .established) ∧ auditAndPublicationDuty = .negated) := by
  cases auditAuthority <;> cases fundsAuditScope <;> cases auditAndPublicationDuty <;> decide

theorem art79_audit_and_result_publication_gate_undetermined_witness :
    art79AuditAndResultPublication.expected .undetermined .established .established = .undetermined ∧
    art79AuditAndResultPublication.expected .established .undetermined .established = .undetermined ∧
    art79AuditAndResultPublication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art79_audit_and_result_publication_provision_article : art79AuditAndResultPublication.provision.article = .ordinary 79 := by decide

theorem art80_supervisory_organs_monitoring_states :
    art80SupervisoryOrgansMonitoring.expected .established .established .established = .established ∧
    art80SupervisoryOrgansMonitoring.expected .established .established .negated = .negated ∧
    art80SupervisoryOrgansMonitoring.expected .established .established .undetermined = .undetermined := by decide

theorem art80_supervisory_organs_monitoring_established_iff (supervisoryOrgan : FactStatus) (participatingOrgansAndStaff : FactStatus) (monitoringDuty : FactStatus) :
    art80SupervisoryOrgansMonitoring.expected supervisoryOrgan participatingOrgansAndStaff monitoringDuty = .established ↔ ((supervisoryOrgan = .established ∧ participatingOrgansAndStaff = .established) ∧ monitoringDuty = .established) := by
  cases supervisoryOrgan <;> cases participatingOrgansAndStaff <;> cases monitoringDuty <;> decide

theorem art80_supervisory_organs_monitoring_negated_iff (supervisoryOrgan : FactStatus) (participatingOrgansAndStaff : FactStatus) (monitoringDuty : FactStatus) :
    art80SupervisoryOrgansMonitoring.expected supervisoryOrgan participatingOrgansAndStaff monitoringDuty = .negated ↔ ((supervisoryOrgan = .established ∧ participatingOrgansAndStaff = .established) ∧ monitoringDuty = .negated) := by
  cases supervisoryOrgan <;> cases participatingOrgansAndStaff <;> cases monitoringDuty <;> decide

theorem art80_supervisory_organs_monitoring_gate_undetermined_witness :
    art80SupervisoryOrgansMonitoring.expected .established .undetermined .established = .undetermined ∧
    art80SupervisoryOrgansMonitoring.expected .undetermined .established .established = .undetermined ∧
    art80SupervisoryOrgansMonitoring.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art80_supervisory_organs_monitoring_provision_article : art80SupervisoryOrgansMonitoring.provision.article = .ordinary 80 := by decide

theorem art81_reporting_right_states :
    art81ReportingRight.expected .established .established .established = .established ∧
    art81ReportingRight.expected .established .established .negated = .negated ∧
    art81ReportingRight.expected .established .established .undetermined = .undetermined := by decide

theorem art81_reporting_right_established_iff (anyUnitOrIndividual : FactStatus) (illegalActInQuakeWork : FactStatus) (rightToReport : FactStatus) :
    art81ReportingRight.expected anyUnitOrIndividual illegalActInQuakeWork rightToReport = .established ↔ ((anyUnitOrIndividual = .established ∧ illegalActInQuakeWork = .established) ∧ rightToReport = .established) := by
  cases anyUnitOrIndividual <;> cases illegalActInQuakeWork <;> cases rightToReport <;> decide

theorem art81_reporting_right_negated_iff (anyUnitOrIndividual : FactStatus) (illegalActInQuakeWork : FactStatus) (rightToReport : FactStatus) :
    art81ReportingRight.expected anyUnitOrIndividual illegalActInQuakeWork rightToReport = .negated ↔ ((anyUnitOrIndividual = .established ∧ illegalActInQuakeWork = .established) ∧ rightToReport = .negated) := by
  cases anyUnitOrIndividual <;> cases illegalActInQuakeWork <;> cases rightToReport <;> decide

theorem art81_reporting_right_gate_undetermined_witness :
    art81ReportingRight.expected .undetermined .established .established = .undetermined ∧
    art81ReportingRight.expected .established .undetermined .established = .undetermined ∧
    art81ReportingRight.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art81_reporting_right_provision_article : art81ReportingRight.provision.article = .ordinary 81 := by decide

theorem art81_report_handling_and_confidentiality_states :
    art81ReportHandlingAndConfidentiality.expected .established .established = .established ∧
    art81ReportHandlingAndConfidentiality.expected .established .negated = .negated ∧
    art81ReportHandlingAndConfidentiality.expected .established .undetermined = .undetermined := by decide

theorem art81_report_handling_and_confidentiality_established_iff (reportReceived : FactStatus) (investigationAndConfidentialityDuty : FactStatus) :
    art81ReportHandlingAndConfidentiality.expected reportReceived investigationAndConfidentialityDuty = .established ↔ (reportReceived = .established ∧ investigationAndConfidentialityDuty = .established) := by
  cases reportReceived <;> cases investigationAndConfidentialityDuty <;> decide

theorem art81_report_handling_and_confidentiality_negated_iff (reportReceived : FactStatus) (investigationAndConfidentialityDuty : FactStatus) :
    art81ReportHandlingAndConfidentiality.expected reportReceived investigationAndConfidentialityDuty = .negated ↔ (reportReceived = .established ∧ investigationAndConfidentialityDuty = .negated) := by
  cases reportReceived <;> cases investigationAndConfidentialityDuty <;> decide

theorem art81_report_handling_and_confidentiality_gate_undetermined_witness :
    art81ReportHandlingAndConfidentiality.expected .undetermined .established = .undetermined := by decide

theorem art81_report_handling_and_confidentiality_provision_article : art81ReportHandlingAndConfidentiality.provision.article = .ordinary 81 := by decide

theorem art82_failure_to_perform_duty_sanction_states :
    art82FailureToPerformDutySanction.expected .established .established .established .established = .established ∧
    art82FailureToPerformDutySanction.expected .established .established .established .negated = .negated ∧
    art82FailureToPerformDutySanction.expected .established .established .established .undetermined = .undetermined := by decide

theorem art82_failure_to_perform_duty_sanction_established_iff (competentSupervisionAuthority : FactStatus) (failureToLicenseOrApprove : FactStatus) (failureToInvestigateReport : FactStatus) (disciplinarySanctionBasis : FactStatus) :
    art82FailureToPerformDutySanction.expected competentSupervisionAuthority failureToLicenseOrApprove failureToInvestigateReport disciplinarySanctionBasis = .established ↔ ((competentSupervisionAuthority = .established ∧ (failureToLicenseOrApprove = .established ∨ failureToInvestigateReport = .established)) ∧ disciplinarySanctionBasis = .established) := by
  cases competentSupervisionAuthority <;> cases failureToLicenseOrApprove <;> cases failureToInvestigateReport <;> cases disciplinarySanctionBasis <;> decide

theorem art82_failure_to_perform_duty_sanction_gate_undetermined_witness :
    art82FailureToPerformDutySanction.expected .undetermined .established .established .established = .undetermined ∧
    art82FailureToPerformDutySanction.expected .established .established .undetermined .established = .established ∧
    art82FailureToPerformDutySanction.expected .established .undetermined .established .established = .established ∧
    art82FailureToPerformDutySanction.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art82_failure_to_perform_duty_sanction_provision_article : art82FailureToPerformDutySanction.provision.article = .ordinary 82 := by decide

theorem art83_noncompliant_network_construction_sanction_states :
    (art83NoncompliantNetworkConstructionSanction.expected .established .established .established .established).1 = .established ∧ (art83NoncompliantNetworkConstructionSanction.expected .established .established .established .established).2 = .established ∧
    (art83NoncompliantNetworkConstructionSanction.expected .established .established .negated .established).1 = .negated ∧ (art83NoncompliantNetworkConstructionSanction.expected .established .established .negated .established).2 = .established ∧
    (art83NoncompliantNetworkConstructionSanction.expected .established .established .undetermined .established).1 = .undetermined ∧ (art83NoncompliantNetworkConstructionSanction.expected .established .established .undetermined .established).2 = .established ∧
    (art83NoncompliantNetworkConstructionSanction.expected .established .established .established .undetermined).1 = .established ∧ (art83NoncompliantNetworkConstructionSanction.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art83_noncompliant_network_construction_sanction_components_distinct :
    (art83NoncompliantNetworkConstructionSanction.expected .established .established .established .negated).1 = .established ∧ (art83NoncompliantNetworkConstructionSanction.expected .established .established .established .negated).2 = .negated := by decide

theorem art83_noncompliant_network_construction_sanction_gate_undetermined_witness :
    (art83NoncompliantNetworkConstructionSanction.expected .undetermined .established .established .established).1 = .undetermined ∧ (art83NoncompliantNetworkConstructionSanction.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art83NoncompliantNetworkConstructionSanction.expected .established .undetermined .established .established).1 = .established ∧ (art83NoncompliantNetworkConstructionSanction.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art83NoncompliantNetworkConstructionSanction.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art83NoncompliantNetworkConstructionSanction.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art83_noncompliant_network_construction_sanction_provision_article : art83NoncompliantNetworkConstructionSanction.provision.article = .ordinary 83 := by decide

theorem art84_cessation_restitution_and_compensation_states :
    (art84CessationRestitutionAndCompensation.expected .established .established .established .established).1 = .established ∧ (art84CessationRestitutionAndCompensation.expected .established .established .established .established).2 = .established ∧
    (art84CessationRestitutionAndCompensation.expected .established .established .negated .established).1 = .negated ∧ (art84CessationRestitutionAndCompensation.expected .established .established .negated .established).2 = .established ∧
    (art84CessationRestitutionAndCompensation.expected .established .established .undetermined .established).1 = .undetermined ∧ (art84CessationRestitutionAndCompensation.expected .established .established .undetermined .established).2 = .established ∧
    (art84CessationRestitutionAndCompensation.expected .established .established .established .undetermined).1 = .established ∧ (art84CessationRestitutionAndCompensation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art84_cessation_restitution_and_compensation_components_distinct :
    (art84CessationRestitutionAndCompensation.expected .established .established .established .negated).1 = .established ∧ (art84CessationRestitutionAndCompensation.expected .established .established .established .negated).2 = .negated := by decide

theorem art84_cessation_restitution_and_compensation_gate_undetermined_witness :
    (art84CessationRestitutionAndCompensation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art84CessationRestitutionAndCompensation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art84CessationRestitutionAndCompensation.expected .established .undetermined .established .established).1 = .established ∧ (art84CessationRestitutionAndCompensation.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art84CessationRestitutionAndCompensation.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art84CessationRestitutionAndCompensation.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art84_cessation_restitution_and_compensation_provision_article : art84CessationRestitutionAndCompensation.provision.article = .ordinary 84 := by decide

theorem art84_aggravated_fine_grades_states :
    art84AggravatedFineGrades.expected .established .established .established = .established ∧
    art84AggravatedFineGrades.expected .established .established .negated = .negated ∧
    art84AggravatedFineGrades.expected .established .established .undetermined = .undetermined := by decide

theorem art84_aggravated_fine_grades_established_iff (unitAggravatedViolation : FactStatus) (individualAggravatedViolation : FactStatus) (statutoryFineGradeBasis : FactStatus) :
    art84AggravatedFineGrades.expected unitAggravatedViolation individualAggravatedViolation statutoryFineGradeBasis = .established ↔ ((unitAggravatedViolation = .established ∨ individualAggravatedViolation = .established) ∧ statutoryFineGradeBasis = .established) := by
  cases unitAggravatedViolation <;> cases individualAggravatedViolation <;> cases statutoryFineGradeBasis <;> decide

theorem art84_aggravated_fine_grades_negated_iff (unitAggravatedViolation : FactStatus) (individualAggravatedViolation : FactStatus) (statutoryFineGradeBasis : FactStatus) :
    art84AggravatedFineGrades.expected unitAggravatedViolation individualAggravatedViolation statutoryFineGradeBasis = .negated ↔ ((unitAggravatedViolation = .established ∨ individualAggravatedViolation = .established) ∧ statutoryFineGradeBasis = .negated) := by
  cases unitAggravatedViolation <;> cases individualAggravatedViolation <;> cases statutoryFineGradeBasis <;> decide

theorem art84_aggravated_fine_grades_gate_undetermined_witness :
    art84AggravatedFineGrades.expected .established .undetermined .established = .established ∧
    art84AggravatedFineGrades.expected .undetermined .established .established = .established ∧
    art84AggravatedFineGrades.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art84_aggravated_fine_grades_provision_article : art84AggravatedFineGrades.provision.article = .ordinary 84 := by decide

end CnLaw.Semantics.Administrative.EarthquakeEmergency.RecoverySupervisionAndLiability
