import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国能源法》总则、能源规划与能源开发利用前段

2024年11月8日第十四届全国人民代表大会常务委员会第十二次会议通过，
2025年1月1日施行，共9章80条。国家能源局转载中国人大网公布文本。
本专题为第1—35条共35条，覆盖第一章总则、第二章能源规划、
第三章能源开发利用前段与第四章能源市场体系前段。
全国库生态环境法 S024（131款规范节点／149条霍菲尔德规范），
逐字引文取自该固定镜像 i_1—i_56（对应 s_1—s_35），
并与 corpus/national/cn_07_024/articles 逐条语料、官方现行全文三方核对。
版别键 2024-11-08，与同目录 Disclosure.lean 的 .inEdition 绑定一致。

纯宣示性、倡导性、政策性、目的性条款（第1、3—10、25、26、28—33条，
第22条第1款、第27条第1款、第29条四款、第34条第1、2款、第35条第3款）不立语义模型；
含「等」「等方面」的开放列举止于镜像引文，列举项文字只在 externalFacts、
双语映射与专题记录披露，不虚构镜像不存在的引文字句，也不建有限枚举。
同法既有登记分片仅覆盖第36、43、45、65、71、72、73条，本区间零覆盖；
按 article_dedup_index --lookup 落入唯一权威目录 CnLaw/Semantics/Ecology/Energy。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；「可以」裁量授权与「应当」羁束义务分列；
许可/审批与必要条作失败关闭门控，必要条未获确证时返回未定、不越级；
法定例外以独立门控与二分量逐分量锁死表达，不否定一般规则；
禁止与排除性定义不以 .not 倒置含义，本模块代码层零 .not 取反；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，不臆造天数、月数、金额、比例、
机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Ecology.Energy.GeneralPrinciplesPlanningAndDevelopment
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 本法所称能源，是指直接或者通过加工、转换而取得有用能的各种资源，包括煤炭、石油、天然气、核能、水能、风能、太阳能、生物质能、地热能、海洋能以及电力、热力、氢能等 -/
@[legal_model] def art2EnergyDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 2) "1"
       "本法所称能源，是指直接或者通过加工、转换而取得有用能的各种资源，包括煤炭、石油、天然气、核能、水能、风能、太阳能、生物质能、地热能、海洋能以及电力、热力、氢能等。"
     methods := [.literal, .systematic]
     conclusion := "本法所称能源，是指直接或者通过加工、转换而取得有用能的各种资源，包括煤炭、石油、天然气、核能、水能、风能、太阳能、生物质能、地热能、海洋能以及电力、热力、氢能等"
     scopeNote := "「本法所称能源」为定义规范，以本法术语作用域为必要条失败关闭门控，触发直接或者通过加工、转换而取得有用能的各种资源与列举的能源种类两项并列合取，再与「等」所表示的开放列举合取、由 negated 主导；煤炭、石油、天然气、核能、水能、风能、太阳能、生物质能、地热能、海洋能以及电力、热力、氢能等为法定列举，作开放列举由外部核定，不臆断互斥或穷尽，不以 .not 倒置定义排除，不据定义推断具体权利义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["本法所称能源", "直接或者通过加工、转换而取得有用能的各种资源", "煤炭、石油、天然气、核能、水能、风能、太阳能、生物质能、地热能、海洋能以及电力、热力、氢能等"] },
   fun definitionScopeOfThisLaw directOrThroughProcessingConversionToUsefulEnergy listedKindsOfEnergyResources openEnumerationAndSoOn => if definitionScopeOfThisLaw = .established then ((directOrThroughProcessingConversionToUsefulEnergy).and (listedKindsOfEnergyResources)).and (openEnumerationAndSoOn) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府应当加强对能源工作的组织领导和统筹协调，及时研究解决能源工作中的重大问题 -/
@[legal_model] def art11GovernmentLeadershipDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 11) "1"
       "县级以上人民政府应当加强对能源工作的组织领导和统筹协调，及时研究解决能源工作中的重大问题。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府应当加强对能源工作的组织领导和统筹协调，及时研究解决能源工作中的重大问题"
     scopeNote := "「县级以上人民政府应当加强对能源工作的组织领导和统筹协调，及时研究解决能源工作中的重大问题」为羁束义务，以县级以上人民政府主体身份为必要条失败关闭门控，触发加强组织领导统筹协调与及时研究解决重大问题两项并列合取、由 negated 主导；及时与重大问题为开放概念由外部核定，不把羁束义务弱化为可以，不外推为具体考核指标或责任后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府", "加强对能源工作的组织领导和统筹协调", "及时研究解决能源工作中的重大问题"] },
   fun countyLevelOrAbovePeopleGovernment strengthenOrganizationLeadershipAndOverallCoordination promptlyStudyAndSolveMajorProblemsInEnergyWork => if countyLevelOrAbovePeopleGovernment = .established then (strengthenOrganizationLeadershipAndOverallCoordination).and (promptlyStudyAndSolveMajorProblemsInEnergyWork) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府应当将能源工作纳入国民经济和社会发展规划、年度计划 -/
@[legal_model] def art11PlanningInclusionDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 11) "2"
       "县级以上人民政府应当将能源工作纳入国民经济和社会发展规划、年度计划。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府应当将能源工作纳入国民经济和社会发展规划、年度计划"
     scopeNote := "「县级以上人民政府应当将能源工作纳入国民经济和社会发展规划、年度计划」为羁束义务，以县级以上人民政府为必要条失败关闭门控，触发纳入国民经济和社会发展规划与纳入年度计划两项并列合取、由 negated 主导；两类规划对象为并列而非择一，不臆断替代关系，不外推为具体编制程序或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府", "将能源工作纳入国民经济和社会发展规划", "年度计划"] },
   fun countyLevelOrAbovePeopleGovernment incorporateIntoNationalEconomicAndSocialDevelopmentPlan incorporateIntoAnnualPlan => if countyLevelOrAbovePeopleGovernment = .established then (incorporateIntoNationalEconomicAndSocialDevelopmentPlan).and (incorporateIntoAnnualPlan) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门负责全国能源工作 -/
@[legal_model] def art12StateCouncilEnergyAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 12) "1"
       "国务院能源主管部门负责全国能源工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门负责全国能源工作"
     scopeNote := "「国务院能源主管部门负责全国能源工作」为权限规范，以国务院能源主管部门主体为必要条失败关闭门控，锁定负责全国能源工作的职责范围；术语相对性按本款限定作用域，不与同条其他部门职责、地方主管部门职责互推，不外推为处罚权或审批权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门", "负责全国能源工作"] },
   fun stateCouncilEnergyDepartment responsibleForNationalEnergyWork => if stateCouncilEnergyDepartment = .established then responsibleForNationalEnergyWork else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院其他有关部门在各自职责范围内负责相关的能源工作 -/
@[legal_model] def art12OtherStateCouncilDepartmentsAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 12) "1"
       "国务院其他有关部门在各自职责范围内负责相关的能源工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院其他有关部门在各自职责范围内负责相关的能源工作"
     scopeNote := "「国务院其他有关部门在各自职责范围内负责相关的能源工作」为权限规范，以其他有关部门身份与各自职责范围两项合取作失败关闭门控，触发负责相关能源工作；职责范围与相关为转致与开放概念由外部核定，主体相对性按本款限定，不与国务院能源主管部门的全国职责互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院其他有关部门", "在各自职责范围内", "负责相关的能源工作"] },
   fun otherStateCouncilDepartments withinRespectiveScopeOfDuties responsibleForRelatedEnergyWork => if (otherStateCouncilDepartments).and (withinRespectiveScopeOfDuties) = .established then responsibleForRelatedEnergyWork else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上地方人民政府能源主管部门负责本行政区域能源工作 -/
@[legal_model] def art12LocalEnergyAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 12) "2"
       "县级以上地方人民政府能源主管部门负责本行政区域能源工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府能源主管部门负责本行政区域能源工作"
     scopeNote := "「县级以上地方人民政府能源主管部门负责本行政区域能源工作」为权限规范，以县级以上地方人民政府能源主管部门为必要条失败关闭门控，锁定本行政区域能源工作的职责范围；按本款限定作用域，不与国务院能源主管部门的全国职责、其他地方部门的职责互推，不臆造层级审批关系。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府能源主管部门", "负责本行政区域能源工作"] },
   fun localEnergyDepartmentAtOrAboveCountyLevel responsibleForEnergyWorkInItsAdministrativeRegion => if localEnergyDepartmentAtOrAboveCountyLevel = .established then responsibleForEnergyWorkInItsAdministrativeRegion else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上地方人民政府其他有关部门在各自职责范围内负责本行政区域相关的能源工作 -/
@[legal_model] def art12OtherLocalDepartmentsAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 12) "2"
       "县级以上地方人民政府其他有关部门在各自职责范围内负责本行政区域相关的能源工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府其他有关部门在各自职责范围内负责本行政区域相关的能源工作"
     scopeNote := "「县级以上地方人民政府其他有关部门在各自职责范围内负责本行政区域相关的能源工作」为权限规范，以其他有关部门身份与各自职责范围两项合取作失败关闭门控，触发负责本行政区域相关能源工作；职责范围、本行政区域与相关为转致与开放概念由外部核定，主体相对性按本款限定，不与同条其他三款互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方人民政府其他有关部门", "在各自职责范围内", "负责本行政区域相关的能源工作"] },
   fun otherLocalDepartmentsAtOrAboveCountyLevel withinRespectiveScopeOfDuties responsibleForRelatedEnergyWorkInAdministrativeRegion => if (otherLocalDepartmentsAtOrAboveCountyLevel).and (withinRespectiveScopeOfDuties) = .established then responsibleForRelatedEnergyWorkInAdministrativeRegion else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府及其有关部门应当采取多种形式，加强对节约能源、能源安全和能源绿色低碳发展的宣传教育，增强全社会的节约能源意识、能源安全意识，促进形成绿色低碳的生产生活方式 -/
@[legal_model] def art13GovernmentPublicityDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 13) "1"
       "县级以上人民政府及其有关部门应当采取多种形式，加强对节约能源、能源安全和能源绿色低碳发展的宣传教育，增强全社会的节约能源意识、能源安全意识，促进形成绿色低碳的生产生活方式。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府及其有关部门应当采取多种形式，加强对节约能源、能源安全和能源绿色低碳发展的宣传教育，增强全社会的节约能源意识、能源安全意识，促进形成绿色低碳的生产生活方式"
     scopeNote := "「县级以上人民政府及其有关部门应当采取多种形式，加强对节约能源、能源安全和能源绿色低碳发展的宣传教育，增强全社会的节约能源意识、能源安全意识，促进形成绿色低碳的生产生活方式」为羁束义务，以县级以上人民政府及其有关部门为必要条失败关闭门控，触发采取多种形式宣传教育、增强两类意识与促进形成绿色低碳生产生活方式三项并列合取、由 negated 主导；多种形式与促进效果为开放概念由外部核定，不把羁束义务弱化为可以，不外推为罚则。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府及其有关部门", "采取多种形式，加强对节约能源、能源安全和能源绿色低碳发展的宣传教育", "增强全社会的节约能源意识、能源安全意识", "促进形成绿色低碳的生产生活方式"] },
   fun countyGovernmentAndItsDepartments publicityByMultipleForms enhanceAwarenessOfEnergyConservationAndSecurity promoteGreenLowCarbonProductionAndLifestyle => if countyGovernmentAndItsDepartments = .established then ((publicityByMultipleForms).and (enhanceAwarenessOfEnergyConservationAndSecurity)).and (promoteGreenLowCarbonProductionAndLifestyle) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 新闻媒体应当开展节约能源、能源安全和能源绿色低碳发展公益宣传 -/
@[legal_model] def art13MediaPublicityDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 13) "2"
       "新闻媒体应当开展节约能源、能源安全和能源绿色低碳发展公益宣传。"
     methods := [.literal, .systematic]
     conclusion := "新闻媒体应当开展节约能源、能源安全和能源绿色低碳发展公益宣传"
     scopeNote := "「新闻媒体应当开展节约能源、能源安全和能源绿色低碳发展公益宣传」为羁束义务，以新闻媒体主体为必要条失败关闭门控，触发开展公益宣传；公益宣传内容与形式为开放概念由外部核定，与前款政府宣传教育义务按主体分列、不互推，不外推为强制刊播频次或处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["新闻媒体", "开展节约能源、能源安全和能源绿色低碳发展公益宣传"] },
   fun newsMedia publicInterestPublicityOnConservationSecurityAndGreenLowCarbon => if newsMedia = .established then publicInterestPublicityOnConservationSecurityAndGreenLowCarbon else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对在能源工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励 -/
@[legal_model] def art14CommendationAndReward : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 14) "1"
       "对在能源工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励。"
     methods := [.literal, .systematic]
     conclusion := "对在能源工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励"
     scopeNote := "「对在能源工作中做出突出贡献的单位和个人，按照国家有关规定给予表彰、奖励」为授权性表彰奖励规范，以突出贡献主体与按照国家有关规定两项合取作失败关闭门控，触发给予表彰奖励；突出贡献与国家有关规定为开放概念与转致由外部核定，本模型不编码为羁束义务、不臆造评选程序、等级或数额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在能源工作中做出突出贡献的单位和个人", "按照国家有关规定", "给予表彰、奖励"] },
   fun unitsAndIndividualsWithOutstandingContribution accordingToRelevantStateRules commendationAndReward => if (unitsAndIndividualsWithOutstandingContribution).and (accordingToRelevantStateRules) = .established then commendationAndReward else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家制定和完善能源规划，发挥能源规划对能源发展的引领、指导和规范作用 -/
@[legal_model] def art15PlanFormulationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 15) "1"
       "国家制定和完善能源规划，发挥能源规划对能源发展的引领、指导和规范作用。"
     methods := [.literal, .systematic]
     conclusion := "国家制定和完善能源规划，发挥能源规划对能源发展的引领、指导和规范作用"
     scopeNote := "「国家制定和完善能源规划，发挥能源规划对能源发展的引领、指导和规范作用」为羁束义务，以国家主体为必要条失败关闭门控，触发制定完善能源规划与发挥引领指导规范作用两项并列合取、由 negated 主导；引领、指导与规范作用为开放概念由外部核定，不与后续各条具体编制主体或程序互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家", "制定和完善能源规划", "发挥能源规划对能源发展的引领、指导和规范作用"] },
   fun state formulateAndImproveEnergyPlans guidingDirectingAndRegulatingRoleOfPlans => if state = .established then (formulateAndImproveEnergyPlans).and (guidingDirectingAndRegulatingRoleOfPlans) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 能源规划包括全国综合能源规划、全国分领域能源规划、区域能源规划和省、自治区、直辖市能源规划等 -/
@[legal_model] def art15PlanCategoryDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 15) "2"
       "能源规划包括全国综合能源规划、全国分领域能源规划、区域能源规划和省、自治区、直辖市能源规划等。"
     methods := [.literal, .systematic]
     conclusion := "能源规划包括全国综合能源规划、全国分领域能源规划、区域能源规划和省、自治区、直辖市能源规划等"
     scopeNote := "「能源规划包括全国综合能源规划、全国分领域能源规划、区域能源规划和省、自治区、直辖市能源规划等」为定义规范，以能源规划的术语作用域为必要条失败关闭门控，触发四类法定规划类型与「等」所表示开放列举的 established 主导择一析取；四类规划为法定列举，不臆断互斥或穷尽，不以 .not 倒置定义排除，不据分类推断各类规划的编制主体、效力或审批层级（第16、17条另定）。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源规划", "全国综合能源规划", "全国分领域能源规划", "区域能源规划和省、自治区、直辖市能源规划", "等（开放列举由外部核定）"] },
   fun energyPlanDefinitionScope nationalComprehensiveEnergyPlan nationalSectoralEnergyPlan regionalAndProvincialEnergyPlans openEnumerationAndSoOn => if energyPlanDefinitionScope = .established then (((nationalComprehensiveEnergyPlan).or (nationalSectoralEnergyPlan)).or (regionalAndProvincialEnergyPlans)).or (openEnumerationAndSoOn) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 全国综合能源规划由国务院能源主管部门会同国务院有关部门组织编制 -/
@[legal_model] def art16ComprehensivePlanCompilationAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 16) "1"
       "全国综合能源规划由国务院能源主管部门会同国务院有关部门组织编制。"
     methods := [.literal, .systematic]
     conclusion := "全国综合能源规划由国务院能源主管部门会同国务院有关部门组织编制"
     scopeNote := "「全国综合能源规划由国务院能源主管部门会同国务院有关部门组织编制」为权限规范，以国务院能源主管部门会同国务院有关部门的会同主体为必要条失败关闭门控，锁定组织编制全国综合能源规划；术语相对性按本款限定，不与全国分领域规划、区域规划、省级规划的编制主体互推，不外推为批准权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门", "组织编制全国综合能源规划"] },
   fun stateCouncilEnergyDepartmentJointlyWithDepartments organizeCompilationOfNationalComprehensiveEnergyPlan => if stateCouncilEnergyDepartmentJointlyWithDepartments = .established then organizeCompilationOfNationalComprehensiveEnergyPlan else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 全国综合能源规划应当依据国民经济和社会发展规划编制，并与国土空间规划等相关规划衔接 -/
@[legal_model] def art16ComprehensivePlanBasisDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 16) "1"
       "全国综合能源规划应当依据国民经济和社会发展规划编制，并与国土空间规划等相关规划衔接。"
     methods := [.literal, .systematic]
     conclusion := "全国综合能源规划应当依据国民经济和社会发展规划编制，并与国土空间规划等相关规划衔接"
     scopeNote := "「全国综合能源规划应当依据国民经济和社会发展规划编制，并与国土空间规划等相关规划衔接」为羁束义务，以全国综合能源规划事项为必要条失败关闭门控，触发依据国民经济和社会发展规划编制与同国土空间规划等相关规划衔接两项并列合取、由 negated 主导；相关规划为开放列举由外部核定，不把羁束义务弱化为可以，不臆断衔接的具体程序或效力优先。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["全国综合能源规划", "依据国民经济和社会发展规划编制", "与国土空间规划等相关规划衔接"] },
   fun nationalComprehensiveEnergyPlan compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan coordinatedWithTerritorialSpaceAndRelatedPlans => if nationalComprehensiveEnergyPlan = .established then (compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan).and (coordinatedWithTerritorialSpaceAndRelatedPlans) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 全国分领域能源规划由国务院能源主管部门会同国务院有关部门依据全国综合能源规划组织编制 -/
@[legal_model] def art16SectoralPlanCompilationAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 16) "2"
       "全国分领域能源规划由国务院能源主管部门会同国务院有关部门依据全国综合能源规划组织编制。"
     methods := [.literal, .systematic]
     conclusion := "全国分领域能源规划由国务院能源主管部门会同国务院有关部门依据全国综合能源规划组织编制"
     scopeNote := "「全国分领域能源规划由国务院能源主管部门会同国务院有关部门依据全国综合能源规划组织编制」为权限规范，以会同主体与依据全国综合能源规划两项合取作许可性质的失败关闭门控，触发组织编制全国分领域能源规划；依据关系为法定必要条，依据未获确证时返回未定、不越级，不与区域规划或省级规划编制主体互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门", "依据全国综合能源规划", "组织编制全国分领域能源规划"] },
   fun stateCouncilEnergyDepartmentJointlyWithDepartments basedOnNationalComprehensiveEnergyPlan organizeCompilationOfNationalSectoralEnergyPlan => if (stateCouncilEnergyDepartmentJointlyWithDepartments).and (basedOnNationalComprehensiveEnergyPlan) = .established then organizeCompilationOfNationalSectoralEnergyPlan else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门会同国务院有关部门和有关省、自治区、直辖市人民政府，根据区域经济社会发展需要和能源资源禀赋情况、能源生产消费特点、生态环境保护要求等，可以编制跨省、自治区、直辖市的区域能源规划 -/
@[legal_model] def art16RegionalPlanDiscretion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 16) "3"
       "国务院能源主管部门会同国务院有关部门和有关省、自治区、直辖市人民政府，根据区域经济社会发展需要和能源资源禀赋情况、能源生产消费特点、生态环境保护要求等，可以编制跨省、自治区、直辖市的区域能源规划。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门和有关省、自治区、直辖市人民政府，根据区域经济社会发展需要和能源资源禀赋情况、能源生产消费特点、生态环境保护要求等，可以编制跨省、自治区、直辖市的区域能源规划"
     scopeNote := "「……根据区域经济社会发展需要和能源资源禀赋情况、能源生产消费特点、生态环境保护要求等，可以编制跨省、自治区、直辖市的区域能源规划」为裁量授权（可以），以会同主体与根据四类情形等开放列举两项合取作失败关闭门控，触发可以编制跨省区域能源规划；本模型不把授权编码为羁束义务、不臆断应当编制或必须编制，不与同款后段「应当符合」的羁束义务互推，列举作开放列举由外部核定、不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门和有关省、自治区、直辖市人民政府", "根据区域经济社会发展需要和能源资源禀赋情况、能源生产消费特点、生态环境保护要求等", "可以编制跨省、自治区、直辖市的区域能源规划"] },
   fun jointAuthoritiesForCrossProvincialRegionalPlan basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc mayCompileCrossProvincialRegionalEnergyPlan => if (jointAuthoritiesForCrossProvincialRegionalPlan).and (basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc) = .established then mayCompileCrossProvincialRegionalEnergyPlan else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 区域能源规划应当符合全国综合能源规划，并与相关全国分领域能源规划衔接 -/
@[legal_model] def art16RegionalPlanConformityDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 16) "3"
       "区域能源规划应当符合全国综合能源规划，并与相关全国分领域能源规划衔接。"
     methods := [.literal, .systematic]
     conclusion := "区域能源规划应当符合全国综合能源规划，并与相关全国分领域能源规划衔接"
     scopeNote := "「区域能源规划应当符合全国综合能源规划，并与相关全国分领域能源规划衔接」为羁束义务，以区域能源规划事项为必要条失败关闭门控，触发符合全国综合能源规划与同相关全国分领域能源规划衔接两项并列合取、由 negated 主导；相关为开放列举由外部核定，与前款裁量授权按款分列、不互推，不臆断不符合的效力后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["区域能源规划", "应当符合全国综合能源规划", "与相关全国分领域能源规划衔接"] },
   fun regionalEnergyPlan conformToNationalComprehensiveEnergyPlan coordinateWithRelatedNationalSectoralEnergyPlans => if regionalEnergyPlan = .established then (conformToNationalComprehensiveEnergyPlan).and (coordinateWithRelatedNationalSectoralEnergyPlans) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 省、自治区、直辖市人民政府能源主管部门会同有关部门，依据全国综合能源规划、相关全国分领域能源规划、相关区域能源规划，组织编制本省、自治区、直辖市的能源规划 -/
@[legal_model] def art17ProvincialPlanCompilationAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 17) "1"
       "省、自治区、直辖市人民政府能源主管部门会同有关部门，依据全国综合能源规划、相关全国分领域能源规划、相关区域能源规划，组织编制本省、自治区、直辖市的能源规划。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区、直辖市人民政府能源主管部门会同有关部门，依据全国综合能源规划、相关全国分领域能源规划、相关区域能源规划，组织编制本省、自治区、直辖市的能源规划"
     scopeNote := "「省、自治区、直辖市人民政府能源主管部门会同有关部门，依据全国综合能源规划、相关全国分领域能源规划、相关区域能源规划，组织编制本省、自治区、直辖市的能源规划」为权限规范，以省级会同主体与依据三类上位规划两项合取作许可性质的失败关闭门控，触发组织编制省级能源规划；三类依据为法定必要条合取、依据未获确证时返回未定、不越级，术语相对性按本款限定，不与设区市县级规划程序互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["省、自治区、直辖市人民政府能源主管部门会同有关部门", "依据全国综合能源规划、相关全国分领域能源规划、相关区域能源规划", "组织编制本省、自治区、直辖市的能源规划"] },
   fun provincialEnergyDepartmentJointlyWithDepartments basedOnNationalComprehensiveSectoralAndRegionalPlans organizeCompilationOfProvincialEnergyPlan => if (provincialEnergyDepartmentJointlyWithDepartments).and (basedOnNationalComprehensiveSectoralAndRegionalPlans) = .established then organizeCompilationOfProvincialEnergyPlan else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 设区的市级人民政府、县级人民政府需要编制能源规划的，按照省、自治区、直辖市人民政府的有关规定执行 -/
@[legal_model] def art17CityCountyPlanProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 17) "2"
       "设区的市级人民政府、县级人民政府需要编制能源规划的，按照省、自治区、直辖市人民政府的有关规定执行。"
     methods := [.literal, .systematic]
     conclusion := "设区的市级人民政府、县级人民政府需要编制能源规划的，按照省、自治区、直辖市人民政府的有关规定执行"
     scopeNote := "「设区的市级人民政府、县级人民政府需要编制能源规划的，按照省、自治区、直辖市人民政府的有关规定执行」为程序性转致规范，以需要编制能源规划的主体情形与按照省级人民政府有关规定两项合取作失败关闭门控，触发按规定执行；省级有关规定为转致由外部核定，不以裸 Nat 表达日期或期限，不与省级规划编制权限互推，不臆造报批层级。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["设区的市级人民政府、县级人民政府", "需要编制能源规划的", "按照省、自治区、直辖市人民政府的有关规定执行"] },
   fun cityOrCountyGovernmentNeedsToCompileEnergyPlan accordingToProvincialGovernmentRules executionOfPlanCompilation => if (cityOrCountyGovernmentNeedsToCompileEnergyPlan).and (accordingToProvincialGovernmentRules) = .established then executionOfPlanCompilation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 编制能源规划，应当遵循能源发展规律，坚持统筹兼顾，强化科学论证 -/
@[legal_model] def art18CompilationPrinciplesDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 18) "1"
       "编制能源规划，应当遵循能源发展规律，坚持统筹兼顾，强化科学论证。"
     methods := [.literal, .systematic]
     conclusion := "编制能源规划，应当遵循能源发展规律，坚持统筹兼顾，强化科学论证"
     scopeNote := "「编制能源规划，应当遵循能源发展规律，坚持统筹兼顾，强化科学论证」为羁束义务，以编制能源规划事项为必要条失败关闭门控，触发遵循能源发展规律、坚持统筹兼顾与强化科学论证三项并列合取、由 negated 主导；三项均为开放概念由外部核定，不臆造论证程序、专家人数或评审结论，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["编制能源规划", "遵循能源发展规律", "坚持统筹兼顾", "强化科学论证"] },
   fun compilingEnergyPlan followEnergyDevelopmentLaws persistInOverallConsideration strengthenScientificDemonstration => if compilingEnergyPlan = .established then ((followEnergyDevelopmentLaws).and (persistInOverallConsideration)).and (strengthenScientificDemonstration) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 组织编制能源规划的部门应当征求有关部门、相关企业和行业组织以及有关专家等方面的意见 -/
@[legal_model] def art18SolicitOpinionsDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 18) "1"
       "组织编制能源规划的部门应当征求有关部门、相关企业和行业组织以及有关专家等方面的意见。"
     methods := [.literal, .systematic]
     conclusion := "组织编制能源规划的部门应当征求有关部门、相关企业和行业组织以及有关专家等方面的意见"
     scopeNote := "「组织编制能源规划的部门应当征求有关部门、相关企业和行业组织以及有关专家等方面的意见」为羁束义务，以组织编制能源规划的部门为必要条失败关闭门控，触发征求所列主体意见与「等方面」所表示开放列举两项合取、由 negated 主导；主体清单与「等」作开放列举由外部核定、不建有限枚举，不臆断征求意见的期限、形式或采纳标准。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["组织编制能源规划的部门", "征求有关部门、相关企业和行业组织以及有关专家等方面的意见", "等方面（开放列举由外部核定）"] },
   fun departmentOrganizingPlanCompilation solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts openEnumerationAndSoOn => if departmentOrganizingPlanCompilation = .established then (solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts).and (openEnumerationAndSoOn) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 能源规划应当明确规划期内能源发展的目标、主要任务、区域布局、重点项目、保障措施等内容 -/
@[legal_model] def art18PlanContentDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 18) "2"
       "能源规划应当明确规划期内能源发展的目标、主要任务、区域布局、重点项目、保障措施等内容。"
     methods := [.literal, .systematic]
     conclusion := "能源规划应当明确规划期内能源发展的目标、主要任务、区域布局、重点项目、保障措施等内容"
     scopeNote := "「能源规划应当明确规划期内能源发展的目标、主要任务、区域布局、重点项目、保障措施等内容」为羁束义务，以能源规划为必要条失败关闭门控，触发明确目标主要任务、明确区域布局重点项目保障措施与「等」所表示开放内容三项并列合取、由 negated 主导；规划期与列举内容为开放概念与开放列举由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不臆断内容穷尽。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源规划", "明确规划期内能源发展的目标、主要任务", "区域布局、重点项目、保障措施等内容"] },
   fun energyPlan specifyObjectivesAndMajorTasks specifyRegionalLayoutKeyProjectsAndSafeguardMeasures openEnumerationOfContent => if energyPlan = .established then ((specifyObjectivesAndMajorTasks).and (specifyRegionalLayoutKeyProjectsAndSafeguardMeasures)).and (openEnumerationOfContent) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 能源规划按照规定的权限和程序报经批准后实施 -/
@[legal_model] def art19PlanApprovalProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 19) "1"
       "能源规划按照规定的权限和程序报经批准后实施。"
     methods := [.literal, .systematic]
     conclusion := "能源规划按照规定的权限和程序报经批准后实施"
     scopeNote := "「能源规划按照规定的权限和程序报经批准后实施」为许可/审批性质的程序规范，以能源规划事项与按照规定的权限和程序报经批准两项合取作必要条失败关闭门控，触发批准后实施；批准未获确证（未定或明确否定）时返回未定、不越级，不把未批准编码为禁止，规定的权限和程序为转致由外部核定，不与第20条调整程序互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源规划", "按照规定的权限和程序报经批准", "后实施"] },
   fun energyPlan approvalByPrescribedAuthorityAndProcedure implementationAfterApproval => if (energyPlan).and (approvalByPrescribedAuthorityAndProcedure) = .established then implementationAfterApproval else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 经批准的能源规划应当按照规定予以公布 -/
@[legal_model] def art19ApprovedPlanPublicationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 19) "2"
       "经批准的能源规划应当按照规定予以公布。"
     methods := [.literal, .systematic]
     conclusion := "经批准的能源规划应当按照规定予以公布"
     scopeNote := "「经批准的能源规划应当按照规定予以公布」为羁束义务，以经批准的能源规划为必要条失败关闭门控，触发按照规定予以公布；按照规定为转致由外部核定，不把羁束义务弱化为可以，不臆造公布期限、范围或方式，与前款批准实施程序按款分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["经批准的能源规划", "按照规定予以公布"] },
   fun approvedEnergyPlan publishedAccordingToRules => if approvedEnergyPlan = .established then publishedAccordingToRules else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 组织编制能源规划的部门应当就能源规划实施情况组织开展评估 -/
@[legal_model] def art20ImplementationEvaluationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 20) "1"
       "组织编制能源规划的部门应当就能源规划实施情况组织开展评估。"
     methods := [.literal, .systematic]
     conclusion := "组织编制能源规划的部门应当就能源规划实施情况组织开展评估"
     scopeNote := "「组织编制能源规划的部门应当就能源规划实施情况组织开展评估」为羁束义务，以组织编制能源规划的部门为必要条失败关闭门控，触发就实施情况组织开展评估；评估周期、方式与标准为开放概念由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不与同款后段调整审批程序互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["组织编制能源规划的部门", "就能源规划实施情况组织开展评估"] },
   fun departmentOrganizingPlanCompilation organizeEvaluationOfPlanImplementation => if departmentOrganizingPlanCompilation = .established then organizeEvaluationOfPlanImplementation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 根据评估结果确需对能源规划进行调整的，应当报经原批准机关同意，国家另有规定的除外 -/
@[legal_model] def art20PlanAdjustmentProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 20) "1"
       "根据评估结果确需对能源规划进行调整的，应当报经原批准机关同意，国家另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "根据评估结果确需对能源规划进行调整的，应当报经原批准机关同意，国家另有规定的除外"
     scopeNote := "「根据评估结果确需对能源规划进行调整的，应当报经原批准机关同意，国家另有规定的除外」为许可/审批程序与法定例外分层，按二分量逐分量锁死：第一分量以根据评估结果确需调整与报经原批准机关同意两项合取作必要条失败关闭门控、触发调整，批准未获确证时返回未定、不越级；第二分量以国家另有规定的独立例外门控、触发同一调整结论。例外分量不否定一般规则、不以 .not 倒置，两个分量互不推导，确需与原批准机关为开放概念与转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["根据评估结果确需对能源规划进行调整", "报经原批准机关同意", "国家另有规定的除外"] },
   fun adjustmentNeededBasedOnEvaluation consentOfOriginalApprovingAuthority stateOtherwiseProvides planAdjustment => (if (adjustmentNeededBasedOnEvaluation).and (consentOfOriginalApprovingAuthority) = .established then planAdjustment else .undetermined, if stateOtherwiseProvides = .established then planAdjustment else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家根据能源资源禀赋情况和经济社会可持续发展的需要，统筹保障能源安全、优化能源结构、促进能源转型和节约能源、保护生态环境等因素，分类制定和完善能源开发利用政策 -/
@[legal_model] def art21DevelopmentAndUtilisationPolicyDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 21) "1"
       "国家根据能源资源禀赋情况和经济社会可持续发展的需要，统筹保障能源安全、优化能源结构、促进能源转型和节约能源、保护生态环境等因素，分类制定和完善能源开发利用政策。"
     methods := [.literal, .systematic]
     conclusion := "国家根据能源资源禀赋情况和经济社会可持续发展的需要，统筹保障能源安全、优化能源结构、促进能源转型和节约能源、保护生态环境等因素，分类制定和完善能源开发利用政策"
     scopeNote := "「国家根据能源资源禀赋情况和经济社会可持续发展的需要，统筹保障能源安全、优化能源结构、促进能源转型和节约能源、保护生态环境等因素，分类制定和完善能源开发利用政策」为羁束义务，以国家主体与根据资源禀赋及可持续发展需要两项合取作失败关闭门控，触发统筹所列因素与分类制定完善政策两项并列合取、由 negated 主导；所列因素为开放列举由外部核定，不臆断因素穷尽或政策目录，不与后续各条具体开发利用规则互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家", "根据能源资源禀赋情况和经济社会可持续发展的需要", "统筹保障能源安全、优化能源结构、促进能源转型和节约能源、保护生态环境等因素", "分类制定和完善能源开发利用政策"] },
   fun state basedOnResourceEndowmentAndSustainableDevelopmentNeeds coordinateEnergySecurityStructureTransitionConservationAndEcology formulateAndImprovePoliciesByCategory => if (state).and (basedOnResourceEndowmentAndSustainableDevelopmentNeeds) = .established then (coordinateEnergySecurityStructureTransitionConservationAndEcology).and (formulateAndImprovePoliciesByCategory) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门会同国务院有关部门制定非化石能源开发利用中长期发展目标，按年度监测非化石能源开发利用情况，并向社会公布 -/
@[legal_model] def art22NonFossilTargetDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 22) "2"
       "国务院能源主管部门会同国务院有关部门制定非化石能源开发利用中长期发展目标，按年度监测非化石能源开发利用情况，并向社会公布。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门制定非化石能源开发利用中长期发展目标，按年度监测非化石能源开发利用情况，并向社会公布"
     scopeNote := "「国务院能源主管部门会同国务院有关部门制定非化石能源开发利用中长期发展目标，按年度监测非化石能源开发利用情况，并向社会公布」为羁束义务，以会同主体为必要条失败关闭门控，触发制定中长期发展目标、按年度监测与向社会公布三项并列合取、由 negated 主导；中长期与按年度为期间措辞，衔接 CnLaw.Kernel.TimePeriod 的公历期间内核、不以裸 Nat 表达日期或硬编码天数，目标数值由外部核定，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门", "制定非化石能源开发利用中长期发展目标", "按年度监测非化石能源开发利用情况", "并向社会公布"] },
   fun stateCouncilEnergyDepartmentJointlyWithDepartments formulateMediumAndLongTermNonFossilDevelopmentTarget annualMonitoringOfNonFossilDevelopment publishToSociety => if stateCouncilEnergyDepartmentJointlyWithDepartments = .established then ((formulateMediumAndLongTermNonFossilDevelopmentTarget).and (annualMonitoringOfNonFossilDevelopment)).and (publishToSociety) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门会同国务院有关部门制定并组织实施可再生能源在能源消费中的最低比重目标 -/
@[legal_model] def art23RenewableMinimumShareDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 23) "1"
       "国务院能源主管部门会同国务院有关部门制定并组织实施可再生能源在能源消费中的最低比重目标。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门制定并组织实施可再生能源在能源消费中的最低比重目标"
     scopeNote := "「国务院能源主管部门会同国务院有关部门制定并组织实施可再生能源在能源消费中的最低比重目标」为羁束义务，以会同主体为必要条失败关闭门控，触发制定最低比重目标与组织实施目标两项并列合取、由 negated 主导；最低比重为比例型开放概念由外部核定、以正分母有理数理解且本模块不折算具体数值，不臆造目标数值或考核周期，不与第23条第2款消纳责任或第3款监测考核互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门", "制定可再生能源在能源消费中的最低比重目标", "组织实施"] },
   fun stateCouncilEnergyDepartmentJointlyWithDepartments formulateMinimumShareTargetOfRenewablesInEnergyConsumption organizeImplementationOfTarget => if stateCouncilEnergyDepartmentJointlyWithDepartments = .established then (formulateMinimumShareTargetOfRenewablesInEnergyConsumption).and (organizeImplementationOfTarget) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家完善可再生能源电力消纳保障机制 -/
@[legal_model] def art23ConsumptionGuaranteeMechanism : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 23) "2"
       "国家完善可再生能源电力消纳保障机制。"
     methods := [.literal, .systematic]
     conclusion := "国家完善可再生能源电力消纳保障机制"
     scopeNote := "「国家完善可再生能源电力消纳保障机制」为羁束义务，以国家主体为必要条失败关闭门控，触发完善消纳保障机制；机制构成为开放概念由外部核定，不与同款后段具体消纳责任主体互推，不外推为责任权重、交易规则或罚则。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家", "完善可再生能源电力消纳保障机制"] },
   fun state improveRenewableElectricityConsumptionGuaranteeMechanism => if state = .established then improveRenewableElectricityConsumptionGuaranteeMechanism else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 供电企业、售电企业、相关电力用户和使用自备电厂供电的企业等应当按照国家有关规定，承担消纳可再生能源发电量的责任 -/
@[legal_model] def art23ConsumptionResponsibilityDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 23) "2"
       "供电企业、售电企业、相关电力用户和使用自备电厂供电的企业等应当按照国家有关规定，承担消纳可再生能源发电量的责任。"
     methods := [.literal, .systematic]
     conclusion := "供电企业、售电企业、相关电力用户和使用自备电厂供电的企业等应当按照国家有关规定，承担消纳可再生能源发电量的责任"
     scopeNote := "「供电企业、售电企业、相关电力用户和使用自备电厂供电的企业等应当按照国家有关规定，承担消纳可再生能源发电量的责任」为羁束义务，以所列主体与按照国家有关规定两项合取作失败关闭门控，触发承担消纳责任与「等」所表示开放列举两项合取、由 negated 主导；主体清单与有关规定为开放列举与转致由外部核定，不臆断主体穷尽或责任权重，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["供电企业、售电企业、相关电力用户和使用自备电厂供电的企业等", "按照国家有关规定", "承担消纳可再生能源发电量的责任"] },
   fun powerSupplySellingEnterprisesRelevantUsersAndSelfSupplyEnterprises accordingToRelevantStateRules bearResponsibilityForConsumingRenewableElectricity openEnumerationOfSubjects => if (powerSupplySellingEnterprisesRelevantUsersAndSelfSupplyEnterprises).and (accordingToRelevantStateRules) = .established then (bearResponsibilityForConsumingRenewableElectricity).and (openEnumerationOfSubjects) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门会同国务院有关部门对可再生能源在能源消费中的最低比重目标以及可再生能源电力消纳责任的实施情况进行监测、考核 -/
@[legal_model] def art23MonitoringAndAssessmentDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 23) "3"
       "国务院能源主管部门会同国务院有关部门对可再生能源在能源消费中的最低比重目标以及可再生能源电力消纳责任的实施情况进行监测、考核。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门对可再生能源在能源消费中的最低比重目标以及可再生能源电力消纳责任的实施情况进行监测、考核"
     scopeNote := "「国务院能源主管部门会同国务院有关部门对可再生能源在能源消费中的最低比重目标以及可再生能源电力消纳责任的实施情况进行监测、考核」为羁束义务，以会同主体为必要条失败关闭门控，触发对最低比重目标实施情况监测与对消纳责任实施情况考核两项并列合取、由 negated 主导；监测考核周期与标准为开放概念由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不外推为处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门", "对可再生能源在能源消费中的最低比重目标实施情况进行监测", "对可再生能源电力消纳责任的实施情况进行考核"] },
   fun stateCouncilEnergyDepartmentJointlyWithDepartments monitorImplementationOfMinimumShareTarget assessImplementationOfConsumptionResponsibility => if stateCouncilEnergyDepartmentJointlyWithDepartments = .established then (monitorImplementationOfMinimumShareTarget).and (assessImplementationOfConsumptionResponsibility) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家统筹水电开发和生态保护，严格控制开发建设小型水电站 -/
@[legal_model] def art24HydropowerCoordinationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 24) "1"
       "国家统筹水电开发和生态保护，严格控制开发建设小型水电站。"
     methods := [.literal, .systematic]
     conclusion := "国家统筹水电开发和生态保护，严格控制开发建设小型水电站"
     scopeNote := "「国家统筹水电开发和生态保护，严格控制开发建设小型水电站」为羁束义务，以国家主体为必要条失败关闭门控，触发统筹水电开发与生态保护及严格控制小型水电站建设两项并列合取、由 negated 主导；严格控制与小型水电站为开放概念由外部核定，不以 .not 倒置为禁止开发，不臆造规模阈值或审批条件，不与同条第2款流域规划义务互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家", "统筹水电开发和生态保护", "严格控制开发建设小型水电站"] },
   fun state coordinateHydropowerDevelopmentAndEcologicalProtection strictlyControlSmallHydropowerStationConstruction => if state = .established then (coordinateHydropowerDevelopmentAndEcologicalProtection).and (strictlyControlSmallHydropowerStationConstruction) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 开发建设和更新改造水电站，应当符合流域相关规划，统筹兼顾防洪、生态、供水、灌溉、航运等方面的需要 -/
@[legal_model] def art24HydropowerPlanningDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 24) "2"
       "开发建设和更新改造水电站，应当符合流域相关规划，统筹兼顾防洪、生态、供水、灌溉、航运等方面的需要。"
     methods := [.literal, .systematic]
     conclusion := "开发建设和更新改造水电站，应当符合流域相关规划，统筹兼顾防洪、生态、供水、灌溉、航运等方面的需要"
     scopeNote := "「开发建设和更新改造水电站，应当符合流域相关规划，统筹兼顾防洪、生态、供水、灌溉、航运等方面的需要」为羁束义务，以开发建设和更新改造水电站事项为必要条失败关闭门控，触发符合流域相关规划、统筹兼顾所列需要与「等方面」开放列举三项并列合取、由 negated 主导；流域相关规划与所列需要为转致与开放列举由外部核定，不臆断规划层级或需要穷尽，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["开发建设和更新改造水电站", "符合流域相关规划", "统筹兼顾防洪、生态、供水、灌溉、航运等方面的需要"] },
   fun constructionOrRenovationOfHydropowerStation conformToRelevantRiverBasinPlans balanceFloodControlEcologyWaterSupplyIrrigationAndNavigation openEnumerationOfNeeds => if constructionOrRenovationOfHydropowerStation = .established then ((conformToRelevantRiverBasinPlans).and (balanceFloodControlEcologyWaterSupplyIrrigationAndNavigation)).and (openEnumerationOfNeeds) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院能源主管部门会同国务院有关部门统筹协调全国核电发展和布局，依据职责加强对核电站规划、选址、设计、建造、运行等环节的管理和监督 -/
@[legal_model] def art27NuclearPowerManagementAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 27) "2"
       "国务院能源主管部门会同国务院有关部门统筹协调全国核电发展和布局，依据职责加强对核电站规划、选址、设计、建造、运行等环节的管理和监督。"
     methods := [.literal, .systematic]
     conclusion := "国务院能源主管部门会同国务院有关部门统筹协调全国核电发展和布局，依据职责加强对核电站规划、选址、设计、建造、运行等环节的管理和监督"
     scopeNote := "「国务院能源主管部门会同国务院有关部门统筹协调全国核电发展和布局，依据职责加强对核电站规划、选址、设计、建造、运行等环节的管理和监督」为权限规范，以会同主体与依据职责两项合取作失败关闭门控，触发统筹协调全国核电发展布局与加强对规划选址设计建造运行等环节管理监督两项并列合取；职责与环节清单为转致与开放列举由外部核定，不与核安全监督管理部门职权或原子能法相关规则互推，不外推为许可审批权或罚则。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院能源主管部门会同国务院有关部门", "依据职责", "统筹协调全国核电发展和布局", "加强对核电站规划、选址、设计、建造、运行等环节的管理和监督"] },
   fun stateCouncilEnergyDepartmentJointlyWithDepartments accordingToRespectiveDuties coordinateNationalNuclearPowerDevelopmentAndLayout strengthenManagementAndSupervisionOfPlanningSitingDesignConstructionOperation => if (stateCouncilEnergyDepartmentJointlyWithDepartments).and (accordingToRespectiveDuties) = .established then (coordinateNationalNuclearPowerDevelopmentAndLayout).and (strengthenManagementAndSupervisionOfPlanningSitingDesignConstructionOperation) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 公共机构应当优先采购、使用可再生能源等清洁低碳能源以及节约能源的产品和服务 -/
@[legal_model] def art34PublicInstitutionProcurementDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 34) "3"
       "公共机构应当优先采购、使用可再生能源等清洁低碳能源以及节约能源的产品和服务。"
     methods := [.literal, .systematic]
     conclusion := "公共机构应当优先采购、使用可再生能源等清洁低碳能源以及节约能源的产品和服务"
     scopeNote := "「公共机构应当优先采购、使用可再生能源等清洁低碳能源以及节约能源的产品和服务」为羁束义务，以公共机构主体为必要条失败关闭门控，触发优先采购使用清洁低碳能源、优先采购使用节约能源产品服务与「等」所表示开放列举三项并列合取、由 negated 主导；优先与列举为开放概念与开放列举由外部核定，不臆断采购比例或目录，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["公共机构", "优先采购、使用可再生能源等清洁低碳能源", "节约能源的产品和服务"] },
   fun publicInstitution prioritiseProcurementAndUseOfCleanLowCarbonEnergy prioritiseEnergySavingProductsAndServices openEnumerationAndSoOn => if publicInstitution = .established then ((prioritiseProcurementAndUseOfCleanLowCarbonEnergy).and (prioritiseEnergySavingProductsAndServices)).and (openEnumerationAndSoOn) else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 能源企业、能源用户应当按照国家有关规定配备、使用能源和碳排放计量器具 -/
@[legal_model] def art35MeteringDevicesDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 35) "1"
       "能源企业、能源用户应当按照国家有关规定配备、使用能源和碳排放计量器具。"
     methods := [.literal, .systematic]
     conclusion := "能源企业、能源用户应当按照国家有关规定配备、使用能源和碳排放计量器具"
     scopeNote := "「能源企业、能源用户应当按照国家有关规定配备、使用能源和碳排放计量器具」为羁束义务，以能源企业与能源用户作 established 主导择一析取、再与按照国家有关规定合取作失败关闭门控，触发配备使用能源和碳排放计量器具；两类主体为法定并列、不臆断互斥，国家有关规定与计量器具种类为转致与开放列举由外部核定，不把羁束义务弱化为可以。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源企业、能源用户", "按照国家有关规定", "配备、使用能源和碳排放计量器具"] },
   fun energyEnterprise energyUser accordingToRelevantStateRules equipAndUseEnergyAndCarbonMeteringDevices => if ((energyEnterprise).or (energyUser)).and (accordingToRelevantStateRules) = .established then equipAndUseEnergyAndCarbonMeteringDevices else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的种类、数量、规模、方式、期限、年度、中长期、规划期、比例、机关清单与开放列举均属法条明文开放概念或转致内容，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、授权与羁束义务分列、许可审批失败关闭、法定例外独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 能源用户应当按照安全使用规范和有关节约能源的规定合理使用能源，依法履行节约能源的义务，积极参与能源需求响应，扩大绿色能源消费，自觉践行绿色低碳的生产生活方式 -/
@[legal_model] def art35UserRationalUseDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_024", "2024-11-08"⟩ (.ordinary 35) "2"
       "能源用户应当按照安全使用规范和有关节约能源的规定合理使用能源，依法履行节约能源的义务，积极参与能源需求响应，扩大绿色能源消费，自觉践行绿色低碳的生产生活方式。"
     methods := [.literal, .systematic]
     conclusion := "能源用户应当按照安全使用规范和有关节约能源的规定合理使用能源，依法履行节约能源的义务，积极参与能源需求响应，扩大绿色能源消费，自觉践行绿色低碳的生产生活方式"
     scopeNote := "「能源用户应当按照安全使用规范和有关节约能源的规定合理使用能源，依法履行节约能源的义务，积极参与能源需求响应，扩大绿色能源消费，自觉践行绿色低碳的生产生活方式」为羁束义务，以能源用户为必要条失败关闭门控，触发合理使用能源、依法履行节约能源义务、积极参与需求响应扩大绿色消费践行绿色低碳生活方式与其余倡导性列举四项并列合取、由 negated 主导；安全使用规范、有关节约能源规定与倡导性事项为转致与开放列举由外部核定，羁束义务与倡导性表述按原文并列、不据倡导性表述推断罚则或强制频次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["能源用户", "按照安全使用规范和有关节约能源的规定合理使用能源", "依法履行节约能源的义务", "积极参与能源需求响应，扩大绿色能源消费，自觉践行绿色低碳的生产生活方式"] },
   fun energyUser rationalUseAccordingToSafetyNormsAndConservationRules fulfilEnergyConservationObligationAccordingToLaw participateInDemandResponseExpandGreenConsumptionAndLowCarbonLifestyle openEnumerationOfAdvocacyItems => if energyUser = .established then (((rationalUseAccordingToSafetyNormsAndConservationRules).and (fulfilEnergyConservationObligationAccordingToLaw)).and (participateInDemandResponseExpandGreenConsumptionAndLowCarbonLifestyle)).and (openEnumerationOfAdvocacyItems) else .undetermined⟩

theorem art2_energy_definition_states :
    art2EnergyDefinition.expected .established .established .established .established = .established ∧
    art2EnergyDefinition.expected .established .established .established .negated = .negated ∧
    art2EnergyDefinition.expected .established .established .established .undetermined = .undetermined := by decide

theorem art2_energy_definition_established_iff (definitionScopeOfThisLaw : FactStatus) (directOrThroughProcessingConversionToUsefulEnergy : FactStatus) (listedKindsOfEnergyResources : FactStatus) (openEnumerationAndSoOn : FactStatus) :
    art2EnergyDefinition.expected definitionScopeOfThisLaw directOrThroughProcessingConversionToUsefulEnergy listedKindsOfEnergyResources openEnumerationAndSoOn = .established ↔ (definitionScopeOfThisLaw = .established ∧ ((directOrThroughProcessingConversionToUsefulEnergy = .established ∧ listedKindsOfEnergyResources = .established) ∧ openEnumerationAndSoOn = .established)) := by
  cases definitionScopeOfThisLaw <;> cases directOrThroughProcessingConversionToUsefulEnergy <;> cases listedKindsOfEnergyResources <;> cases openEnumerationAndSoOn <;> decide

theorem art2_energy_definition_gate_undetermined_witness :
    art2EnergyDefinition.expected .undetermined .established .established .established = .undetermined := by decide

theorem art2_energy_definition_provision_article : art2EnergyDefinition.provision.article = .ordinary 2 := by decide

theorem art11_government_leadership_duty_states :
    art11GovernmentLeadershipDuty.expected .established .established .established = .established ∧
    art11GovernmentLeadershipDuty.expected .established .established .negated = .negated ∧
    art11GovernmentLeadershipDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art11_government_leadership_duty_established_iff (countyLevelOrAbovePeopleGovernment : FactStatus) (strengthenOrganizationLeadershipAndOverallCoordination : FactStatus) (promptlyStudyAndSolveMajorProblemsInEnergyWork : FactStatus) :
    art11GovernmentLeadershipDuty.expected countyLevelOrAbovePeopleGovernment strengthenOrganizationLeadershipAndOverallCoordination promptlyStudyAndSolveMajorProblemsInEnergyWork = .established ↔ (countyLevelOrAbovePeopleGovernment = .established ∧ (strengthenOrganizationLeadershipAndOverallCoordination = .established ∧ promptlyStudyAndSolveMajorProblemsInEnergyWork = .established)) := by
  cases countyLevelOrAbovePeopleGovernment <;> cases strengthenOrganizationLeadershipAndOverallCoordination <;> cases promptlyStudyAndSolveMajorProblemsInEnergyWork <;> decide

theorem art11_government_leadership_duty_negated_iff (countyLevelOrAbovePeopleGovernment : FactStatus) (strengthenOrganizationLeadershipAndOverallCoordination : FactStatus) (promptlyStudyAndSolveMajorProblemsInEnergyWork : FactStatus) :
    art11GovernmentLeadershipDuty.expected countyLevelOrAbovePeopleGovernment strengthenOrganizationLeadershipAndOverallCoordination promptlyStudyAndSolveMajorProblemsInEnergyWork = .negated ↔ (countyLevelOrAbovePeopleGovernment = .established ∧ (strengthenOrganizationLeadershipAndOverallCoordination = .negated ∨ promptlyStudyAndSolveMajorProblemsInEnergyWork = .negated)) := by
  cases countyLevelOrAbovePeopleGovernment <;> cases strengthenOrganizationLeadershipAndOverallCoordination <;> cases promptlyStudyAndSolveMajorProblemsInEnergyWork <;> decide

theorem art11_government_leadership_duty_gate_undetermined_witness :
    art11GovernmentLeadershipDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art11_government_leadership_duty_provision_article : art11GovernmentLeadershipDuty.provision.article = .ordinary 11 := by decide

theorem art11_planning_inclusion_duty_states :
    art11PlanningInclusionDuty.expected .established .established .established = .established ∧
    art11PlanningInclusionDuty.expected .established .established .negated = .negated ∧
    art11PlanningInclusionDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art11_planning_inclusion_duty_established_iff (countyLevelOrAbovePeopleGovernment : FactStatus) (incorporateIntoNationalEconomicAndSocialDevelopmentPlan : FactStatus) (incorporateIntoAnnualPlan : FactStatus) :
    art11PlanningInclusionDuty.expected countyLevelOrAbovePeopleGovernment incorporateIntoNationalEconomicAndSocialDevelopmentPlan incorporateIntoAnnualPlan = .established ↔ (countyLevelOrAbovePeopleGovernment = .established ∧ (incorporateIntoNationalEconomicAndSocialDevelopmentPlan = .established ∧ incorporateIntoAnnualPlan = .established)) := by
  cases countyLevelOrAbovePeopleGovernment <;> cases incorporateIntoNationalEconomicAndSocialDevelopmentPlan <;> cases incorporateIntoAnnualPlan <;> decide

theorem art11_planning_inclusion_duty_negated_iff (countyLevelOrAbovePeopleGovernment : FactStatus) (incorporateIntoNationalEconomicAndSocialDevelopmentPlan : FactStatus) (incorporateIntoAnnualPlan : FactStatus) :
    art11PlanningInclusionDuty.expected countyLevelOrAbovePeopleGovernment incorporateIntoNationalEconomicAndSocialDevelopmentPlan incorporateIntoAnnualPlan = .negated ↔ (countyLevelOrAbovePeopleGovernment = .established ∧ (incorporateIntoNationalEconomicAndSocialDevelopmentPlan = .negated ∨ incorporateIntoAnnualPlan = .negated)) := by
  cases countyLevelOrAbovePeopleGovernment <;> cases incorporateIntoNationalEconomicAndSocialDevelopmentPlan <;> cases incorporateIntoAnnualPlan <;> decide

theorem art11_planning_inclusion_duty_gate_undetermined_witness :
    art11PlanningInclusionDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art11_planning_inclusion_duty_provision_article : art11PlanningInclusionDuty.provision.article = .ordinary 11 := by decide

theorem art12_state_council_energy_authority_states :
    art12StateCouncilEnergyAuthority.expected .established .established = .established ∧
    art12StateCouncilEnergyAuthority.expected .established .negated = .negated ∧
    art12StateCouncilEnergyAuthority.expected .established .undetermined = .undetermined := by decide

theorem art12_state_council_energy_authority_established_iff (stateCouncilEnergyDepartment : FactStatus) (responsibleForNationalEnergyWork : FactStatus) :
    art12StateCouncilEnergyAuthority.expected stateCouncilEnergyDepartment responsibleForNationalEnergyWork = .established ↔ (stateCouncilEnergyDepartment = .established ∧ responsibleForNationalEnergyWork = .established) := by
  cases stateCouncilEnergyDepartment <;> cases responsibleForNationalEnergyWork <;> decide

theorem art12_state_council_energy_authority_negated_iff (stateCouncilEnergyDepartment : FactStatus) (responsibleForNationalEnergyWork : FactStatus) :
    art12StateCouncilEnergyAuthority.expected stateCouncilEnergyDepartment responsibleForNationalEnergyWork = .negated ↔ (stateCouncilEnergyDepartment = .established ∧ responsibleForNationalEnergyWork = .negated) := by
  cases stateCouncilEnergyDepartment <;> cases responsibleForNationalEnergyWork <;> decide

theorem art12_state_council_energy_authority_gate_undetermined_witness :
    art12StateCouncilEnergyAuthority.expected .undetermined .established = .undetermined := by decide

theorem art12_state_council_energy_authority_provision_article : art12StateCouncilEnergyAuthority.provision.article = .ordinary 12 := by decide

theorem art12_other_state_council_departments_authority_states :
    art12OtherStateCouncilDepartmentsAuthority.expected .established .established .established = .established ∧
    art12OtherStateCouncilDepartmentsAuthority.expected .established .established .negated = .negated ∧
    art12OtherStateCouncilDepartmentsAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art12_other_state_council_departments_authority_established_iff (otherStateCouncilDepartments : FactStatus) (withinRespectiveScopeOfDuties : FactStatus) (responsibleForRelatedEnergyWork : FactStatus) :
    art12OtherStateCouncilDepartmentsAuthority.expected otherStateCouncilDepartments withinRespectiveScopeOfDuties responsibleForRelatedEnergyWork = .established ↔ ((otherStateCouncilDepartments = .established ∧ withinRespectiveScopeOfDuties = .established) ∧ responsibleForRelatedEnergyWork = .established) := by
  cases otherStateCouncilDepartments <;> cases withinRespectiveScopeOfDuties <;> cases responsibleForRelatedEnergyWork <;> decide

theorem art12_other_state_council_departments_authority_negated_iff (otherStateCouncilDepartments : FactStatus) (withinRespectiveScopeOfDuties : FactStatus) (responsibleForRelatedEnergyWork : FactStatus) :
    art12OtherStateCouncilDepartmentsAuthority.expected otherStateCouncilDepartments withinRespectiveScopeOfDuties responsibleForRelatedEnergyWork = .negated ↔ ((otherStateCouncilDepartments = .established ∧ withinRespectiveScopeOfDuties = .established) ∧ responsibleForRelatedEnergyWork = .negated) := by
  cases otherStateCouncilDepartments <;> cases withinRespectiveScopeOfDuties <;> cases responsibleForRelatedEnergyWork <;> decide

theorem art12_other_state_council_departments_authority_gate_undetermined_witness :
    art12OtherStateCouncilDepartmentsAuthority.expected .undetermined .established .established = .undetermined ∧
    art12OtherStateCouncilDepartmentsAuthority.expected .established .undetermined .established = .undetermined ∧
    art12OtherStateCouncilDepartmentsAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_other_state_council_departments_authority_provision_article : art12OtherStateCouncilDepartmentsAuthority.provision.article = .ordinary 12 := by decide

theorem art12_local_energy_authority_states :
    art12LocalEnergyAuthority.expected .established .established = .established ∧
    art12LocalEnergyAuthority.expected .established .negated = .negated ∧
    art12LocalEnergyAuthority.expected .established .undetermined = .undetermined := by decide

theorem art12_local_energy_authority_established_iff (localEnergyDepartmentAtOrAboveCountyLevel : FactStatus) (responsibleForEnergyWorkInItsAdministrativeRegion : FactStatus) :
    art12LocalEnergyAuthority.expected localEnergyDepartmentAtOrAboveCountyLevel responsibleForEnergyWorkInItsAdministrativeRegion = .established ↔ (localEnergyDepartmentAtOrAboveCountyLevel = .established ∧ responsibleForEnergyWorkInItsAdministrativeRegion = .established) := by
  cases localEnergyDepartmentAtOrAboveCountyLevel <;> cases responsibleForEnergyWorkInItsAdministrativeRegion <;> decide

theorem art12_local_energy_authority_negated_iff (localEnergyDepartmentAtOrAboveCountyLevel : FactStatus) (responsibleForEnergyWorkInItsAdministrativeRegion : FactStatus) :
    art12LocalEnergyAuthority.expected localEnergyDepartmentAtOrAboveCountyLevel responsibleForEnergyWorkInItsAdministrativeRegion = .negated ↔ (localEnergyDepartmentAtOrAboveCountyLevel = .established ∧ responsibleForEnergyWorkInItsAdministrativeRegion = .negated) := by
  cases localEnergyDepartmentAtOrAboveCountyLevel <;> cases responsibleForEnergyWorkInItsAdministrativeRegion <;> decide

theorem art12_local_energy_authority_gate_undetermined_witness :
    art12LocalEnergyAuthority.expected .undetermined .established = .undetermined := by decide

theorem art12_local_energy_authority_provision_article : art12LocalEnergyAuthority.provision.article = .ordinary 12 := by decide

theorem art12_other_local_departments_authority_states :
    art12OtherLocalDepartmentsAuthority.expected .established .established .established = .established ∧
    art12OtherLocalDepartmentsAuthority.expected .established .established .negated = .negated ∧
    art12OtherLocalDepartmentsAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art12_other_local_departments_authority_established_iff (otherLocalDepartmentsAtOrAboveCountyLevel : FactStatus) (withinRespectiveScopeOfDuties : FactStatus) (responsibleForRelatedEnergyWorkInAdministrativeRegion : FactStatus) :
    art12OtherLocalDepartmentsAuthority.expected otherLocalDepartmentsAtOrAboveCountyLevel withinRespectiveScopeOfDuties responsibleForRelatedEnergyWorkInAdministrativeRegion = .established ↔ ((otherLocalDepartmentsAtOrAboveCountyLevel = .established ∧ withinRespectiveScopeOfDuties = .established) ∧ responsibleForRelatedEnergyWorkInAdministrativeRegion = .established) := by
  cases otherLocalDepartmentsAtOrAboveCountyLevel <;> cases withinRespectiveScopeOfDuties <;> cases responsibleForRelatedEnergyWorkInAdministrativeRegion <;> decide

theorem art12_other_local_departments_authority_negated_iff (otherLocalDepartmentsAtOrAboveCountyLevel : FactStatus) (withinRespectiveScopeOfDuties : FactStatus) (responsibleForRelatedEnergyWorkInAdministrativeRegion : FactStatus) :
    art12OtherLocalDepartmentsAuthority.expected otherLocalDepartmentsAtOrAboveCountyLevel withinRespectiveScopeOfDuties responsibleForRelatedEnergyWorkInAdministrativeRegion = .negated ↔ ((otherLocalDepartmentsAtOrAboveCountyLevel = .established ∧ withinRespectiveScopeOfDuties = .established) ∧ responsibleForRelatedEnergyWorkInAdministrativeRegion = .negated) := by
  cases otherLocalDepartmentsAtOrAboveCountyLevel <;> cases withinRespectiveScopeOfDuties <;> cases responsibleForRelatedEnergyWorkInAdministrativeRegion <;> decide

theorem art12_other_local_departments_authority_gate_undetermined_witness :
    art12OtherLocalDepartmentsAuthority.expected .undetermined .established .established = .undetermined ∧
    art12OtherLocalDepartmentsAuthority.expected .established .undetermined .established = .undetermined ∧
    art12OtherLocalDepartmentsAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_other_local_departments_authority_provision_article : art12OtherLocalDepartmentsAuthority.provision.article = .ordinary 12 := by decide

theorem art13_government_publicity_duty_states :
    art13GovernmentPublicityDuty.expected .established .established .established .established = .established ∧
    art13GovernmentPublicityDuty.expected .established .established .established .negated = .negated ∧
    art13GovernmentPublicityDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art13_government_publicity_duty_established_iff (countyGovernmentAndItsDepartments : FactStatus) (publicityByMultipleForms : FactStatus) (enhanceAwarenessOfEnergyConservationAndSecurity : FactStatus) (promoteGreenLowCarbonProductionAndLifestyle : FactStatus) :
    art13GovernmentPublicityDuty.expected countyGovernmentAndItsDepartments publicityByMultipleForms enhanceAwarenessOfEnergyConservationAndSecurity promoteGreenLowCarbonProductionAndLifestyle = .established ↔ (countyGovernmentAndItsDepartments = .established ∧ ((publicityByMultipleForms = .established ∧ enhanceAwarenessOfEnergyConservationAndSecurity = .established) ∧ promoteGreenLowCarbonProductionAndLifestyle = .established)) := by
  cases countyGovernmentAndItsDepartments <;> cases publicityByMultipleForms <;> cases enhanceAwarenessOfEnergyConservationAndSecurity <;> cases promoteGreenLowCarbonProductionAndLifestyle <;> decide

theorem art13_government_publicity_duty_gate_undetermined_witness :
    art13GovernmentPublicityDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art13_government_publicity_duty_provision_article : art13GovernmentPublicityDuty.provision.article = .ordinary 13 := by decide

theorem art13_media_publicity_duty_states :
    art13MediaPublicityDuty.expected .established .established = .established ∧
    art13MediaPublicityDuty.expected .established .negated = .negated ∧
    art13MediaPublicityDuty.expected .established .undetermined = .undetermined := by decide

theorem art13_media_publicity_duty_established_iff (newsMedia : FactStatus) (publicInterestPublicityOnConservationSecurityAndGreenLowCarbon : FactStatus) :
    art13MediaPublicityDuty.expected newsMedia publicInterestPublicityOnConservationSecurityAndGreenLowCarbon = .established ↔ (newsMedia = .established ∧ publicInterestPublicityOnConservationSecurityAndGreenLowCarbon = .established) := by
  cases newsMedia <;> cases publicInterestPublicityOnConservationSecurityAndGreenLowCarbon <;> decide

theorem art13_media_publicity_duty_negated_iff (newsMedia : FactStatus) (publicInterestPublicityOnConservationSecurityAndGreenLowCarbon : FactStatus) :
    art13MediaPublicityDuty.expected newsMedia publicInterestPublicityOnConservationSecurityAndGreenLowCarbon = .negated ↔ (newsMedia = .established ∧ publicInterestPublicityOnConservationSecurityAndGreenLowCarbon = .negated) := by
  cases newsMedia <;> cases publicInterestPublicityOnConservationSecurityAndGreenLowCarbon <;> decide

theorem art13_media_publicity_duty_gate_undetermined_witness :
    art13MediaPublicityDuty.expected .undetermined .established = .undetermined := by decide

theorem art13_media_publicity_duty_provision_article : art13MediaPublicityDuty.provision.article = .ordinary 13 := by decide

theorem art14_commendation_and_reward_states :
    art14CommendationAndReward.expected .established .established .established = .established ∧
    art14CommendationAndReward.expected .established .established .negated = .negated ∧
    art14CommendationAndReward.expected .established .established .undetermined = .undetermined := by decide

theorem art14_commendation_and_reward_established_iff (unitsAndIndividualsWithOutstandingContribution : FactStatus) (accordingToRelevantStateRules : FactStatus) (commendationAndReward : FactStatus) :
    art14CommendationAndReward.expected unitsAndIndividualsWithOutstandingContribution accordingToRelevantStateRules commendationAndReward = .established ↔ ((unitsAndIndividualsWithOutstandingContribution = .established ∧ accordingToRelevantStateRules = .established) ∧ commendationAndReward = .established) := by
  cases unitsAndIndividualsWithOutstandingContribution <;> cases accordingToRelevantStateRules <;> cases commendationAndReward <;> decide

theorem art14_commendation_and_reward_negated_iff (unitsAndIndividualsWithOutstandingContribution : FactStatus) (accordingToRelevantStateRules : FactStatus) (commendationAndReward : FactStatus) :
    art14CommendationAndReward.expected unitsAndIndividualsWithOutstandingContribution accordingToRelevantStateRules commendationAndReward = .negated ↔ ((unitsAndIndividualsWithOutstandingContribution = .established ∧ accordingToRelevantStateRules = .established) ∧ commendationAndReward = .negated) := by
  cases unitsAndIndividualsWithOutstandingContribution <;> cases accordingToRelevantStateRules <;> cases commendationAndReward <;> decide

theorem art14_commendation_and_reward_gate_undetermined_witness :
    art14CommendationAndReward.expected .established .undetermined .established = .undetermined ∧
    art14CommendationAndReward.expected .undetermined .established .established = .undetermined ∧
    art14CommendationAndReward.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art14_commendation_and_reward_provision_article : art14CommendationAndReward.provision.article = .ordinary 14 := by decide

theorem art15_plan_formulation_duty_states :
    art15PlanFormulationDuty.expected .established .established .established = .established ∧
    art15PlanFormulationDuty.expected .established .established .negated = .negated ∧
    art15PlanFormulationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art15_plan_formulation_duty_established_iff (state : FactStatus) (formulateAndImproveEnergyPlans : FactStatus) (guidingDirectingAndRegulatingRoleOfPlans : FactStatus) :
    art15PlanFormulationDuty.expected state formulateAndImproveEnergyPlans guidingDirectingAndRegulatingRoleOfPlans = .established ↔ (state = .established ∧ (formulateAndImproveEnergyPlans = .established ∧ guidingDirectingAndRegulatingRoleOfPlans = .established)) := by
  cases state <;> cases formulateAndImproveEnergyPlans <;> cases guidingDirectingAndRegulatingRoleOfPlans <;> decide

theorem art15_plan_formulation_duty_negated_iff (state : FactStatus) (formulateAndImproveEnergyPlans : FactStatus) (guidingDirectingAndRegulatingRoleOfPlans : FactStatus) :
    art15PlanFormulationDuty.expected state formulateAndImproveEnergyPlans guidingDirectingAndRegulatingRoleOfPlans = .negated ↔ (state = .established ∧ (formulateAndImproveEnergyPlans = .negated ∨ guidingDirectingAndRegulatingRoleOfPlans = .negated)) := by
  cases state <;> cases formulateAndImproveEnergyPlans <;> cases guidingDirectingAndRegulatingRoleOfPlans <;> decide

theorem art15_plan_formulation_duty_gate_undetermined_witness :
    art15PlanFormulationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art15_plan_formulation_duty_provision_article : art15PlanFormulationDuty.provision.article = .ordinary 15 := by decide

theorem art15_plan_category_definition_states :
    art15PlanCategoryDefinition.expected .established .established .established .established .established = .established ∧
    art15PlanCategoryDefinition.expected .established .negated .negated .negated .negated = .negated ∧
    art15PlanCategoryDefinition.expected .established .negated .negated .negated .undetermined = .undetermined ∧
    art15PlanCategoryDefinition.expected .established .established .established .established .undetermined = .established := by decide

theorem art15_plan_category_definition_gate_undetermined_witness :
    art15PlanCategoryDefinition.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art15_plan_category_definition_provision_article : art15PlanCategoryDefinition.provision.article = .ordinary 15 := by decide

theorem art16_comprehensive_plan_compilation_authority_states :
    art16ComprehensivePlanCompilationAuthority.expected .established .established = .established ∧
    art16ComprehensivePlanCompilationAuthority.expected .established .negated = .negated ∧
    art16ComprehensivePlanCompilationAuthority.expected .established .undetermined = .undetermined := by decide

theorem art16_comprehensive_plan_compilation_authority_established_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (organizeCompilationOfNationalComprehensiveEnergyPlan : FactStatus) :
    art16ComprehensivePlanCompilationAuthority.expected stateCouncilEnergyDepartmentJointlyWithDepartments organizeCompilationOfNationalComprehensiveEnergyPlan = .established ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ organizeCompilationOfNationalComprehensiveEnergyPlan = .established) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases organizeCompilationOfNationalComprehensiveEnergyPlan <;> decide

theorem art16_comprehensive_plan_compilation_authority_negated_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (organizeCompilationOfNationalComprehensiveEnergyPlan : FactStatus) :
    art16ComprehensivePlanCompilationAuthority.expected stateCouncilEnergyDepartmentJointlyWithDepartments organizeCompilationOfNationalComprehensiveEnergyPlan = .negated ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ organizeCompilationOfNationalComprehensiveEnergyPlan = .negated) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases organizeCompilationOfNationalComprehensiveEnergyPlan <;> decide

theorem art16_comprehensive_plan_compilation_authority_gate_undetermined_witness :
    art16ComprehensivePlanCompilationAuthority.expected .undetermined .established = .undetermined := by decide

theorem art16_comprehensive_plan_compilation_authority_provision_article : art16ComprehensivePlanCompilationAuthority.provision.article = .ordinary 16 := by decide

theorem art16_comprehensive_plan_basis_duty_states :
    art16ComprehensivePlanBasisDuty.expected .established .established .established = .established ∧
    art16ComprehensivePlanBasisDuty.expected .established .established .negated = .negated ∧
    art16ComprehensivePlanBasisDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art16_comprehensive_plan_basis_duty_established_iff (nationalComprehensiveEnergyPlan : FactStatus) (compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan : FactStatus) (coordinatedWithTerritorialSpaceAndRelatedPlans : FactStatus) :
    art16ComprehensivePlanBasisDuty.expected nationalComprehensiveEnergyPlan compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan coordinatedWithTerritorialSpaceAndRelatedPlans = .established ↔ (nationalComprehensiveEnergyPlan = .established ∧ (compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan = .established ∧ coordinatedWithTerritorialSpaceAndRelatedPlans = .established)) := by
  cases nationalComprehensiveEnergyPlan <;> cases compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan <;> cases coordinatedWithTerritorialSpaceAndRelatedPlans <;> decide

theorem art16_comprehensive_plan_basis_duty_negated_iff (nationalComprehensiveEnergyPlan : FactStatus) (compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan : FactStatus) (coordinatedWithTerritorialSpaceAndRelatedPlans : FactStatus) :
    art16ComprehensivePlanBasisDuty.expected nationalComprehensiveEnergyPlan compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan coordinatedWithTerritorialSpaceAndRelatedPlans = .negated ↔ (nationalComprehensiveEnergyPlan = .established ∧ (compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan = .negated ∨ coordinatedWithTerritorialSpaceAndRelatedPlans = .negated)) := by
  cases nationalComprehensiveEnergyPlan <;> cases compiledOnBasisOfNationalEconomicAndSocialDevelopmentPlan <;> cases coordinatedWithTerritorialSpaceAndRelatedPlans <;> decide

theorem art16_comprehensive_plan_basis_duty_gate_undetermined_witness :
    art16ComprehensivePlanBasisDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art16_comprehensive_plan_basis_duty_provision_article : art16ComprehensivePlanBasisDuty.provision.article = .ordinary 16 := by decide

theorem art16_sectoral_plan_compilation_authority_states :
    art16SectoralPlanCompilationAuthority.expected .established .established .established = .established ∧
    art16SectoralPlanCompilationAuthority.expected .established .established .negated = .negated ∧
    art16SectoralPlanCompilationAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art16_sectoral_plan_compilation_authority_established_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (basedOnNationalComprehensiveEnergyPlan : FactStatus) (organizeCompilationOfNationalSectoralEnergyPlan : FactStatus) :
    art16SectoralPlanCompilationAuthority.expected stateCouncilEnergyDepartmentJointlyWithDepartments basedOnNationalComprehensiveEnergyPlan organizeCompilationOfNationalSectoralEnergyPlan = .established ↔ ((stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ basedOnNationalComprehensiveEnergyPlan = .established) ∧ organizeCompilationOfNationalSectoralEnergyPlan = .established) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases basedOnNationalComprehensiveEnergyPlan <;> cases organizeCompilationOfNationalSectoralEnergyPlan <;> decide

theorem art16_sectoral_plan_compilation_authority_negated_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (basedOnNationalComprehensiveEnergyPlan : FactStatus) (organizeCompilationOfNationalSectoralEnergyPlan : FactStatus) :
    art16SectoralPlanCompilationAuthority.expected stateCouncilEnergyDepartmentJointlyWithDepartments basedOnNationalComprehensiveEnergyPlan organizeCompilationOfNationalSectoralEnergyPlan = .negated ↔ ((stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ basedOnNationalComprehensiveEnergyPlan = .established) ∧ organizeCompilationOfNationalSectoralEnergyPlan = .negated) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases basedOnNationalComprehensiveEnergyPlan <;> cases organizeCompilationOfNationalSectoralEnergyPlan <;> decide

theorem art16_sectoral_plan_compilation_authority_gate_undetermined_witness :
    art16SectoralPlanCompilationAuthority.expected .established .undetermined .established = .undetermined ∧
    art16SectoralPlanCompilationAuthority.expected .undetermined .established .established = .undetermined ∧
    art16SectoralPlanCompilationAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_sectoral_plan_compilation_authority_provision_article : art16SectoralPlanCompilationAuthority.provision.article = .ordinary 16 := by decide

theorem art16_regional_plan_discretion_states :
    art16RegionalPlanDiscretion.expected .established .established .established = .established ∧
    art16RegionalPlanDiscretion.expected .established .established .negated = .negated ∧
    art16RegionalPlanDiscretion.expected .established .established .undetermined = .undetermined := by decide

theorem art16_regional_plan_discretion_established_iff (jointAuthoritiesForCrossProvincialRegionalPlan : FactStatus) (basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc : FactStatus) (mayCompileCrossProvincialRegionalEnergyPlan : FactStatus) :
    art16RegionalPlanDiscretion.expected jointAuthoritiesForCrossProvincialRegionalPlan basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc mayCompileCrossProvincialRegionalEnergyPlan = .established ↔ ((jointAuthoritiesForCrossProvincialRegionalPlan = .established ∧ basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc = .established) ∧ mayCompileCrossProvincialRegionalEnergyPlan = .established) := by
  cases jointAuthoritiesForCrossProvincialRegionalPlan <;> cases basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc <;> cases mayCompileCrossProvincialRegionalEnergyPlan <;> decide

theorem art16_regional_plan_discretion_negated_iff (jointAuthoritiesForCrossProvincialRegionalPlan : FactStatus) (basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc : FactStatus) (mayCompileCrossProvincialRegionalEnergyPlan : FactStatus) :
    art16RegionalPlanDiscretion.expected jointAuthoritiesForCrossProvincialRegionalPlan basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc mayCompileCrossProvincialRegionalEnergyPlan = .negated ↔ ((jointAuthoritiesForCrossProvincialRegionalPlan = .established ∧ basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc = .established) ∧ mayCompileCrossProvincialRegionalEnergyPlan = .negated) := by
  cases jointAuthoritiesForCrossProvincialRegionalPlan <;> cases basedOnRegionalEconomicSocialNeedsAndResourceEndowmentEtc <;> cases mayCompileCrossProvincialRegionalEnergyPlan <;> decide

theorem art16_regional_plan_discretion_gate_undetermined_witness :
    art16RegionalPlanDiscretion.expected .established .undetermined .established = .undetermined ∧
    art16RegionalPlanDiscretion.expected .undetermined .established .established = .undetermined ∧
    art16RegionalPlanDiscretion.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_regional_plan_discretion_provision_article : art16RegionalPlanDiscretion.provision.article = .ordinary 16 := by decide

theorem art16_regional_plan_conformity_duty_states :
    art16RegionalPlanConformityDuty.expected .established .established .established = .established ∧
    art16RegionalPlanConformityDuty.expected .established .established .negated = .negated ∧
    art16RegionalPlanConformityDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art16_regional_plan_conformity_duty_established_iff (regionalEnergyPlan : FactStatus) (conformToNationalComprehensiveEnergyPlan : FactStatus) (coordinateWithRelatedNationalSectoralEnergyPlans : FactStatus) :
    art16RegionalPlanConformityDuty.expected regionalEnergyPlan conformToNationalComprehensiveEnergyPlan coordinateWithRelatedNationalSectoralEnergyPlans = .established ↔ (regionalEnergyPlan = .established ∧ (conformToNationalComprehensiveEnergyPlan = .established ∧ coordinateWithRelatedNationalSectoralEnergyPlans = .established)) := by
  cases regionalEnergyPlan <;> cases conformToNationalComprehensiveEnergyPlan <;> cases coordinateWithRelatedNationalSectoralEnergyPlans <;> decide

theorem art16_regional_plan_conformity_duty_negated_iff (regionalEnergyPlan : FactStatus) (conformToNationalComprehensiveEnergyPlan : FactStatus) (coordinateWithRelatedNationalSectoralEnergyPlans : FactStatus) :
    art16RegionalPlanConformityDuty.expected regionalEnergyPlan conformToNationalComprehensiveEnergyPlan coordinateWithRelatedNationalSectoralEnergyPlans = .negated ↔ (regionalEnergyPlan = .established ∧ (conformToNationalComprehensiveEnergyPlan = .negated ∨ coordinateWithRelatedNationalSectoralEnergyPlans = .negated)) := by
  cases regionalEnergyPlan <;> cases conformToNationalComprehensiveEnergyPlan <;> cases coordinateWithRelatedNationalSectoralEnergyPlans <;> decide

theorem art16_regional_plan_conformity_duty_gate_undetermined_witness :
    art16RegionalPlanConformityDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art16_regional_plan_conformity_duty_provision_article : art16RegionalPlanConformityDuty.provision.article = .ordinary 16 := by decide

theorem art17_provincial_plan_compilation_authority_states :
    art17ProvincialPlanCompilationAuthority.expected .established .established .established = .established ∧
    art17ProvincialPlanCompilationAuthority.expected .established .established .negated = .negated ∧
    art17ProvincialPlanCompilationAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art17_provincial_plan_compilation_authority_established_iff (provincialEnergyDepartmentJointlyWithDepartments : FactStatus) (basedOnNationalComprehensiveSectoralAndRegionalPlans : FactStatus) (organizeCompilationOfProvincialEnergyPlan : FactStatus) :
    art17ProvincialPlanCompilationAuthority.expected provincialEnergyDepartmentJointlyWithDepartments basedOnNationalComprehensiveSectoralAndRegionalPlans organizeCompilationOfProvincialEnergyPlan = .established ↔ ((provincialEnergyDepartmentJointlyWithDepartments = .established ∧ basedOnNationalComprehensiveSectoralAndRegionalPlans = .established) ∧ organizeCompilationOfProvincialEnergyPlan = .established) := by
  cases provincialEnergyDepartmentJointlyWithDepartments <;> cases basedOnNationalComprehensiveSectoralAndRegionalPlans <;> cases organizeCompilationOfProvincialEnergyPlan <;> decide

theorem art17_provincial_plan_compilation_authority_negated_iff (provincialEnergyDepartmentJointlyWithDepartments : FactStatus) (basedOnNationalComprehensiveSectoralAndRegionalPlans : FactStatus) (organizeCompilationOfProvincialEnergyPlan : FactStatus) :
    art17ProvincialPlanCompilationAuthority.expected provincialEnergyDepartmentJointlyWithDepartments basedOnNationalComprehensiveSectoralAndRegionalPlans organizeCompilationOfProvincialEnergyPlan = .negated ↔ ((provincialEnergyDepartmentJointlyWithDepartments = .established ∧ basedOnNationalComprehensiveSectoralAndRegionalPlans = .established) ∧ organizeCompilationOfProvincialEnergyPlan = .negated) := by
  cases provincialEnergyDepartmentJointlyWithDepartments <;> cases basedOnNationalComprehensiveSectoralAndRegionalPlans <;> cases organizeCompilationOfProvincialEnergyPlan <;> decide

theorem art17_provincial_plan_compilation_authority_gate_undetermined_witness :
    art17ProvincialPlanCompilationAuthority.expected .established .undetermined .established = .undetermined ∧
    art17ProvincialPlanCompilationAuthority.expected .undetermined .established .established = .undetermined ∧
    art17ProvincialPlanCompilationAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_provincial_plan_compilation_authority_provision_article : art17ProvincialPlanCompilationAuthority.provision.article = .ordinary 17 := by decide

theorem art17_city_county_plan_procedure_states :
    art17CityCountyPlanProcedure.expected .established .established .established = .established ∧
    art17CityCountyPlanProcedure.expected .established .established .negated = .negated ∧
    art17CityCountyPlanProcedure.expected .established .established .undetermined = .undetermined := by decide

theorem art17_city_county_plan_procedure_established_iff (cityOrCountyGovernmentNeedsToCompileEnergyPlan : FactStatus) (accordingToProvincialGovernmentRules : FactStatus) (executionOfPlanCompilation : FactStatus) :
    art17CityCountyPlanProcedure.expected cityOrCountyGovernmentNeedsToCompileEnergyPlan accordingToProvincialGovernmentRules executionOfPlanCompilation = .established ↔ ((cityOrCountyGovernmentNeedsToCompileEnergyPlan = .established ∧ accordingToProvincialGovernmentRules = .established) ∧ executionOfPlanCompilation = .established) := by
  cases cityOrCountyGovernmentNeedsToCompileEnergyPlan <;> cases accordingToProvincialGovernmentRules <;> cases executionOfPlanCompilation <;> decide

theorem art17_city_county_plan_procedure_negated_iff (cityOrCountyGovernmentNeedsToCompileEnergyPlan : FactStatus) (accordingToProvincialGovernmentRules : FactStatus) (executionOfPlanCompilation : FactStatus) :
    art17CityCountyPlanProcedure.expected cityOrCountyGovernmentNeedsToCompileEnergyPlan accordingToProvincialGovernmentRules executionOfPlanCompilation = .negated ↔ ((cityOrCountyGovernmentNeedsToCompileEnergyPlan = .established ∧ accordingToProvincialGovernmentRules = .established) ∧ executionOfPlanCompilation = .negated) := by
  cases cityOrCountyGovernmentNeedsToCompileEnergyPlan <;> cases accordingToProvincialGovernmentRules <;> cases executionOfPlanCompilation <;> decide

theorem art17_city_county_plan_procedure_gate_undetermined_witness :
    art17CityCountyPlanProcedure.expected .established .undetermined .established = .undetermined ∧
    art17CityCountyPlanProcedure.expected .undetermined .established .established = .undetermined ∧
    art17CityCountyPlanProcedure.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_city_county_plan_procedure_provision_article : art17CityCountyPlanProcedure.provision.article = .ordinary 17 := by decide

theorem art18_compilation_principles_duty_states :
    art18CompilationPrinciplesDuty.expected .established .established .established .established = .established ∧
    art18CompilationPrinciplesDuty.expected .established .established .established .negated = .negated ∧
    art18CompilationPrinciplesDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art18_compilation_principles_duty_established_iff (compilingEnergyPlan : FactStatus) (followEnergyDevelopmentLaws : FactStatus) (persistInOverallConsideration : FactStatus) (strengthenScientificDemonstration : FactStatus) :
    art18CompilationPrinciplesDuty.expected compilingEnergyPlan followEnergyDevelopmentLaws persistInOverallConsideration strengthenScientificDemonstration = .established ↔ (compilingEnergyPlan = .established ∧ ((followEnergyDevelopmentLaws = .established ∧ persistInOverallConsideration = .established) ∧ strengthenScientificDemonstration = .established)) := by
  cases compilingEnergyPlan <;> cases followEnergyDevelopmentLaws <;> cases persistInOverallConsideration <;> cases strengthenScientificDemonstration <;> decide

theorem art18_compilation_principles_duty_gate_undetermined_witness :
    art18CompilationPrinciplesDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art18_compilation_principles_duty_provision_article : art18CompilationPrinciplesDuty.provision.article = .ordinary 18 := by decide

theorem art18_solicit_opinions_duty_states :
    art18SolicitOpinionsDuty.expected .established .established .established = .established ∧
    art18SolicitOpinionsDuty.expected .established .established .negated = .negated ∧
    art18SolicitOpinionsDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art18_solicit_opinions_duty_established_iff (departmentOrganizingPlanCompilation : FactStatus) (solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts : FactStatus) (openEnumerationAndSoOn : FactStatus) :
    art18SolicitOpinionsDuty.expected departmentOrganizingPlanCompilation solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts openEnumerationAndSoOn = .established ↔ (departmentOrganizingPlanCompilation = .established ∧ (solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts = .established ∧ openEnumerationAndSoOn = .established)) := by
  cases departmentOrganizingPlanCompilation <;> cases solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts <;> cases openEnumerationAndSoOn <;> decide

theorem art18_solicit_opinions_duty_negated_iff (departmentOrganizingPlanCompilation : FactStatus) (solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts : FactStatus) (openEnumerationAndSoOn : FactStatus) :
    art18SolicitOpinionsDuty.expected departmentOrganizingPlanCompilation solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts openEnumerationAndSoOn = .negated ↔ (departmentOrganizingPlanCompilation = .established ∧ (solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts = .negated ∨ openEnumerationAndSoOn = .negated)) := by
  cases departmentOrganizingPlanCompilation <;> cases solicitOpinionsFromDepartmentsEnterprisesIndustryOrganizationsAndExperts <;> cases openEnumerationAndSoOn <;> decide

theorem art18_solicit_opinions_duty_gate_undetermined_witness :
    art18SolicitOpinionsDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art18_solicit_opinions_duty_provision_article : art18SolicitOpinionsDuty.provision.article = .ordinary 18 := by decide

theorem art18_plan_content_duty_states :
    art18PlanContentDuty.expected .established .established .established .established = .established ∧
    art18PlanContentDuty.expected .established .established .established .negated = .negated ∧
    art18PlanContentDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art18_plan_content_duty_established_iff (energyPlan : FactStatus) (specifyObjectivesAndMajorTasks : FactStatus) (specifyRegionalLayoutKeyProjectsAndSafeguardMeasures : FactStatus) (openEnumerationOfContent : FactStatus) :
    art18PlanContentDuty.expected energyPlan specifyObjectivesAndMajorTasks specifyRegionalLayoutKeyProjectsAndSafeguardMeasures openEnumerationOfContent = .established ↔ (energyPlan = .established ∧ ((specifyObjectivesAndMajorTasks = .established ∧ specifyRegionalLayoutKeyProjectsAndSafeguardMeasures = .established) ∧ openEnumerationOfContent = .established)) := by
  cases energyPlan <;> cases specifyObjectivesAndMajorTasks <;> cases specifyRegionalLayoutKeyProjectsAndSafeguardMeasures <;> cases openEnumerationOfContent <;> decide

theorem art18_plan_content_duty_gate_undetermined_witness :
    art18PlanContentDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art18_plan_content_duty_provision_article : art18PlanContentDuty.provision.article = .ordinary 18 := by decide

theorem art19_plan_approval_procedure_states :
    art19PlanApprovalProcedure.expected .established .established .established = .established ∧
    art19PlanApprovalProcedure.expected .established .established .negated = .negated ∧
    art19PlanApprovalProcedure.expected .established .established .undetermined = .undetermined := by decide

theorem art19_plan_approval_procedure_established_iff (energyPlan : FactStatus) (approvalByPrescribedAuthorityAndProcedure : FactStatus) (implementationAfterApproval : FactStatus) :
    art19PlanApprovalProcedure.expected energyPlan approvalByPrescribedAuthorityAndProcedure implementationAfterApproval = .established ↔ ((energyPlan = .established ∧ approvalByPrescribedAuthorityAndProcedure = .established) ∧ implementationAfterApproval = .established) := by
  cases energyPlan <;> cases approvalByPrescribedAuthorityAndProcedure <;> cases implementationAfterApproval <;> decide

theorem art19_plan_approval_procedure_negated_iff (energyPlan : FactStatus) (approvalByPrescribedAuthorityAndProcedure : FactStatus) (implementationAfterApproval : FactStatus) :
    art19PlanApprovalProcedure.expected energyPlan approvalByPrescribedAuthorityAndProcedure implementationAfterApproval = .negated ↔ ((energyPlan = .established ∧ approvalByPrescribedAuthorityAndProcedure = .established) ∧ implementationAfterApproval = .negated) := by
  cases energyPlan <;> cases approvalByPrescribedAuthorityAndProcedure <;> cases implementationAfterApproval <;> decide

theorem art19_plan_approval_procedure_gate_undetermined_witness :
    art19PlanApprovalProcedure.expected .established .undetermined .established = .undetermined ∧
    art19PlanApprovalProcedure.expected .undetermined .established .established = .undetermined ∧
    art19PlanApprovalProcedure.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_plan_approval_procedure_provision_article : art19PlanApprovalProcedure.provision.article = .ordinary 19 := by decide

theorem art19_approved_plan_publication_duty_states :
    art19ApprovedPlanPublicationDuty.expected .established .established = .established ∧
    art19ApprovedPlanPublicationDuty.expected .established .negated = .negated ∧
    art19ApprovedPlanPublicationDuty.expected .established .undetermined = .undetermined := by decide

theorem art19_approved_plan_publication_duty_established_iff (approvedEnergyPlan : FactStatus) (publishedAccordingToRules : FactStatus) :
    art19ApprovedPlanPublicationDuty.expected approvedEnergyPlan publishedAccordingToRules = .established ↔ (approvedEnergyPlan = .established ∧ publishedAccordingToRules = .established) := by
  cases approvedEnergyPlan <;> cases publishedAccordingToRules <;> decide

theorem art19_approved_plan_publication_duty_negated_iff (approvedEnergyPlan : FactStatus) (publishedAccordingToRules : FactStatus) :
    art19ApprovedPlanPublicationDuty.expected approvedEnergyPlan publishedAccordingToRules = .negated ↔ (approvedEnergyPlan = .established ∧ publishedAccordingToRules = .negated) := by
  cases approvedEnergyPlan <;> cases publishedAccordingToRules <;> decide

theorem art19_approved_plan_publication_duty_gate_undetermined_witness :
    art19ApprovedPlanPublicationDuty.expected .undetermined .established = .undetermined := by decide

theorem art19_approved_plan_publication_duty_provision_article : art19ApprovedPlanPublicationDuty.provision.article = .ordinary 19 := by decide

theorem art20_implementation_evaluation_duty_states :
    art20ImplementationEvaluationDuty.expected .established .established = .established ∧
    art20ImplementationEvaluationDuty.expected .established .negated = .negated ∧
    art20ImplementationEvaluationDuty.expected .established .undetermined = .undetermined := by decide

theorem art20_implementation_evaluation_duty_established_iff (departmentOrganizingPlanCompilation : FactStatus) (organizeEvaluationOfPlanImplementation : FactStatus) :
    art20ImplementationEvaluationDuty.expected departmentOrganizingPlanCompilation organizeEvaluationOfPlanImplementation = .established ↔ (departmentOrganizingPlanCompilation = .established ∧ organizeEvaluationOfPlanImplementation = .established) := by
  cases departmentOrganizingPlanCompilation <;> cases organizeEvaluationOfPlanImplementation <;> decide

theorem art20_implementation_evaluation_duty_negated_iff (departmentOrganizingPlanCompilation : FactStatus) (organizeEvaluationOfPlanImplementation : FactStatus) :
    art20ImplementationEvaluationDuty.expected departmentOrganizingPlanCompilation organizeEvaluationOfPlanImplementation = .negated ↔ (departmentOrganizingPlanCompilation = .established ∧ organizeEvaluationOfPlanImplementation = .negated) := by
  cases departmentOrganizingPlanCompilation <;> cases organizeEvaluationOfPlanImplementation <;> decide

theorem art20_implementation_evaluation_duty_gate_undetermined_witness :
    art20ImplementationEvaluationDuty.expected .undetermined .established = .undetermined := by decide

theorem art20_implementation_evaluation_duty_provision_article : art20ImplementationEvaluationDuty.provision.article = .ordinary 20 := by decide

theorem art20_plan_adjustment_procedure_states :
    (art20PlanAdjustmentProcedure.expected .established .established .established .established).1 = .established ∧ (art20PlanAdjustmentProcedure.expected .established .established .established .established).2 = .established ∧
    (art20PlanAdjustmentProcedure.expected .established .established .established .negated).1 = .negated ∧ (art20PlanAdjustmentProcedure.expected .established .established .established .negated).2 = .negated ∧
    (art20PlanAdjustmentProcedure.expected .established .established .established .undetermined).1 = .undetermined ∧ (art20PlanAdjustmentProcedure.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art20_plan_adjustment_procedure_components_distinct :
    (art20PlanAdjustmentProcedure.expected .established .established .negated .established).1 = .established ∧ (art20PlanAdjustmentProcedure.expected .established .established .negated .established).2 = .undetermined := by decide

theorem art20_plan_adjustment_procedure_gate_undetermined_witness :
    (art20PlanAdjustmentProcedure.expected .undetermined .established .established .established).1 = .undetermined ∧ (art20PlanAdjustmentProcedure.expected .undetermined .established .established .established).2 = .established ∧
    (art20PlanAdjustmentProcedure.expected .established .undetermined .established .established).1 = .undetermined ∧ (art20PlanAdjustmentProcedure.expected .established .undetermined .established .established).2 = .established ∧
    (art20PlanAdjustmentProcedure.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art20PlanAdjustmentProcedure.expected .undetermined .undetermined .established .established).2 = .established ∧
    (art20PlanAdjustmentProcedure.expected .established .established .undetermined .established).1 = .established ∧ (art20PlanAdjustmentProcedure.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art20_plan_adjustment_procedure_provision_article : art20PlanAdjustmentProcedure.provision.article = .ordinary 20 := by decide

theorem art21_development_and_utilisation_policy_duty_states :
    art21DevelopmentAndUtilisationPolicyDuty.expected .established .established .established .established = .established ∧
    art21DevelopmentAndUtilisationPolicyDuty.expected .established .established .established .negated = .negated ∧
    art21DevelopmentAndUtilisationPolicyDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art21_development_and_utilisation_policy_duty_established_iff (state : FactStatus) (basedOnResourceEndowmentAndSustainableDevelopmentNeeds : FactStatus) (coordinateEnergySecurityStructureTransitionConservationAndEcology : FactStatus) (formulateAndImprovePoliciesByCategory : FactStatus) :
    art21DevelopmentAndUtilisationPolicyDuty.expected state basedOnResourceEndowmentAndSustainableDevelopmentNeeds coordinateEnergySecurityStructureTransitionConservationAndEcology formulateAndImprovePoliciesByCategory = .established ↔ ((state = .established ∧ basedOnResourceEndowmentAndSustainableDevelopmentNeeds = .established) ∧ (coordinateEnergySecurityStructureTransitionConservationAndEcology = .established ∧ formulateAndImprovePoliciesByCategory = .established)) := by
  cases state <;> cases basedOnResourceEndowmentAndSustainableDevelopmentNeeds <;> cases coordinateEnergySecurityStructureTransitionConservationAndEcology <;> cases formulateAndImprovePoliciesByCategory <;> decide

theorem art21_development_and_utilisation_policy_duty_gate_undetermined_witness :
    art21DevelopmentAndUtilisationPolicyDuty.expected .established .undetermined .established .established = .undetermined ∧
    art21DevelopmentAndUtilisationPolicyDuty.expected .undetermined .established .established .established = .undetermined ∧
    art21DevelopmentAndUtilisationPolicyDuty.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art21_development_and_utilisation_policy_duty_provision_article : art21DevelopmentAndUtilisationPolicyDuty.provision.article = .ordinary 21 := by decide

theorem art22_non_fossil_target_duty_states :
    art22NonFossilTargetDuty.expected .established .established .established .established = .established ∧
    art22NonFossilTargetDuty.expected .established .established .established .negated = .negated ∧
    art22NonFossilTargetDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art22_non_fossil_target_duty_established_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (formulateMediumAndLongTermNonFossilDevelopmentTarget : FactStatus) (annualMonitoringOfNonFossilDevelopment : FactStatus) (publishToSociety : FactStatus) :
    art22NonFossilTargetDuty.expected stateCouncilEnergyDepartmentJointlyWithDepartments formulateMediumAndLongTermNonFossilDevelopmentTarget annualMonitoringOfNonFossilDevelopment publishToSociety = .established ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ ((formulateMediumAndLongTermNonFossilDevelopmentTarget = .established ∧ annualMonitoringOfNonFossilDevelopment = .established) ∧ publishToSociety = .established)) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases formulateMediumAndLongTermNonFossilDevelopmentTarget <;> cases annualMonitoringOfNonFossilDevelopment <;> cases publishToSociety <;> decide

theorem art22_non_fossil_target_duty_gate_undetermined_witness :
    art22NonFossilTargetDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art22_non_fossil_target_duty_provision_article : art22NonFossilTargetDuty.provision.article = .ordinary 22 := by decide

theorem art23_renewable_minimum_share_duty_states :
    art23RenewableMinimumShareDuty.expected .established .established .established = .established ∧
    art23RenewableMinimumShareDuty.expected .established .established .negated = .negated ∧
    art23RenewableMinimumShareDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art23_renewable_minimum_share_duty_established_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (formulateMinimumShareTargetOfRenewablesInEnergyConsumption : FactStatus) (organizeImplementationOfTarget : FactStatus) :
    art23RenewableMinimumShareDuty.expected stateCouncilEnergyDepartmentJointlyWithDepartments formulateMinimumShareTargetOfRenewablesInEnergyConsumption organizeImplementationOfTarget = .established ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ (formulateMinimumShareTargetOfRenewablesInEnergyConsumption = .established ∧ organizeImplementationOfTarget = .established)) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases formulateMinimumShareTargetOfRenewablesInEnergyConsumption <;> cases organizeImplementationOfTarget <;> decide

theorem art23_renewable_minimum_share_duty_negated_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (formulateMinimumShareTargetOfRenewablesInEnergyConsumption : FactStatus) (organizeImplementationOfTarget : FactStatus) :
    art23RenewableMinimumShareDuty.expected stateCouncilEnergyDepartmentJointlyWithDepartments formulateMinimumShareTargetOfRenewablesInEnergyConsumption organizeImplementationOfTarget = .negated ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ (formulateMinimumShareTargetOfRenewablesInEnergyConsumption = .negated ∨ organizeImplementationOfTarget = .negated)) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases formulateMinimumShareTargetOfRenewablesInEnergyConsumption <;> cases organizeImplementationOfTarget <;> decide

theorem art23_renewable_minimum_share_duty_gate_undetermined_witness :
    art23RenewableMinimumShareDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art23_renewable_minimum_share_duty_provision_article : art23RenewableMinimumShareDuty.provision.article = .ordinary 23 := by decide

theorem art23_consumption_guarantee_mechanism_states :
    art23ConsumptionGuaranteeMechanism.expected .established .established = .established ∧
    art23ConsumptionGuaranteeMechanism.expected .established .negated = .negated ∧
    art23ConsumptionGuaranteeMechanism.expected .established .undetermined = .undetermined := by decide

theorem art23_consumption_guarantee_mechanism_established_iff (state : FactStatus) (improveRenewableElectricityConsumptionGuaranteeMechanism : FactStatus) :
    art23ConsumptionGuaranteeMechanism.expected state improveRenewableElectricityConsumptionGuaranteeMechanism = .established ↔ (state = .established ∧ improveRenewableElectricityConsumptionGuaranteeMechanism = .established) := by
  cases state <;> cases improveRenewableElectricityConsumptionGuaranteeMechanism <;> decide

theorem art23_consumption_guarantee_mechanism_negated_iff (state : FactStatus) (improveRenewableElectricityConsumptionGuaranteeMechanism : FactStatus) :
    art23ConsumptionGuaranteeMechanism.expected state improveRenewableElectricityConsumptionGuaranteeMechanism = .negated ↔ (state = .established ∧ improveRenewableElectricityConsumptionGuaranteeMechanism = .negated) := by
  cases state <;> cases improveRenewableElectricityConsumptionGuaranteeMechanism <;> decide

theorem art23_consumption_guarantee_mechanism_gate_undetermined_witness :
    art23ConsumptionGuaranteeMechanism.expected .undetermined .established = .undetermined := by decide

theorem art23_consumption_guarantee_mechanism_provision_article : art23ConsumptionGuaranteeMechanism.provision.article = .ordinary 23 := by decide

theorem art23_consumption_responsibility_duty_states :
    art23ConsumptionResponsibilityDuty.expected .established .established .established .established = .established ∧
    art23ConsumptionResponsibilityDuty.expected .established .established .established .negated = .negated ∧
    art23ConsumptionResponsibilityDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art23_consumption_responsibility_duty_established_iff (powerSupplySellingEnterprisesRelevantUsersAndSelfSupplyEnterprises : FactStatus) (accordingToRelevantStateRules : FactStatus) (bearResponsibilityForConsumingRenewableElectricity : FactStatus) (openEnumerationOfSubjects : FactStatus) :
    art23ConsumptionResponsibilityDuty.expected powerSupplySellingEnterprisesRelevantUsersAndSelfSupplyEnterprises accordingToRelevantStateRules bearResponsibilityForConsumingRenewableElectricity openEnumerationOfSubjects = .established ↔ ((powerSupplySellingEnterprisesRelevantUsersAndSelfSupplyEnterprises = .established ∧ accordingToRelevantStateRules = .established) ∧ (bearResponsibilityForConsumingRenewableElectricity = .established ∧ openEnumerationOfSubjects = .established)) := by
  cases powerSupplySellingEnterprisesRelevantUsersAndSelfSupplyEnterprises <;> cases accordingToRelevantStateRules <;> cases bearResponsibilityForConsumingRenewableElectricity <;> cases openEnumerationOfSubjects <;> decide

theorem art23_consumption_responsibility_duty_gate_undetermined_witness :
    art23ConsumptionResponsibilityDuty.expected .established .undetermined .established .established = .undetermined ∧
    art23ConsumptionResponsibilityDuty.expected .undetermined .established .established .established = .undetermined ∧
    art23ConsumptionResponsibilityDuty.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art23_consumption_responsibility_duty_provision_article : art23ConsumptionResponsibilityDuty.provision.article = .ordinary 23 := by decide

theorem art23_monitoring_and_assessment_duty_states :
    art23MonitoringAndAssessmentDuty.expected .established .established .established = .established ∧
    art23MonitoringAndAssessmentDuty.expected .established .established .negated = .negated ∧
    art23MonitoringAndAssessmentDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art23_monitoring_and_assessment_duty_established_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (monitorImplementationOfMinimumShareTarget : FactStatus) (assessImplementationOfConsumptionResponsibility : FactStatus) :
    art23MonitoringAndAssessmentDuty.expected stateCouncilEnergyDepartmentJointlyWithDepartments monitorImplementationOfMinimumShareTarget assessImplementationOfConsumptionResponsibility = .established ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ (monitorImplementationOfMinimumShareTarget = .established ∧ assessImplementationOfConsumptionResponsibility = .established)) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases monitorImplementationOfMinimumShareTarget <;> cases assessImplementationOfConsumptionResponsibility <;> decide

theorem art23_monitoring_and_assessment_duty_negated_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (monitorImplementationOfMinimumShareTarget : FactStatus) (assessImplementationOfConsumptionResponsibility : FactStatus) :
    art23MonitoringAndAssessmentDuty.expected stateCouncilEnergyDepartmentJointlyWithDepartments monitorImplementationOfMinimumShareTarget assessImplementationOfConsumptionResponsibility = .negated ↔ (stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ (monitorImplementationOfMinimumShareTarget = .negated ∨ assessImplementationOfConsumptionResponsibility = .negated)) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases monitorImplementationOfMinimumShareTarget <;> cases assessImplementationOfConsumptionResponsibility <;> decide

theorem art23_monitoring_and_assessment_duty_gate_undetermined_witness :
    art23MonitoringAndAssessmentDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art23_monitoring_and_assessment_duty_provision_article : art23MonitoringAndAssessmentDuty.provision.article = .ordinary 23 := by decide

theorem art24_hydropower_coordination_duty_states :
    art24HydropowerCoordinationDuty.expected .established .established .established = .established ∧
    art24HydropowerCoordinationDuty.expected .established .established .negated = .negated ∧
    art24HydropowerCoordinationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art24_hydropower_coordination_duty_established_iff (state : FactStatus) (coordinateHydropowerDevelopmentAndEcologicalProtection : FactStatus) (strictlyControlSmallHydropowerStationConstruction : FactStatus) :
    art24HydropowerCoordinationDuty.expected state coordinateHydropowerDevelopmentAndEcologicalProtection strictlyControlSmallHydropowerStationConstruction = .established ↔ (state = .established ∧ (coordinateHydropowerDevelopmentAndEcologicalProtection = .established ∧ strictlyControlSmallHydropowerStationConstruction = .established)) := by
  cases state <;> cases coordinateHydropowerDevelopmentAndEcologicalProtection <;> cases strictlyControlSmallHydropowerStationConstruction <;> decide

theorem art24_hydropower_coordination_duty_negated_iff (state : FactStatus) (coordinateHydropowerDevelopmentAndEcologicalProtection : FactStatus) (strictlyControlSmallHydropowerStationConstruction : FactStatus) :
    art24HydropowerCoordinationDuty.expected state coordinateHydropowerDevelopmentAndEcologicalProtection strictlyControlSmallHydropowerStationConstruction = .negated ↔ (state = .established ∧ (coordinateHydropowerDevelopmentAndEcologicalProtection = .negated ∨ strictlyControlSmallHydropowerStationConstruction = .negated)) := by
  cases state <;> cases coordinateHydropowerDevelopmentAndEcologicalProtection <;> cases strictlyControlSmallHydropowerStationConstruction <;> decide

theorem art24_hydropower_coordination_duty_gate_undetermined_witness :
    art24HydropowerCoordinationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art24_hydropower_coordination_duty_provision_article : art24HydropowerCoordinationDuty.provision.article = .ordinary 24 := by decide

theorem art24_hydropower_planning_duty_states :
    art24HydropowerPlanningDuty.expected .established .established .established .established = .established ∧
    art24HydropowerPlanningDuty.expected .established .established .established .negated = .negated ∧
    art24HydropowerPlanningDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art24_hydropower_planning_duty_established_iff (constructionOrRenovationOfHydropowerStation : FactStatus) (conformToRelevantRiverBasinPlans : FactStatus) (balanceFloodControlEcologyWaterSupplyIrrigationAndNavigation : FactStatus) (openEnumerationOfNeeds : FactStatus) :
    art24HydropowerPlanningDuty.expected constructionOrRenovationOfHydropowerStation conformToRelevantRiverBasinPlans balanceFloodControlEcologyWaterSupplyIrrigationAndNavigation openEnumerationOfNeeds = .established ↔ (constructionOrRenovationOfHydropowerStation = .established ∧ ((conformToRelevantRiverBasinPlans = .established ∧ balanceFloodControlEcologyWaterSupplyIrrigationAndNavigation = .established) ∧ openEnumerationOfNeeds = .established)) := by
  cases constructionOrRenovationOfHydropowerStation <;> cases conformToRelevantRiverBasinPlans <;> cases balanceFloodControlEcologyWaterSupplyIrrigationAndNavigation <;> cases openEnumerationOfNeeds <;> decide

theorem art24_hydropower_planning_duty_gate_undetermined_witness :
    art24HydropowerPlanningDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art24_hydropower_planning_duty_provision_article : art24HydropowerPlanningDuty.provision.article = .ordinary 24 := by decide

theorem art27_nuclear_power_management_authority_states :
    art27NuclearPowerManagementAuthority.expected .established .established .established .established = .established ∧
    art27NuclearPowerManagementAuthority.expected .established .established .established .negated = .negated ∧
    art27NuclearPowerManagementAuthority.expected .established .established .established .undetermined = .undetermined := by decide

theorem art27_nuclear_power_management_authority_established_iff (stateCouncilEnergyDepartmentJointlyWithDepartments : FactStatus) (accordingToRespectiveDuties : FactStatus) (coordinateNationalNuclearPowerDevelopmentAndLayout : FactStatus) (strengthenManagementAndSupervisionOfPlanningSitingDesignConstructionOperation : FactStatus) :
    art27NuclearPowerManagementAuthority.expected stateCouncilEnergyDepartmentJointlyWithDepartments accordingToRespectiveDuties coordinateNationalNuclearPowerDevelopmentAndLayout strengthenManagementAndSupervisionOfPlanningSitingDesignConstructionOperation = .established ↔ ((stateCouncilEnergyDepartmentJointlyWithDepartments = .established ∧ accordingToRespectiveDuties = .established) ∧ (coordinateNationalNuclearPowerDevelopmentAndLayout = .established ∧ strengthenManagementAndSupervisionOfPlanningSitingDesignConstructionOperation = .established)) := by
  cases stateCouncilEnergyDepartmentJointlyWithDepartments <;> cases accordingToRespectiveDuties <;> cases coordinateNationalNuclearPowerDevelopmentAndLayout <;> cases strengthenManagementAndSupervisionOfPlanningSitingDesignConstructionOperation <;> decide

theorem art27_nuclear_power_management_authority_gate_undetermined_witness :
    art27NuclearPowerManagementAuthority.expected .established .undetermined .established .established = .undetermined ∧
    art27NuclearPowerManagementAuthority.expected .undetermined .established .established .established = .undetermined ∧
    art27NuclearPowerManagementAuthority.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art27_nuclear_power_management_authority_provision_article : art27NuclearPowerManagementAuthority.provision.article = .ordinary 27 := by decide

theorem art34_public_institution_procurement_duty_states :
    art34PublicInstitutionProcurementDuty.expected .established .established .established .established = .established ∧
    art34PublicInstitutionProcurementDuty.expected .established .established .established .negated = .negated ∧
    art34PublicInstitutionProcurementDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art34_public_institution_procurement_duty_established_iff (publicInstitution : FactStatus) (prioritiseProcurementAndUseOfCleanLowCarbonEnergy : FactStatus) (prioritiseEnergySavingProductsAndServices : FactStatus) (openEnumerationAndSoOn : FactStatus) :
    art34PublicInstitutionProcurementDuty.expected publicInstitution prioritiseProcurementAndUseOfCleanLowCarbonEnergy prioritiseEnergySavingProductsAndServices openEnumerationAndSoOn = .established ↔ (publicInstitution = .established ∧ ((prioritiseProcurementAndUseOfCleanLowCarbonEnergy = .established ∧ prioritiseEnergySavingProductsAndServices = .established) ∧ openEnumerationAndSoOn = .established)) := by
  cases publicInstitution <;> cases prioritiseProcurementAndUseOfCleanLowCarbonEnergy <;> cases prioritiseEnergySavingProductsAndServices <;> cases openEnumerationAndSoOn <;> decide

theorem art34_public_institution_procurement_duty_gate_undetermined_witness :
    art34PublicInstitutionProcurementDuty.expected .undetermined .established .established .established = .undetermined := by decide

theorem art34_public_institution_procurement_duty_provision_article : art34PublicInstitutionProcurementDuty.provision.article = .ordinary 34 := by decide

theorem art35_metering_devices_duty_states :
    art35MeteringDevicesDuty.expected .established .established .established .established = .established ∧
    art35MeteringDevicesDuty.expected .established .established .established .negated = .negated ∧
    art35MeteringDevicesDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art35_metering_devices_duty_established_iff (energyEnterprise : FactStatus) (energyUser : FactStatus) (accordingToRelevantStateRules : FactStatus) (equipAndUseEnergyAndCarbonMeteringDevices : FactStatus) :
    art35MeteringDevicesDuty.expected energyEnterprise energyUser accordingToRelevantStateRules equipAndUseEnergyAndCarbonMeteringDevices = .established ↔ (((energyEnterprise = .established ∨ energyUser = .established) ∧ accordingToRelevantStateRules = .established) ∧ equipAndUseEnergyAndCarbonMeteringDevices = .established) := by
  cases energyEnterprise <;> cases energyUser <;> cases accordingToRelevantStateRules <;> cases equipAndUseEnergyAndCarbonMeteringDevices <;> decide

theorem art35_metering_devices_duty_gate_undetermined_witness :
    art35MeteringDevicesDuty.expected .established .established .undetermined .established = .undetermined ∧
    art35MeteringDevicesDuty.expected .undetermined .established .established .established = .established ∧
    art35MeteringDevicesDuty.expected .established .undetermined .established .established = .established ∧
    art35MeteringDevicesDuty.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art35_metering_devices_duty_provision_article : art35MeteringDevicesDuty.provision.article = .ordinary 35 := by decide

theorem art35_user_rational_use_duty_states :
    art35UserRationalUseDuty.expected .established .established .established .established .established = .established ∧
    art35UserRationalUseDuty.expected .established .established .established .established .negated = .negated ∧
    art35UserRationalUseDuty.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art35_user_rational_use_duty_gate_undetermined_witness :
    art35UserRationalUseDuty.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art35_user_rational_use_duty_provision_article : art35UserRationalUseDuty.provision.article = .ordinary 35 := by decide

end CnLaw.Semantics.Ecology.Energy.GeneralPrinciplesPlanningAndDevelopment
