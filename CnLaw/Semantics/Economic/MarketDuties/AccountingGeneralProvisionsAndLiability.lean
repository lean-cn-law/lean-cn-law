import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Economic.MarketDuties.AccountingRecords

/-!
# 《中华人民共和国会计法》第1—10、43—51条 · 总则、会计核算基本要求与法律责任
1999-10-31 第九届全国人民代表大会常务委员会第十二次会议修订通过，2017-11-04 第一次修正，
2024-06-28 第十四届全国人民代表大会常务委员会第十次会议第三次修正（主席令第二十八号），
2024-07-01 施行，共 51 条。版别身份取自既有集中版别家族
CnLaw.Semantics.MarketDuties.AccountingRecords.family 的 v2024 版本，登记参考键为
2024-07-01（施行日）；corpus/national/cn_05_004/source.json 的 edition 2024-06-28 为
第三次修正通过日、effective 2024-07-01 为施行日，kind consolidated_edition、
mirror_commit 8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f，与
reports/national_300_skeleton_index.json 一致。版本条号陷阱：2017 版单位负责人保证与
拒绝权为第28条、检举为第30条，2024 年第三次修正后前移为第26/28条，本模块一律按 2024 版
51 条条号体系，不与 2017 版旧条号混用。官方法条全文（国家法律法规数据库 flk.npc.gov.cn、
财政部公布的现行有效文本）与仓库固定镜像 CnLawNational.N.Economic.S004
（85 款规范节点／123 条霍菲尔德规范）及 corpus/national/cn_05_004/articles
逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Economic/MarketDuties，未新建专题子目录，
覆盖第一章「总则」第1—10条与第六章「法律责任」及附则第43—51条共 19 条：单位范围与
依法设账、单位负责人责任、会计核算与监督、禁止授意指使与打击报复、中央与地方主管部门权限、
统一会计制度制定公布与行业具体办法审批、实际发生业务核算与虚假资料禁止、六项会计核算事项、
打击报复处分与刑责与恢复名誉职务、工作人员违法与泄密处分、检举材料转给处分、行政处罚法
从轻减轻不予处罚例外、信用记录与竞合处罚、单位负责人与国家统一的会计制度定义、军队与
个体工商户具体办法授权。同法既有登记分片（accounting-records.json 与 market-duties.json）
仅登记第11、12、14、15、20、21、22、25、35、36、38、40、41、42条，本专题区间与之零重叠；
第11—42条不在本专题范围。同题 CLOSED 未合并 PR #2963 仅覆盖第26至31条，不触及本区间，
也不构成在审或已合并冲突，模块、登记分片与双语映射均为新命名路径。

第1条立法目的、第6条奖励、第8条第3款信息化建设鼓励、第8条第1款前段制度宣告、
第48条第1款引导句、第51条施行日期属宣示、倡导、引导或效力性文字，按规范经济性硬门槛
不立语义模型；其余 26 条实质引文逐引文一一对应建模。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」「必须」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，法定例外以独立门控表达，
授权、批准、认定与必要条作失败关闭门控且未获确证（未定或明确否定）时返回未定、不越级，
开放列举与兜底由外部事实核定，范围外保持未定。单位范围、依法与实际发生、以任何方式与
其他会计资料、特殊要求行业与审核批准内容、六项会计核算事项的第六项兜底、降级撤职调离
解聘开除等方式、国家秘密工作秘密商业秘密个人隐私个人信息、行政处罚法从轻减轻不予处罚
情形、国家有关规定与职权范围、单位负责人与国家统一的会计制度定义、军队具体办法与
个体工商户具体办法等开放列举、开放概念与转致内容均由外部核定；本模块不硬编码天数、
金额、比例或技术清单，不以裸 Nat 表达日期，期限数值衔接 CnLaw.Kernel.TimePeriod 的
公历期间内核；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
镜像 i_16#1 引文止于引导句冒号，六项列举内容在逐条语料、双语映射与审查记录披露，
不虚构镜像不存在的引文字句。
-/

namespace CnLaw.Semantics.Economic.MarketDuties.AccountingGeneralProvisionsAndLiability
open CnLaw CnLaw.Organization

/-- 国家机关、社会团体、公司、企业、事业单位和其他组织必须依照本法办理会计事务 -/
@[legal_model] def art2UnitsMustFollowLaw : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 2) "2"
       "国家机关、社会团体、公司、企业、事业单位和其他组织（以下统称单位）必须依照本法办理会计事务。"
     methods := [.literal, .systematic]
     conclusion := "国家机关、社会团体、公司、企业、事业单位和其他组织必须依照本法办理会计事务"
     scopeNote := "「必须」为羁束义务，以单位属于本款列举范围为必要条失败关闭门控，触发依照本法办理会计事务；列举后的统称单位属开放概括由外部核定，不臆断穷尽主体清单，必要条未获确证（未定或明确否定）时返回未定、不越级，术语相对性限定本条第2款。"
     externalFacts := ["国家机关、社会团体、公司、企业、事业单位和其他组织（统称单位）", "依照本法办理会计事务"] },
   fun unitInScope handlesAccountingUnderThisLaw => if unitInScope = .established then handlesAccountingUnderThisLaw else .undetermined⟩

/-- 各单位必须依法设置会计账簿，并保证其真实、完整 -/
@[legal_model] def art3BooksLawfulTrueComplete : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 3) "1"
       "各单位必须依法设置会计账簿，并保证其真实、完整。"
     methods := [.literal, .systematic]
     conclusion := "各单位必须依法设置会计账簿，并保证其真实、完整"
     scopeNote := "「必须」依法设置会计账簿与「保证」真实、完整三项并列合取，由 negated 主导；依法为转致由外部核定，不把真实性或完整性弱化为可以，任一项未定且无明确否定时整体保持未定、有明确否定即由 negated 主导，术语相对性限定本条。"
     externalFacts := ["依法设置会计账簿", "会计账簿真实", "会计账簿完整"] },
   fun setsBooksLawfully booksTrue booksComplete => (setsBooksLawfully).and ((booksTrue).and (booksComplete))⟩

/-- 单位负责人对本单位的会计工作和会计资料的真实性、完整性负责 -/
@[legal_model] def art4HeadResponsibility : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 4) "1"
       "单位负责人对本单位的会计工作和会计资料的真实性、完整性负责。"
     methods := [.literal, .systematic]
     conclusion := "单位负责人对本单位的会计工作和会计资料的真实性、完整性负责"
     scopeNote := "以单位负责人为必要条失败关闭门控，固定本单位会计工作与会计资料真实性、完整性的责任归属；本条不编码罚则、行政责任或民事赔偿，责任内容与单位负责人认定衔接第48条第2款定义并由外部核定，必要条未获确证时返回未定、不越级。"
     externalFacts := ["单位负责人", "本单位会计工作和会计资料的真实性、完整性"] },
   fun isUnitHead responsibleForWorkAndMaterialsTruthCompleteness => if isUnitHead = .established then responsibleForWorkAndMaterialsTruthCompleteness else .undetermined⟩

/-- 会计机构、会计人员依照本法规定进行会计核算，实行会计监督 -/
@[legal_model] def art5AccountingAndSupervision : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 5) "1"
       "会计机构、会计人员依照本法规定进行会计核算，实行会计监督。"
     methods := [.literal, .systematic]
     conclusion := "会计机构、会计人员依照本法规定进行会计核算，实行会计监督"
     scopeNote := "会计核算与会计监督两项并列合取、由 negated 主导，主体为会计机构与会计人员；「依照本法规定」为转致由外部核定，不把职权弱化为义务之外的裁量，也不外推为对单位负责人的义务，术语相对性限定本条第1款。"
     externalFacts := ["依照本法规定进行会计核算", "实行会计监督"] },
   fun conductsAccountingPerThisLaw conductsAccountingSupervision => (conductsAccountingPerThisLaw).and (conductsAccountingSupervision)⟩

/-- 任何单位或者个人不得以任何方式授意、指使、强令会计机构、会计人员伪造、变造会计凭证、会计账簿和其他会计资料，提供虚假财务会计报告 -/
@[legal_model] def art5IncitementProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 5) "2"
       "任何单位或者个人不得以任何方式授意、指使、强令会计机构、会计人员伪造、变造会计凭证、会计账簿和其他会计资料，提供虚假财务会计报告。"
     methods := [.literal, .systematic]
     conclusion := "任何单位或者个人不得以任何方式授意、指使、强令会计机构、会计人员伪造、变造会计凭证、会计账簿和其他会计资料，提供虚假财务会计报告"
     scopeNote := "「不得」为禁止规范，作以被禁止事实成立为触发的恒等映射，由 established 主导择一析取归纳两类授意指使强令结果，不以 .not 倒置造成无禁止事实反而禁止成立；「以任何方式」「其他会计资料」为开放概括由外部核定，禁止仅及于所列行为、不外推为处罚条款或合同效力，范围外保持未定。"
     externalFacts := ["以任何方式授意、指使、强令", "伪造、变造会计凭证、会计账簿和其他会计资料", "提供虚假财务会计报告"] },
   fun ordersForgeAlterOrOtherFalseMaterials ordersFalseFinancialReport => (ordersForgeAlterOrOtherFalseMaterials).or (ordersFalseFinancialReport)⟩

/-- 任何单位或者个人不得对依法履行职责、抵制违反本法规定行为的会计人员实行打击报复 -/
@[legal_model] def art5RetaliationProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 5) "3"
       "任何单位或者个人不得对依法履行职责、抵制违反本法规定行为的会计人员实行打击报复。"
     methods := [.literal, .systematic]
     conclusion := "任何单位或者个人不得对依法履行职责、抵制违反本法规定行为的会计人员实行打击报复"
     scopeNote := "「不得」为禁止规范恒等映射，由 established 主导择一析取归纳对依法履行职责与抵制违法两类会计人员的打击报复，不以 .not 倒置；「依法履行职责」「违反本法规定行为」为开放概念由外部核定，本条不编码罚则（第43条另定），范围外保持未定。"
     externalFacts := ["对依法履行职责的会计人员实行打击报复", "对抵制违反本法规定行为的会计人员实行打击报复"] },
   fun retaliationAgainstDutifulAccountant retaliationAgainstResistingAccountant => (retaliationAgainstDutifulAccountant).or (retaliationAgainstResistingAccountant)⟩

/-- 国务院财政部门主管全国的会计工作 -/
@[legal_model] def art7StateCouncilAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 7) "1"
       "国务院财政部门主管全国的会计工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院财政部门主管全国的会计工作"
     scopeNote := "以国务院财政部门为必要条失败关闭门控，固定主管全国会计工作的权限归属；「全国」为地域作用域限定，与县级以上地方财政部门本行政区域管理权分列、不合并为单一全局权限，必要条未获确证时返回未定、不越级。"
     externalFacts := ["国务院财政部门", "主管全国的会计工作"] },
   fun stateCouncilFinanceDept supervisesNationalAccounting => if stateCouncilFinanceDept = .established then supervisesNationalAccounting else .undetermined⟩

/-- 县级以上地方各级人民政府财政部门管理本行政区域内的会计工作 -/
@[legal_model] def art7LocalAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 7) "2"
       "县级以上地方各级人民政府财政部门管理本行政区域内的会计工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方各级人民政府财政部门管理本行政区域内的会计工作"
     scopeNote := "以县级以上地方各级人民政府财政部门为必要条失败关闭门控，管理权限严格限定本行政区域；层级与地域边界由外部核定，与国务院财政部门全国主管权按层级分列、术语相对性限定本条第2款，必要条未获确证时返回未定、不越级。"
     externalFacts := ["县级以上地方各级人民政府财政部门", "本行政区域内的会计工作"] },
   fun countyLevelOrAboveLocalFinanceDept managesAccountingInOwnRegion => if countyLevelOrAboveLocalFinanceDept = .established then managesAccountingInOwnRegion else .undetermined⟩

/-- 国家统一的会计制度由国务院财政部门根据本法制定并公布 -/
@[legal_model] def art8UnifiedSystemPromulgation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 8) "1"
       "国家统一的会计制度由国务院财政部门根据本法制定并公布。"
     methods := [.literal, .systematic]
     conclusion := "国家统一的会计制度由国务院财政部门根据本法制定并公布"
     scopeNote := "以国务院财政部门为必要条失败关闭门控，制定与公布二分量逐分量锁死，二者不互推；「根据本法」为转致由外部核定，不臆造制度内容或公布方式，门控未获确证时返回未定、不越级，术语相对性限定本条第1款后段。"
     externalFacts := ["国务院财政部门", "根据本法制定", "公布国家统一的会计制度"] },
   fun formulatedByFinanceDeptUnderThisLaw formulatesUnderThisLaw promulgatesUnifiedSystem => (if formulatedByFinanceDeptUnderThisLaw = .established then formulatesUnderThisLaw else .undetermined, if formulatedByFinanceDeptUnderThisLaw = .established then promulgatesUnifiedSystem else .undetermined)⟩

/-- 国务院有关部门可以依照本法和国家统一的会计制度制定对会计核算和会计监督有特殊要求的行业实施国家统一的会计制度的具体办法或者补充规定，报国务院财政部门审核批准 -/
@[legal_model] def art8IndustryRulesApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 8) "2"
       "国务院有关部门可以依照本法和国家统一的会计制度制定对会计核算和会计监督有特殊要求的行业实施国家统一的会计制度的具体办法或者补充规定，报国务院财政部门审核批准。"
     methods := [.literal, .systematic]
     conclusion := "国务院有关部门可以依照本法和国家统一的会计制度制定对会计核算和会计监督有特殊要求的行业实施国家统一的会计制度的具体办法或者补充规定，报国务院财政部门审核批准"
     scopeNote := "「可以」为裁量授权非羁束义务，以具有特殊要求的行业与报国务院财政部门审核批准两项合取作必要条失败关闭门控；许可与审批作必要条件，特殊要求的行业范围、具体办法或者补充规定内容由外部核定，不臆造部门清单或规则文本，必要条未获确证（未定或明确否定）时返回未定、不越级。"
     externalFacts := ["对会计核算和会计监督有特殊要求的行业", "具体办法或者补充规定", "报国务院财政部门审核批准"] },
   fun industryWithSpecialRequirements draftsConcreteRulesOrSupplementaryProvisions approvalByFinanceDept => if (industryWithSpecialRequirements).and (approvalByFinanceDept) = .established then draftsConcreteRulesOrSupplementaryProvisions else .undetermined⟩

/-- 各单位必须根据实际发生的经济业务事项进行会计核算，填制会计凭证，登记会计账簿，编制财务会计报告 -/
@[legal_model] def art9RealTransactionsDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 9) "1"
       "各单位必须根据实际发生的经济业务事项进行会计核算，填制会计凭证，登记会计账簿，编制财务会计报告。"
     methods := [.literal, .systematic]
     conclusion := "各单位必须根据实际发生的经济业务事项进行会计核算，填制会计凭证，登记会计账簿，编制财务会计报告"
     scopeNote := "「必须」以实际发生的经济业务事项为核算依据，填制凭证、登记账簿、编制财务会计报告四项并列合取、由 negated 主导；「实际发生」为事实认定由外部核定，不把四项义务弱化为可以，任一项未定且无明确否定时整体保持未定、有明确否定即由 negated 主导。"
     externalFacts := ["根据实际发生的经济业务事项", "填制会计凭证", "登记会计账簿", "编制财务会计报告"] },
   fun basedOnActualEconomicBusiness fillsAccountingVouchers registersBooks preparesFinancialReport => ((basedOnActualEconomicBusiness).and (fillsAccountingVouchers)).and ((registersBooks).and (preparesFinancialReport))⟩

/-- 任何单位不得以虚假的经济业务事项或者资料进行会计核算 -/
@[legal_model] def art9FalseDataProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 9) "2"
       "任何单位不得以虚假的经济业务事项或者资料进行会计核算。"
     methods := [.literal, .systematic]
     conclusion := "任何单位不得以虚假的经济业务事项或者资料进行会计核算"
     scopeNote := "「不得」为禁止规范恒等映射，以虚假经济业务事项或者虚假资料两类事实 established 主导择一析取为触发，不以 .not 倒置；「虚假」为事实认定由外部核定，禁止仅及于以虚假事项或资料进行会计核算，不外推为罚则或凭证无效，范围外保持未定。"
     externalFacts := ["以虚假的经济业务事项进行会计核算", "以虚假的资料进行会计核算"] },
   fun falseEconomicBusiness falseMaterialsUsedForAccounting => (falseEconomicBusiness).or (falseMaterialsUsedForAccounting)⟩

/-- 各单位应当对下列经济业务事项办理会计手续，进行会计核算：资产的增减和使用；负债的增减；净资产的增减；收入、支出、费用、成本的增减；财务成果的计算和处理；需要办理会计手续、进行会计核算的其他事项 -/
@[legal_model] def art10AccountingScopeEnumeration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 10) "1"
       "各单位应当对下列经济业务事项办理会计手续，进行会计核算："
     methods := [.literal, .systematic]
     conclusion := "各单位应当对下列经济业务事项办理会计手续，进行会计核算：资产的增减和使用；负债的增减；净资产的增减；收入、支出、费用、成本的增减；财务成果的计算和处理；需要办理会计手续、进行会计核算的其他事项"
     scopeNote := "「应当」办理会计手续并进行会计核算为羁束义务，六项法定列举作 established 主导择一析取、negated 仅在六项全部明确否定时主导；六项均无明确肯定且至少一项未定时整体保持未定，任一项明确肯定即由 established 主导；第（六）项「其他事项」为兜底开放列举由外部核定，不建有限枚举、不臆断穷尽，镜像引文止于引导句冒号、六项内容在逐条语料与本注释披露，不虚构镜像不存在的引文字句。"
     externalFacts := ["资产的增减和使用", "负债的增减", "净资产（所有者权益）的增减", "收入、支出、费用、成本的增减", "财务成果的计算和处理", "需要办理会计手续、进行会计核算的其他事项"] },
   fun assetIncreaseDecreaseOrUse liabilityIncreaseDecrease netAssetIncreaseDecrease incomeExpenseCostChange financialResultComputationAndTreatment otherMattersRequiringAccounting => (assetIncreaseDecreaseOrUse).or ((liabilityIncreaseDecrease).or ((netAssetIncreaseDecrease).or ((incomeExpenseCostChange).or ((financialResultComputationAndTreatment).or (otherMattersRequiringAccounting)))))⟩

/-- 单位负责人对依法履行职责、抵制违反本法规定行为的会计人员以降级、撤职、调离工作岗位、解聘或者开除等方式实行打击报复的，依法给予处分 -/
@[legal_model] def art43RetaliationSanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 43) "1"
       "单位负责人对依法履行职责、抵制违反本法规定行为的会计人员以降级、撤职、调离工作岗位、解聘或者开除等方式实行打击报复的，依法给予处分；"
     methods := [.literal, .systematic]
     conclusion := "单位负责人对依法履行职责、抵制违反本法规定行为的会计人员以降级、撤职、调离工作岗位、解聘或者开除等方式实行打击报复的，依法给予处分"
     scopeNote := "罚则以单位负责人实行打击报复与会计人员依法履行职责或抵制违法两项合取为必要条失败关闭门控，触发依法给予处分；「等方式」为开放列举由外部核定，本条不把处分外推为刑事责任（构成犯罪另见第43条后段），必要条未获确证（未定或明确否定）时返回未定、不越级。"
     externalFacts := ["以降级、撤职、调离工作岗位、解聘或者开除等方式实行打击报复", "依法履行职责、抵制违反本法规定行为的会计人员", "依法给予处分"] },
   fun unitHeadRetaliationByListedMeans accountantPerformedDutiesOrResisted dispositionAccordingToLaw => if (unitHeadRetaliationByListedMeans).and (accountantPerformedDutiesOrResisted) = .established then dispositionAccordingToLaw else .undetermined⟩

/-- 构成犯罪的，依法追究刑事责任 -/
@[legal_model] def art43CriminalLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 43) "1"
       "构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "构成犯罪的，依法追究刑事责任"
     scopeNote := "以构成犯罪为必要条失败关闭门控，触发依法追究刑事责任；犯罪构成属刑事法域由外部核定，不与行政处分互为充分条件、不互推，必要条未获确证时返回未定、不越级。"
     externalFacts := ["构成犯罪", "依法追究刑事责任"] },
   fun constitutesCrime criminalLiabilityPursuedAccordingToLaw => if constitutesCrime = .established then criminalLiabilityPursuedAccordingToLaw else .undetermined⟩

/-- 对受打击报复的会计人员，应当恢复其名誉和原有职务、级别 -/
@[legal_model] def art43RestorationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 43) "1"
       "对受打击报复的会计人员，应当恢复其名誉和原有职务、级别。"
     methods := [.literal, .systematic]
     conclusion := "对受打击报复的会计人员，应当恢复其名誉和原有职务、级别"
     scopeNote := "「应当」为羁束义务，以受打击报复的会计人员为必要条失败关闭门控；恢复名誉与恢复原有职务、级别二分量逐分量锁死、由 negated 主导，二者不互推，门控未获确证时返回未定、不越级，术语相对性限定本款。"
     externalFacts := ["受打击报复的会计人员", "恢复其名誉", "恢复原有职务、级别"] },
   fun accountantSufferedRetaliation restoresReputation restoresOriginalPostAndRank => (if accountantSufferedRetaliation = .established then restoresReputation else .undetermined, if accountantSufferedRetaliation = .established then restoresOriginalPostAndRank else .undetermined)⟩

/-- 财政部门及有关行政部门的工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊或者泄露国家秘密、工作秘密、商业秘密、个人隐私、个人信息的，依法给予处分 -/
@[legal_model] def art44OfficialMisconductSanction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 44) "1"
       "财政部门及有关行政部门的工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊或者泄露国家秘密、工作秘密、商业秘密、个人隐私、个人信息的，依法给予处分；"
     methods := [.literal, .systematic]
     conclusion := "财政部门及有关行政部门的工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊或者泄露国家秘密、工作秘密、商业秘密、个人隐私、个人信息的，依法给予处分"
     scopeNote := "罚则以工作人员在实施监督管理中与滥用职权、玩忽职守、徇私舞弊或者泄露四类受保护信息两类行为 established 主导择一析取作合取门控，触发依法给予处分；「有关行政部门」「国家秘密、工作秘密、商业秘密、个人隐私、个人信息」为开放概念由外部核定，不把处分外推为刑事责任（构成犯罪另见后段），必要条未获确证（未定或明确否定）时返回未定、不越级。"
     externalFacts := ["财政部门及有关行政部门的工作人员", "在实施监督管理中滥用职权、玩忽职守、徇私舞弊", "泄露国家秘密、工作秘密、商业秘密、个人隐私、个人信息", "依法给予处分"] },
   fun officialInSupervisionAndAdministration abuseNegligenceOrFavoritism leaksStateWorkCommercialPrivacyOrPersonalInfo dispositionAccordingToLaw => if (officialInSupervisionAndAdministration).and ((abuseNegligenceOrFavoritism).or (leaksStateWorkCommercialPrivacyOrPersonalInfo)) = .established then dispositionAccordingToLaw else .undetermined⟩

/-- 构成犯罪的，依法追究刑事责任 -/
@[legal_model] def art44CriminalLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 44) "1"
       "构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "构成犯罪的，依法追究刑事责任"
     scopeNote := "以构成犯罪为必要条失败关闭门控，触发依法追究刑事责任；犯罪构成由外部核定，与第43条后段同属独立条款、不合并为同一全局谓词，不与行政处分互推，必要条未获确证时返回未定、不越级。"
     externalFacts := ["构成犯罪", "依法追究刑事责任"] },
   fun constitutesCrime criminalLiabilityPursuedAccordingToLaw => if constitutesCrime = .established then criminalLiabilityPursuedAccordingToLaw else .undetermined⟩

/-- 违反本法规定，将检举人姓名和检举材料转给被检举单位和被检举人个人的，依法给予处分 -/
@[legal_model] def art45DisclosureOfWhistleblower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 45) "1"
       "违反本法规定，将检举人姓名和检举材料转给被检举单位和被检举人个人的，依法给予处分。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，将检举人姓名和检举材料转给被检举单位和被检举人个人的，依法给予处分"
     scopeNote := "以违反本法规定与将检举人姓名和检举材料转给被检举单位和被检举人个人两项合取为必要条失败关闭门控，触发依法给予处分；转给行为以被禁止事实成立为触发、不以 .not 倒置，检举权与保密义务见第28条（本专题范围外），必要条未获确证（未定或明确否定）时返回未定、不越级。"
     externalFacts := ["违反本法规定", "将检举人姓名和检举材料转给被检举单位和被检举人个人", "依法给予处分"] },
   fun violatesThisLaw transfersNameOrMaterialsToRespondent dispositionAccordingToLaw => if (violatesThisLaw).and (transfersNameOrMaterialsToRespondent) = .established then dispositionAccordingToLaw else .undetermined⟩

/-- 违反本法规定，但具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚 -/
@[legal_model] def art46AdministrativePenaltyActExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 46) "1"
       "违反本法规定，但具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，但具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形的，依照其规定从轻、减轻或者不予处罚"
     scopeNote := "法定例外以违反本法规定与具有行政处罚法规定的从轻、减轻或者不予处罚情形两项合取为独立失败关闭门控，触发依照其规定从轻、减轻或者不予处罚；「但」为法定例外而非对一般罚则的否定，不以 .not 倒置、不否定本法其他责任条款，情形清单与转致内容由外部核定，必要条未获确证（未定或明确否定）时返回未定、不越级。"
     externalFacts := ["具有《中华人民共和国行政处罚法》规定的从轻、减轻或者不予处罚情形", "依照其规定从轻、减轻或者不予处罚"] },
   fun violatesThisLaw hasMitigationReductionOrNonPunishmentGrounds lenientReducedOrNoPunishmentUnderThatLaw => if (violatesThisLaw).and (hasMitigationReductionOrNonPunishmentGrounds) = .established then lenientReducedOrNoPunishmentUnderThatLaw else .undetermined⟩

/-- 因违反本法规定受到处罚的，按照国家有关规定记入信用记录 -/
@[legal_model] def art47CreditRecord : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 47) "1"
       "因违反本法规定受到处罚的，按照国家有关规定记入信用记录。"
     methods := [.literal, .systematic]
     conclusion := "因违反本法规定受到处罚的，按照国家有关规定记入信用记录"
     scopeNote := "以因违反本法规定受到处罚为必要条失败关闭门控，触发按照国家有关规定记入信用记录；「国家有关规定」为转致由外部核定，不臆造信用记录范围、期限或程序，必要条未获确证时返回未定、不越级，术语相对性限定本条第1款。"
     externalFacts := ["因违反本法规定受到处罚", "按照国家有关规定记入信用记录"] },
   fun punishedForViolationOfThisLaw recordedInCreditRecordsUnderStateRules => if punishedForViolationOfThisLaw = .established then recordedInCreditRecordsUnderStateRules else .undetermined⟩

/-- 违反本法规定，同时违反其他法律规定的，由有关部门在各自职权范围内依法进行处罚 -/
@[legal_model] def art47ConcurrentPenalties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 47) "2"
       "违反本法规定，同时违反其他法律规定的，由有关部门在各自职权范围内依法进行处罚。"
     methods := [.literal, .systematic]
     conclusion := "违反本法规定，同时违反其他法律规定的，由有关部门在各自职权范围内依法进行处罚"
     scopeNote := "以违反本法规定与同时违反其他法律规定两项合取为必要条失败关闭门控；有关部门在各自职权范围内依法处罚按二分量逐分量锁死、分别表达本部门与其他部门的职权范围，不合并为单一全局处罚谓词、不互推，其他法律规定与职权范围由外部核定，必要条未获确证（未定或明确否定）时返回未定、不越级。"
     externalFacts := ["违反本法规定", "同时违反其他法律规定", "由有关部门在各自职权范围内依法进行处罚"] },
   fun violatesThisLaw alsoViolatesOtherLaws penaltyByOwnDepartmentWithinAuthority penaltyByOtherDepartmentsWithinAuthority => (if (violatesThisLaw).and (alsoViolatesOtherLaws) = .established then penaltyByOwnDepartmentWithinAuthority else .undetermined, if (violatesThisLaw).and (alsoViolatesOtherLaws) = .established then penaltyByOtherDepartmentsWithinAuthority else .undetermined)⟩

/-- 单位负责人，是指单位法定代表人或者法律、行政法规规定代表单位行使职权的主要负责人 -/
@[legal_model] def art48UnitHeadDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 48) "2"
       "单位负责人，是指单位法定代表人或者法律、行政法规规定代表单位行使职权的主要负责人。"
     methods := [.literal, .systematic]
     conclusion := "单位负责人，是指单位法定代表人或者法律、行政法规规定代表单位行使职权的主要负责人"
     scopeNote := "定义性规范以单位法定代表人或者法律、行政法规规定代表单位行使职权的主要负责人作 established 主导择一析取；「法律、行政法规规定」为转致由外部核定，定义作用域严格限定本法，不与第4条责任归属或其他法律中的负责人概念合并为全局类型，范围外保持未定。"
     externalFacts := ["单位法定代表人", "法律、行政法规规定代表单位行使职权的主要负责人"] },
   fun isLegalRepresentativeOfUnit mainHeadRepresentingUnitPerLawOrRegulation => (isLegalRepresentativeOfUnit).or (mainHeadRepresentingUnitPerLawOrRegulation)⟩

/-- 国家统一的会计制度，是指国务院财政部门根据本法制定的关于会计核算、会计监督、会计机构和会计人员以及会计工作管理的制度 -/
@[legal_model] def art48UnifiedSystemDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 48) "3"
       "国家统一的会计制度，是指国务院财政部门根据本法制定的关于会计核算、会计监督、会计机构和会计人员以及会计工作管理的制度。"
     methods := [.literal, .systematic]
     conclusion := "国家统一的会计制度，是指国务院财政部门根据本法制定的关于会计核算、会计监督、会计机构和会计人员以及会计工作管理的制度"
     scopeNote := "定义性规范以国务院财政部门根据本法制定与涵盖会计核算、会计监督、会计机构和会计人员以及会计工作管理两项并列合取、由 negated 主导；列举领域为开放概括由外部核定、不臆断穷尽，定义作用域严格限定本法，不与第8条第1款制定公布规则或第8条第2款行业具体办法合并，术语相对性按款分列。"
     externalFacts := ["国务院财政部门根据本法制定", "关于会计核算、会计监督、会计机构和会计人员以及会计工作管理的制度"] },
   fun formulatedByFinanceDeptUnderThisLaw coversAccountingSupervisionBodiesPersonnelAndAdministration => (formulatedByFinanceDeptUnderThisLaw).and (coversAccountingSupervisionBodiesPersonnelAndAdministration)⟩

/-- 中央军事委员会有关部门可以依照本法和国家统一的会计制度制定军队实施国家统一的会计制度的具体办法，抄送国务院财政部门 -/
@[legal_model] def art49MilitaryRulesPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 49) "1"
       "中央军事委员会有关部门可以依照本法和国家统一的会计制度制定军队实施国家统一的会计制度的具体办法，抄送国务院财政部门。"
     methods := [.literal, .systematic]
     conclusion := "中央军事委员会有关部门可以依照本法和国家统一的会计制度制定军队实施国家统一的会计制度的具体办法，抄送国务院财政部门"
     scopeNote := "「可以」制定具体办法为裁量授权非羁束义务，与「抄送国务院财政部门」并列合取、由 negated 主导；以中央军事委员会有关部门为必要条失败关闭门控，具体办法内容由外部核定、不臆造军队会计规则文本，必要条未获确证时返回未定、不越级。"
     externalFacts := ["中央军事委员会有关部门", "依照本法和国家统一的会计制度制定军队实施国家统一的会计制度的具体办法", "抄送国务院财政部门"] },
   fun militaryCommissionDept formulatesConcreteRulesUnderLawAndUnifiedSystem copiesToFinanceDept => if militaryCommissionDept = .established then (formulatesConcreteRulesUnderLawAndUnifiedSystem).and (copiesToFinanceDept) else .undetermined⟩

/-- 个体工商户会计管理的具体办法，由国务院财政部门根据本法的原则另行规定 -/
@[legal_model] def art50IndividualBusinessRulesPower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .fromFamily CnLaw.Semantics.MarketDuties.AccountingRecords.family CnLaw.Semantics.MarketDuties.AccountingRecords.Revision.v2024 (.ordinary 50) "1"
       "个体工商户会计管理的具体办法，由国务院财政部门根据本法的原则另行规定。"
     methods := [.literal, .systematic]
     conclusion := "个体工商户会计管理的具体办法，由国务院财政部门根据本法的原则另行规定"
     scopeNote := "以根据本法的原则为必要条失败关闭门控，触发由国务院财政部门另行规定个体工商户会计管理的具体办法；「原则」「另行规定」为开放概念与转致由外部核定，不臆造具体办法内容、不把授权编码为已生效的义务，必要条未获确证时返回未定、不越级。"
     externalFacts := ["个体工商户会计管理的具体办法", "国务院财政部门根据本法的原则另行规定"] },
   fun basedOnPrinciplesOfThisLaw financeDeptFormulatesSeparateRules => if basedOnPrinciplesOfThisLaw = .established then financeDeptFormulatesSeparateRules else .undetermined⟩

theorem art2_units_must_follow_law_states :
    art2UnitsMustFollowLaw.expected .established .established = .established ∧
    art2UnitsMustFollowLaw.expected .established .negated = .negated ∧
    art2UnitsMustFollowLaw.expected .established .undetermined = .undetermined := by decide

theorem art2_units_must_follow_law_established_iff (unitInScope : FactStatus) (handlesAccountingUnderThisLaw : FactStatus) :
    art2UnitsMustFollowLaw.expected unitInScope handlesAccountingUnderThisLaw = .established ↔ (unitInScope = .established ∧ handlesAccountingUnderThisLaw = .established) := by
  cases unitInScope <;> cases handlesAccountingUnderThisLaw <;> decide

theorem art2_units_must_follow_law_negated_iff (unitInScope : FactStatus) (handlesAccountingUnderThisLaw : FactStatus) :
    art2UnitsMustFollowLaw.expected unitInScope handlesAccountingUnderThisLaw = .negated ↔ (unitInScope = .established ∧ handlesAccountingUnderThisLaw = .negated) := by
  cases unitInScope <;> cases handlesAccountingUnderThisLaw <;> decide

theorem art2_units_must_follow_law_gate_undetermined_witness :
    art2UnitsMustFollowLaw.expected .undetermined .established = .undetermined := by decide

theorem art2_units_must_follow_law_provision_article : art2UnitsMustFollowLaw.provision.article = .ordinary 2 := by decide

theorem art3_books_lawful_true_complete_states :
    art3BooksLawfulTrueComplete.expected .established .established .established = .established ∧
    art3BooksLawfulTrueComplete.expected .established .established .negated = .negated ∧
    art3BooksLawfulTrueComplete.expected .established .established .undetermined = .undetermined := by decide

theorem art3_books_lawful_true_complete_established_iff (setsBooksLawfully : FactStatus) (booksTrue : FactStatus) (booksComplete : FactStatus) :
    art3BooksLawfulTrueComplete.expected setsBooksLawfully booksTrue booksComplete = .established ↔ (setsBooksLawfully = .established ∧ (booksTrue = .established ∧ booksComplete = .established)) := by
  cases setsBooksLawfully <;> cases booksTrue <;> cases booksComplete <;> decide

theorem art3_books_lawful_true_complete_negated_iff (setsBooksLawfully : FactStatus) (booksTrue : FactStatus) (booksComplete : FactStatus) :
    art3BooksLawfulTrueComplete.expected setsBooksLawfully booksTrue booksComplete = .negated ↔ (setsBooksLawfully = .negated ∨ (booksTrue = .negated ∨ booksComplete = .negated)) := by
  cases setsBooksLawfully <;> cases booksTrue <;> cases booksComplete <;> decide

theorem art3_books_lawful_true_complete_provision_article : art3BooksLawfulTrueComplete.provision.article = .ordinary 3 := by decide

theorem art4_head_responsibility_states :
    art4HeadResponsibility.expected .established .established = .established ∧
    art4HeadResponsibility.expected .established .negated = .negated ∧
    art4HeadResponsibility.expected .established .undetermined = .undetermined := by decide

theorem art4_head_responsibility_established_iff (isUnitHead : FactStatus) (responsibleForWorkAndMaterialsTruthCompleteness : FactStatus) :
    art4HeadResponsibility.expected isUnitHead responsibleForWorkAndMaterialsTruthCompleteness = .established ↔ (isUnitHead = .established ∧ responsibleForWorkAndMaterialsTruthCompleteness = .established) := by
  cases isUnitHead <;> cases responsibleForWorkAndMaterialsTruthCompleteness <;> decide

theorem art4_head_responsibility_negated_iff (isUnitHead : FactStatus) (responsibleForWorkAndMaterialsTruthCompleteness : FactStatus) :
    art4HeadResponsibility.expected isUnitHead responsibleForWorkAndMaterialsTruthCompleteness = .negated ↔ (isUnitHead = .established ∧ responsibleForWorkAndMaterialsTruthCompleteness = .negated) := by
  cases isUnitHead <;> cases responsibleForWorkAndMaterialsTruthCompleteness <;> decide

theorem art4_head_responsibility_gate_undetermined_witness :
    art4HeadResponsibility.expected .undetermined .established = .undetermined := by decide

theorem art4_head_responsibility_provision_article : art4HeadResponsibility.provision.article = .ordinary 4 := by decide

theorem art5_accounting_and_supervision_states :
    art5AccountingAndSupervision.expected .established .established = .established ∧
    art5AccountingAndSupervision.expected .established .negated = .negated ∧
    art5AccountingAndSupervision.expected .established .undetermined = .undetermined := by decide

theorem art5_accounting_and_supervision_established_iff (conductsAccountingPerThisLaw : FactStatus) (conductsAccountingSupervision : FactStatus) :
    art5AccountingAndSupervision.expected conductsAccountingPerThisLaw conductsAccountingSupervision = .established ↔ (conductsAccountingPerThisLaw = .established ∧ conductsAccountingSupervision = .established) := by
  cases conductsAccountingPerThisLaw <;> cases conductsAccountingSupervision <;> decide

theorem art5_accounting_and_supervision_negated_iff (conductsAccountingPerThisLaw : FactStatus) (conductsAccountingSupervision : FactStatus) :
    art5AccountingAndSupervision.expected conductsAccountingPerThisLaw conductsAccountingSupervision = .negated ↔ (conductsAccountingPerThisLaw = .negated ∨ conductsAccountingSupervision = .negated) := by
  cases conductsAccountingPerThisLaw <;> cases conductsAccountingSupervision <;> decide

theorem art5_accounting_and_supervision_provision_article : art5AccountingAndSupervision.provision.article = .ordinary 5 := by decide

theorem art5_incitement_prohibition_states :
    art5IncitementProhibition.expected .established .established = .established ∧
    art5IncitementProhibition.expected .negated .negated = .negated ∧
    art5IncitementProhibition.expected .negated .undetermined = .undetermined ∧
    art5IncitementProhibition.expected .established .undetermined = .established := by decide

theorem art5_incitement_prohibition_established_iff (ordersForgeAlterOrOtherFalseMaterials : FactStatus) (ordersFalseFinancialReport : FactStatus) :
    art5IncitementProhibition.expected ordersForgeAlterOrOtherFalseMaterials ordersFalseFinancialReport = .established ↔ (ordersForgeAlterOrOtherFalseMaterials = .established ∨ ordersFalseFinancialReport = .established) := by
  cases ordersForgeAlterOrOtherFalseMaterials <;> cases ordersFalseFinancialReport <;> decide

theorem art5_incitement_prohibition_negated_iff (ordersForgeAlterOrOtherFalseMaterials : FactStatus) (ordersFalseFinancialReport : FactStatus) :
    art5IncitementProhibition.expected ordersForgeAlterOrOtherFalseMaterials ordersFalseFinancialReport = .negated ↔ (ordersForgeAlterOrOtherFalseMaterials = .negated ∧ ordersFalseFinancialReport = .negated) := by
  cases ordersForgeAlterOrOtherFalseMaterials <;> cases ordersFalseFinancialReport <;> decide

theorem art5_incitement_prohibition_provision_article : art5IncitementProhibition.provision.article = .ordinary 5 := by decide

theorem art5_retaliation_prohibition_states :
    art5RetaliationProhibition.expected .established .established = .established ∧
    art5RetaliationProhibition.expected .negated .negated = .negated ∧
    art5RetaliationProhibition.expected .negated .undetermined = .undetermined ∧
    art5RetaliationProhibition.expected .established .undetermined = .established := by decide

theorem art5_retaliation_prohibition_established_iff (retaliationAgainstDutifulAccountant : FactStatus) (retaliationAgainstResistingAccountant : FactStatus) :
    art5RetaliationProhibition.expected retaliationAgainstDutifulAccountant retaliationAgainstResistingAccountant = .established ↔ (retaliationAgainstDutifulAccountant = .established ∨ retaliationAgainstResistingAccountant = .established) := by
  cases retaliationAgainstDutifulAccountant <;> cases retaliationAgainstResistingAccountant <;> decide

theorem art5_retaliation_prohibition_negated_iff (retaliationAgainstDutifulAccountant : FactStatus) (retaliationAgainstResistingAccountant : FactStatus) :
    art5RetaliationProhibition.expected retaliationAgainstDutifulAccountant retaliationAgainstResistingAccountant = .negated ↔ (retaliationAgainstDutifulAccountant = .negated ∧ retaliationAgainstResistingAccountant = .negated) := by
  cases retaliationAgainstDutifulAccountant <;> cases retaliationAgainstResistingAccountant <;> decide

theorem art5_retaliation_prohibition_provision_article : art5RetaliationProhibition.provision.article = .ordinary 5 := by decide

theorem art7_state_council_authority_states :
    art7StateCouncilAuthority.expected .established .established = .established ∧
    art7StateCouncilAuthority.expected .established .negated = .negated ∧
    art7StateCouncilAuthority.expected .established .undetermined = .undetermined := by decide

theorem art7_state_council_authority_established_iff (stateCouncilFinanceDept : FactStatus) (supervisesNationalAccounting : FactStatus) :
    art7StateCouncilAuthority.expected stateCouncilFinanceDept supervisesNationalAccounting = .established ↔ (stateCouncilFinanceDept = .established ∧ supervisesNationalAccounting = .established) := by
  cases stateCouncilFinanceDept <;> cases supervisesNationalAccounting <;> decide

theorem art7_state_council_authority_negated_iff (stateCouncilFinanceDept : FactStatus) (supervisesNationalAccounting : FactStatus) :
    art7StateCouncilAuthority.expected stateCouncilFinanceDept supervisesNationalAccounting = .negated ↔ (stateCouncilFinanceDept = .established ∧ supervisesNationalAccounting = .negated) := by
  cases stateCouncilFinanceDept <;> cases supervisesNationalAccounting <;> decide

theorem art7_state_council_authority_gate_undetermined_witness :
    art7StateCouncilAuthority.expected .undetermined .established = .undetermined := by decide

theorem art7_state_council_authority_provision_article : art7StateCouncilAuthority.provision.article = .ordinary 7 := by decide

theorem art7_local_authority_states :
    art7LocalAuthority.expected .established .established = .established ∧
    art7LocalAuthority.expected .established .negated = .negated ∧
    art7LocalAuthority.expected .established .undetermined = .undetermined := by decide

theorem art7_local_authority_established_iff (countyLevelOrAboveLocalFinanceDept : FactStatus) (managesAccountingInOwnRegion : FactStatus) :
    art7LocalAuthority.expected countyLevelOrAboveLocalFinanceDept managesAccountingInOwnRegion = .established ↔ (countyLevelOrAboveLocalFinanceDept = .established ∧ managesAccountingInOwnRegion = .established) := by
  cases countyLevelOrAboveLocalFinanceDept <;> cases managesAccountingInOwnRegion <;> decide

theorem art7_local_authority_negated_iff (countyLevelOrAboveLocalFinanceDept : FactStatus) (managesAccountingInOwnRegion : FactStatus) :
    art7LocalAuthority.expected countyLevelOrAboveLocalFinanceDept managesAccountingInOwnRegion = .negated ↔ (countyLevelOrAboveLocalFinanceDept = .established ∧ managesAccountingInOwnRegion = .negated) := by
  cases countyLevelOrAboveLocalFinanceDept <;> cases managesAccountingInOwnRegion <;> decide

theorem art7_local_authority_gate_undetermined_witness :
    art7LocalAuthority.expected .undetermined .established = .undetermined := by decide

theorem art7_local_authority_provision_article : art7LocalAuthority.provision.article = .ordinary 7 := by decide

theorem art8_unified_system_promulgation_states :
    (art8UnifiedSystemPromulgation.expected .established .established .established).1 = .established ∧ (art8UnifiedSystemPromulgation.expected .established .established .established).2 = .established ∧
    (art8UnifiedSystemPromulgation.expected .established .negated .established).1 = .negated ∧ (art8UnifiedSystemPromulgation.expected .established .negated .established).2 = .established ∧
    (art8UnifiedSystemPromulgation.expected .established .undetermined .established).1 = .undetermined ∧ (art8UnifiedSystemPromulgation.expected .established .undetermined .established).2 = .established ∧
    (art8UnifiedSystemPromulgation.expected .established .established .undetermined).1 = .established ∧ (art8UnifiedSystemPromulgation.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art8_unified_system_promulgation_components_distinct :
    (art8UnifiedSystemPromulgation.expected .established .established .negated).1 = .established ∧ (art8UnifiedSystemPromulgation.expected .established .established .negated).2 = .negated := by decide

theorem art8_unified_system_promulgation_gate_undetermined_witness :
    (art8UnifiedSystemPromulgation.expected .undetermined .established .established).1 = .undetermined ∧ (art8UnifiedSystemPromulgation.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art8_unified_system_promulgation_provision_article : art8UnifiedSystemPromulgation.provision.article = .ordinary 8 := by decide

theorem art8_industry_rules_approval_states :
    art8IndustryRulesApproval.expected .established .established .established = .established ∧
    art8IndustryRulesApproval.expected .established .negated .established = .negated ∧
    art8IndustryRulesApproval.expected .established .established .negated = .undetermined ∧
    art8IndustryRulesApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art8_industry_rules_approval_established_iff (industryWithSpecialRequirements : FactStatus) (draftsConcreteRulesOrSupplementaryProvisions : FactStatus) (approvalByFinanceDept : FactStatus) :
    art8IndustryRulesApproval.expected industryWithSpecialRequirements draftsConcreteRulesOrSupplementaryProvisions approvalByFinanceDept = .established ↔ ((industryWithSpecialRequirements = .established ∧ approvalByFinanceDept = .established) ∧ draftsConcreteRulesOrSupplementaryProvisions = .established) := by
  cases industryWithSpecialRequirements <;> cases draftsConcreteRulesOrSupplementaryProvisions <;> cases approvalByFinanceDept <;> decide

theorem art8_industry_rules_approval_negated_iff (industryWithSpecialRequirements : FactStatus) (draftsConcreteRulesOrSupplementaryProvisions : FactStatus) (approvalByFinanceDept : FactStatus) :
    art8IndustryRulesApproval.expected industryWithSpecialRequirements draftsConcreteRulesOrSupplementaryProvisions approvalByFinanceDept = .negated ↔ ((industryWithSpecialRequirements = .established ∧ approvalByFinanceDept = .established) ∧ draftsConcreteRulesOrSupplementaryProvisions = .negated) := by
  cases industryWithSpecialRequirements <;> cases draftsConcreteRulesOrSupplementaryProvisions <;> cases approvalByFinanceDept <;> decide

theorem art8_industry_rules_approval_gate_undetermined_witness :
    art8IndustryRulesApproval.expected .established .established .undetermined = .undetermined ∧
    art8IndustryRulesApproval.expected .undetermined .established .established = .undetermined ∧
    art8IndustryRulesApproval.expected .undetermined .established .undetermined = .undetermined := by decide

theorem art8_industry_rules_approval_provision_article : art8IndustryRulesApproval.provision.article = .ordinary 8 := by decide

theorem art9_real_transactions_duty_states :
    art9RealTransactionsDuty.expected .established .established .established .established = .established ∧
    art9RealTransactionsDuty.expected .established .established .established .negated = .negated ∧
    art9RealTransactionsDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art9_real_transactions_duty_established_iff (basedOnActualEconomicBusiness : FactStatus) (fillsAccountingVouchers : FactStatus) (registersBooks : FactStatus) (preparesFinancialReport : FactStatus) :
    art9RealTransactionsDuty.expected basedOnActualEconomicBusiness fillsAccountingVouchers registersBooks preparesFinancialReport = .established ↔ ((basedOnActualEconomicBusiness = .established ∧ fillsAccountingVouchers = .established) ∧ (registersBooks = .established ∧ preparesFinancialReport = .established)) := by
  cases basedOnActualEconomicBusiness <;> cases fillsAccountingVouchers <;> cases registersBooks <;> cases preparesFinancialReport <;> decide

theorem art9_real_transactions_duty_provision_article : art9RealTransactionsDuty.provision.article = .ordinary 9 := by decide

theorem art9_false_data_prohibition_states :
    art9FalseDataProhibition.expected .established .established = .established ∧
    art9FalseDataProhibition.expected .negated .negated = .negated ∧
    art9FalseDataProhibition.expected .negated .undetermined = .undetermined ∧
    art9FalseDataProhibition.expected .established .undetermined = .established := by decide

theorem art9_false_data_prohibition_established_iff (falseEconomicBusiness : FactStatus) (falseMaterialsUsedForAccounting : FactStatus) :
    art9FalseDataProhibition.expected falseEconomicBusiness falseMaterialsUsedForAccounting = .established ↔ (falseEconomicBusiness = .established ∨ falseMaterialsUsedForAccounting = .established) := by
  cases falseEconomicBusiness <;> cases falseMaterialsUsedForAccounting <;> decide

theorem art9_false_data_prohibition_negated_iff (falseEconomicBusiness : FactStatus) (falseMaterialsUsedForAccounting : FactStatus) :
    art9FalseDataProhibition.expected falseEconomicBusiness falseMaterialsUsedForAccounting = .negated ↔ (falseEconomicBusiness = .negated ∧ falseMaterialsUsedForAccounting = .negated) := by
  cases falseEconomicBusiness <;> cases falseMaterialsUsedForAccounting <;> decide

theorem art9_false_data_prohibition_provision_article : art9FalseDataProhibition.provision.article = .ordinary 9 := by decide

theorem art10_accounting_scope_enumeration_states :
    art10AccountingScopeEnumeration.expected .established .established .established .established .established .established = .established ∧
    art10AccountingScopeEnumeration.expected .negated .negated .negated .negated .negated .negated = .negated ∧
    art10AccountingScopeEnumeration.expected .negated .negated .negated .negated .negated .undetermined = .undetermined ∧
    art10AccountingScopeEnumeration.expected .established .established .established .established .established .undetermined = .established := by decide

theorem art10_accounting_scope_enumeration_provision_article : art10AccountingScopeEnumeration.provision.article = .ordinary 10 := by decide

theorem art43_retaliation_sanction_states :
    art43RetaliationSanction.expected .established .established .established = .established ∧
    art43RetaliationSanction.expected .established .established .negated = .negated ∧
    art43RetaliationSanction.expected .established .established .undetermined = .undetermined := by decide

theorem art43_retaliation_sanction_established_iff (unitHeadRetaliationByListedMeans : FactStatus) (accountantPerformedDutiesOrResisted : FactStatus) (dispositionAccordingToLaw : FactStatus) :
    art43RetaliationSanction.expected unitHeadRetaliationByListedMeans accountantPerformedDutiesOrResisted dispositionAccordingToLaw = .established ↔ ((unitHeadRetaliationByListedMeans = .established ∧ accountantPerformedDutiesOrResisted = .established) ∧ dispositionAccordingToLaw = .established) := by
  cases unitHeadRetaliationByListedMeans <;> cases accountantPerformedDutiesOrResisted <;> cases dispositionAccordingToLaw <;> decide

theorem art43_retaliation_sanction_negated_iff (unitHeadRetaliationByListedMeans : FactStatus) (accountantPerformedDutiesOrResisted : FactStatus) (dispositionAccordingToLaw : FactStatus) :
    art43RetaliationSanction.expected unitHeadRetaliationByListedMeans accountantPerformedDutiesOrResisted dispositionAccordingToLaw = .negated ↔ ((unitHeadRetaliationByListedMeans = .established ∧ accountantPerformedDutiesOrResisted = .established) ∧ dispositionAccordingToLaw = .negated) := by
  cases unitHeadRetaliationByListedMeans <;> cases accountantPerformedDutiesOrResisted <;> cases dispositionAccordingToLaw <;> decide

theorem art43_retaliation_sanction_gate_undetermined_witness :
    art43RetaliationSanction.expected .established .undetermined .established = .undetermined ∧
    art43RetaliationSanction.expected .undetermined .established .established = .undetermined ∧
    art43RetaliationSanction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art43_retaliation_sanction_provision_article : art43RetaliationSanction.provision.article = .ordinary 43 := by decide

theorem art43_criminal_liability_states :
    art43CriminalLiability.expected .established .established = .established ∧
    art43CriminalLiability.expected .established .negated = .negated ∧
    art43CriminalLiability.expected .established .undetermined = .undetermined := by decide

theorem art43_criminal_liability_established_iff (constitutesCrime : FactStatus) (criminalLiabilityPursuedAccordingToLaw : FactStatus) :
    art43CriminalLiability.expected constitutesCrime criminalLiabilityPursuedAccordingToLaw = .established ↔ (constitutesCrime = .established ∧ criminalLiabilityPursuedAccordingToLaw = .established) := by
  cases constitutesCrime <;> cases criminalLiabilityPursuedAccordingToLaw <;> decide

theorem art43_criminal_liability_negated_iff (constitutesCrime : FactStatus) (criminalLiabilityPursuedAccordingToLaw : FactStatus) :
    art43CriminalLiability.expected constitutesCrime criminalLiabilityPursuedAccordingToLaw = .negated ↔ (constitutesCrime = .established ∧ criminalLiabilityPursuedAccordingToLaw = .negated) := by
  cases constitutesCrime <;> cases criminalLiabilityPursuedAccordingToLaw <;> decide

theorem art43_criminal_liability_gate_undetermined_witness :
    art43CriminalLiability.expected .undetermined .established = .undetermined := by decide

theorem art43_criminal_liability_provision_article : art43CriminalLiability.provision.article = .ordinary 43 := by decide

theorem art43_restoration_duty_states :
    (art43RestorationDuty.expected .established .established .established).1 = .established ∧ (art43RestorationDuty.expected .established .established .established).2 = .established ∧
    (art43RestorationDuty.expected .established .negated .established).1 = .negated ∧ (art43RestorationDuty.expected .established .negated .established).2 = .established ∧
    (art43RestorationDuty.expected .established .undetermined .established).1 = .undetermined ∧ (art43RestorationDuty.expected .established .undetermined .established).2 = .established ∧
    (art43RestorationDuty.expected .established .established .undetermined).1 = .established ∧ (art43RestorationDuty.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art43_restoration_duty_components_distinct :
    (art43RestorationDuty.expected .established .established .negated).1 = .established ∧ (art43RestorationDuty.expected .established .established .negated).2 = .negated := by decide

theorem art43_restoration_duty_gate_undetermined_witness :
    (art43RestorationDuty.expected .undetermined .established .established).1 = .undetermined ∧ (art43RestorationDuty.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art43_restoration_duty_provision_article : art43RestorationDuty.provision.article = .ordinary 43 := by decide

theorem art44_official_misconduct_sanction_states :
    art44OfficialMisconductSanction.expected .established .established .established .established = .established ∧
    art44OfficialMisconductSanction.expected .established .established .established .negated = .negated ∧
    art44OfficialMisconductSanction.expected .established .established .established .undetermined = .undetermined := by decide

theorem art44_official_misconduct_sanction_established_iff (officialInSupervisionAndAdministration : FactStatus) (abuseNegligenceOrFavoritism : FactStatus) (leaksStateWorkCommercialPrivacyOrPersonalInfo : FactStatus) (dispositionAccordingToLaw : FactStatus) :
    art44OfficialMisconductSanction.expected officialInSupervisionAndAdministration abuseNegligenceOrFavoritism leaksStateWorkCommercialPrivacyOrPersonalInfo dispositionAccordingToLaw = .established ↔ ((officialInSupervisionAndAdministration = .established ∧ (abuseNegligenceOrFavoritism = .established ∨ leaksStateWorkCommercialPrivacyOrPersonalInfo = .established)) ∧ dispositionAccordingToLaw = .established) := by
  cases officialInSupervisionAndAdministration <;> cases abuseNegligenceOrFavoritism <;> cases leaksStateWorkCommercialPrivacyOrPersonalInfo <;> cases dispositionAccordingToLaw <;> decide

theorem art44_official_misconduct_sanction_gate_undetermined_witness :
    art44OfficialMisconductSanction.expected .established .undetermined .established .established = .established ∧
    art44OfficialMisconductSanction.expected .established .established .undetermined .established = .established ∧
    art44OfficialMisconductSanction.expected .undetermined .established .established .established = .undetermined ∧
    art44OfficialMisconductSanction.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art44_official_misconduct_sanction_provision_article : art44OfficialMisconductSanction.provision.article = .ordinary 44 := by decide

theorem art44_criminal_liability_states :
    art44CriminalLiability.expected .established .established = .established ∧
    art44CriminalLiability.expected .established .negated = .negated ∧
    art44CriminalLiability.expected .established .undetermined = .undetermined := by decide

theorem art44_criminal_liability_established_iff (constitutesCrime : FactStatus) (criminalLiabilityPursuedAccordingToLaw : FactStatus) :
    art44CriminalLiability.expected constitutesCrime criminalLiabilityPursuedAccordingToLaw = .established ↔ (constitutesCrime = .established ∧ criminalLiabilityPursuedAccordingToLaw = .established) := by
  cases constitutesCrime <;> cases criminalLiabilityPursuedAccordingToLaw <;> decide

theorem art44_criminal_liability_negated_iff (constitutesCrime : FactStatus) (criminalLiabilityPursuedAccordingToLaw : FactStatus) :
    art44CriminalLiability.expected constitutesCrime criminalLiabilityPursuedAccordingToLaw = .negated ↔ (constitutesCrime = .established ∧ criminalLiabilityPursuedAccordingToLaw = .negated) := by
  cases constitutesCrime <;> cases criminalLiabilityPursuedAccordingToLaw <;> decide

theorem art44_criminal_liability_gate_undetermined_witness :
    art44CriminalLiability.expected .undetermined .established = .undetermined := by decide

theorem art44_criminal_liability_provision_article : art44CriminalLiability.provision.article = .ordinary 44 := by decide

theorem art45_disclosure_of_whistleblower_states :
    art45DisclosureOfWhistleblower.expected .established .established .established = .established ∧
    art45DisclosureOfWhistleblower.expected .established .established .negated = .negated ∧
    art45DisclosureOfWhistleblower.expected .established .established .undetermined = .undetermined := by decide

theorem art45_disclosure_of_whistleblower_established_iff (violatesThisLaw : FactStatus) (transfersNameOrMaterialsToRespondent : FactStatus) (dispositionAccordingToLaw : FactStatus) :
    art45DisclosureOfWhistleblower.expected violatesThisLaw transfersNameOrMaterialsToRespondent dispositionAccordingToLaw = .established ↔ ((violatesThisLaw = .established ∧ transfersNameOrMaterialsToRespondent = .established) ∧ dispositionAccordingToLaw = .established) := by
  cases violatesThisLaw <;> cases transfersNameOrMaterialsToRespondent <;> cases dispositionAccordingToLaw <;> decide

theorem art45_disclosure_of_whistleblower_negated_iff (violatesThisLaw : FactStatus) (transfersNameOrMaterialsToRespondent : FactStatus) (dispositionAccordingToLaw : FactStatus) :
    art45DisclosureOfWhistleblower.expected violatesThisLaw transfersNameOrMaterialsToRespondent dispositionAccordingToLaw = .negated ↔ ((violatesThisLaw = .established ∧ transfersNameOrMaterialsToRespondent = .established) ∧ dispositionAccordingToLaw = .negated) := by
  cases violatesThisLaw <;> cases transfersNameOrMaterialsToRespondent <;> cases dispositionAccordingToLaw <;> decide

theorem art45_disclosure_of_whistleblower_gate_undetermined_witness :
    art45DisclosureOfWhistleblower.expected .established .undetermined .established = .undetermined ∧
    art45DisclosureOfWhistleblower.expected .undetermined .established .established = .undetermined ∧
    art45DisclosureOfWhistleblower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art45_disclosure_of_whistleblower_provision_article : art45DisclosureOfWhistleblower.provision.article = .ordinary 45 := by decide

theorem art46_administrative_penalty_act_exemption_states :
    art46AdministrativePenaltyActExemption.expected .established .established .established = .established ∧
    art46AdministrativePenaltyActExemption.expected .established .established .negated = .negated ∧
    art46AdministrativePenaltyActExemption.expected .established .established .undetermined = .undetermined := by decide

theorem art46_administrative_penalty_act_exemption_established_iff (violatesThisLaw : FactStatus) (hasMitigationReductionOrNonPunishmentGrounds : FactStatus) (lenientReducedOrNoPunishmentUnderThatLaw : FactStatus) :
    art46AdministrativePenaltyActExemption.expected violatesThisLaw hasMitigationReductionOrNonPunishmentGrounds lenientReducedOrNoPunishmentUnderThatLaw = .established ↔ ((violatesThisLaw = .established ∧ hasMitigationReductionOrNonPunishmentGrounds = .established) ∧ lenientReducedOrNoPunishmentUnderThatLaw = .established) := by
  cases violatesThisLaw <;> cases hasMitigationReductionOrNonPunishmentGrounds <;> cases lenientReducedOrNoPunishmentUnderThatLaw <;> decide

theorem art46_administrative_penalty_act_exemption_negated_iff (violatesThisLaw : FactStatus) (hasMitigationReductionOrNonPunishmentGrounds : FactStatus) (lenientReducedOrNoPunishmentUnderThatLaw : FactStatus) :
    art46AdministrativePenaltyActExemption.expected violatesThisLaw hasMitigationReductionOrNonPunishmentGrounds lenientReducedOrNoPunishmentUnderThatLaw = .negated ↔ ((violatesThisLaw = .established ∧ hasMitigationReductionOrNonPunishmentGrounds = .established) ∧ lenientReducedOrNoPunishmentUnderThatLaw = .negated) := by
  cases violatesThisLaw <;> cases hasMitigationReductionOrNonPunishmentGrounds <;> cases lenientReducedOrNoPunishmentUnderThatLaw <;> decide

theorem art46_administrative_penalty_act_exemption_gate_undetermined_witness :
    art46AdministrativePenaltyActExemption.expected .established .undetermined .established = .undetermined ∧
    art46AdministrativePenaltyActExemption.expected .undetermined .established .established = .undetermined ∧
    art46AdministrativePenaltyActExemption.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art46_administrative_penalty_act_exemption_provision_article : art46AdministrativePenaltyActExemption.provision.article = .ordinary 46 := by decide

theorem art47_credit_record_states :
    art47CreditRecord.expected .established .established = .established ∧
    art47CreditRecord.expected .established .negated = .negated ∧
    art47CreditRecord.expected .established .undetermined = .undetermined := by decide

theorem art47_credit_record_established_iff (punishedForViolationOfThisLaw : FactStatus) (recordedInCreditRecordsUnderStateRules : FactStatus) :
    art47CreditRecord.expected punishedForViolationOfThisLaw recordedInCreditRecordsUnderStateRules = .established ↔ (punishedForViolationOfThisLaw = .established ∧ recordedInCreditRecordsUnderStateRules = .established) := by
  cases punishedForViolationOfThisLaw <;> cases recordedInCreditRecordsUnderStateRules <;> decide

theorem art47_credit_record_negated_iff (punishedForViolationOfThisLaw : FactStatus) (recordedInCreditRecordsUnderStateRules : FactStatus) :
    art47CreditRecord.expected punishedForViolationOfThisLaw recordedInCreditRecordsUnderStateRules = .negated ↔ (punishedForViolationOfThisLaw = .established ∧ recordedInCreditRecordsUnderStateRules = .negated) := by
  cases punishedForViolationOfThisLaw <;> cases recordedInCreditRecordsUnderStateRules <;> decide

theorem art47_credit_record_gate_undetermined_witness :
    art47CreditRecord.expected .undetermined .established = .undetermined := by decide

theorem art47_credit_record_provision_article : art47CreditRecord.provision.article = .ordinary 47 := by decide

theorem art47_concurrent_penalties_states :
    (art47ConcurrentPenalties.expected .established .established .established .established).1 = .established ∧ (art47ConcurrentPenalties.expected .established .established .established .established).2 = .established ∧
    (art47ConcurrentPenalties.expected .established .established .negated .established).1 = .negated ∧ (art47ConcurrentPenalties.expected .established .established .negated .established).2 = .established ∧
    (art47ConcurrentPenalties.expected .established .established .undetermined .established).1 = .undetermined ∧ (art47ConcurrentPenalties.expected .established .established .undetermined .established).2 = .established ∧
    (art47ConcurrentPenalties.expected .established .established .established .undetermined).1 = .established ∧ (art47ConcurrentPenalties.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art47_concurrent_penalties_components_distinct :
    (art47ConcurrentPenalties.expected .established .established .established .negated).1 = .established ∧ (art47ConcurrentPenalties.expected .established .established .established .negated).2 = .negated := by decide

theorem art47_concurrent_penalties_gate_undetermined_witness :
    (art47ConcurrentPenalties.expected .established .undetermined .established .established).1 = .undetermined ∧ (art47ConcurrentPenalties.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art47ConcurrentPenalties.expected .undetermined .established .established .established).1 = .undetermined ∧ (art47ConcurrentPenalties.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art47ConcurrentPenalties.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art47ConcurrentPenalties.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art47_concurrent_penalties_provision_article : art47ConcurrentPenalties.provision.article = .ordinary 47 := by decide

theorem art48_unit_head_definition_states :
    art48UnitHeadDefinition.expected .established .established = .established ∧
    art48UnitHeadDefinition.expected .negated .negated = .negated ∧
    art48UnitHeadDefinition.expected .negated .undetermined = .undetermined ∧
    art48UnitHeadDefinition.expected .established .undetermined = .established := by decide

theorem art48_unit_head_definition_established_iff (isLegalRepresentativeOfUnit : FactStatus) (mainHeadRepresentingUnitPerLawOrRegulation : FactStatus) :
    art48UnitHeadDefinition.expected isLegalRepresentativeOfUnit mainHeadRepresentingUnitPerLawOrRegulation = .established ↔ (isLegalRepresentativeOfUnit = .established ∨ mainHeadRepresentingUnitPerLawOrRegulation = .established) := by
  cases isLegalRepresentativeOfUnit <;> cases mainHeadRepresentingUnitPerLawOrRegulation <;> decide

theorem art48_unit_head_definition_negated_iff (isLegalRepresentativeOfUnit : FactStatus) (mainHeadRepresentingUnitPerLawOrRegulation : FactStatus) :
    art48UnitHeadDefinition.expected isLegalRepresentativeOfUnit mainHeadRepresentingUnitPerLawOrRegulation = .negated ↔ (isLegalRepresentativeOfUnit = .negated ∧ mainHeadRepresentingUnitPerLawOrRegulation = .negated) := by
  cases isLegalRepresentativeOfUnit <;> cases mainHeadRepresentingUnitPerLawOrRegulation <;> decide

theorem art48_unit_head_definition_provision_article : art48UnitHeadDefinition.provision.article = .ordinary 48 := by decide

theorem art48_unified_system_definition_states :
    art48UnifiedSystemDefinition.expected .established .established = .established ∧
    art48UnifiedSystemDefinition.expected .established .negated = .negated ∧
    art48UnifiedSystemDefinition.expected .established .undetermined = .undetermined := by decide

theorem art48_unified_system_definition_established_iff (formulatedByFinanceDeptUnderThisLaw : FactStatus) (coversAccountingSupervisionBodiesPersonnelAndAdministration : FactStatus) :
    art48UnifiedSystemDefinition.expected formulatedByFinanceDeptUnderThisLaw coversAccountingSupervisionBodiesPersonnelAndAdministration = .established ↔ (formulatedByFinanceDeptUnderThisLaw = .established ∧ coversAccountingSupervisionBodiesPersonnelAndAdministration = .established) := by
  cases formulatedByFinanceDeptUnderThisLaw <;> cases coversAccountingSupervisionBodiesPersonnelAndAdministration <;> decide

theorem art48_unified_system_definition_negated_iff (formulatedByFinanceDeptUnderThisLaw : FactStatus) (coversAccountingSupervisionBodiesPersonnelAndAdministration : FactStatus) :
    art48UnifiedSystemDefinition.expected formulatedByFinanceDeptUnderThisLaw coversAccountingSupervisionBodiesPersonnelAndAdministration = .negated ↔ (formulatedByFinanceDeptUnderThisLaw = .negated ∨ coversAccountingSupervisionBodiesPersonnelAndAdministration = .negated) := by
  cases formulatedByFinanceDeptUnderThisLaw <;> cases coversAccountingSupervisionBodiesPersonnelAndAdministration <;> decide

theorem art48_unified_system_definition_provision_article : art48UnifiedSystemDefinition.provision.article = .ordinary 48 := by decide

theorem art49_military_rules_power_states :
    art49MilitaryRulesPower.expected .established .established .established = .established ∧
    art49MilitaryRulesPower.expected .established .established .negated = .negated ∧
    art49MilitaryRulesPower.expected .established .established .undetermined = .undetermined := by decide

theorem art49_military_rules_power_established_iff (militaryCommissionDept : FactStatus) (formulatesConcreteRulesUnderLawAndUnifiedSystem : FactStatus) (copiesToFinanceDept : FactStatus) :
    art49MilitaryRulesPower.expected militaryCommissionDept formulatesConcreteRulesUnderLawAndUnifiedSystem copiesToFinanceDept = .established ↔ (militaryCommissionDept = .established ∧ (formulatesConcreteRulesUnderLawAndUnifiedSystem = .established ∧ copiesToFinanceDept = .established)) := by
  cases militaryCommissionDept <;> cases formulatesConcreteRulesUnderLawAndUnifiedSystem <;> cases copiesToFinanceDept <;> decide

theorem art49_military_rules_power_negated_iff (militaryCommissionDept : FactStatus) (formulatesConcreteRulesUnderLawAndUnifiedSystem : FactStatus) (copiesToFinanceDept : FactStatus) :
    art49MilitaryRulesPower.expected militaryCommissionDept formulatesConcreteRulesUnderLawAndUnifiedSystem copiesToFinanceDept = .negated ↔ (militaryCommissionDept = .established ∧ (formulatesConcreteRulesUnderLawAndUnifiedSystem = .negated ∨ copiesToFinanceDept = .negated)) := by
  cases militaryCommissionDept <;> cases formulatesConcreteRulesUnderLawAndUnifiedSystem <;> cases copiesToFinanceDept <;> decide

theorem art49_military_rules_power_gate_undetermined_witness :
    art49MilitaryRulesPower.expected .undetermined .established .established = .undetermined := by decide

theorem art49_military_rules_power_provision_article : art49MilitaryRulesPower.provision.article = .ordinary 49 := by decide

theorem art50_individual_business_rules_power_states :
    art50IndividualBusinessRulesPower.expected .established .established = .established ∧
    art50IndividualBusinessRulesPower.expected .established .negated = .negated ∧
    art50IndividualBusinessRulesPower.expected .established .undetermined = .undetermined := by decide

theorem art50_individual_business_rules_power_established_iff (basedOnPrinciplesOfThisLaw : FactStatus) (financeDeptFormulatesSeparateRules : FactStatus) :
    art50IndividualBusinessRulesPower.expected basedOnPrinciplesOfThisLaw financeDeptFormulatesSeparateRules = .established ↔ (basedOnPrinciplesOfThisLaw = .established ∧ financeDeptFormulatesSeparateRules = .established) := by
  cases basedOnPrinciplesOfThisLaw <;> cases financeDeptFormulatesSeparateRules <;> decide

theorem art50_individual_business_rules_power_negated_iff (basedOnPrinciplesOfThisLaw : FactStatus) (financeDeptFormulatesSeparateRules : FactStatus) :
    art50IndividualBusinessRulesPower.expected basedOnPrinciplesOfThisLaw financeDeptFormulatesSeparateRules = .negated ↔ (basedOnPrinciplesOfThisLaw = .established ∧ financeDeptFormulatesSeparateRules = .negated) := by
  cases basedOnPrinciplesOfThisLaw <;> cases financeDeptFormulatesSeparateRules <;> decide

theorem art50_individual_business_rules_power_gate_undetermined_witness :
    art50IndividualBusinessRulesPower.expected .undetermined .established = .undetermined := by decide

theorem art50_individual_business_rules_power_provision_article : art50IndividualBusinessRulesPower.provision.article = .ordinary 50 := by decide

end CnLaw.Semantics.Economic.MarketDuties.AccountingGeneralProvisionsAndLiability
