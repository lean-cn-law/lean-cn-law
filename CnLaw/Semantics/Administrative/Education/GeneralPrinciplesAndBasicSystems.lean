import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国教育法》总则与教育基本制度（第1—25条）

1995年3月18日第八届全国人民代表大会第三次会议通过；
根据2009年8月27日第十一届全国人民代表大会常务委员会第十次会议《关于修改部分法律的决定》第一次修正；
根据2015年12月27日第十二届全国人民代表大会常务委员会第十八次会议《关于修改〈中华人民共和国教育法〉的决定》第二次修正；
根据2021年4月29日第十三届全国人民代表大会常务委员会第二十八次会议《关于修改〈中华人民共和国教育法〉的决定》第三次修正
（中华人民共和国主席令第八十号公布，自2021年4月30日起施行）；现行修正版共10章86条，
第1—25条在历次修正中无条号位移，旧版条号陷阱已排除。
官方现行全文（教育部官网、邵阳市教育局与东营市教育局公开转录、官方公众号转载全文）
与仓库固定镜像、逐条语料三方逐字核对一致。
本专题为第1—25条共25条，覆盖第一章总则与第二章教育基本制度两个相邻章的
完整制度合批（One-Shot 甜点粒度）。
全国库行政法 S024（145款规范节点／逐款逐字引证校验），
逐字引文取自该固定镜像 CnLawNational.N.Administrative.S024 的 Part001 与 Part002
（i_0—i_49 对应 s_1—s_25 目标区间，50个规范节点／50条逐字引文），
并与 corpus/national/cn_04_024/articles 逐条语料、官方现行全文三方核对。
版别键取施行日 2021-04-30，与 source.json 的 effective 及同目录 Duties.lean 的
.inEdition 绑定一致；本法无集中 legal_edition_family 登记（Economic/Administrative/
Constitutional 下家族登记均属他法），沿用字面 .inEdition（版别家族双向判读），
并以严格 check_semantics_conformance.py --base 0 issue 前置验证。
article_dedup_index --lookup cn_04_024 返回唯一权威目录
CnLaw/Semantics/Administrative/Education，故语义模块落入该目录、
不新造同名专题目录、不触发规范主目录棘轮。
三层查重：远程1136登记分片（300法／26097绑定）中本法仅9条已登记
（第26条及教育考试、教育职责等专题条号），第1—25条逐条 --lookup 均零登记；
3299个全量 PR 标题与118个 OPEN PR body 中无同法在审语义建模专题
（#2626 已合并且覆盖第26条之后条款，#2722 为法学复核文档），
gh search prs/issues 对「教育法」在 open 与 closed 双态检索无同题在审或已合并冲突；
工作区无同名结论文件。未公开认领、未指派审查者。

按规范经济性硬门槛，纯立法目的、指导思想、工作方针、政策倡导与制度宣示性条款
（第1条、第3条、第4条第1至3款、第5条、第6条第1款、第7条、第11条第1款、
第18条第1款、第20条第3款）不立语义模型，其条文身份在中英双语映射逐条披露，
不据立法目的、政策表述或制度宣示推断具体权利义务；
含「等」「各种措施」「一定水平」「必要时」的开放列举、兜底与转致
止于镜像引文，列举项文字只在 externalFacts、双语映射与范围边界披露，
不虚构镜像不存在的引文字句，也不建有限枚举。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；羁束义务、程序规范、
权限规范、裁量授权、许可规范、定义规范与禁止规范分列，权限不编码为羁束义务、
裁量授权不升格为应当、权利不编码为义务、许可不升格为应当；
第9条第1款以二分量逐分量锁死受教育的权利与受教育的义务，
第20条第1款逐分量锁死职业教育制度与继续教育制度，
第25条逐分量锁死教育督导制度与教育评估制度，互不推导、不越级；
第16条、第17条第2款、第19条第3款、第20条第2款、第22条第2款、
第23条第2款以 established 主导的「或者」择一析取表达，
项外未定保持未定、不编码为禁止；
许可/审批、授权与管理权限作失败关闭必要条件（第12条第2款、第14条、
第15条、第17条第2款、第21条第2款、第22条第2款），
必要条未获确证时返回未定、不越级；
法定例外与兜底条款开放列举，不否定一般规则；
第8条第2款禁止成立以被禁止事实成立为触发的恒等映射，
禁止与排除性定义不以 .not 倒置含义，本模块代码层零 .not 取反；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，
不臆造天数、届数、人数、金额、比例、机关清单或期限数值，
「九年制」等法条明文期限不折算日数、不以裸 Nat 表达日期，
期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域——
第6条第2款教育内容、第8条公共利益与政教分离、第9条公民与平等机会、
第10条三类扶持对象、第12条通用语言文字与双语教育、第14条与第15条
层级事权、第17条学制系统、第19条义务教育主体、第20条职业教育与继续教育、
第21条至第23条考试、学业证书与学位各自分列，不合并为单一全局谓词。
缺陷台账中第77条线索在本区间之外，模型未触及亦未擦除该边界。
本专题不作立法技术瑕疵、解释空白或有意留白的定性，
也不据授权转致、条文指代或位阶差异推断规范冲突。
-/

namespace CnLaw.Semantics.Administrative.Education.GeneralPrinciplesAndBasicSystems
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 在中华人民共和国境内的各级各类教育，适用本法 -/
@[legal_model] def art2ScopeOfApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 2) "1"
       "在中华人民共和国境内的各级各类教育，适用本法。"
     methods := [.literal, .systematic]
     conclusion := "在中华人民共和国境内的各级各类教育，适用本法"
     scopeNote := "第2条为适用范围规范：以在中华人民共和国境内与各级各类教育两项合取作失败关闭门控，锁定本法的适用效力；适用范围不编码为具体权利义务，也不据本条推断域外教育或境外办学的准据规则（第85条另定，属范围外未定）。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中华人民共和国境内的各级各类教育", "适用本法"] },
   fun educationWithinChina allLevelsAndTypesOfEducation statuteApplies => if (educationWithinChina).and (allLevelsAndTypesOfEducation) = .established then statuteApplies else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家在受教育者中进行爱国主义、集体主义、中国特色社会主义的教育，进行理想、道德、纪律、法治、国防和民族团结的教育 -/
@[legal_model] def art6IdeologicalPoliticalEducationContent : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 6) "2"
       "国家在受教育者中进行爱国主义、集体主义、中国特色社会主义的教育，进行理想、道德、纪律、法治、国防和民族团结的教育。"
     methods := [.literal, .systematic]
     conclusion := "国家在受教育者中进行爱国主义、集体主义、中国特色社会主义的教育，进行理想、道德、纪律、法治、国防和民族团结的教育"
     scopeNote := "第6条第2款为教育内容规范：以国家在受教育者中进行教育与爱国主义、集体主义、中国特色社会主义、理想、道德、纪律、法治、国防和民族团结等法定内容两项合取作门控；列举内容为法条明文开放概念，由外部事实核定、不臆断穷尽，与第1款立德树人方针分列，不把方针性表述编码为具体处罚或课程清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家在受教育者中进行爱国主义、集体主义、中国特色社会主义的教育", "进行理想、道德、纪律、法治、国防和民族团结的教育"] },
   fun stateConductsEducationAmongEducatees listedEducationContents contentEducationBasis => if (stateConductsEducationAmongEducatees).and (listedEducationContents) = .established then contentEducationBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 教育活动必须符合国家和社会公共利益 -/
@[legal_model] def art8PublicInterestCompliance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 8) "1"
       "教育活动必须符合国家和社会公共利益。"
     methods := [.literal, .systematic]
     conclusion := "教育活动必须符合国家和社会公共利益"
     scopeNote := "第8条第1款为羁束规范：以教育活动存在与符合国家和社会公共利益两项合取作失败关闭门控；「必须」为羁束必要条而非裁量授权，公共利益属开放概念由外部核定，不与第2款政教分离禁止规范混同，也不据本款推断许可或审批程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["教育活动必须符合国家和社会公共利益", "国家和社会公共利益由外部事实核定"] },
   fun educationActivity conformsToStateAndPublicInterest complianceNecessaryCondition => if (educationActivity).and (conformsToStateAndPublicInterest) = .established then complianceNecessaryCondition else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 任何组织和个人不得利用宗教进行妨碍国家教育制度的活动 -/
@[legal_model] def art8ReligionSeparationProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 8) "2"
       "任何组织和个人不得利用宗教进行妨碍国家教育制度的活动。"
     methods := [.literal, .systematic]
     conclusion := "任何组织和个人不得利用宗教进行妨碍国家教育制度的活动"
     scopeNote := "第8条第2款为禁止规范：以利用宗教进行妨碍国家教育制度的活动这一被禁止事实成立为触发的恒等映射表达禁止成立，代码层零 .not 取反，不出现「无禁止事实反而禁止成立」的语义倒置；国家实行教育与宗教相分离为制度性表述，与具体禁止事实分列，不据本款推断处罚档次或宗教活动一般禁止。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["任何组织和个人不得利用宗教进行妨碍国家教育制度的活动", "国家实行教育与宗教相分离"] },
   fun useOfReligionToObstructEducationSystem prohibitionEstablished => if useOfReligionToObstructEducationSystem = .established then prohibitionEstablished else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 中华人民共和国公民有受教育的权利和义务 -/
@[legal_model] def art9RightAndDutyOfEducation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 9) "1"
       "中华人民共和国公民有受教育的权利和义务。"
     methods := [.literal, .systematic]
     conclusion := "中华人民共和国公民有受教育的权利和义务"
     scopeNote := "第9条第1款以二分量逐分量锁死中华人民共和国公民受教育的权利与受教育的义务两类独立结论，互不推导、不越级；权利不编码为义务、义务不编码为权利，主体资格由外部事实核定，不与第2款平等受教育机会的开放列举混同。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["中华人民共和国公民有受教育的权利和义务", "权利与义务按本款主体分列"] },
   fun citizenOfPRC rightToEducation dutyOfEducation => (if citizenOfPRC = .established then rightToEducation else .undetermined, if citizenOfPRC = .established then dutyOfEducation else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 公民不分民族、种族、性别、职业、财产状况、宗教信仰等，依法享有平等的受教育机会 -/
@[legal_model] def art9EqualEducationOpportunity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 9) "2"
       "公民不分民族、种族、性别、职业、财产状况、宗教信仰等，依法享有平等的受教育机会。"
     methods := [.literal, .systematic]
     conclusion := "公民不分民族、种族、性别、职业、财产状况、宗教信仰等，依法享有平等的受教育机会"
     scopeNote := "第9条第2款为平等权规范：以公民身份与不分民族、种族、性别、职业、财产状况、宗教信仰等法定列举事由两项合取作门控，锁定依法享有平等受教育机会；「等」为法条明文开放列举，由外部事实核定、不臆断穷尽，依法享有为法定条件由外部核定，不与第1款权利与义务二分量混同。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["公民不分民族、种族、性别、职业、财产状况、宗教信仰等", "依法享有平等的受教育机会"] },
   fun citizenStatus noDiscriminationOnListedGrounds equalEducationOpportunity => if (citizenStatus).and (noDiscriminationOnListedGrounds) = .established then equalEducationOpportunity else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家根据各少数民族的特点和需要，帮助各少数民族地区发展教育事业 -/
@[legal_model] def art10MinorityEducationSupport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 10) "1"
       "国家根据各少数民族的特点和需要，帮助各少数民族地区发展教育事业。"
     methods := [.literal, .systematic]
     conclusion := "国家根据各少数民族的特点和需要，帮助各少数民族地区发展教育事业"
     scopeNote := "第10条第1款为国家扶持义务：以根据各少数民族的特点和需要与国家帮助两项合取作失败关闭门控；特点与需要属开放概念由外部核定，与第2款边远贫困地区、第3款残疾人教育事业扶持分列，术语相对性按款限定，不把扶持义务升格为具体经费或学校设置义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家根据各少数民族的特点和需要", "帮助各少数民族地区发展教育事业"] },
   fun minorityCharacteristicsAndNeeds stateAssistance minorityEducationDevelopment => if (minorityCharacteristicsAndNeeds).and (stateAssistance) = .established then minorityEducationDevelopment else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家扶持边远贫困地区发展教育事业 -/
@[legal_model] def art10RemotePovertySupport : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 10) "2"
       "国家扶持边远贫困地区发展教育事业。"
     methods := [.literal, .systematic]
     conclusion := "国家扶持边远贫困地区发展教育事业"
     scopeNote := "第10条第2款为国家扶持义务：以边远贫困地区为必要条作失败关闭门控；地区范围由外部事实核定，与第1款少数民族地区、第3款残疾人教育事业分列，不臆造扶持标准或金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家扶持边远贫困地区发展教育事业", "边远贫困地区由外部事实核定"] },
   fun remotePovertyRegion stateSupportDuty => if remotePovertyRegion = .established then stateSupportDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家扶持和发展残疾人教育事业 -/
@[legal_model] def art10DisabilityEducationSupport : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 10) "3"
       "国家扶持和发展残疾人教育事业。"
     methods := [.literal, .systematic]
     conclusion := "国家扶持和发展残疾人教育事业"
     scopeNote := "第10条第3款为国家扶持义务：以残疾人教育事业为必要条作失败关闭门控；与第1、2款主体与对象分列，不据本款推断随班就读或特殊教育的具体安置规则（第39条另定）。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家扶持和发展残疾人教育事业", "残疾人教育事业与本条其他扶持对象分列"] },
   fun disabilityEducation stateSupportAndDevelopmentDuty => if disabilityEducation = .established then stateSupportAndDevelopmentDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家采取措施促进教育公平，推动教育均衡发展 -/
@[legal_model] def art11EducationEquityMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 11) "2"
       "国家采取措施促进教育公平，推动教育均衡发展。"
     methods := [.literal, .systematic]
     conclusion := "国家采取措施促进教育公平，推动教育均衡发展"
     scopeNote := "第11条第2款为措施性规范：以国家采取措施为必要条作失败关闭门控，锁定促进教育公平与推动教育均衡发展两项法定目标；措施与目标属开放概念由外部核定，不与第1款教育改革与体系完善、第3款教育科学研究分列混同，不折算具体指标。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家采取措施促进教育公平", "推动教育均衡发展"] },
   fun stateTakesMeasures educationEquityAndBalancedDevelopment => if stateTakesMeasures = .established then educationEquityAndBalancedDevelopment else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家支持、鼓励和组织教育科学研究，推广教育科学研究成果，促进教育质量提高 -/
@[legal_model] def art11EducationResearchPromotion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 11) "3"
       "国家支持、鼓励和组织教育科学研究，推广教育科学研究成果，促进教育质量提高。"
     methods := [.literal, .systematic]
     conclusion := "国家支持、鼓励和组织教育科学研究，推广教育科学研究成果，促进教育质量提高"
     scopeNote := "第11条第3款为促进性规范：以支持、鼓励和组织教育科学研究与推广教育科学研究成果两项合取作门控，锁定促进教育质量提高的法定目标；「支持、鼓励」不升格为羁束义务，成果与质量由外部核定，不与第1、2款混同。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家支持、鼓励和组织教育科学研究", "推广教育科学研究成果，促进教育质量提高"] },
   fun stateSupportsEncouragesOrganisesResearch disseminationOfResearchResults educationQualityImprovement => if (stateSupportsEncouragesOrganisesResearch).and (disseminationOfResearchResults) = .established then educationQualityImprovement else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家通用语言文字为学校及其他教育机构的基本教育教学语言文字，学校及其他教育机构应当使用国家通用语言文字进行教育教学 -/
@[legal_model] def art12CommonLanguageInstruction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 12) "1"
       "国家通用语言文字为学校及其他教育机构的基本教育教学语言文字，学校及其他教育机构应当使用国家通用语言文字进行教育教学。"
     methods := [.literal, .systematic]
     conclusion := "国家通用语言文字为学校及其他教育机构的基本教育教学语言文字，学校及其他教育机构应当使用国家通用语言文字进行教育教学"
     scopeNote := "第12条第1款为定义与羁束义务合取规范：以国家通用语言文字为学校及其他教育机构的基本教育教学语言文字与学校及其他教育机构应当使用国家通用语言文字进行教育教学两项合取作失败关闭门控；「应当」为羁束义务，与第2款双语教育许可、第3款条件和支持分列，不把本款义务升格为排斥双语教育的禁止。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家通用语言文字为学校及其他教育机构的基本教育教学语言文字", "学校及其他教育机构应当使用国家通用语言文字进行教育教学"] },
   fun commonLanguageAsBasicInstructionLanguage schoolsUseCommonLanguage commonLanguageInstructionBasis => if (commonLanguageAsBasicInstructionLanguage).and (schoolsUseCommonLanguage) = .established then commonLanguageInstructionBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 民族自治地方以少数民族学生为主的学校及其他教育机构，从实际出发，使用国家通用语言文字和本民族或者当地民族通用的语言文字实施双语教育 -/
@[legal_model] def art12BilingualEducationPermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 12) "2"
       "民族自治地方以少数民族学生为主的学校及其他教育机构，从实际出发，使用国家通用语言文字和本民族或者当地民族通用的语言文字实施双语教育。"
     methods := [.literal, .systematic]
     conclusion := "民族自治地方以少数民族学生为主的学校及其他教育机构，从实际出发，使用国家通用语言文字和本民族或者当地民族通用的语言文字实施双语教育"
     scopeNote := "第12条第2款为许可性规范：以民族自治地方以少数民族学生为主的学校及其他教育机构与从实际出发两项合取作失败关闭门控；「从实际出发，使用……实施双语教育」为裁量授权，不升格为羁束义务（应当），也不编码为对第1款通用语言文字义务的否定；适用主体与语言组合由外部事实核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["民族自治地方以少数民族学生为主的学校及其他教育机构", "从实际出发，使用国家通用语言文字和本民族或者当地民族通用的语言文字实施双语教育"] },
   fun ethnicAutonomousAreaMinorityStudentSchool fromActualConditions bilingualEducationPermission => if (ethnicAutonomousAreaMinorityStudentSchool).and (fromActualConditions) = .established then bilingualEducationPermission else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家采取措施，为少数民族学生为主的学校及其他教育机构实施双语教育提供条件和支持 -/
@[legal_model] def art12BilingualEducationSupport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 12) "3"
       "国家采取措施，为少数民族学生为主的学校及其他教育机构实施双语教育提供条件和支持。"
     methods := [.literal, .systematic]
     conclusion := "国家采取措施，为少数民族学生为主的学校及其他教育机构实施双语教育提供条件和支持"
     scopeNote := "第12条第3款为国家支持义务：以国家采取措施与为少数民族学生为主的学校及其他教育机构两项合取作门控，锁定实施双语教育的条件和支持；与第2款许可分列，不把支持义务升格为强制实施双语教育。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家采取措施", "为少数民族学生为主的学校及其他教育机构实施双语教育提供条件和支持"] },
   fun stateTakesMeasures schoolsWithMinorityStudents conditionsAndSupportForBilingualEducation => if (stateTakesMeasures).and (schoolsWithMinorityStudents) = .established then conditionsAndSupportForBilingualEducation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家对发展教育事业做出突出贡献的组织和个人，给予奖励 -/
@[legal_model] def art13RewardForOutstandingContribution : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 13) "1"
       "国家对发展教育事业做出突出贡献的组织和个人，给予奖励。"
     methods := [.literal, .systematic]
     conclusion := "国家对发展教育事业做出突出贡献的组织和个人，给予奖励"
     scopeNote := "第13条为权限规范：以对发展教育事业做出突出贡献的组织和个人为必要条作失败关闭门控，锁定国家给予奖励的权限；「给予奖励」不编码为羁束义务或自动给付，突出贡献由外部事实核定，不臆造奖励种类或档次。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家对发展教育事业做出突出贡献的组织和个人", "给予奖励"] },
   fun outstandingContributionToEducation stateRewardAuthority => if outstandingContributionToEducation = .established then stateRewardAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院和地方各级人民政府根据分级管理、分工负责的原则，领导和管理教育工作 -/
@[legal_model] def art14HierarchicalAdministration : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 14) "1"
       "国务院和地方各级人民政府根据分级管理、分工负责的原则，领导和管理教育工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院和地方各级人民政府根据分级管理、分工负责的原则，领导和管理教育工作"
     scopeNote := "第14条第1款为权限规范：以根据分级管理、分工负责的原则为必要条作失败关闭门控，锁定国务院和地方各级人民政府领导和管理教育工作的权限；权限不编码为羁束义务，与第2、3款分级事权分列，原则内容由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院和地方各级人民政府根据分级管理、分工负责的原则", "领导和管理教育工作"] },
   fun gradedManagementAndDivisionOfResponsibility stateCouncilAndLocalGovernmentsLeadEducation => if gradedManagementAndDivisionOfResponsibility = .established then stateCouncilAndLocalGovernmentsLeadEducation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 中等及中等以下教育在国务院领导下，由地方人民政府管理 -/
@[legal_model] def art14BasicAndSecondaryEducationManagement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 14) "2"
       "中等及中等以下教育在国务院领导下，由地方人民政府管理。"
     methods := [.literal, .systematic]
     conclusion := "中等及中等以下教育在国务院领导下，由地方人民政府管理"
     scopeNote := "第14条第2款为事权规范：以中等及中等以下教育在国务院领导下与由地方人民政府管理两项合取作失败关闭门控；两层关系为合取必要条，不相互推导，与第3款高等教育事权分列，术语相对性按款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["中等及中等以下教育在国务院领导下", "由地方人民政府管理"] },
   fun underStateCouncilLeadership managedByLocalGovernments basicSecondaryManagementBasis => if (underStateCouncilLeadership).and (managedByLocalGovernments) = .established then basicSecondaryManagementBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 高等教育由国务院和省、自治区、直辖市人民政府管理 -/
@[legal_model] def art14HigherEducationManagement : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 14) "3"
       "高等教育由国务院和省、自治区、直辖市人民政府管理。"
     methods := [.literal, .systematic]
     conclusion := "高等教育由国务院和省、自治区、直辖市人民政府管理"
     scopeNote := "第14条第3款为事权规范：以高等教育为必要条作失败关闭门控，锁定由国务院和省、自治区、直辖市人民政府管理的法定层级；层级清单由外部事实核定，与第2款中等及中等以下教育事权分列，不臆断其他层级或排他管辖。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["高等教育由国务院和省、自治区、直辖市人民政府管理", "高等教育事权与第2款事权分列"] },
   fun higherEducation stateCouncilAndProvincialGovernmentsManagement => if higherEducation = .established then stateCouncilAndProvincialGovernmentsManagement else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院教育行政部门主管全国教育工作，统筹规划、协调管理全国的教育事业 -/
@[legal_model] def art15NationalEducationAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 15) "1"
       "国务院教育行政部门主管全国教育工作，统筹规划、协调管理全国的教育事业。"
     methods := [.literal, .systematic]
     conclusion := "国务院教育行政部门主管全国教育工作，统筹规划、协调管理全国的教育事业"
     scopeNote := "第15条第1款为权限规范：以国务院教育行政部门为必要条作失败关闭门控，锁定主管全国教育工作、统筹规划与协调管理全国教育事业的法定职权；权限不编码为羁束义务，与第2款地方、第3款其他部门职责分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院教育行政部门主管全国教育工作", "统筹规划、协调管理全国的教育事业"] },
   fun stateCouncilEducationAdministrativeDepartment nationwideEducationCompetence => if stateCouncilEducationAdministrativeDepartment = .established then nationwideEducationCompetence else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上地方各级人民政府教育行政部门主管本行政区域内的教育工作 -/
@[legal_model] def art15LocalEducationAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 15) "2"
       "县级以上地方各级人民政府教育行政部门主管本行政区域内的教育工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上地方各级人民政府教育行政部门主管本行政区域内的教育工作"
     scopeNote := "第15条第2款为权限规范：以县级以上地方各级人民政府教育行政部门为必要条作失败关闭门控，锁定主管本行政区域内教育工作的法定职权；行政区域由外部事实核定，与第1、3款分列，不臆断乡镇层级或排他管辖。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上地方各级人民政府教育行政部门主管本行政区域内的教育工作", "县级以上与本行政区域由外部事实核定"] },
   fun countyLevelLocalEducationDepartment localEducationCompetence => if countyLevelLocalEducationDepartment = .established then localEducationCompetence else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上各级人民政府其他有关部门在各自的职责范围内，负责有关的教育工作 -/
@[legal_model] def art15OtherDepartmentsCompetence : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 15) "3"
       "县级以上各级人民政府其他有关部门在各自的职责范围内，负责有关的教育工作。"
     methods := [.literal, .systematic]
     conclusion := "县级以上各级人民政府其他有关部门在各自的职责范围内，负责有关的教育工作"
     scopeNote := "第15条第3款为权限规范：以县级以上各级人民政府其他有关部门与在各自的职责范围内两项合取作失败关闭门控；职责范围为开放概念由外部核定，与第1、2款教育行政部门主管职权分列，不编码为排他或兜底管辖。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上各级人民政府其他有关部门在各自的职责范围内", "负责有关的教育工作"] },
   fun otherDepartmentsAtCountyLevel withinRespectiveResponsibilityScope educationWorkResponsibility => if (otherDepartmentsAtCountyLevel).and (withinRespectiveResponsibilityScope) = .established then educationWorkResponsibility else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院和县级以上地方各级人民政府应当向本级人民代表大会或者其常务委员会报告教育工作和教育经费预算、决算情况，接受监督 -/
@[legal_model] def art16ReportingAndSupervisionDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 16) "1"
       "国务院和县级以上地方各级人民政府应当向本级人民代表大会或者其常务委员会报告教育工作和教育经费预算、决算情况，接受监督。"
     methods := [.literal, .systematic]
     conclusion := "国务院和县级以上地方各级人民政府应当向本级人民代表大会或者其常务委员会报告教育工作和教育经费预算、决算情况，接受监督"
     scopeNote := "第16条为羁束义务：以国务院和县级以上地方各级人民政府、向本级人民代表大会或者其常务委员会报告教育工作和教育经费预算决算情况两项合取作失败关闭门控，锁定接受监督的法定关系；「或者」以 established 主导的析取表达，项外未定保持未定，「应当」为羁束义务，不臆造报告周期或预算口径。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院和县级以上地方各级人民政府应当向本级人民代表大会或者其常务委员会报告教育工作和教育经费预算、决算情况", "接受监督"] },
   fun governmentReportingBody reportToPeoplesCongress reportToStandingCommittee acceptsSupervision => if (governmentReportingBody).and ((reportToPeoplesCongress).or (reportToStandingCommittee)) = .established then acceptsSupervision else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行学前教育、初等教育、中等教育、高等教育的学校教育制度 -/
@[legal_model] def art17SchoolEducationSystem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 17) "1"
       "国家实行学前教育、初等教育、中等教育、高等教育的学校教育制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行学前教育、初等教育、中等教育、高等教育的学校教育制度"
     scopeNote := "第17条第1款为制度设立规范：以国家实行学校教育制度为必要条作失败关闭门控；学前教育、初等教育、中等教育、高等教育四类为法条明文列举，由外部事实核定、不臆断穷尽，与第2款学制系统规定权限分列，不折算修业年限或入学年龄。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行学前教育、初等教育、中等教育、高等教育的学校教育制度", "四类学校教育制度由外部事实核定"] },
   fun stateEstablishesSchoolSystem fourStageSchoolSystem => if stateEstablishesSchoolSystem = .established then fourStageSchoolSystem else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 学制系统内的学校和其他教育机构的设置、教育形式、修业年限、招生对象、培养目标等，由国务院或者由国务院授权教育行政部门规定 -/
@[legal_model] def art17SchoolSystemRuleMaking : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 17) "2"
       "学制系统内的学校和其他教育机构的设置、教育形式、修业年限、招生对象、培养目标等，由国务院或者由国务院授权教育行政部门规定。"
     methods := [.literal, .systematic]
     conclusion := "学制系统内的学校和其他教育机构的设置、教育形式、修业年限、招生对象、培养目标等，由国务院或者由国务院授权教育行政部门规定"
     scopeNote := "第17条第2款为权限规范：以由国务院或者由国务院授权教育行政部门规定为 established 主导的择一析取作门控，锁定学制系统内学校设置、教育形式、修业年限、招生对象、培养目标等事项的规定权限；「等」为开放列举由外部核定、不臆断穷尽，两项授权主体择一、项外未定保持未定，不编码为禁止。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["学制系统内的学校和其他教育机构的设置、教育形式、修业年限、招生对象、培养目标等", "由国务院或者由国务院授权教育行政部门规定"] },
   fun stateCouncilPrescribes stateCouncilAuthorisesEducationDepartment schoolSystemMattersPrescribed => if (stateCouncilPrescribes).or (stateCouncilAuthorisesEducationDepartment) = .established then schoolSystemMattersPrescribed else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级人民政府应当采取措施，为适龄儿童接受学前教育提供条件和支持 -/
@[legal_model] def art18PreschoolAccessSupport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 18) "2"
       "各级人民政府应当采取措施，为适龄儿童接受学前教育提供条件和支持。"
     methods := [.literal, .systematic]
     conclusion := "各级人民政府应当采取措施，为适龄儿童接受学前教育提供条件和支持"
     scopeNote := "第18条第2款为羁束义务：以各级人民政府应当采取措施与为适龄儿童接受学前教育两项合取作失败关闭门控；「应当」为羁束义务，适龄与条件支持由外部核定，与第1款学前教育标准与公共服务体系政策表述分列，不折算年龄或服务供给标准。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级人民政府应当采取措施", "为适龄儿童接受学前教育提供条件和支持"] },
   fun governmentsTakeMeasures schoolAgeChildrenPreschool conditionsAndSupportForPreschool => if (governmentsTakeMeasures).and (schoolAgeChildrenPreschool) = .established then conditionsAndSupportForPreschool else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行九年制义务教育制度 -/
@[legal_model] def art19NineYearCompulsoryEducation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 19) "1"
       "国家实行九年制义务教育制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行九年制义务教育制度"
     scopeNote := "第19条第1款为制度设立规范：以国家实行九年制义务教育制度为必要条作失败关闭门控；「九年制」为法条明文期限，按规范经济性不折算具体日数或数值档位、不以裸 Nat 表达日期，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，与第2、3款就学保障与义务分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行九年制义务教育制度", "九年制为法条明文期限由外部核定"] },
   fun stateEstablishesCompulsorySystem nineYearTermExternallyDetermined => if stateEstablishesCompulsorySystem = .established then nineYearTermExternallyDetermined else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级人民政府采取各种措施保障适龄儿童、少年就学 -/
@[legal_model] def art19CompulsoryAttendanceGuarantee : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 19) "2"
       "各级人民政府采取各种措施保障适龄儿童、少年就学。"
     methods := [.literal, .systematic]
     conclusion := "各级人民政府采取各种措施保障适龄儿童、少年就学"
     scopeNote := "第19条第2款为保障性规范：以各级人民政府采取各种措施为必要条作失败关闭门控，锁定保障适龄儿童、少年就学的法定目标；措施属开放概念由外部核定，与第3款监护人义务分列，不臆造具体安置或强制措施。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级人民政府采取各种措施保障适龄儿童、少年就学", "适龄儿童、少年由外部事实核定"] },
   fun governmentsTakeVariousMeasures schoolAgeChildrenAndJuvenilesAttendance => if governmentsTakeVariousMeasures = .established then schoolAgeChildrenAndJuvenilesAttendance else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 适龄儿童、少年的父母或者其他监护人以及有关社会组织和个人有义务使适龄儿童、少年接受并完成规定年限的义务教育 -/
@[legal_model] def art19GuardianCompulsoryDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 19) "3"
       "适龄儿童、少年的父母或者其他监护人以及有关社会组织和个人有义务使适龄儿童、少年接受并完成规定年限的义务教育。"
     methods := [.literal, .systematic]
     conclusion := "适龄儿童、少年的父母或者其他监护人以及有关社会组织和个人有义务使适龄儿童、少年接受并完成规定年限的义务教育"
     scopeNote := "第19条第3款为羁束义务：以适龄儿童、少年的父母或者其他监护人以及有关社会组织和个人为 established 主导的择一析取作门控，锁定使适龄儿童、少年接受并完成规定年限义务教育的义务；主体择一、项外未定保持未定，规定年限由外部核定，不折算具体日数，与第2款政府保障分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["适龄儿童、少年的父母或者其他监护人以及有关社会组织和个人有义务", "使适龄儿童、少年接受并完成规定年限的义务教育"] },
   fun parentsOrOtherGuardians relevantOrganisationsAndIndividuals dutyToCompleteCompulsoryEducation => if (parentsOrOtherGuardians).or (relevantOrganisationsAndIndividuals) = .established then dutyToCompleteCompulsoryEducation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行职业教育制度和继续教育制度 -/
@[legal_model] def art20VocationalAndContinuingEducationSystems : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 20) "1"
       "国家实行职业教育制度和继续教育制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行职业教育制度和继续教育制度"
     scopeNote := "第20条第1款以二分量逐分量锁死国家实行职业教育制度与继续教育制度两类独立制度结论，互不推导、不越级；与第2款职业培训保障、第3款继续教育鼓励分列，不把制度设立编码为具体办学许可或个人给付请求权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行职业教育制度和继续教育制度", "两类制度按本款逐分量锁死"] },
   fun stateEstablishesSystems vocationalEducationSystem continuingEducationSystem => (if stateEstablishesSystems = .established then vocationalEducationSystem else .undetermined, if stateEstablishesSystems = .established then continuingEducationSystem else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级人民政府、有关行政部门和行业组织以及企业事业组织应当采取措施，发展并保障公民接受职业学校教育或者各种形式的职业培训 -/
@[legal_model] def art20VocationalTrainingGuarantee : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 20) "2"
       "各级人民政府、有关行政部门和行业组织以及企业事业组织应当采取措施，发展并保障公民接受职业学校教育或者各种形式的职业培训。"
     methods := [.literal, .systematic]
     conclusion := "各级人民政府、有关行政部门和行业组织以及企业事业组织应当采取措施，发展并保障公民接受职业学校教育或者各种形式的职业培训"
     scopeNote := "第20条第2款为羁束义务：以各级人民政府、有关行政部门和行业组织以及企业事业组织应当采取措施与接受职业学校教育或者各种形式的职业培训两项择一合取作失败关闭门控；「或者」以 established 主导析取表达，项外未定保持未定，「应当」为羁束义务，主体清单与培训形式由外部核定、不臆断穷尽。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级人民政府、有关行政部门和行业组织以及企业事业组织应当采取措施", "发展并保障公民接受职业学校教育或者各种形式的职业培训"] },
   fun responsibleBodiesTakeMeasures vocationalSchoolEducation variousFormsOfVocationalTraining developmentAndGuarantee => if (responsibleBodiesTakeMeasures).and ((vocationalSchoolEducation).or (variousFormsOfVocationalTraining)) = .established then developmentAndGuarantee else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行国家教育考试制度 -/
@[legal_model] def art21NationalEducationExaminationSystem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 21) "1"
       "国家实行国家教育考试制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行国家教育考试制度"
     scopeNote := "第21条第1款为制度设立规范：以国家实行国家教育考试制度为必要条作失败关闭门控；与第2款种类确定与承办权限分列，不把制度设立编码为具体考试科目或报名条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行国家教育考试制度", "国家教育考试制度由本款设立"] },
   fun stateEstablishesExaminationSystem examinationSystemStatus => if stateEstablishesExaminationSystem = .established then examinationSystemStatus else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家教育考试由国务院教育行政部门确定种类，并由国家批准的实施教育考试的机构承办 -/
@[legal_model] def art21ExaminationTypeAndAdministration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 21) "2"
       "国家教育考试由国务院教育行政部门确定种类，并由国家批准的实施教育考试的机构承办。"
     methods := [.literal, .systematic]
     conclusion := "国家教育考试由国务院教育行政部门确定种类，并由国家批准的实施教育考试的机构承办"
     scopeNote := "第21条第2款为权限规范：以国家教育考试由国务院教育行政部门确定种类与由国家批准的实施教育考试的机构承办两项合取作失败关闭门控；批准为许可性必要条、未获确证返回未定、不越级，机构清单由外部核定，不臆造考试种类或承办方式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家教育考试由国务院教育行政部门确定种类", "由国家批准的实施教育考试的机构承办"] },
   fun educationDepartmentDeterminesTypes approvedInstitutionConducts examinationAdministrationBasis => if (educationDepartmentDeterminesTypes).and (approvedInstitutionConducts) = .established then examinationAdministrationBasis else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行学业证书制度 -/
@[legal_model] def art22AcademicCertificateSystem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 22) "1"
       "国家实行学业证书制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行学业证书制度"
     scopeNote := "第22条第1款为制度设立规范：以国家实行学业证书制度为必要条作失败关闭门控；与第2款颁发权限分列，不把制度设立编码为具体颁发条件或学历效力认定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行学业证书制度", "学业证书制度由本款设立"] },
   fun stateEstablishesCertificateSystem certificateSystemStatus => if stateEstablishesCertificateSystem = .established then certificateSystemStatus else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 经国家批准设立或者认可的学校及其他教育机构按照国家有关规定，颁发学历证书或者其他学业证书 -/
@[legal_model] def art22CertificateIssuance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 22) "2"
       "经国家批准设立或者认可的学校及其他教育机构按照国家有关规定，颁发学历证书或者其他学业证书。"
     methods := [.literal, .systematic]
     conclusion := "经国家批准设立或者认可的学校及其他教育机构按照国家有关规定，颁发学历证书或者其他学业证书"
     scopeNote := "第22条第2款为权限规范：以经国家批准设立或者认可的学校及其他教育机构（择一析取）与颁发学历证书或者其他学业证书（择一析取）两项合取作失败关闭门控；批准/认可为许可性必要条，按照国家有关规定由外部核定，两处「或者」以 established 主导析取表达、项外未定保持未定，不编码为禁止。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["经国家批准设立或者认可的学校及其他教育机构按照国家有关规定", "颁发学历证书或者其他学业证书"] },
   fun approvedEstablishment recognisedSchool diplomaCertificate otherAcademicCertificate lawfulIssuance => if ((approvedEstablishment).or (recognisedSchool)).and ((diplomaCertificate).or (otherAcademicCertificate)) = .established then lawfulIssuance else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行学位制度 -/
@[legal_model] def art23DegreeSystem : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 23) "1"
       "国家实行学位制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行学位制度"
     scopeNote := "第23条第1款为制度设立规范：以国家实行学位制度为必要条作失败关闭门控；与第2款学位授予权限分列，不把制度设立编码为具体学位层级或授予条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行学位制度", "学位制度由本款设立"] },
   fun stateEstablishesDegreeSystem degreeSystemStatus => if stateEstablishesDegreeSystem = .established then degreeSystemStatus else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 学位授予单位依法对达到一定学术水平或者专业技术水平的人员授予相应的学位，颁发学位证书 -/
@[legal_model] def art23DegreeConferral : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 23) "2"
       "学位授予单位依法对达到一定学术水平或者专业技术水平的人员授予相应的学位，颁发学位证书。"
     methods := [.literal, .systematic]
     conclusion := "学位授予单位依法对达到一定学术水平或者专业技术水平的人员授予相应的学位，颁发学位证书"
     scopeNote := "第23条第2款为权限规范：以学位授予单位与达到一定学术水平或者专业技术水平（择一析取）两项合取作失败关闭门控；「依法」为法定条件由外部核定，「一定水平」为开放概念不折算数值档位，「或者」以 established 主导析取表达、项外未定保持未定，不臆造学位等级或学科目录。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["学位授予单位依法对达到一定学术水平或者专业技术水平的人员", "授予相应的学位，颁发学位证书"] },
   fun degreeAwardingUnit academicLevel professionalTechnicalLevel confersDegreeAndIssuesCertificate => if (degreeAwardingUnit).and ((academicLevel).or (professionalTechnicalLevel)) = .established then confersDegreeAndIssuesCertificate else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 各级人民政府、基层群众性自治组织和企业事业组织应当采取各种措施，开展扫除文盲的教育工作 -/
@[legal_model] def art24IlliteracyEliminationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 24) "1"
       "各级人民政府、基层群众性自治组织和企业事业组织应当采取各种措施，开展扫除文盲的教育工作。"
     methods := [.literal, .systematic]
     conclusion := "各级人民政府、基层群众性自治组织和企业事业组织应当采取各种措施，开展扫除文盲的教育工作"
     scopeNote := "第24条第1款为羁束义务：以各级人民政府、基层群众性自治组织和企业事业组织与采取各种措施两项合取作失败关闭门控；「应当」为羁束义务，主体清单与措施属开放概念由外部核定、不臆断穷尽，与第2款公民接受扫除文盲教育义务分列。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["各级人民政府、基层群众性自治组织和企业事业组织应当采取各种措施", "开展扫除文盲的教育工作"] },
   fun governmentsGrassrootsOrgsAndEnterprises variousMeasures illiteracyEliminationEducation => if (governmentsGrassrootsOrgsAndEnterprises).and (variousMeasures) = .established then illiteracyEliminationEducation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 按照国家规定具有接受扫除文盲教育能力的公民，应当接受扫除文盲的教育 -/
@[legal_model] def art24IlliteracyEducationDutyOfCitizens : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 24) "2"
       "按照国家规定具有接受扫除文盲教育能力的公民，应当接受扫除文盲的教育。"
     methods := [.literal, .systematic]
     conclusion := "按照国家规定具有接受扫除文盲教育能力的公民，应当接受扫除文盲的教育"
     scopeNote := "第24条第2款为羁束义务：以按照国家规定具有接受扫除文盲教育能力与公民身份两项合取作失败关闭门控；「应当」为羁束义务，国家规定与能力认定由外部核定，不与第1款组织主体义务混同，不臆造考核或强制方式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["按照国家规定具有接受扫除文盲教育能力的公民", "应当接受扫除文盲的教育"] },
   fun capacityPrescribedByState citizenConcerned dutyToReceiveIlliteracyEducation => if (capacityPrescribedByState).and (citizenConcerned) = .established then dutyToReceiveIlliteracyEducation else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家实行教育督导制度和学校及其他教育机构教育评估制度 -/
@[legal_model] def art25SupervisionAndEvaluationSystems : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (.ordinary 25) "1"
       "国家实行教育督导制度和学校及其他教育机构教育评估制度。"
     methods := [.literal, .systematic]
     conclusion := "国家实行教育督导制度和学校及其他教育机构教育评估制度"
     scopeNote := "第25条以二分量逐分量锁死国家实行教育督导制度与学校及其他教育机构教育评估制度两类独立制度结论，互不推导、不越级；不把制度设立编码为具体督导程序、评估指标或责任后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家实行教育督导制度", "学校及其他教育机构教育评估制度"] },
   fun stateEstablishesSystems educationSupervisionSystem educationEvaluationSystem => (if stateEstablishesSystems = .established then educationSupervisionSystem else .undetermined, if stateEstablishesSystems = .established then educationEvaluationSystem else .undetermined)⟩

theorem art2_scope_of_application_states :
    art2ScopeOfApplication.expected .established .established .established = .established ∧
    art2ScopeOfApplication.expected .established .established .negated = .negated ∧
    art2ScopeOfApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art2_scope_of_application_established_iff (educationWithinChina : FactStatus) (allLevelsAndTypesOfEducation : FactStatus) (statuteApplies : FactStatus) :
    art2ScopeOfApplication.expected educationWithinChina allLevelsAndTypesOfEducation statuteApplies = .established ↔ ((educationWithinChina = .established ∧ allLevelsAndTypesOfEducation = .established) ∧ statuteApplies = .established) := by
  cases educationWithinChina <;> cases allLevelsAndTypesOfEducation <;> cases statuteApplies <;> decide

theorem art2_scope_of_application_negated_iff (educationWithinChina : FactStatus) (allLevelsAndTypesOfEducation : FactStatus) (statuteApplies : FactStatus) :
    art2ScopeOfApplication.expected educationWithinChina allLevelsAndTypesOfEducation statuteApplies = .negated ↔ ((educationWithinChina = .established ∧ allLevelsAndTypesOfEducation = .established) ∧ statuteApplies = .negated) := by
  cases educationWithinChina <;> cases allLevelsAndTypesOfEducation <;> cases statuteApplies <;> decide

theorem art2_scope_of_application_gate_undetermined_witness :
    art2ScopeOfApplication.expected .established .undetermined .established = .undetermined ∧
    art2ScopeOfApplication.expected .undetermined .established .established = .undetermined ∧
    art2ScopeOfApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art2_scope_of_application_provision_article : art2ScopeOfApplication.provision.article = .ordinary 2 := by decide

theorem art6_ideological_political_education_content_states :
    art6IdeologicalPoliticalEducationContent.expected .established .established .established = .established ∧
    art6IdeologicalPoliticalEducationContent.expected .established .established .negated = .negated ∧
    art6IdeologicalPoliticalEducationContent.expected .established .established .undetermined = .undetermined := by decide

theorem art6_ideological_political_education_content_established_iff (stateConductsEducationAmongEducatees : FactStatus) (listedEducationContents : FactStatus) (contentEducationBasis : FactStatus) :
    art6IdeologicalPoliticalEducationContent.expected stateConductsEducationAmongEducatees listedEducationContents contentEducationBasis = .established ↔ ((stateConductsEducationAmongEducatees = .established ∧ listedEducationContents = .established) ∧ contentEducationBasis = .established) := by
  cases stateConductsEducationAmongEducatees <;> cases listedEducationContents <;> cases contentEducationBasis <;> decide

theorem art6_ideological_political_education_content_negated_iff (stateConductsEducationAmongEducatees : FactStatus) (listedEducationContents : FactStatus) (contentEducationBasis : FactStatus) :
    art6IdeologicalPoliticalEducationContent.expected stateConductsEducationAmongEducatees listedEducationContents contentEducationBasis = .negated ↔ ((stateConductsEducationAmongEducatees = .established ∧ listedEducationContents = .established) ∧ contentEducationBasis = .negated) := by
  cases stateConductsEducationAmongEducatees <;> cases listedEducationContents <;> cases contentEducationBasis <;> decide

theorem art6_ideological_political_education_content_gate_undetermined_witness :
    art6IdeologicalPoliticalEducationContent.expected .established .undetermined .established = .undetermined ∧
    art6IdeologicalPoliticalEducationContent.expected .undetermined .established .established = .undetermined ∧
    art6IdeologicalPoliticalEducationContent.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art6_ideological_political_education_content_provision_article : art6IdeologicalPoliticalEducationContent.provision.article = .ordinary 6 := by decide

theorem art8_public_interest_compliance_states :
    art8PublicInterestCompliance.expected .established .established .established = .established ∧
    art8PublicInterestCompliance.expected .established .established .negated = .negated ∧
    art8PublicInterestCompliance.expected .established .established .undetermined = .undetermined := by decide

theorem art8_public_interest_compliance_established_iff (educationActivity : FactStatus) (conformsToStateAndPublicInterest : FactStatus) (complianceNecessaryCondition : FactStatus) :
    art8PublicInterestCompliance.expected educationActivity conformsToStateAndPublicInterest complianceNecessaryCondition = .established ↔ ((educationActivity = .established ∧ conformsToStateAndPublicInterest = .established) ∧ complianceNecessaryCondition = .established) := by
  cases educationActivity <;> cases conformsToStateAndPublicInterest <;> cases complianceNecessaryCondition <;> decide

theorem art8_public_interest_compliance_negated_iff (educationActivity : FactStatus) (conformsToStateAndPublicInterest : FactStatus) (complianceNecessaryCondition : FactStatus) :
    art8PublicInterestCompliance.expected educationActivity conformsToStateAndPublicInterest complianceNecessaryCondition = .negated ↔ ((educationActivity = .established ∧ conformsToStateAndPublicInterest = .established) ∧ complianceNecessaryCondition = .negated) := by
  cases educationActivity <;> cases conformsToStateAndPublicInterest <;> cases complianceNecessaryCondition <;> decide

theorem art8_public_interest_compliance_gate_undetermined_witness :
    art8PublicInterestCompliance.expected .established .undetermined .established = .undetermined ∧
    art8PublicInterestCompliance.expected .undetermined .established .established = .undetermined ∧
    art8PublicInterestCompliance.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art8_public_interest_compliance_provision_article : art8PublicInterestCompliance.provision.article = .ordinary 8 := by decide

theorem art8_religion_separation_prohibition_states :
    art8ReligionSeparationProhibition.expected .established .established = .established ∧
    art8ReligionSeparationProhibition.expected .established .negated = .negated ∧
    art8ReligionSeparationProhibition.expected .established .undetermined = .undetermined := by decide

theorem art8_religion_separation_prohibition_established_iff (useOfReligionToObstructEducationSystem : FactStatus) (prohibitionEstablished : FactStatus) :
    art8ReligionSeparationProhibition.expected useOfReligionToObstructEducationSystem prohibitionEstablished = .established ↔ (useOfReligionToObstructEducationSystem = .established ∧ prohibitionEstablished = .established) := by
  cases useOfReligionToObstructEducationSystem <;> cases prohibitionEstablished <;> decide

theorem art8_religion_separation_prohibition_negated_iff (useOfReligionToObstructEducationSystem : FactStatus) (prohibitionEstablished : FactStatus) :
    art8ReligionSeparationProhibition.expected useOfReligionToObstructEducationSystem prohibitionEstablished = .negated ↔ (useOfReligionToObstructEducationSystem = .established ∧ prohibitionEstablished = .negated) := by
  cases useOfReligionToObstructEducationSystem <;> cases prohibitionEstablished <;> decide

theorem art8_religion_separation_prohibition_gate_undetermined_witness :
    art8ReligionSeparationProhibition.expected .undetermined .established = .undetermined := by decide

theorem art8_religion_separation_prohibition_provision_article : art8ReligionSeparationProhibition.provision.article = .ordinary 8 := by decide

theorem art9_right_and_duty_of_education_states :
    (art9RightAndDutyOfEducation.expected .established .established .established).1 = .established ∧ (art9RightAndDutyOfEducation.expected .established .established .established).2 = .established ∧
    (art9RightAndDutyOfEducation.expected .established .negated .established).1 = .negated ∧ (art9RightAndDutyOfEducation.expected .established .negated .established).2 = .established ∧
    (art9RightAndDutyOfEducation.expected .established .undetermined .established).1 = .undetermined ∧ (art9RightAndDutyOfEducation.expected .established .undetermined .established).2 = .established ∧
    (art9RightAndDutyOfEducation.expected .established .established .undetermined).1 = .established ∧ (art9RightAndDutyOfEducation.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art9_right_and_duty_of_education_components_distinct :
    (art9RightAndDutyOfEducation.expected .established .established .negated).1 = .established ∧ (art9RightAndDutyOfEducation.expected .established .established .negated).2 = .negated := by decide

theorem art9_right_and_duty_of_education_gate_undetermined_witness :
    (art9RightAndDutyOfEducation.expected .undetermined .established .established).1 = .undetermined ∧ (art9RightAndDutyOfEducation.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art9_right_and_duty_of_education_provision_article : art9RightAndDutyOfEducation.provision.article = .ordinary 9 := by decide

theorem art9_equal_education_opportunity_states :
    art9EqualEducationOpportunity.expected .established .established .established = .established ∧
    art9EqualEducationOpportunity.expected .established .established .negated = .negated ∧
    art9EqualEducationOpportunity.expected .established .established .undetermined = .undetermined := by decide

theorem art9_equal_education_opportunity_established_iff (citizenStatus : FactStatus) (noDiscriminationOnListedGrounds : FactStatus) (equalEducationOpportunity : FactStatus) :
    art9EqualEducationOpportunity.expected citizenStatus noDiscriminationOnListedGrounds equalEducationOpportunity = .established ↔ ((citizenStatus = .established ∧ noDiscriminationOnListedGrounds = .established) ∧ equalEducationOpportunity = .established) := by
  cases citizenStatus <;> cases noDiscriminationOnListedGrounds <;> cases equalEducationOpportunity <;> decide

theorem art9_equal_education_opportunity_negated_iff (citizenStatus : FactStatus) (noDiscriminationOnListedGrounds : FactStatus) (equalEducationOpportunity : FactStatus) :
    art9EqualEducationOpportunity.expected citizenStatus noDiscriminationOnListedGrounds equalEducationOpportunity = .negated ↔ ((citizenStatus = .established ∧ noDiscriminationOnListedGrounds = .established) ∧ equalEducationOpportunity = .negated) := by
  cases citizenStatus <;> cases noDiscriminationOnListedGrounds <;> cases equalEducationOpportunity <;> decide

theorem art9_equal_education_opportunity_gate_undetermined_witness :
    art9EqualEducationOpportunity.expected .undetermined .established .established = .undetermined ∧
    art9EqualEducationOpportunity.expected .established .undetermined .established = .undetermined ∧
    art9EqualEducationOpportunity.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_equal_education_opportunity_provision_article : art9EqualEducationOpportunity.provision.article = .ordinary 9 := by decide

theorem art10_minority_education_support_states :
    art10MinorityEducationSupport.expected .established .established .established = .established ∧
    art10MinorityEducationSupport.expected .established .established .negated = .negated ∧
    art10MinorityEducationSupport.expected .established .established .undetermined = .undetermined := by decide

theorem art10_minority_education_support_established_iff (minorityCharacteristicsAndNeeds : FactStatus) (stateAssistance : FactStatus) (minorityEducationDevelopment : FactStatus) :
    art10MinorityEducationSupport.expected minorityCharacteristicsAndNeeds stateAssistance minorityEducationDevelopment = .established ↔ ((minorityCharacteristicsAndNeeds = .established ∧ stateAssistance = .established) ∧ minorityEducationDevelopment = .established) := by
  cases minorityCharacteristicsAndNeeds <;> cases stateAssistance <;> cases minorityEducationDevelopment <;> decide

theorem art10_minority_education_support_negated_iff (minorityCharacteristicsAndNeeds : FactStatus) (stateAssistance : FactStatus) (minorityEducationDevelopment : FactStatus) :
    art10MinorityEducationSupport.expected minorityCharacteristicsAndNeeds stateAssistance minorityEducationDevelopment = .negated ↔ ((minorityCharacteristicsAndNeeds = .established ∧ stateAssistance = .established) ∧ minorityEducationDevelopment = .negated) := by
  cases minorityCharacteristicsAndNeeds <;> cases stateAssistance <;> cases minorityEducationDevelopment <;> decide

theorem art10_minority_education_support_gate_undetermined_witness :
    art10MinorityEducationSupport.expected .undetermined .established .established = .undetermined ∧
    art10MinorityEducationSupport.expected .established .undetermined .established = .undetermined ∧
    art10MinorityEducationSupport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art10_minority_education_support_provision_article : art10MinorityEducationSupport.provision.article = .ordinary 10 := by decide

theorem art10_remote_poverty_support_states :
    art10RemotePovertySupport.expected .established .established = .established ∧
    art10RemotePovertySupport.expected .established .negated = .negated ∧
    art10RemotePovertySupport.expected .established .undetermined = .undetermined := by decide

theorem art10_remote_poverty_support_established_iff (remotePovertyRegion : FactStatus) (stateSupportDuty : FactStatus) :
    art10RemotePovertySupport.expected remotePovertyRegion stateSupportDuty = .established ↔ (remotePovertyRegion = .established ∧ stateSupportDuty = .established) := by
  cases remotePovertyRegion <;> cases stateSupportDuty <;> decide

theorem art10_remote_poverty_support_negated_iff (remotePovertyRegion : FactStatus) (stateSupportDuty : FactStatus) :
    art10RemotePovertySupport.expected remotePovertyRegion stateSupportDuty = .negated ↔ (remotePovertyRegion = .established ∧ stateSupportDuty = .negated) := by
  cases remotePovertyRegion <;> cases stateSupportDuty <;> decide

theorem art10_remote_poverty_support_gate_undetermined_witness :
    art10RemotePovertySupport.expected .undetermined .established = .undetermined := by decide

theorem art10_remote_poverty_support_provision_article : art10RemotePovertySupport.provision.article = .ordinary 10 := by decide

theorem art10_disability_education_support_states :
    art10DisabilityEducationSupport.expected .established .established = .established ∧
    art10DisabilityEducationSupport.expected .established .negated = .negated ∧
    art10DisabilityEducationSupport.expected .established .undetermined = .undetermined := by decide

theorem art10_disability_education_support_established_iff (disabilityEducation : FactStatus) (stateSupportAndDevelopmentDuty : FactStatus) :
    art10DisabilityEducationSupport.expected disabilityEducation stateSupportAndDevelopmentDuty = .established ↔ (disabilityEducation = .established ∧ stateSupportAndDevelopmentDuty = .established) := by
  cases disabilityEducation <;> cases stateSupportAndDevelopmentDuty <;> decide

theorem art10_disability_education_support_negated_iff (disabilityEducation : FactStatus) (stateSupportAndDevelopmentDuty : FactStatus) :
    art10DisabilityEducationSupport.expected disabilityEducation stateSupportAndDevelopmentDuty = .negated ↔ (disabilityEducation = .established ∧ stateSupportAndDevelopmentDuty = .negated) := by
  cases disabilityEducation <;> cases stateSupportAndDevelopmentDuty <;> decide

theorem art10_disability_education_support_gate_undetermined_witness :
    art10DisabilityEducationSupport.expected .undetermined .established = .undetermined := by decide

theorem art10_disability_education_support_provision_article : art10DisabilityEducationSupport.provision.article = .ordinary 10 := by decide

theorem art11_education_equity_measures_states :
    art11EducationEquityMeasures.expected .established .established = .established ∧
    art11EducationEquityMeasures.expected .established .negated = .negated ∧
    art11EducationEquityMeasures.expected .established .undetermined = .undetermined := by decide

theorem art11_education_equity_measures_established_iff (stateTakesMeasures : FactStatus) (educationEquityAndBalancedDevelopment : FactStatus) :
    art11EducationEquityMeasures.expected stateTakesMeasures educationEquityAndBalancedDevelopment = .established ↔ (stateTakesMeasures = .established ∧ educationEquityAndBalancedDevelopment = .established) := by
  cases stateTakesMeasures <;> cases educationEquityAndBalancedDevelopment <;> decide

theorem art11_education_equity_measures_negated_iff (stateTakesMeasures : FactStatus) (educationEquityAndBalancedDevelopment : FactStatus) :
    art11EducationEquityMeasures.expected stateTakesMeasures educationEquityAndBalancedDevelopment = .negated ↔ (stateTakesMeasures = .established ∧ educationEquityAndBalancedDevelopment = .negated) := by
  cases stateTakesMeasures <;> cases educationEquityAndBalancedDevelopment <;> decide

theorem art11_education_equity_measures_gate_undetermined_witness :
    art11EducationEquityMeasures.expected .undetermined .established = .undetermined := by decide

theorem art11_education_equity_measures_provision_article : art11EducationEquityMeasures.provision.article = .ordinary 11 := by decide

theorem art11_education_research_promotion_states :
    art11EducationResearchPromotion.expected .established .established .established = .established ∧
    art11EducationResearchPromotion.expected .established .established .negated = .negated ∧
    art11EducationResearchPromotion.expected .established .established .undetermined = .undetermined := by decide

theorem art11_education_research_promotion_established_iff (stateSupportsEncouragesOrganisesResearch : FactStatus) (disseminationOfResearchResults : FactStatus) (educationQualityImprovement : FactStatus) :
    art11EducationResearchPromotion.expected stateSupportsEncouragesOrganisesResearch disseminationOfResearchResults educationQualityImprovement = .established ↔ ((stateSupportsEncouragesOrganisesResearch = .established ∧ disseminationOfResearchResults = .established) ∧ educationQualityImprovement = .established) := by
  cases stateSupportsEncouragesOrganisesResearch <;> cases disseminationOfResearchResults <;> cases educationQualityImprovement <;> decide

theorem art11_education_research_promotion_negated_iff (stateSupportsEncouragesOrganisesResearch : FactStatus) (disseminationOfResearchResults : FactStatus) (educationQualityImprovement : FactStatus) :
    art11EducationResearchPromotion.expected stateSupportsEncouragesOrganisesResearch disseminationOfResearchResults educationQualityImprovement = .negated ↔ ((stateSupportsEncouragesOrganisesResearch = .established ∧ disseminationOfResearchResults = .established) ∧ educationQualityImprovement = .negated) := by
  cases stateSupportsEncouragesOrganisesResearch <;> cases disseminationOfResearchResults <;> cases educationQualityImprovement <;> decide

theorem art11_education_research_promotion_gate_undetermined_witness :
    art11EducationResearchPromotion.expected .established .undetermined .established = .undetermined ∧
    art11EducationResearchPromotion.expected .undetermined .established .established = .undetermined ∧
    art11EducationResearchPromotion.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art11_education_research_promotion_provision_article : art11EducationResearchPromotion.provision.article = .ordinary 11 := by decide

theorem art12_common_language_instruction_states :
    art12CommonLanguageInstruction.expected .established .established .established = .established ∧
    art12CommonLanguageInstruction.expected .established .established .negated = .negated ∧
    art12CommonLanguageInstruction.expected .established .established .undetermined = .undetermined := by decide

theorem art12_common_language_instruction_established_iff (commonLanguageAsBasicInstructionLanguage : FactStatus) (schoolsUseCommonLanguage : FactStatus) (commonLanguageInstructionBasis : FactStatus) :
    art12CommonLanguageInstruction.expected commonLanguageAsBasicInstructionLanguage schoolsUseCommonLanguage commonLanguageInstructionBasis = .established ↔ ((commonLanguageAsBasicInstructionLanguage = .established ∧ schoolsUseCommonLanguage = .established) ∧ commonLanguageInstructionBasis = .established) := by
  cases commonLanguageAsBasicInstructionLanguage <;> cases schoolsUseCommonLanguage <;> cases commonLanguageInstructionBasis <;> decide

theorem art12_common_language_instruction_negated_iff (commonLanguageAsBasicInstructionLanguage : FactStatus) (schoolsUseCommonLanguage : FactStatus) (commonLanguageInstructionBasis : FactStatus) :
    art12CommonLanguageInstruction.expected commonLanguageAsBasicInstructionLanguage schoolsUseCommonLanguage commonLanguageInstructionBasis = .negated ↔ ((commonLanguageAsBasicInstructionLanguage = .established ∧ schoolsUseCommonLanguage = .established) ∧ commonLanguageInstructionBasis = .negated) := by
  cases commonLanguageAsBasicInstructionLanguage <;> cases schoolsUseCommonLanguage <;> cases commonLanguageInstructionBasis <;> decide

theorem art12_common_language_instruction_gate_undetermined_witness :
    art12CommonLanguageInstruction.expected .undetermined .established .established = .undetermined ∧
    art12CommonLanguageInstruction.expected .established .undetermined .established = .undetermined ∧
    art12CommonLanguageInstruction.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_common_language_instruction_provision_article : art12CommonLanguageInstruction.provision.article = .ordinary 12 := by decide

theorem art12_bilingual_education_permission_states :
    art12BilingualEducationPermission.expected .established .established .established = .established ∧
    art12BilingualEducationPermission.expected .established .established .negated = .negated ∧
    art12BilingualEducationPermission.expected .established .established .undetermined = .undetermined := by decide

theorem art12_bilingual_education_permission_established_iff (ethnicAutonomousAreaMinorityStudentSchool : FactStatus) (fromActualConditions : FactStatus) (bilingualEducationPermission : FactStatus) :
    art12BilingualEducationPermission.expected ethnicAutonomousAreaMinorityStudentSchool fromActualConditions bilingualEducationPermission = .established ↔ ((ethnicAutonomousAreaMinorityStudentSchool = .established ∧ fromActualConditions = .established) ∧ bilingualEducationPermission = .established) := by
  cases ethnicAutonomousAreaMinorityStudentSchool <;> cases fromActualConditions <;> cases bilingualEducationPermission <;> decide

theorem art12_bilingual_education_permission_negated_iff (ethnicAutonomousAreaMinorityStudentSchool : FactStatus) (fromActualConditions : FactStatus) (bilingualEducationPermission : FactStatus) :
    art12BilingualEducationPermission.expected ethnicAutonomousAreaMinorityStudentSchool fromActualConditions bilingualEducationPermission = .negated ↔ ((ethnicAutonomousAreaMinorityStudentSchool = .established ∧ fromActualConditions = .established) ∧ bilingualEducationPermission = .negated) := by
  cases ethnicAutonomousAreaMinorityStudentSchool <;> cases fromActualConditions <;> cases bilingualEducationPermission <;> decide

theorem art12_bilingual_education_permission_gate_undetermined_witness :
    art12BilingualEducationPermission.expected .undetermined .established .established = .undetermined ∧
    art12BilingualEducationPermission.expected .established .undetermined .established = .undetermined ∧
    art12BilingualEducationPermission.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_bilingual_education_permission_provision_article : art12BilingualEducationPermission.provision.article = .ordinary 12 := by decide

theorem art12_bilingual_education_support_states :
    art12BilingualEducationSupport.expected .established .established .established = .established ∧
    art12BilingualEducationSupport.expected .established .established .negated = .negated ∧
    art12BilingualEducationSupport.expected .established .established .undetermined = .undetermined := by decide

theorem art12_bilingual_education_support_established_iff (stateTakesMeasures : FactStatus) (schoolsWithMinorityStudents : FactStatus) (conditionsAndSupportForBilingualEducation : FactStatus) :
    art12BilingualEducationSupport.expected stateTakesMeasures schoolsWithMinorityStudents conditionsAndSupportForBilingualEducation = .established ↔ ((stateTakesMeasures = .established ∧ schoolsWithMinorityStudents = .established) ∧ conditionsAndSupportForBilingualEducation = .established) := by
  cases stateTakesMeasures <;> cases schoolsWithMinorityStudents <;> cases conditionsAndSupportForBilingualEducation <;> decide

theorem art12_bilingual_education_support_negated_iff (stateTakesMeasures : FactStatus) (schoolsWithMinorityStudents : FactStatus) (conditionsAndSupportForBilingualEducation : FactStatus) :
    art12BilingualEducationSupport.expected stateTakesMeasures schoolsWithMinorityStudents conditionsAndSupportForBilingualEducation = .negated ↔ ((stateTakesMeasures = .established ∧ schoolsWithMinorityStudents = .established) ∧ conditionsAndSupportForBilingualEducation = .negated) := by
  cases stateTakesMeasures <;> cases schoolsWithMinorityStudents <;> cases conditionsAndSupportForBilingualEducation <;> decide

theorem art12_bilingual_education_support_gate_undetermined_witness :
    art12BilingualEducationSupport.expected .established .undetermined .established = .undetermined ∧
    art12BilingualEducationSupport.expected .undetermined .established .established = .undetermined ∧
    art12BilingualEducationSupport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_bilingual_education_support_provision_article : art12BilingualEducationSupport.provision.article = .ordinary 12 := by decide

theorem art13_reward_for_outstanding_contribution_states :
    art13RewardForOutstandingContribution.expected .established .established = .established ∧
    art13RewardForOutstandingContribution.expected .established .negated = .negated ∧
    art13RewardForOutstandingContribution.expected .established .undetermined = .undetermined := by decide

theorem art13_reward_for_outstanding_contribution_established_iff (outstandingContributionToEducation : FactStatus) (stateRewardAuthority : FactStatus) :
    art13RewardForOutstandingContribution.expected outstandingContributionToEducation stateRewardAuthority = .established ↔ (outstandingContributionToEducation = .established ∧ stateRewardAuthority = .established) := by
  cases outstandingContributionToEducation <;> cases stateRewardAuthority <;> decide

theorem art13_reward_for_outstanding_contribution_negated_iff (outstandingContributionToEducation : FactStatus) (stateRewardAuthority : FactStatus) :
    art13RewardForOutstandingContribution.expected outstandingContributionToEducation stateRewardAuthority = .negated ↔ (outstandingContributionToEducation = .established ∧ stateRewardAuthority = .negated) := by
  cases outstandingContributionToEducation <;> cases stateRewardAuthority <;> decide

theorem art13_reward_for_outstanding_contribution_gate_undetermined_witness :
    art13RewardForOutstandingContribution.expected .undetermined .established = .undetermined := by decide

theorem art13_reward_for_outstanding_contribution_provision_article : art13RewardForOutstandingContribution.provision.article = .ordinary 13 := by decide

theorem art14_hierarchical_administration_states :
    art14HierarchicalAdministration.expected .established .established = .established ∧
    art14HierarchicalAdministration.expected .established .negated = .negated ∧
    art14HierarchicalAdministration.expected .established .undetermined = .undetermined := by decide

theorem art14_hierarchical_administration_established_iff (gradedManagementAndDivisionOfResponsibility : FactStatus) (stateCouncilAndLocalGovernmentsLeadEducation : FactStatus) :
    art14HierarchicalAdministration.expected gradedManagementAndDivisionOfResponsibility stateCouncilAndLocalGovernmentsLeadEducation = .established ↔ (gradedManagementAndDivisionOfResponsibility = .established ∧ stateCouncilAndLocalGovernmentsLeadEducation = .established) := by
  cases gradedManagementAndDivisionOfResponsibility <;> cases stateCouncilAndLocalGovernmentsLeadEducation <;> decide

theorem art14_hierarchical_administration_negated_iff (gradedManagementAndDivisionOfResponsibility : FactStatus) (stateCouncilAndLocalGovernmentsLeadEducation : FactStatus) :
    art14HierarchicalAdministration.expected gradedManagementAndDivisionOfResponsibility stateCouncilAndLocalGovernmentsLeadEducation = .negated ↔ (gradedManagementAndDivisionOfResponsibility = .established ∧ stateCouncilAndLocalGovernmentsLeadEducation = .negated) := by
  cases gradedManagementAndDivisionOfResponsibility <;> cases stateCouncilAndLocalGovernmentsLeadEducation <;> decide

theorem art14_hierarchical_administration_gate_undetermined_witness :
    art14HierarchicalAdministration.expected .undetermined .established = .undetermined := by decide

theorem art14_hierarchical_administration_provision_article : art14HierarchicalAdministration.provision.article = .ordinary 14 := by decide

theorem art14_basic_and_secondary_education_management_states :
    art14BasicAndSecondaryEducationManagement.expected .established .established .established = .established ∧
    art14BasicAndSecondaryEducationManagement.expected .established .established .negated = .negated ∧
    art14BasicAndSecondaryEducationManagement.expected .established .established .undetermined = .undetermined := by decide

theorem art14_basic_and_secondary_education_management_established_iff (underStateCouncilLeadership : FactStatus) (managedByLocalGovernments : FactStatus) (basicSecondaryManagementBasis : FactStatus) :
    art14BasicAndSecondaryEducationManagement.expected underStateCouncilLeadership managedByLocalGovernments basicSecondaryManagementBasis = .established ↔ ((underStateCouncilLeadership = .established ∧ managedByLocalGovernments = .established) ∧ basicSecondaryManagementBasis = .established) := by
  cases underStateCouncilLeadership <;> cases managedByLocalGovernments <;> cases basicSecondaryManagementBasis <;> decide

theorem art14_basic_and_secondary_education_management_negated_iff (underStateCouncilLeadership : FactStatus) (managedByLocalGovernments : FactStatus) (basicSecondaryManagementBasis : FactStatus) :
    art14BasicAndSecondaryEducationManagement.expected underStateCouncilLeadership managedByLocalGovernments basicSecondaryManagementBasis = .negated ↔ ((underStateCouncilLeadership = .established ∧ managedByLocalGovernments = .established) ∧ basicSecondaryManagementBasis = .negated) := by
  cases underStateCouncilLeadership <;> cases managedByLocalGovernments <;> cases basicSecondaryManagementBasis <;> decide

theorem art14_basic_and_secondary_education_management_gate_undetermined_witness :
    art14BasicAndSecondaryEducationManagement.expected .established .undetermined .established = .undetermined ∧
    art14BasicAndSecondaryEducationManagement.expected .undetermined .established .established = .undetermined ∧
    art14BasicAndSecondaryEducationManagement.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art14_basic_and_secondary_education_management_provision_article : art14BasicAndSecondaryEducationManagement.provision.article = .ordinary 14 := by decide

theorem art14_higher_education_management_states :
    art14HigherEducationManagement.expected .established .established = .established ∧
    art14HigherEducationManagement.expected .established .negated = .negated ∧
    art14HigherEducationManagement.expected .established .undetermined = .undetermined := by decide

theorem art14_higher_education_management_established_iff (higherEducation : FactStatus) (stateCouncilAndProvincialGovernmentsManagement : FactStatus) :
    art14HigherEducationManagement.expected higherEducation stateCouncilAndProvincialGovernmentsManagement = .established ↔ (higherEducation = .established ∧ stateCouncilAndProvincialGovernmentsManagement = .established) := by
  cases higherEducation <;> cases stateCouncilAndProvincialGovernmentsManagement <;> decide

theorem art14_higher_education_management_negated_iff (higherEducation : FactStatus) (stateCouncilAndProvincialGovernmentsManagement : FactStatus) :
    art14HigherEducationManagement.expected higherEducation stateCouncilAndProvincialGovernmentsManagement = .negated ↔ (higherEducation = .established ∧ stateCouncilAndProvincialGovernmentsManagement = .negated) := by
  cases higherEducation <;> cases stateCouncilAndProvincialGovernmentsManagement <;> decide

theorem art14_higher_education_management_gate_undetermined_witness :
    art14HigherEducationManagement.expected .undetermined .established = .undetermined := by decide

theorem art14_higher_education_management_provision_article : art14HigherEducationManagement.provision.article = .ordinary 14 := by decide

theorem art15_national_education_authority_states :
    art15NationalEducationAuthority.expected .established .established = .established ∧
    art15NationalEducationAuthority.expected .established .negated = .negated ∧
    art15NationalEducationAuthority.expected .established .undetermined = .undetermined := by decide

theorem art15_national_education_authority_established_iff (stateCouncilEducationAdministrativeDepartment : FactStatus) (nationwideEducationCompetence : FactStatus) :
    art15NationalEducationAuthority.expected stateCouncilEducationAdministrativeDepartment nationwideEducationCompetence = .established ↔ (stateCouncilEducationAdministrativeDepartment = .established ∧ nationwideEducationCompetence = .established) := by
  cases stateCouncilEducationAdministrativeDepartment <;> cases nationwideEducationCompetence <;> decide

theorem art15_national_education_authority_negated_iff (stateCouncilEducationAdministrativeDepartment : FactStatus) (nationwideEducationCompetence : FactStatus) :
    art15NationalEducationAuthority.expected stateCouncilEducationAdministrativeDepartment nationwideEducationCompetence = .negated ↔ (stateCouncilEducationAdministrativeDepartment = .established ∧ nationwideEducationCompetence = .negated) := by
  cases stateCouncilEducationAdministrativeDepartment <;> cases nationwideEducationCompetence <;> decide

theorem art15_national_education_authority_gate_undetermined_witness :
    art15NationalEducationAuthority.expected .undetermined .established = .undetermined := by decide

theorem art15_national_education_authority_provision_article : art15NationalEducationAuthority.provision.article = .ordinary 15 := by decide

theorem art15_local_education_authority_states :
    art15LocalEducationAuthority.expected .established .established = .established ∧
    art15LocalEducationAuthority.expected .established .negated = .negated ∧
    art15LocalEducationAuthority.expected .established .undetermined = .undetermined := by decide

theorem art15_local_education_authority_established_iff (countyLevelLocalEducationDepartment : FactStatus) (localEducationCompetence : FactStatus) :
    art15LocalEducationAuthority.expected countyLevelLocalEducationDepartment localEducationCompetence = .established ↔ (countyLevelLocalEducationDepartment = .established ∧ localEducationCompetence = .established) := by
  cases countyLevelLocalEducationDepartment <;> cases localEducationCompetence <;> decide

theorem art15_local_education_authority_negated_iff (countyLevelLocalEducationDepartment : FactStatus) (localEducationCompetence : FactStatus) :
    art15LocalEducationAuthority.expected countyLevelLocalEducationDepartment localEducationCompetence = .negated ↔ (countyLevelLocalEducationDepartment = .established ∧ localEducationCompetence = .negated) := by
  cases countyLevelLocalEducationDepartment <;> cases localEducationCompetence <;> decide

theorem art15_local_education_authority_gate_undetermined_witness :
    art15LocalEducationAuthority.expected .undetermined .established = .undetermined := by decide

theorem art15_local_education_authority_provision_article : art15LocalEducationAuthority.provision.article = .ordinary 15 := by decide

theorem art15_other_departments_competence_states :
    art15OtherDepartmentsCompetence.expected .established .established .established = .established ∧
    art15OtherDepartmentsCompetence.expected .established .established .negated = .negated ∧
    art15OtherDepartmentsCompetence.expected .established .established .undetermined = .undetermined := by decide

theorem art15_other_departments_competence_established_iff (otherDepartmentsAtCountyLevel : FactStatus) (withinRespectiveResponsibilityScope : FactStatus) (educationWorkResponsibility : FactStatus) :
    art15OtherDepartmentsCompetence.expected otherDepartmentsAtCountyLevel withinRespectiveResponsibilityScope educationWorkResponsibility = .established ↔ ((otherDepartmentsAtCountyLevel = .established ∧ withinRespectiveResponsibilityScope = .established) ∧ educationWorkResponsibility = .established) := by
  cases otherDepartmentsAtCountyLevel <;> cases withinRespectiveResponsibilityScope <;> cases educationWorkResponsibility <;> decide

theorem art15_other_departments_competence_negated_iff (otherDepartmentsAtCountyLevel : FactStatus) (withinRespectiveResponsibilityScope : FactStatus) (educationWorkResponsibility : FactStatus) :
    art15OtherDepartmentsCompetence.expected otherDepartmentsAtCountyLevel withinRespectiveResponsibilityScope educationWorkResponsibility = .negated ↔ ((otherDepartmentsAtCountyLevel = .established ∧ withinRespectiveResponsibilityScope = .established) ∧ educationWorkResponsibility = .negated) := by
  cases otherDepartmentsAtCountyLevel <;> cases withinRespectiveResponsibilityScope <;> cases educationWorkResponsibility <;> decide

theorem art15_other_departments_competence_gate_undetermined_witness :
    art15OtherDepartmentsCompetence.expected .undetermined .established .established = .undetermined ∧
    art15OtherDepartmentsCompetence.expected .established .undetermined .established = .undetermined ∧
    art15OtherDepartmentsCompetence.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_other_departments_competence_provision_article : art15OtherDepartmentsCompetence.provision.article = .ordinary 15 := by decide

theorem art16_reporting_and_supervision_duty_states :
    art16ReportingAndSupervisionDuty.expected .established .established .established .established = .established ∧
    art16ReportingAndSupervisionDuty.expected .established .established .established .negated = .negated ∧
    art16ReportingAndSupervisionDuty.expected .established .established .established .undetermined = .undetermined := by decide

theorem art16_reporting_and_supervision_duty_established_iff (governmentReportingBody : FactStatus) (reportToPeoplesCongress : FactStatus) (reportToStandingCommittee : FactStatus) (acceptsSupervision : FactStatus) :
    art16ReportingAndSupervisionDuty.expected governmentReportingBody reportToPeoplesCongress reportToStandingCommittee acceptsSupervision = .established ↔ ((governmentReportingBody = .established ∧ (reportToPeoplesCongress = .established ∨ reportToStandingCommittee = .established)) ∧ acceptsSupervision = .established) := by
  cases governmentReportingBody <;> cases reportToPeoplesCongress <;> cases reportToStandingCommittee <;> cases acceptsSupervision <;> decide

theorem art16_reporting_and_supervision_duty_gate_undetermined_witness :
    art16ReportingAndSupervisionDuty.expected .undetermined .established .established .established = .undetermined ∧
    art16ReportingAndSupervisionDuty.expected .established .undetermined .established .established = .established ∧
    art16ReportingAndSupervisionDuty.expected .established .established .undetermined .established = .established ∧
    art16ReportingAndSupervisionDuty.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art16_reporting_and_supervision_duty_provision_article : art16ReportingAndSupervisionDuty.provision.article = .ordinary 16 := by decide

theorem art17_school_education_system_states :
    art17SchoolEducationSystem.expected .established .established = .established ∧
    art17SchoolEducationSystem.expected .established .negated = .negated ∧
    art17SchoolEducationSystem.expected .established .undetermined = .undetermined := by decide

theorem art17_school_education_system_established_iff (stateEstablishesSchoolSystem : FactStatus) (fourStageSchoolSystem : FactStatus) :
    art17SchoolEducationSystem.expected stateEstablishesSchoolSystem fourStageSchoolSystem = .established ↔ (stateEstablishesSchoolSystem = .established ∧ fourStageSchoolSystem = .established) := by
  cases stateEstablishesSchoolSystem <;> cases fourStageSchoolSystem <;> decide

theorem art17_school_education_system_negated_iff (stateEstablishesSchoolSystem : FactStatus) (fourStageSchoolSystem : FactStatus) :
    art17SchoolEducationSystem.expected stateEstablishesSchoolSystem fourStageSchoolSystem = .negated ↔ (stateEstablishesSchoolSystem = .established ∧ fourStageSchoolSystem = .negated) := by
  cases stateEstablishesSchoolSystem <;> cases fourStageSchoolSystem <;> decide

theorem art17_school_education_system_gate_undetermined_witness :
    art17SchoolEducationSystem.expected .undetermined .established = .undetermined := by decide

theorem art17_school_education_system_provision_article : art17SchoolEducationSystem.provision.article = .ordinary 17 := by decide

theorem art17_school_system_rule_making_states :
    art17SchoolSystemRuleMaking.expected .established .established .established = .established ∧
    art17SchoolSystemRuleMaking.expected .established .established .negated = .negated ∧
    art17SchoolSystemRuleMaking.expected .established .established .undetermined = .undetermined := by decide

theorem art17_school_system_rule_making_established_iff (stateCouncilPrescribes : FactStatus) (stateCouncilAuthorisesEducationDepartment : FactStatus) (schoolSystemMattersPrescribed : FactStatus) :
    art17SchoolSystemRuleMaking.expected stateCouncilPrescribes stateCouncilAuthorisesEducationDepartment schoolSystemMattersPrescribed = .established ↔ ((stateCouncilPrescribes = .established ∨ stateCouncilAuthorisesEducationDepartment = .established) ∧ schoolSystemMattersPrescribed = .established) := by
  cases stateCouncilPrescribes <;> cases stateCouncilAuthorisesEducationDepartment <;> cases schoolSystemMattersPrescribed <;> decide

theorem art17_school_system_rule_making_negated_iff (stateCouncilPrescribes : FactStatus) (stateCouncilAuthorisesEducationDepartment : FactStatus) (schoolSystemMattersPrescribed : FactStatus) :
    art17SchoolSystemRuleMaking.expected stateCouncilPrescribes stateCouncilAuthorisesEducationDepartment schoolSystemMattersPrescribed = .negated ↔ ((stateCouncilPrescribes = .established ∨ stateCouncilAuthorisesEducationDepartment = .established) ∧ schoolSystemMattersPrescribed = .negated) := by
  cases stateCouncilPrescribes <;> cases stateCouncilAuthorisesEducationDepartment <;> cases schoolSystemMattersPrescribed <;> decide

theorem art17_school_system_rule_making_gate_undetermined_witness :
    art17SchoolSystemRuleMaking.expected .established .undetermined .established = .established ∧
    art17SchoolSystemRuleMaking.expected .undetermined .established .established = .established ∧
    art17SchoolSystemRuleMaking.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_school_system_rule_making_provision_article : art17SchoolSystemRuleMaking.provision.article = .ordinary 17 := by decide

theorem art18_preschool_access_support_states :
    art18PreschoolAccessSupport.expected .established .established .established = .established ∧
    art18PreschoolAccessSupport.expected .established .established .negated = .negated ∧
    art18PreschoolAccessSupport.expected .established .established .undetermined = .undetermined := by decide

theorem art18_preschool_access_support_established_iff (governmentsTakeMeasures : FactStatus) (schoolAgeChildrenPreschool : FactStatus) (conditionsAndSupportForPreschool : FactStatus) :
    art18PreschoolAccessSupport.expected governmentsTakeMeasures schoolAgeChildrenPreschool conditionsAndSupportForPreschool = .established ↔ ((governmentsTakeMeasures = .established ∧ schoolAgeChildrenPreschool = .established) ∧ conditionsAndSupportForPreschool = .established) := by
  cases governmentsTakeMeasures <;> cases schoolAgeChildrenPreschool <;> cases conditionsAndSupportForPreschool <;> decide

theorem art18_preschool_access_support_negated_iff (governmentsTakeMeasures : FactStatus) (schoolAgeChildrenPreschool : FactStatus) (conditionsAndSupportForPreschool : FactStatus) :
    art18PreschoolAccessSupport.expected governmentsTakeMeasures schoolAgeChildrenPreschool conditionsAndSupportForPreschool = .negated ↔ ((governmentsTakeMeasures = .established ∧ schoolAgeChildrenPreschool = .established) ∧ conditionsAndSupportForPreschool = .negated) := by
  cases governmentsTakeMeasures <;> cases schoolAgeChildrenPreschool <;> cases conditionsAndSupportForPreschool <;> decide

theorem art18_preschool_access_support_gate_undetermined_witness :
    art18PreschoolAccessSupport.expected .undetermined .established .established = .undetermined ∧
    art18PreschoolAccessSupport.expected .established .undetermined .established = .undetermined ∧
    art18PreschoolAccessSupport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art18_preschool_access_support_provision_article : art18PreschoolAccessSupport.provision.article = .ordinary 18 := by decide

theorem art19_nine_year_compulsory_education_states :
    art19NineYearCompulsoryEducation.expected .established .established = .established ∧
    art19NineYearCompulsoryEducation.expected .established .negated = .negated ∧
    art19NineYearCompulsoryEducation.expected .established .undetermined = .undetermined := by decide

theorem art19_nine_year_compulsory_education_established_iff (stateEstablishesCompulsorySystem : FactStatus) (nineYearTermExternallyDetermined : FactStatus) :
    art19NineYearCompulsoryEducation.expected stateEstablishesCompulsorySystem nineYearTermExternallyDetermined = .established ↔ (stateEstablishesCompulsorySystem = .established ∧ nineYearTermExternallyDetermined = .established) := by
  cases stateEstablishesCompulsorySystem <;> cases nineYearTermExternallyDetermined <;> decide

theorem art19_nine_year_compulsory_education_negated_iff (stateEstablishesCompulsorySystem : FactStatus) (nineYearTermExternallyDetermined : FactStatus) :
    art19NineYearCompulsoryEducation.expected stateEstablishesCompulsorySystem nineYearTermExternallyDetermined = .negated ↔ (stateEstablishesCompulsorySystem = .established ∧ nineYearTermExternallyDetermined = .negated) := by
  cases stateEstablishesCompulsorySystem <;> cases nineYearTermExternallyDetermined <;> decide

theorem art19_nine_year_compulsory_education_gate_undetermined_witness :
    art19NineYearCompulsoryEducation.expected .undetermined .established = .undetermined := by decide

theorem art19_nine_year_compulsory_education_provision_article : art19NineYearCompulsoryEducation.provision.article = .ordinary 19 := by decide

theorem art19_compulsory_attendance_guarantee_states :
    art19CompulsoryAttendanceGuarantee.expected .established .established = .established ∧
    art19CompulsoryAttendanceGuarantee.expected .established .negated = .negated ∧
    art19CompulsoryAttendanceGuarantee.expected .established .undetermined = .undetermined := by decide

theorem art19_compulsory_attendance_guarantee_established_iff (governmentsTakeVariousMeasures : FactStatus) (schoolAgeChildrenAndJuvenilesAttendance : FactStatus) :
    art19CompulsoryAttendanceGuarantee.expected governmentsTakeVariousMeasures schoolAgeChildrenAndJuvenilesAttendance = .established ↔ (governmentsTakeVariousMeasures = .established ∧ schoolAgeChildrenAndJuvenilesAttendance = .established) := by
  cases governmentsTakeVariousMeasures <;> cases schoolAgeChildrenAndJuvenilesAttendance <;> decide

theorem art19_compulsory_attendance_guarantee_negated_iff (governmentsTakeVariousMeasures : FactStatus) (schoolAgeChildrenAndJuvenilesAttendance : FactStatus) :
    art19CompulsoryAttendanceGuarantee.expected governmentsTakeVariousMeasures schoolAgeChildrenAndJuvenilesAttendance = .negated ↔ (governmentsTakeVariousMeasures = .established ∧ schoolAgeChildrenAndJuvenilesAttendance = .negated) := by
  cases governmentsTakeVariousMeasures <;> cases schoolAgeChildrenAndJuvenilesAttendance <;> decide

theorem art19_compulsory_attendance_guarantee_gate_undetermined_witness :
    art19CompulsoryAttendanceGuarantee.expected .undetermined .established = .undetermined := by decide

theorem art19_compulsory_attendance_guarantee_provision_article : art19CompulsoryAttendanceGuarantee.provision.article = .ordinary 19 := by decide

theorem art19_guardian_compulsory_duty_states :
    art19GuardianCompulsoryDuty.expected .established .established .established = .established ∧
    art19GuardianCompulsoryDuty.expected .established .established .negated = .negated ∧
    art19GuardianCompulsoryDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art19_guardian_compulsory_duty_established_iff (parentsOrOtherGuardians : FactStatus) (relevantOrganisationsAndIndividuals : FactStatus) (dutyToCompleteCompulsoryEducation : FactStatus) :
    art19GuardianCompulsoryDuty.expected parentsOrOtherGuardians relevantOrganisationsAndIndividuals dutyToCompleteCompulsoryEducation = .established ↔ ((parentsOrOtherGuardians = .established ∨ relevantOrganisationsAndIndividuals = .established) ∧ dutyToCompleteCompulsoryEducation = .established) := by
  cases parentsOrOtherGuardians <;> cases relevantOrganisationsAndIndividuals <;> cases dutyToCompleteCompulsoryEducation <;> decide

theorem art19_guardian_compulsory_duty_negated_iff (parentsOrOtherGuardians : FactStatus) (relevantOrganisationsAndIndividuals : FactStatus) (dutyToCompleteCompulsoryEducation : FactStatus) :
    art19GuardianCompulsoryDuty.expected parentsOrOtherGuardians relevantOrganisationsAndIndividuals dutyToCompleteCompulsoryEducation = .negated ↔ ((parentsOrOtherGuardians = .established ∨ relevantOrganisationsAndIndividuals = .established) ∧ dutyToCompleteCompulsoryEducation = .negated) := by
  cases parentsOrOtherGuardians <;> cases relevantOrganisationsAndIndividuals <;> cases dutyToCompleteCompulsoryEducation <;> decide

theorem art19_guardian_compulsory_duty_gate_undetermined_witness :
    art19GuardianCompulsoryDuty.expected .undetermined .established .established = .established ∧
    art19GuardianCompulsoryDuty.expected .established .undetermined .established = .established ∧
    art19GuardianCompulsoryDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_guardian_compulsory_duty_provision_article : art19GuardianCompulsoryDuty.provision.article = .ordinary 19 := by decide

theorem art20_vocational_and_continuing_education_systems_states :
    (art20VocationalAndContinuingEducationSystems.expected .established .established .established).1 = .established ∧ (art20VocationalAndContinuingEducationSystems.expected .established .established .established).2 = .established ∧
    (art20VocationalAndContinuingEducationSystems.expected .established .negated .established).1 = .negated ∧ (art20VocationalAndContinuingEducationSystems.expected .established .negated .established).2 = .established ∧
    (art20VocationalAndContinuingEducationSystems.expected .established .undetermined .established).1 = .undetermined ∧ (art20VocationalAndContinuingEducationSystems.expected .established .undetermined .established).2 = .established ∧
    (art20VocationalAndContinuingEducationSystems.expected .established .established .undetermined).1 = .established ∧ (art20VocationalAndContinuingEducationSystems.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art20_vocational_and_continuing_education_systems_components_distinct :
    (art20VocationalAndContinuingEducationSystems.expected .established .established .negated).1 = .established ∧ (art20VocationalAndContinuingEducationSystems.expected .established .established .negated).2 = .negated := by decide

theorem art20_vocational_and_continuing_education_systems_gate_undetermined_witness :
    (art20VocationalAndContinuingEducationSystems.expected .undetermined .established .established).1 = .undetermined ∧ (art20VocationalAndContinuingEducationSystems.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art20_vocational_and_continuing_education_systems_provision_article : art20VocationalAndContinuingEducationSystems.provision.article = .ordinary 20 := by decide

theorem art20_vocational_training_guarantee_states :
    art20VocationalTrainingGuarantee.expected .established .established .established .established = .established ∧
    art20VocationalTrainingGuarantee.expected .established .established .established .negated = .negated ∧
    art20VocationalTrainingGuarantee.expected .established .established .established .undetermined = .undetermined := by decide

theorem art20_vocational_training_guarantee_established_iff (responsibleBodiesTakeMeasures : FactStatus) (vocationalSchoolEducation : FactStatus) (variousFormsOfVocationalTraining : FactStatus) (developmentAndGuarantee : FactStatus) :
    art20VocationalTrainingGuarantee.expected responsibleBodiesTakeMeasures vocationalSchoolEducation variousFormsOfVocationalTraining developmentAndGuarantee = .established ↔ ((responsibleBodiesTakeMeasures = .established ∧ (vocationalSchoolEducation = .established ∨ variousFormsOfVocationalTraining = .established)) ∧ developmentAndGuarantee = .established) := by
  cases responsibleBodiesTakeMeasures <;> cases vocationalSchoolEducation <;> cases variousFormsOfVocationalTraining <;> cases developmentAndGuarantee <;> decide

theorem art20_vocational_training_guarantee_gate_undetermined_witness :
    art20VocationalTrainingGuarantee.expected .undetermined .established .established .established = .undetermined ∧
    art20VocationalTrainingGuarantee.expected .established .established .undetermined .established = .established ∧
    art20VocationalTrainingGuarantee.expected .established .undetermined .established .established = .established ∧
    art20VocationalTrainingGuarantee.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art20_vocational_training_guarantee_provision_article : art20VocationalTrainingGuarantee.provision.article = .ordinary 20 := by decide

theorem art21_national_education_examination_system_states :
    art21NationalEducationExaminationSystem.expected .established .established = .established ∧
    art21NationalEducationExaminationSystem.expected .established .negated = .negated ∧
    art21NationalEducationExaminationSystem.expected .established .undetermined = .undetermined := by decide

theorem art21_national_education_examination_system_established_iff (stateEstablishesExaminationSystem : FactStatus) (examinationSystemStatus : FactStatus) :
    art21NationalEducationExaminationSystem.expected stateEstablishesExaminationSystem examinationSystemStatus = .established ↔ (stateEstablishesExaminationSystem = .established ∧ examinationSystemStatus = .established) := by
  cases stateEstablishesExaminationSystem <;> cases examinationSystemStatus <;> decide

theorem art21_national_education_examination_system_negated_iff (stateEstablishesExaminationSystem : FactStatus) (examinationSystemStatus : FactStatus) :
    art21NationalEducationExaminationSystem.expected stateEstablishesExaminationSystem examinationSystemStatus = .negated ↔ (stateEstablishesExaminationSystem = .established ∧ examinationSystemStatus = .negated) := by
  cases stateEstablishesExaminationSystem <;> cases examinationSystemStatus <;> decide

theorem art21_national_education_examination_system_gate_undetermined_witness :
    art21NationalEducationExaminationSystem.expected .undetermined .established = .undetermined := by decide

theorem art21_national_education_examination_system_provision_article : art21NationalEducationExaminationSystem.provision.article = .ordinary 21 := by decide

theorem art21_examination_type_and_administration_states :
    art21ExaminationTypeAndAdministration.expected .established .established .established = .established ∧
    art21ExaminationTypeAndAdministration.expected .established .established .negated = .negated ∧
    art21ExaminationTypeAndAdministration.expected .established .established .undetermined = .undetermined := by decide

theorem art21_examination_type_and_administration_established_iff (educationDepartmentDeterminesTypes : FactStatus) (approvedInstitutionConducts : FactStatus) (examinationAdministrationBasis : FactStatus) :
    art21ExaminationTypeAndAdministration.expected educationDepartmentDeterminesTypes approvedInstitutionConducts examinationAdministrationBasis = .established ↔ ((educationDepartmentDeterminesTypes = .established ∧ approvedInstitutionConducts = .established) ∧ examinationAdministrationBasis = .established) := by
  cases educationDepartmentDeterminesTypes <;> cases approvedInstitutionConducts <;> cases examinationAdministrationBasis <;> decide

theorem art21_examination_type_and_administration_negated_iff (educationDepartmentDeterminesTypes : FactStatus) (approvedInstitutionConducts : FactStatus) (examinationAdministrationBasis : FactStatus) :
    art21ExaminationTypeAndAdministration.expected educationDepartmentDeterminesTypes approvedInstitutionConducts examinationAdministrationBasis = .negated ↔ ((educationDepartmentDeterminesTypes = .established ∧ approvedInstitutionConducts = .established) ∧ examinationAdministrationBasis = .negated) := by
  cases educationDepartmentDeterminesTypes <;> cases approvedInstitutionConducts <;> cases examinationAdministrationBasis <;> decide

theorem art21_examination_type_and_administration_gate_undetermined_witness :
    art21ExaminationTypeAndAdministration.expected .established .undetermined .established = .undetermined ∧
    art21ExaminationTypeAndAdministration.expected .undetermined .established .established = .undetermined ∧
    art21ExaminationTypeAndAdministration.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art21_examination_type_and_administration_provision_article : art21ExaminationTypeAndAdministration.provision.article = .ordinary 21 := by decide

theorem art22_academic_certificate_system_states :
    art22AcademicCertificateSystem.expected .established .established = .established ∧
    art22AcademicCertificateSystem.expected .established .negated = .negated ∧
    art22AcademicCertificateSystem.expected .established .undetermined = .undetermined := by decide

theorem art22_academic_certificate_system_established_iff (stateEstablishesCertificateSystem : FactStatus) (certificateSystemStatus : FactStatus) :
    art22AcademicCertificateSystem.expected stateEstablishesCertificateSystem certificateSystemStatus = .established ↔ (stateEstablishesCertificateSystem = .established ∧ certificateSystemStatus = .established) := by
  cases stateEstablishesCertificateSystem <;> cases certificateSystemStatus <;> decide

theorem art22_academic_certificate_system_negated_iff (stateEstablishesCertificateSystem : FactStatus) (certificateSystemStatus : FactStatus) :
    art22AcademicCertificateSystem.expected stateEstablishesCertificateSystem certificateSystemStatus = .negated ↔ (stateEstablishesCertificateSystem = .established ∧ certificateSystemStatus = .negated) := by
  cases stateEstablishesCertificateSystem <;> cases certificateSystemStatus <;> decide

theorem art22_academic_certificate_system_gate_undetermined_witness :
    art22AcademicCertificateSystem.expected .undetermined .established = .undetermined := by decide

theorem art22_academic_certificate_system_provision_article : art22AcademicCertificateSystem.provision.article = .ordinary 22 := by decide

theorem art22_certificate_issuance_states :
    art22CertificateIssuance.expected .established .established .established .established .established = .established ∧
    art22CertificateIssuance.expected .established .established .established .established .negated = .negated ∧
    art22CertificateIssuance.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art22_certificate_issuance_gate_undetermined_witness :
    art22CertificateIssuance.expected .undetermined .established .established .established .established = .established ∧
    art22CertificateIssuance.expected .established .established .undetermined .established .established = .established ∧
    art22CertificateIssuance.expected .established .established .established .undetermined .established = .established ∧
    art22CertificateIssuance.expected .established .undetermined .established .established .established = .established ∧
    art22CertificateIssuance.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art22_certificate_issuance_provision_article : art22CertificateIssuance.provision.article = .ordinary 22 := by decide

theorem art23_degree_system_states :
    art23DegreeSystem.expected .established .established = .established ∧
    art23DegreeSystem.expected .established .negated = .negated ∧
    art23DegreeSystem.expected .established .undetermined = .undetermined := by decide

theorem art23_degree_system_established_iff (stateEstablishesDegreeSystem : FactStatus) (degreeSystemStatus : FactStatus) :
    art23DegreeSystem.expected stateEstablishesDegreeSystem degreeSystemStatus = .established ↔ (stateEstablishesDegreeSystem = .established ∧ degreeSystemStatus = .established) := by
  cases stateEstablishesDegreeSystem <;> cases degreeSystemStatus <;> decide

theorem art23_degree_system_negated_iff (stateEstablishesDegreeSystem : FactStatus) (degreeSystemStatus : FactStatus) :
    art23DegreeSystem.expected stateEstablishesDegreeSystem degreeSystemStatus = .negated ↔ (stateEstablishesDegreeSystem = .established ∧ degreeSystemStatus = .negated) := by
  cases stateEstablishesDegreeSystem <;> cases degreeSystemStatus <;> decide

theorem art23_degree_system_gate_undetermined_witness :
    art23DegreeSystem.expected .undetermined .established = .undetermined := by decide

theorem art23_degree_system_provision_article : art23DegreeSystem.provision.article = .ordinary 23 := by decide

theorem art23_degree_conferral_states :
    art23DegreeConferral.expected .established .established .established .established = .established ∧
    art23DegreeConferral.expected .established .established .established .negated = .negated ∧
    art23DegreeConferral.expected .established .established .established .undetermined = .undetermined := by decide

theorem art23_degree_conferral_established_iff (degreeAwardingUnit : FactStatus) (academicLevel : FactStatus) (professionalTechnicalLevel : FactStatus) (confersDegreeAndIssuesCertificate : FactStatus) :
    art23DegreeConferral.expected degreeAwardingUnit academicLevel professionalTechnicalLevel confersDegreeAndIssuesCertificate = .established ↔ ((degreeAwardingUnit = .established ∧ (academicLevel = .established ∨ professionalTechnicalLevel = .established)) ∧ confersDegreeAndIssuesCertificate = .established) := by
  cases degreeAwardingUnit <;> cases academicLevel <;> cases professionalTechnicalLevel <;> cases confersDegreeAndIssuesCertificate <;> decide

theorem art23_degree_conferral_gate_undetermined_witness :
    art23DegreeConferral.expected .established .undetermined .established .established = .established ∧
    art23DegreeConferral.expected .undetermined .established .established .established = .undetermined ∧
    art23DegreeConferral.expected .established .established .undetermined .established = .established ∧
    art23DegreeConferral.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art23_degree_conferral_provision_article : art23DegreeConferral.provision.article = .ordinary 23 := by decide

theorem art24_illiteracy_elimination_duty_states :
    art24IlliteracyEliminationDuty.expected .established .established .established = .established ∧
    art24IlliteracyEliminationDuty.expected .established .established .negated = .negated ∧
    art24IlliteracyEliminationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art24_illiteracy_elimination_duty_established_iff (governmentsGrassrootsOrgsAndEnterprises : FactStatus) (variousMeasures : FactStatus) (illiteracyEliminationEducation : FactStatus) :
    art24IlliteracyEliminationDuty.expected governmentsGrassrootsOrgsAndEnterprises variousMeasures illiteracyEliminationEducation = .established ↔ ((governmentsGrassrootsOrgsAndEnterprises = .established ∧ variousMeasures = .established) ∧ illiteracyEliminationEducation = .established) := by
  cases governmentsGrassrootsOrgsAndEnterprises <;> cases variousMeasures <;> cases illiteracyEliminationEducation <;> decide

theorem art24_illiteracy_elimination_duty_negated_iff (governmentsGrassrootsOrgsAndEnterprises : FactStatus) (variousMeasures : FactStatus) (illiteracyEliminationEducation : FactStatus) :
    art24IlliteracyEliminationDuty.expected governmentsGrassrootsOrgsAndEnterprises variousMeasures illiteracyEliminationEducation = .negated ↔ ((governmentsGrassrootsOrgsAndEnterprises = .established ∧ variousMeasures = .established) ∧ illiteracyEliminationEducation = .negated) := by
  cases governmentsGrassrootsOrgsAndEnterprises <;> cases variousMeasures <;> cases illiteracyEliminationEducation <;> decide

theorem art24_illiteracy_elimination_duty_gate_undetermined_witness :
    art24IlliteracyEliminationDuty.expected .undetermined .established .established = .undetermined ∧
    art24IlliteracyEliminationDuty.expected .established .undetermined .established = .undetermined ∧
    art24IlliteracyEliminationDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art24_illiteracy_elimination_duty_provision_article : art24IlliteracyEliminationDuty.provision.article = .ordinary 24 := by decide

theorem art24_illiteracy_education_duty_of_citizens_states :
    art24IlliteracyEducationDutyOfCitizens.expected .established .established .established = .established ∧
    art24IlliteracyEducationDutyOfCitizens.expected .established .established .negated = .negated ∧
    art24IlliteracyEducationDutyOfCitizens.expected .established .established .undetermined = .undetermined := by decide

theorem art24_illiteracy_education_duty_of_citizens_established_iff (capacityPrescribedByState : FactStatus) (citizenConcerned : FactStatus) (dutyToReceiveIlliteracyEducation : FactStatus) :
    art24IlliteracyEducationDutyOfCitizens.expected capacityPrescribedByState citizenConcerned dutyToReceiveIlliteracyEducation = .established ↔ ((capacityPrescribedByState = .established ∧ citizenConcerned = .established) ∧ dutyToReceiveIlliteracyEducation = .established) := by
  cases capacityPrescribedByState <;> cases citizenConcerned <;> cases dutyToReceiveIlliteracyEducation <;> decide

theorem art24_illiteracy_education_duty_of_citizens_negated_iff (capacityPrescribedByState : FactStatus) (citizenConcerned : FactStatus) (dutyToReceiveIlliteracyEducation : FactStatus) :
    art24IlliteracyEducationDutyOfCitizens.expected capacityPrescribedByState citizenConcerned dutyToReceiveIlliteracyEducation = .negated ↔ ((capacityPrescribedByState = .established ∧ citizenConcerned = .established) ∧ dutyToReceiveIlliteracyEducation = .negated) := by
  cases capacityPrescribedByState <;> cases citizenConcerned <;> cases dutyToReceiveIlliteracyEducation <;> decide

theorem art24_illiteracy_education_duty_of_citizens_gate_undetermined_witness :
    art24IlliteracyEducationDutyOfCitizens.expected .undetermined .established .established = .undetermined ∧
    art24IlliteracyEducationDutyOfCitizens.expected .established .undetermined .established = .undetermined ∧
    art24IlliteracyEducationDutyOfCitizens.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art24_illiteracy_education_duty_of_citizens_provision_article : art24IlliteracyEducationDutyOfCitizens.provision.article = .ordinary 24 := by decide

theorem art25_supervision_and_evaluation_systems_states :
    (art25SupervisionAndEvaluationSystems.expected .established .established .established).1 = .established ∧ (art25SupervisionAndEvaluationSystems.expected .established .established .established).2 = .established ∧
    (art25SupervisionAndEvaluationSystems.expected .established .negated .established).1 = .negated ∧ (art25SupervisionAndEvaluationSystems.expected .established .negated .established).2 = .established ∧
    (art25SupervisionAndEvaluationSystems.expected .established .undetermined .established).1 = .undetermined ∧ (art25SupervisionAndEvaluationSystems.expected .established .undetermined .established).2 = .established ∧
    (art25SupervisionAndEvaluationSystems.expected .established .established .undetermined).1 = .established ∧ (art25SupervisionAndEvaluationSystems.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art25_supervision_and_evaluation_systems_components_distinct :
    (art25SupervisionAndEvaluationSystems.expected .established .established .negated).1 = .established ∧ (art25SupervisionAndEvaluationSystems.expected .established .established .negated).2 = .negated := by decide

theorem art25_supervision_and_evaluation_systems_gate_undetermined_witness :
    (art25SupervisionAndEvaluationSystems.expected .undetermined .established .established).1 = .undetermined ∧ (art25SupervisionAndEvaluationSystems.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art25_supervision_and_evaluation_systems_provision_article : art25SupervisionAndEvaluationSystems.provision.article = .ordinary 25 := by decide

end CnLaw.Semantics.Administrative.Education.GeneralPrinciplesAndBasicSystems
