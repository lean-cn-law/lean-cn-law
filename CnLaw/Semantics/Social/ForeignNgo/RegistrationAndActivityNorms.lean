import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国境外非政府组织境内活动管理法》总则、登记和备案与活动规范前段

2016年4月28日第十二届全国人民代表大会常务委员会第二十次会议通过，
自2017年1月1日起施行；根据2017年11月4日第十二届全国人民代表大会常务委员会
第三十次会议《关于修改〈中华人民共和国会计法〉等十一部法律的决定》修正，
修正版自2017年11月5日起生效，共7章54条。
中国人大网现行全文与仓库固定镜像、逐条语料三方逐字核对。
本专题为第1—21、25—30条共27条，覆盖第一章总则、第二章登记和备案、
第三章活动规范前段的完整制度专题合批。
全国库社会法 S025（84款规范节点／93条霍菲尔德规范），
逐字引文取自该固定镜像 i_0—i_36、i_42—i_49（对应 s_1—s_21、s_25—s_30 目标区间，
45 个规范节点／50 条逐字引文），
并与 corpus/national/cn_06_025/articles 逐条语料、官方现行全文三方核对。
版别键取修正版生效日 2017-11-05，与 source.json 的 effective 一致；
本法无集中 legal_edition_family 登记，沿用字面 .inEdition。
2017 年修正将第17条第1款「十五日内」改为「十五日前」，旧版字句陷阱已排除；
本区间无条号位移。

纯宣示性、目的性、倡导性条款（第1条、第2条第1款、第8条）不立语义模型，
其条文身份在双语映射与专题记录逐条披露，不据立法目的或政策表述推断具体权利义务；
含「等」「等方面」「国务院另有规定的除外」的开放列举、兜底与转致止于镜像引文，
列举项文字只在 externalFacts、双语映射与范围边界披露，
不虚构镜像不存在的引文字句，也不建有限枚举。
该法此前尚无 CnLaw/Semantics 实质建模，article_dedup_index --lookup 返回的
权威目录仅为 CnLaw/Findings/NationalAudit（缺陷台账登记），
故语义模块建于 CnLaw/Semantics/Social/ForeignNgo/；
同法既有登记分片仅第31条一处，本区间零覆盖；
在审 OPEN PR 中同法仅第22至24、42、44条被覆盖，与本区间零重叠。

三值状态复用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼语义：
合取由 negated 主导，析取由 established 主导；权限规范与羁束义务分列，
许可性授权、定义规范、禁止规范与程序规范各自独立；
第18条第2款、第28条以二分量逐分量锁死禁止成立与法定例外分支；
许可/审批、必要条与转致作失败关闭门控，必要条未获确证时返回未定、不越级；
法定例外（第17条第2款紧急情况备案时间不受前款规定限制、
第18条第2款与第28条国务院另有规定的除外）以独立门控或独立分量表达、
不否定一般规则；禁止与排除性定义不以 .not 倒置含义，本模块代码层零 .not 取反；
开放列举、转致与开放概念由外部事实核定，不臆断穷尽，
不臆造天数、月数、金额、比例、机关清单、办法内容或期限数值，
期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达；
多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
第17条第2款仅免除前款备案时间限制，紧急情形后的补备案期限本法无明文，
属范围外未定，按反隐藏冲突铁律如实保留、不编码为禁止也不臆设期限。
-/

namespace CnLaw.Semantics.Social.ForeignNgo.RegistrationAndActivityNorms
open CnLaw CnLaw.Organization

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 本法所称境外非政府组织，是指在境外合法成立的基金会、社会团体、智库机构等非营利、非政府的社会组织 -/
@[legal_model] def art2NgoDefinition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 2) "2"
       "本法所称境外非政府组织，是指在境外合法成立的基金会、社会团体、智库机构等非营利、非政府的社会组织。"
     methods := [.literal, .systematic]
     conclusion := "本法所称境外非政府组织，是指在境外合法成立的基金会、社会团体、智库机构等非营利、非政府的社会组织"
     scopeNote := "第2条第2款为定义规范：以在境外合法成立与基金会、社会团体、智库机构等非营利、非政府社会组织开放列举两项合取作失败关闭门控，锁定本法所称境外非政府组织的术语作用域；「等」为法条明文开放列举由外部事实核定、不臆断穷尽，不据定义推断具体活动准入或审批条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在境外合法成立的基金会、社会团体、智库机构等社会组织", "非营利、非政府的社会组织属性与本法术语作用域"] },
   fun legallyEstablishedOverseas nonprofitNongovernmentalOpenEnumeration statutoryNgoTermScope => if (legallyEstablishedOverseas).and (nonprofitNongovernmentalOpenEnumeration) = .established then statutoryNgoTermScope else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织依照本法可以在经济、教育、科技、文化、卫生、体育、环保等领域和济困、救灾等方面开展有利于公益事业发展的活动 -/
@[legal_model] def art3PermittedPublicWelfareActivity : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 3) "1"
       "境外非政府组织依照本法可以在经济、教育、科技、文化、卫生、体育、环保等领域和济困、救灾等方面开展有利于公益事业发展的活动。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织依照本法可以在经济、教育、科技、文化、卫生、体育、环保等领域和济困、救灾等方面开展有利于公益事业发展的活动"
     scopeNote := "第3条为许可性授权：以依照本法与经济、教育、科技、文化、卫生、体育、环保等领域和济困、救灾等方面开展有利于公益事业发展的活动两项合取作许可性质失败关闭门控；「等领域」「等方面」为开放列举由外部核定，「可以」不升格为「应当」羁束义务，不臆造活动清单或准入条件。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照本法开展活动", "有利于公益事业发展的活动及领域与方面开放列举"] },
   fun accordingToThisLaw publicWelfareFieldOpenEnumeration mayConductBeneficialActivity => if (accordingToThisLaw).and (publicWelfareFieldOpenEnumeration) = .established then mayConductBeneficialActivity else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内依法开展活动，受法律保护 -/
@[legal_model] def art4LawfulActivityProtected : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 4) "1"
       "境外非政府组织在中国境内依法开展活动，受法律保护。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内依法开展活动，受法律保护"
     scopeNote := "第4条为权利保护规范：以在中国境内开展活动与依法开展两项合取作失败关闭门控，触发受法律保护；「依法」为必要条，未获确证（未定或明确否定）时返回未定、不越级，不据保护表述推断具体权利内容或救济程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内开展活动", "依法开展活动的事实"] },
   fun activitiesInChina lawfullyConducted protectedByLaw => if (activitiesInChina).and (lawfullyConducted) = .established then protectedByLaw else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内开展活动应当遵守中国法律，不得危害中国的国家统一、安全和民族团结，不得损害中国国家利益、社会公共利益和公民、法人以及其他组织的合法权益 -/
@[legal_model] def art5ComplianceDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 5) "1"
       "境外非政府组织在中国境内开展活动应当遵守中国法律，不得危害中国的国家统一、安全和民族团结，不得损害中国国家利益、社会公共利益和公民、法人以及其他组织的合法权益。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内开展活动应当遵守中国法律，不得危害中国的国家统一、安全和民族团结，不得损害中国国家利益、社会公共利益和公民、法人以及其他组织的合法权益"
     scopeNote := "第5条第1款为羁束义务：以在中国境内开展活动与遵守中国法律两项合取作失败关闭门控，锁定遵守中国法律及不得危害国家统一、安全和民族团结、不得损害国家利益、社会公共利益和公民法人及其他组织合法权益的并列内容；两项禁止不在本模型以 .not 倒置含义，第2款禁止另立模型。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内开展活动", "遵守中国法律与并列不得危害、不得损害内容"] },
   fun activitiesInChina compliesWithChineseLaw complianceAndNonHarmDuty => if (activitiesInChina).and (compliesWithChineseLaw) = .established then complianceAndNonHarmDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内不得从事或者资助营利性活动、政治活动，不得非法从事或者资助宗教活动 -/
@[legal_model] def art5ProhibitedActivities : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 5) "2"
       "境外非政府组织在中国境内不得从事或者资助营利性活动、政治活动，不得非法从事或者资助宗教活动。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内不得从事或者资助营利性活动、政治活动，不得非法从事或者资助宗教活动"
     scopeNote := "第5条第2款为禁止规范：以在中国境内与从事或者资助营利性活动、政治活动、非法从事或者资助宗教活动的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，禁止与排除性定义不以 .not 倒置含义；「不得非法从事」的非法性判断由外部事实核定，不臆造活动分类。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内从事或者资助营利性活动、政治活动", "非法从事或者资助宗教活动的事实与相应禁止成立"] },
   fun activitiesInChina forProfitPoliticalOrIllegalReligiousFunding prohibitionBars => if (activitiesInChina).and (forProfitPoliticalOrIllegalReligiousFunding) = .established then prohibitionBars else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院公安部门和省级人民政府公安机关，是境外非政府组织在中国境内开展活动的登记管理机关 -/
@[legal_model] def art6RegistrationAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 6) "1"
       "国务院公安部门和省级人民政府公安机关，是境外非政府组织在中国境内开展活动的登记管理机关。"
     methods := [.literal, .systematic]
     conclusion := "国务院公安部门和省级人民政府公安机关，是境外非政府组织在中国境内开展活动的登记管理机关"
     scopeNote := "第6条第1款为权限规范：以国务院公安部门和省级人民政府公安机关为门控，锁定境外非政府组织在中国境内开展活动的登记管理机关；权限不编码为羁束义务、不外推为专属审批权，机关层级相对性按本款限定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院公安部门和省级人民政府公安机关", "登记管理机关的法定身份与权限作用域"] },
   fun stateCouncilAndProvincialPublicSecurity registrationAuthorityScope => if stateCouncilAndProvincialPublicSecurity = .established then registrationAuthorityScope else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国务院有关部门和单位、省级人民政府有关部门和单位，是境外非政府组织在中国境内开展活动的相应业务主管单位 -/
@[legal_model] def art6CompetentAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 6) "2"
       "国务院有关部门和单位、省级人民政府有关部门和单位，是境外非政府组织在中国境内开展活动的相应业务主管单位。"
     methods := [.literal, .systematic]
     conclusion := "国务院有关部门和单位、省级人民政府有关部门和单位，是境外非政府组织在中国境内开展活动的相应业务主管单位"
     scopeNote := "第6条第2款为权限规范：以国务院有关部门和单位、省级人民政府有关部门和单位为门控，锁定相应业务主管单位；与第1款登记管理机关分列，主体术语相对性按法按款限定，不互相推导、不臆造部门清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院有关部门和单位、省级人民政府有关部门和单位", "相应业务主管单位的法定身份与权限作用域"] },
   fun stateCouncilAndProvincialUnits correspondingCompetentUnitScope => if stateCouncilAndProvincialUnits = .established then correspondingCompetentUnitScope else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 县级以上人民政府公安机关和有关部门在各自职责范围内对境外非政府组织在中国境内开展活动依法实施监督管理、提供服务 -/
@[legal_model] def art7SupervisionAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 7) "1"
       "县级以上人民政府公安机关和有关部门在各自职责范围内对境外非政府组织在中国境内开展活动依法实施监督管理、提供服务。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府公安机关和有关部门在各自职责范围内对境外非政府组织在中国境内开展活动依法实施监督管理、提供服务"
     scopeNote := "第7条第1款为权限规范：以县级以上人民政府公安机关和有关部门与在各自职责范围内两项合取作失败关闭门控，锁定依法实施监督管理、提供服务的权限；职责范围相对性按本款限定，不臆断机关清单或职权边界。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["县级以上人民政府公安机关和有关部门", "在各自职责范围内依法实施监督管理、提供服务"] },
   fun countyLevelPublicSecurityAndDepartments withinRespectiveDuties supervisionAndServiceAuthority => if (countyLevelPublicSecurityAndDepartments).and (withinRespectiveDuties) = .established then supervisionAndServiceAuthority else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 国家建立境外非政府组织监督管理工作协调机制，负责研究、协调、解决境外非政府组织在中国境内开展活动监督管理和服务便利中的重大问题 -/
@[legal_model] def art7CoordinationMechanism : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 7) "2"
       "国家建立境外非政府组织监督管理工作协调机制，负责研究、协调、解决境外非政府组织在中国境内开展活动监督管理和服务便利中的重大问题。"
     methods := [.literal, .systematic]
     conclusion := "国家建立境外非政府组织监督管理工作协调机制，负责研究、协调、解决境外非政府组织在中国境内开展活动监督管理和服务便利中的重大问题"
     scopeNote := "第7条第2款为程序规范：以国家建立监督管理工作协调机制与监督管理和服务便利中的重大问题两项合取作门控，锁定研究、协调、解决的职责范围；「重大问题」为开放概念由外部核定，不臆造问题清单、议事规则或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国家建立境外非政府组织监督管理工作协调机制", "监督管理和服务便利中的重大问题及研究协调解决事项"] },
   fun stateEstablishesMechanism majorIssuesInSupervision coordinationMechanismRemit => if (stateEstablishesMechanism).and (majorIssuesInSupervision) = .established then coordinationMechanismRemit else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内开展活动，应当依法登记设立代表机构；未登记设立代表机构需要在中国境内开展临时活动的，应当依法备案 -/
@[legal_model] def art9RegistrationOrFilingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 9) "1"
       "境外非政府组织在中国境内开展活动，应当依法登记设立代表机构；未登记设立代表机构需要在中国境内开展临时活动的，应当依法备案。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内开展活动，应当依法登记设立代表机构；未登记设立代表机构需要在中国境内开展临时活动的，应当依法备案"
     scopeNote := "第9条第1款为羁束义务：以在中国境内开展活动与依法登记设立代表机构、未登记设立代表机构需要开展临时活动的应当依法备案两项择一合取作失败关闭门控；登记与备案为不同通道分列，不把备案编码为登记、不臆造登记条件或备案材料。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内开展活动", "依法登记设立代表机构或者未登记设立代表机构开展临时活动依法备案"] },
   fun activitiesInChina registrationOrTemporaryActivityFiling lawfulRegistrationFilingDuty => if (activitiesInChina).and (registrationOrTemporaryActivityFiling) = .established then lawfulRegistrationFilingDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织未登记设立代表机构、开展临时活动未经备案的，不得在中国境内开展或者变相开展活动，不得委托、资助或者变相委托、资助中国境内任何单位和个人在中国境内开展活动 -/
@[legal_model] def art9ProhibitionWithoutRegistration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 9) "2"
       "境外非政府组织未登记设立代表机构、开展临时活动未经备案的，不得在中国境内开展或者变相开展活动，不得委托、资助或者变相委托、资助中国境内任何单位和个人在中国境内开展活动。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织未登记设立代表机构、开展临时活动未经备案的，不得在中国境内开展或者变相开展活动，不得委托、资助或者变相委托、资助中国境内任何单位和个人在中国境内开展活动"
     scopeNote := "第9条第2款为禁止规范：以未登记设立代表机构、开展临时活动未经备案与在中国境内开展或者变相开展活动、委托资助或者变相委托资助境内单位和个人开展活动的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，不以 .not 倒置；「变相」为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["未登记设立代表机构、开展临时活动未经备案", "在中国境内开展或者变相开展活动、委托资助或者变相委托资助境内单位和个人开展活动"] },
   fun noRegistrationAndNoFiling conductOrEntrustConductInChina prohibitionBars => if (noRegistrationAndNoFiling).and (conductOrEntrustConductInChina) = .established then prohibitionBars else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织符合下列条件，根据业务范围、活动地域和开展活动的需要，可以申请在中国境内登记设立代表机构 -/
@[legal_model] def art10RepresentationOfficeApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 10) "1"
       "境外非政府组织符合下列条件，根据业务范围、活动地域和开展活动的需要，可以申请在中国境内登记设立代表机构："
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织符合下列条件，根据业务范围、活动地域和开展活动的需要，可以申请在中国境内登记设立代表机构"
     scopeNote := "第10条为许可性授权：以符合下列条件与根据业务范围、活动地域和开展活动的需要两项合取作许可性质失败关闭门控，触发可以申请登记设立代表机构；在境外合法成立、能够独立承担民事责任、章程宗旨和业务范围有利于公益事业发展、在境外存续二年以上并实质性开展活动、法律行政法规规定的其他条件为法条明列必要条，由外部事实核定，不臆断穷尽、不把「可以」升格为羁束义务。镜像引文止于逐字引导句，五类列举项按逐条语料与 externalFacts 披露、不虚构镜像不存在的引文字句。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["符合本法第十条所列五项条件及法律、行政法规规定的其他条件", "根据业务范围、活动地域和开展活动的需要"] },
   fun statutoryConditionsMet scopeRegionAndActivityNeeds mayApplyForRegistration => if (statutoryConditionsMet).and (scopeRegionAndActivityNeeds) = .established then mayApplyForRegistration else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织申请登记设立代表机构，应当经业务主管单位同意 -/
@[legal_model] def art11CompetentUnitConsent : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 11) "1"
       "境外非政府组织申请登记设立代表机构，应当经业务主管单位同意。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织申请登记设立代表机构，应当经业务主管单位同意"
     scopeNote := "第11条第1款为羁束义务：以申请登记设立代表机构与经业务主管单位同意两项合取作失败关闭门控；业务主管单位同意为法定必要条，未获确证（未定或明确否定）时返回未定、不越级，不把未同意编码为禁止、不臆造同意形式或期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["申请登记设立代表机构", "经业务主管单位同意"] },
   fun appliesForRegistration competentUnitConsent consentRequiredForApplication => if (appliesForRegistration).and (competentUnitConsent) = .established then consentRequiredForApplication else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 业务主管单位的名录由国务院公安部门和省级人民政府公安机关会同有关部门公布 -/
@[legal_model] def art11CompetentUnitDirectory : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 11) "2"
       "业务主管单位的名录由国务院公安部门和省级人民政府公安机关会同有关部门公布。"
     methods := [.literal, .systematic]
     conclusion := "业务主管单位的名录由国务院公安部门和省级人民政府公安机关会同有关部门公布"
     scopeNote := "第11条第2款为程序规范：以国务院公安部门和省级人民政府公安机关会同有关部门为门控，锁定公布业务主管单位名录的程序；会同主体为法定必要条由外部核定，不臆造名录内容、公布形式或时限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["国务院公安部门和省级人民政府公安机关会同有关部门", "业务主管单位名录的公布程序"] },
   fun jointlyWithRelevantDepartments directoryPublicationProcedure => if jointlyWithRelevantDepartments = .established then directoryPublicationProcedure else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织应当自业务主管单位同意之日起三十日内，向登记管理机关申请设立代表机构登记。申请设立代表机构登记，应当向登记管理机关提交下列文件、材料 -/
@[legal_model] def art12ThirtyDayApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 12) "1"
       "境外非政府组织应当自业务主管单位同意之日起三十日内，向登记管理机关申请设立代表机构登记。申请设立代表机构登记，应当向登记管理机关提交下列文件、材料："
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织应当自业务主管单位同意之日起三十日内，向登记管理机关申请设立代表机构登记。申请设立代表机构登记，应当向登记管理机关提交下列文件、材料"
     scopeNote := "第12条第1款为羁束义务：以自业务主管单位同意之日起三十日内与向登记管理机关提交下列文件、材料两项合取作失败关闭门控；申请书、符合第十条规定的证明文件材料、首席代表身份证明简历及无犯罪记录证明或者声明、住所证明、资金来源证明、业务主管单位同意文件、法律行政法规规定的其他文件材料为法条明列必要条，由外部核定，不臆造材料清单或审批结论。三十日为法条明文日数期限，期间计算衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期；镜像引文止于引导句，列举项按逐条语料与 externalFacts 披露。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["自业务主管单位同意之日起三十日内", "向登记管理机关申请设立代表机构登记并提交法定文件、材料"] },
   fun withinThirtyDaysOfConsent submitsRequiredDocuments applicationDutySatisfied => if (withinThirtyDaysOfConsent).and (submitsRequiredDocuments) = .established then applicationDutySatisfied else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 登记管理机关审查境外非政府组织代表机构设立申请，根据需要可以组织专家进行评估 -/
@[legal_model] def art12ReviewAndExpertEvaluation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 12) "2"
       "登记管理机关审查境外非政府组织代表机构设立申请，根据需要可以组织专家进行评估。"
     methods := [.literal, .systematic]
     conclusion := "登记管理机关审查境外非政府组织代表机构设立申请，根据需要可以组织专家进行评估"
     scopeNote := "第12条第2款为权限兼裁量规范：以登记管理机关审查设立申请与根据需要可以组织专家进行评估两项合取作门控；「可以」为裁量授权，与羁束义务分列、不升格为应当组织评估，评估条件与结论由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["登记管理机关审查境外非政府组织代表机构设立申请", "根据需要可以组织专家进行评估"] },
   fun registrationAuthorityReview expertEvaluationAsNeeded reviewAuthorityOutcome => if (registrationAuthorityReview).and (expertEvaluationAsNeeded) = .established then reviewAuthorityOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 登记管理机关应当自受理申请之日起六十日内作出准予登记或者不予登记的决定 -/
@[legal_model] def art12SixtyDayDecision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 12) "3"
       "登记管理机关应当自受理申请之日起六十日内作出准予登记或者不予登记的决定。"
     methods := [.literal, .systematic]
     conclusion := "登记管理机关应当自受理申请之日起六十日内作出准予登记或者不予登记的决定"
     scopeNote := "第12条第3款为程序规范：以自受理申请之日起六十日内与作出准予登记或者不予登记的决定两项合取作门控；六十日为法条明文日数期限，期间计算衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，不臆造决定内容或救济途径。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["自受理申请之日起六十日内", "作出准予登记或者不予登记的决定"] },
   fun withinSixtyDaysOfAcceptance grantOrRefuseDecision decisionProcedureOutcome => if (withinSixtyDaysOfAcceptance).and (grantOrRefuseDecision) = .established then decisionProcedureOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 对准予登记的境外非政府组织代表机构，登记管理机关发给登记证书，并向社会公告 -/
@[legal_model] def art13CertificateAndAnnouncement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 13) "1"
       "对准予登记的境外非政府组织代表机构，登记管理机关发给登记证书，并向社会公告。"
     methods := [.literal, .systematic]
     conclusion := "对准予登记的境外非政府组织代表机构，登记管理机关发给登记证书，并向社会公告"
     scopeNote := "第13条第1款前段为程序规范：以对准予登记的境外非政府组织代表机构与发给登记证书并向社会公告两项合取作门控；公告形式由外部核定，不臆造证书内容或生效时点。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织代表机构准予登记", "登记管理机关发给登记证书并向社会公告"] },
   fun registrationGranted certificateAndPublicAnnouncement certificateProcedureOutcome => if (registrationGranted).and (certificateAndPublicAnnouncement) = .established then certificateProcedureOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 登记事项包括：（一）名称；（二）住所；（三）业务范围；（四）活动地域；（五）首席代表；（六）业务主管单位 -/
@[legal_model] def art13RegistrationItemsDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 13) "1"
       "登记事项包括：（一）名称；（二）住所；（三）业务范围；（四）活动地域；（五）首席代表；（六）业务主管单位。"
     methods := [.literal, .systematic]
     conclusion := "登记事项包括：（一）名称；（二）住所；（三）业务范围；（四）活动地域；（五）首席代表；（六）业务主管单位"
     scopeNote := "第13条第1款后段为定义规范：以名称、住所、业务范围、活动地域、首席代表、业务主管单位六项登记事项为门控，锁定登记事项的法定作用域；六项为法条明文列举，不在本模型建有限枚举或推断未列事项，不据列举推断变更程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["名称、住所、业务范围、活动地域、首席代表、业务主管单位六项登记事项", "登记事项的法定范围与作用域"] },
   fun sixRegistrationItems statutoryRegistrationItemsScope => if sixRegistrationItems = .established then statutoryRegistrationItemsScope else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构凭登记证书依法办理税务登记，刻制印章，在中国境内的银行开立银行账户，并将税务登记证件复印件、印章式样以及银行账户报登记管理机关备案 -/
@[legal_model] def art13PostCertificateDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 13) "2"
       "境外非政府组织代表机构凭登记证书依法办理税务登记，刻制印章，在中国境内的银行开立银行账户，并将税务登记证件复印件、印章式样以及银行账户报登记管理机关备案。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构凭登记证书依法办理税务登记，刻制印章，在中国境内的银行开立银行账户，并将税务登记证件复印件、印章式样以及银行账户报登记管理机关备案"
     scopeNote := "第13条第2款为羁束义务：以凭登记证书与依法办理税务登记、刻制印章、在中国境内的银行开立银行账户并将税务登记证件复印件、印章式样以及银行账户报登记管理机关备案两项合取作失败关闭门控；不臆造办理顺序、时限或备案形式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["凭登记证书依法办理相关事项", "税务登记、刻制印章、开立银行账户并将有关材料报登记管理机关备案"] },
   fun holdsRegistrationCertificate taxSealBankAndFilingDuties postCertificateDutyOutcome => if (holdsRegistrationCertificate).and (taxSealBankAndFilingDuties) = .established then postCertificateDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构需要变更登记事项的，应当自业务主管单位同意之日起三十日内，向登记管理机关申请变更登记 -/
@[legal_model] def art14ChangeRegistration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 14) "1"
       "境外非政府组织代表机构需要变更登记事项的，应当自业务主管单位同意之日起三十日内，向登记管理机关申请变更登记。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构需要变更登记事项的，应当自业务主管单位同意之日起三十日内，向登记管理机关申请变更登记"
     scopeNote := "第14条为羁束义务：以需要变更登记事项与自业务主管单位同意之日起三十日内向登记管理机关申请变更登记两项合取作失败关闭门控；三十日为法条明文日数期限，期间计算衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，不臆造变更类型或审查结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织代表机构需要变更登记事项", "自业务主管单位同意之日起三十日内向登记管理机关申请变更登记"] },
   fun needsToChangeRegistrationItems withinThirtyDaysOfConsent changeApplicationDuty => if (needsToChangeRegistrationItems).and (withinThirtyDaysOfConsent) = .established then changeApplicationDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 有下列情形之一的，境外非政府组织代表机构由登记管理机关注销登记，并向社会公告：（一）境外非政府组织撤销代表机构的；（二）境外非政府组织终止的；（三）境外非政府组织代表机构依法被撤销登记或者吊销登记证书的；（四）由于其他原因终止的 -/
@[legal_model] def art15CancellationGrounds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 15) "1"
       "有下列情形之一的，境外非政府组织代表机构由登记管理机关注销登记，并向社会公告：（一）境外非政府组织撤销代表机构的；（二）境外非政府组织终止的；（三）境外非政府组织代表机构依法被撤销登记或者吊销登记证书的；（四）由于其他原因终止的。"
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，境外非政府组织代表机构由登记管理机关注销登记，并向社会公告：（一）境外非政府组织撤销代表机构的；（二）境外非政府组织终止的；（三）境外非政府组织代表机构依法被撤销登记或者吊销登记证书的；（四）由于其他原因终止的"
     scopeNote := "第15条第1款为程序规范：以撤销代表机构、境外非政府组织终止、依法被撤销登记或者吊销登记证书、由于其他原因终止四类情形之一与登记管理机关注销登记并向社会公告两项合取作门控；「由于其他原因终止」为兜底开放列举由外部核定，不臆断穷尽、不建有限枚举，公告形式不臆造。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["四类法定注销情形之一（含由于其他原因终止的兜底项）", "登记管理机关注销登记并向社会公告"] },
   fun statutoryCancellationGround cancellationAndAnnouncement cancellationProcedureOutcome => if (statutoryCancellationGround).and (cancellationAndAnnouncement) = .established then cancellationProcedureOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构注销登记后，设立该代表机构的境外非政府组织应当妥善办理善后事宜 -/
@[legal_model] def art15WindingUpAndNoLegalPersonality : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 15) "2"
       "境外非政府组织代表机构注销登记后，设立该代表机构的境外非政府组织应当妥善办理善后事宜。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构注销登记后，设立该代表机构的境外非政府组织应当妥善办理善后事宜"
     scopeNote := "第15条第2款前段为羁束义务：以代表机构注销登记后与设立该代表机构的境外非政府组织妥善办理善后事宜两项合取作门控；同款后段「代表机构不具有法人资格，涉及相关法律责任的，由该境外非政府组织承担」为归属定义，按法按款限定作用域、不由本模型推导，责任范围由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织代表机构注销登记后", "设立该代表机构的境外非政府组织妥善办理善后事宜及法律责任归属"] },
   fun afterCancellation settlesAftermathAndLiabilityAttribution windingUpOutcome => if (afterCancellation).and (settlesAftermathAndLiabilityAttribution) = .established then windingUpOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织未在中国境内设立代表机构，在中国境内开展临时活动的，应当与中国的国家机关、人民团体、事业单位、社会组织（以下称中方合作单位）合作进行 -/
@[legal_model] def art16CooperationWithChinesePartner : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 16) "1"
       "境外非政府组织未在中国境内设立代表机构，在中国境内开展临时活动的，应当与中国的国家机关、人民团体、事业单位、社会组织（以下称中方合作单位）合作进行。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织未在中国境内设立代表机构，在中国境内开展临时活动的，应当与中国的国家机关、人民团体、事业单位、社会组织（以下称中方合作单位）合作进行"
     scopeNote := "第16条为羁束义务：以未在中国境内设立代表机构、在中国境内开展临时活动与同中国的国家机关、人民团体、事业单位、社会组织（中方合作单位）合作进行两项合取作失败关闭门控；中方合作单位四类为法条明文列举由外部核定，不臆断穷尽、不据合作要求推断审批结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["未在中国境内设立代表机构且在中国境内开展临时活动", "与中方合作单位合作进行（国家机关、人民团体、事业单位、社会组织）"] },
   fun noRepresentativeOfficeInChina temporaryActivityWithChinesePartner cooperationDuty => if (noRepresentativeOfficeInChina).and (temporaryActivityWithChinesePartner) = .established then cooperationDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织开展临时活动，中方合作单位应当按照国家规定办理审批手续，并在开展临时活动十五日前向其所在地的登记管理机关备案 -/
@[legal_model] def art17ApprovalAndAdvanceFiling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 17) "1"
       "境外非政府组织开展临时活动，中方合作单位应当按照国家规定办理审批手续，并在开展临时活动十五日前向其所在地的登记管理机关备案。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织开展临时活动，中方合作单位应当按照国家规定办理审批手续，并在开展临时活动十五日前向其所在地的登记管理机关备案"
     scopeNote := "第17条第1款前段为羁束义务：以中方合作单位按照国家规定办理审批手续与在开展临时活动十五日前向其所在地的登记管理机关备案两项合取作失败关闭门控；「按照国家规定」为转致必要条由外部核定，十五日前为法条明文日数期限（2017年11月4日修正版，旧版作「十五日内」，版本陷阱已排除），期间计算衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，不臆造审批层级或备案结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["中方合作单位按照国家规定办理审批手续", "在开展临时活动十五日前向其所在地的登记管理机关备案"] },
   fun prescribedApprovalProcedures filingFifteenDaysBeforeActivity advanceFilingDuty => if (prescribedApprovalProcedures).and (filingFifteenDaysBeforeActivity) = .established then advanceFilingDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 备案应当提交下列文件、材料：（一）境外非政府组织合法成立的证明文件、材料；（二）境外非政府组织与中方合作单位的书面协议；（三）临时活动的名称、宗旨、地域和期限等相关材料；（四）项目经费、资金来源证明材料及中方合作单位的银行账户；（五）中方合作单位获得批准的文件；（六）法律、行政法规规定的其他文件、材料 -/
@[legal_model] def art17FilingDocuments : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 17) "1"
       "备案应当提交下列文件、材料：（一）境外非政府组织合法成立的证明文件、材料；（二）境外非政府组织与中方合作单位的书面协议；（三）临时活动的名称、宗旨、地域和期限等相关材料；（四）项目经费、资金来源证明材料及中方合作单位的银行账户；（五）中方合作单位获得批准的文件；（六）法律、行政法规规定的其他文件、材料。"
     methods := [.literal, .systematic]
     conclusion := "备案应当提交下列文件、材料：（一）境外非政府组织合法成立的证明文件、材料；（二）境外非政府组织与中方合作单位的书面协议；（三）临时活动的名称、宗旨、地域和期限等相关材料；（四）项目经费、资金来源证明材料及中方合作单位的银行账户；（五）中方合作单位获得批准的文件；（六）法律、行政法规规定的其他文件、材料"
     scopeNote := "第17条第1款后段为程序规范：以备案与提交六类文件、材料两项合取作门控；合法成立的证明文件材料、与中方合作单位的书面协议、临时活动名称宗旨地域和期限等相关材料、项目经费资金来源证明材料及中方合作单位银行账户、中方合作单位获得批准的文件、法律行政法规规定的其他文件材料为法条明列必要条，由外部核定，不臆造材料格式或补正规则。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["备案应当提交文件、材料", "六类法定文件、材料（含法律、行政法规规定的其他文件、材料）"] },
   fun filingSubmission sixDocumentCategories filingDocumentRequirement => if (filingSubmission).and (sixDocumentCategories) = .established then filingDocumentRequirement else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 在赈灾、救援等紧急情况下，需要开展临时活动的，备案时间不受前款规定的限制 -/
@[legal_model] def art17EmergencyExemption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 17) "2"
       "在赈灾、救援等紧急情况下，需要开展临时活动的，备案时间不受前款规定的限制。"
     methods := [.literal, .systematic]
     conclusion := "在赈灾、救援等紧急情况下，需要开展临时活动的，备案时间不受前款规定的限制"
     scopeNote := "第17条第2款为法定例外：以在赈灾、救援等紧急情况下需要开展临时活动与备案时间不受前款规定的限制两项合取作独立门控；例外不否定第1款一般备案义务、不以 .not 倒置含义，「等」为开放列举由外部核定。本款仅免除前款备案时间限制，紧急情形后的补备案期限在本法无明文，属范围外未定，不编码为禁止也不臆设期限，已知缺陷台账线索关于「仅免提前备案而未明确补备案期限」的边界在此如实保留、不被模型抹除。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在赈灾、救援等紧急情况下需要开展临时活动", "备案时间不受前款规定的限制（仅免除备案时间限制）"] },
   fun emergencyDisasterRescue filingTimeLimitNotApplied emergencyExemptionOutcome => if (emergencyDisasterRescue).and (filingTimeLimitNotApplied) = .established then emergencyExemptionOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 临时活动期限不超过一年，确实需要延长期限的，应当重新备案 -/
@[legal_model] def art17OneYearLimitAndRefiling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 17) "3"
       "临时活动期限不超过一年，确实需要延长期限的，应当重新备案。"
     methods := [.literal, .systematic]
     conclusion := "临时活动期限不超过一年，确实需要延长期限的，应当重新备案"
     scopeNote := "第17条第3款为羁束义务：以临时活动期限不超过一年与确实需要延长期限两项合取作门控，触发应当重新备案；一年为法条明文公历期间，衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，不以裸 Nat 或 365 天近似表达，不臆造延期次数上限或重新备案材料。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["临时活动期限不超过一年", "确实需要延长期限并应当重新备案"] },
   fun temporaryActivityWithinOneYear needsExtension refilingDuty => if (temporaryActivityWithinOneYear).and (needsExtension) = .established then refilingDuty else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 登记管理机关认为备案的临时活动不符合本法第五条规定的，应当及时通知中方合作单位停止临时活动 -/
@[legal_model] def art17NonConformityStopNotice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 17) "4"
       "登记管理机关认为备案的临时活动不符合本法第五条规定的，应当及时通知中方合作单位停止临时活动。"
     methods := [.literal, .systematic]
     conclusion := "登记管理机关认为备案的临时活动不符合本法第五条规定的，应当及时通知中方合作单位停止临时活动"
     scopeNote := "第17条第4款为权限兼程序规范：以登记管理机关认为备案的临时活动不符合本法第五条规定与应当及时通知中方合作单位停止临时活动两项合取作门控；「认为」属机关判断由外部核定，「第五条」为法内转致、不在本模型折算条款内容，不臆造通知形式或救济途径。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["登记管理机关认为备案的临时活动不符合本法第五条规定", "应当及时通知中方合作单位停止临时活动"] },
   fun authorityFindsNonConformityWithArt5 notifyPartnerToStop stopNoticeProcedureOutcome => if (authorityFindsNonConformityWithArt5).and (notifyPartnerToStop) = .established then stopNoticeProcedureOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构应当以登记的名称，在登记的业务范围和活动地域内开展活动 -/
@[legal_model] def art18RegisteredScopeDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 18) "1"
       "境外非政府组织代表机构应当以登记的名称，在登记的业务范围和活动地域内开展活动。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构应当以登记的名称，在登记的业务范围和活动地域内开展活动"
     scopeNote := "第18条第1款为羁束义务：以登记的名称与在登记的业务范围和活动地域内开展活动两项合取作失败关闭门控；登记事项内容由外部核定，不臆造超范围后果或处罚。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["以登记的名称开展活动", "在登记的业务范围和活动地域内开展活动"] },
   fun registeredNameAndScope activitiesWithinRegisteredRegion registeredScopeDutyOutcome => if (registeredNameAndScope).and (activitiesWithinRegisteredRegion) = .established then registeredScopeDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织不得在中国境内设立分支机构，国务院另有规定的除外 -/
@[legal_model] def art18BranchProhibitionWithException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 18) "2"
       "境外非政府组织不得在中国境内设立分支机构，国务院另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织不得在中国境内设立分支机构，国务院另有规定的除外"
     scopeNote := "第18条第2款为禁止规范附法定例外：以在中国境内设立分支机构的被禁止事实为触发，二分量逐分量锁死「不得设立分支机构」的禁止成立与「国务院另有规定的除外」的例外分支，两者互不推导；禁止恒等映射不以 .not 倒置，例外为独立核定事实、不否定一般规则、不臆造国务院规定的内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织在中国境内设立分支机构的事实", "国务院另有规定的除外（独立例外核定）"] },
   fun branchEstablishmentInChina prohibitionBars stateCouncilOtherwiseProvides => (if branchEstablishmentInChina = .established then prohibitionBars else .undetermined, if branchEstablishmentInChina = .established then stateCouncilOtherwiseProvides else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构应当于每年12月31日前将包含项目实施、资金使用等内容的下一年度活动计划报业务主管单位，业务主管单位同意后十日内报登记管理机关备案 -/
@[legal_model] def art19AnnualPlanFiling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 19) "1"
       "境外非政府组织代表机构应当于每年12月31日前将包含项目实施、资金使用等内容的下一年度活动计划报业务主管单位，业务主管单位同意后十日内报登记管理机关备案。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构应当于每年12月31日前将包含项目实施、资金使用等内容的下一年度活动计划报业务主管单位，业务主管单位同意后十日内报登记管理机关备案"
     scopeNote := "第19条第1款前段为羁束义务：以每年12月31日前将包含项目实施、资金使用等内容的下一年度活动计划报业务主管单位与业务主管单位同意后十日内报登记管理机关备案两项合取作失败关闭门控；「等」为开放列举，12月31日与十日内为法条明文日期与日数期限，衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，不臆造计划内容或同意形式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["每年12月31日前报下一年度活动计划", "业务主管单位同意后十日内报登记管理机关备案"] },
   fun annualPlanBeforeDec31 consentAndTenDayFiling annualPlanFilingDutyOutcome => if (annualPlanBeforeDec31).and (consentAndTenDayFiling) = .established then annualPlanFilingDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 特殊情况下需要调整活动计划的，应当及时向登记管理机关备案 -/
@[legal_model] def art19PlanAdjustmentFiling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 19) "1"
       "特殊情况下需要调整活动计划的，应当及时向登记管理机关备案。"
     methods := [.literal, .systematic]
     conclusion := "特殊情况下需要调整活动计划的，应当及时向登记管理机关备案"
     scopeNote := "第19条第1款后段为羁束义务：以特殊情况下需要调整活动计划与及时向登记管理机关备案两项合取作门控；「特殊情况」「及时」为开放概念由外部核定，不臆造情形清单、日数或备案形式。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["特殊情况下需要调整活动计划", "应当及时向登记管理机关备案"] },
   fun specialCircumstancesAdjustment timelyFilingOfAdjustment adjustmentFilingDutyOutcome => if (specialCircumstancesAdjustment).and (timelyFilingOfAdjustment) = .established then adjustmentFilingDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内开展活动不得对中方合作单位、受益人附加违反中国法律法规的条件 -/
@[legal_model] def art20NoUnlawfulConditions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 20) "1"
       "境外非政府组织在中国境内开展活动不得对中方合作单位、受益人附加违反中国法律法规的条件。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内开展活动不得对中方合作单位、受益人附加违反中国法律法规的条件"
     scopeNote := "第20条为禁止规范：以在中国境内开展活动与对中方合作单位、受益人附加违反中国法律法规的条件的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，不以 .not 倒置；「违反中国法律法规」为转致判断由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内开展活动", "对中方合作单位、受益人附加违反中国法律法规的条件"] },
   fun activitiesInChina conditionsContraveningChineseLaws prohibitionBars => if (activitiesInChina).and (conditionsContraveningChineseLaws) = .established then prohibitionBars else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内活动资金包括：（一）境外合法来源的资金；（二）中国境内的银行存款利息；（三）中国境内合法取得的其他资金 -/
@[legal_model] def art21FundingSourcesDefinition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 21) "1"
       "境外非政府组织在中国境内活动资金包括：（一）境外合法来源的资金；（二）中国境内的银行存款利息；（三）中国境内合法取得的其他资金。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内活动资金包括：（一）境外合法来源的资金；（二）中国境内的银行存款利息；（三）中国境内合法取得的其他资金"
     scopeNote := "第21条第1款为定义规范：以境外合法来源的资金、中国境内的银行存款利息、中国境内合法取得的其他资金三类为门控，锁定在中国境内活动资金的法定作用域；「其他资金」为开放兜底由外部核定，不建有限枚举、不据定义推断取得程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外合法来源的资金、中国境内的银行存款利息、中国境内合法取得的其他资金", "在中国境内活动资金的法定范围与作用域"] },
   fun threeStatutoryFundingCategories statutoryFundingScope => if threeStatutoryFundingCategories = .established then statutoryFundingScope else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内活动不得取得或者使用前款规定以外的资金 -/
@[legal_model] def art21OtherFundsProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 21) "2"
       "境外非政府组织在中国境内活动不得取得或者使用前款规定以外的资金。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内活动不得取得或者使用前款规定以外的资金"
     scopeNote := "第21条第2款为禁止规范：以取得或者使用前款规定以外的资金与不得取得或者使用的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，不以 .not 倒置；前款范围为法内转致，不折算条款内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["前款规定以外的资金", "在中国境内活动取得或者使用该资金的事实与相应禁止成立"] },
   fun fundsOutsidePrecedingParagraph acquisitionOrUseProhibited prohibitionBars => if (fundsOutsidePrecedingParagraph).and (acquisitionOrUseProhibited) = .established then prohibitionBars else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织及其代表机构不得在中国境内进行募捐 -/
@[legal_model] def art21FundraisingProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 21) "3"
       "境外非政府组织及其代表机构不得在中国境内进行募捐。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织及其代表机构不得在中国境内进行募捐"
     scopeNote := "第21条第3款为禁止规范：以境外非政府组织及其代表机构与在中国境内进行募捐的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，不以 .not 倒置；主体并列按本款限定，不臆造募捐形式或例外。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织及其代表机构", "在中国境内进行募捐的事实与相应禁止成立"] },
   fun ngoOrRepresentativeOffice fundraisingInChina prohibitionBars => if (ngoOrRepresentativeOffice).and (fundraisingInChina) = .established then prohibitionBars else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织在中国境内开展活动，应当按照中国有关外汇管理的规定办理外汇收支 -/
@[legal_model] def art25ForeignExchangeCompliance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 25) "1"
       "境外非政府组织在中国境内开展活动，应当按照中国有关外汇管理的规定办理外汇收支。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织在中国境内开展活动，应当按照中国有关外汇管理的规定办理外汇收支"
     scopeNote := "第25条为羁束义务：以在中国境内开展活动与按照中国有关外汇管理的规定办理外汇收支两项合取作失败关闭门控；「中国有关外汇管理的规定」为转致必要条由外部核定，不臆造外汇规则、额度或审批程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内开展活动", "按照中国有关外汇管理的规定办理外汇收支"] },
   fun activitiesInChina foreignExchangeRulesCompliance foreignExchangeDutyOutcome => if (activitiesInChina).and (foreignExchangeRulesCompliance) = .established then foreignExchangeDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构应当依法办理税务登记、纳税申报和税款缴纳等事项 -/
@[legal_model] def art26TaxDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 26) "1"
       "境外非政府组织代表机构应当依法办理税务登记、纳税申报和税款缴纳等事项。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构应当依法办理税务登记、纳税申报和税款缴纳等事项"
     scopeNote := "第26条为羁束义务：以境外非政府组织代表机构与依法办理税务登记、纳税申报和税款缴纳等事项两项合取作门控；「等」为开放列举、具体税种与期限由外部核定，不臆造税率或申报周期。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织代表机构", "依法办理税务登记、纳税申报和税款缴纳等事项"] },
   fun representativeOffice taxRegistrationDeclarationAndPayment taxDutyOutcome => if (representativeOffice).and (taxRegistrationDeclarationAndPayment) = .established then taxDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构在中国境内聘用工作人员应当遵守法律、行政法规，并将聘用的工作人员信息报业务主管单位和登记管理机关备案 -/
@[legal_model] def art27StaffEmploymentFiling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 27) "1"
       "境外非政府组织代表机构在中国境内聘用工作人员应当遵守法律、行政法规，并将聘用的工作人员信息报业务主管单位和登记管理机关备案。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构在中国境内聘用工作人员应当遵守法律、行政法规，并将聘用的工作人员信息报业务主管单位和登记管理机关备案"
     scopeNote := "第27条为羁束义务：以在中国境内聘用工作人员与遵守法律、行政法规并将聘用的工作人员信息报业务主管单位和登记管理机关备案两项合取作门控；备案主体并列按本条限定，不臆造人员范围或备案时限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在中国境内聘用工作人员", "遵守法律、行政法规并将聘用的工作人员信息报业务主管单位和登记管理机关备案"] },
   fun employsStaffInChina compliesWithLawsAndReportsStaffInfo staffFilingDutyOutcome => if (employsStaffInChina).and (compliesWithLawsAndReportsStaffInfo) = .established then staffFilingDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构、开展临时活动的境外非政府组织不得在中国境内发展会员，国务院另有规定的除外 -/
@[legal_model] def art28MembershipProhibitionWithException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 28) "1"
       "境外非政府组织代表机构、开展临时活动的境外非政府组织不得在中国境内发展会员，国务院另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构、开展临时活动的境外非政府组织不得在中国境内发展会员，国务院另有规定的除外"
     scopeNote := "第28条为禁止规范附法定例外：以境外非政府组织代表机构、开展临时活动的境外非政府组织与在中国境内发展会员的被禁止事实两项合取作触发，二分量逐分量锁死「不得发展会员」的禁止成立与「国务院另有规定的除外」的例外分支，两者互不推导；禁止恒等映射不以 .not 倒置，例外为独立核定事实、不否定一般规则、不臆造国务院规定的内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["代表机构、开展临时活动的境外非政府组织在中国境内发展会员的事实", "国务院另有规定的除外（独立例外核定）"] },
   fun representativeOfficeOrTemporaryNgo developsMembersInChina prohibitionBars stateCouncilOtherwiseProvides => (if (representativeOfficeOrTemporaryNgo).and (developsMembersInChina) = .established then prohibitionBars else .undetermined, if (representativeOfficeOrTemporaryNgo).and (developsMembersInChina) = .established then stateCouncilOtherwiseProvides else .undetermined)⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织代表机构应当设一名首席代表 -/
@[legal_model] def art29ChiefRepresentative : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 29) "1"
       "境外非政府组织代表机构应当设一名首席代表"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织代表机构应当设一名首席代表"
     scopeNote := "第29条第1款前段为羁束义务：以代表机构与应当设一名首席代表两项合取作门控；一名为法条明文数量由外部核定，不臆造任职资格或备案程序。镜像引文止于逐字款文、无句末标点，按镜像逐字子串使用、不补字。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["境外非政府组织代表机构", "应当设一名首席代表"] },
   fun representativeOffice oneChiefRepresentativeRequired chiefRepresentativeDutyOutcome => if (representativeOffice).and (oneChiefRepresentativeRequired) = .established then chiefRepresentativeDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 可以根据业务需要设一至三名代表 -/
@[legal_model] def art29RepresentativePermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 29) "1"
       "可以根据业务需要设一至三名代表。"
     methods := [.literal, .systematic]
     conclusion := "可以根据业务需要设一至三名代表"
     scopeNote := "第29条第1款后段为许可性授权：以根据业务需要与可以设一至三名代表两项合取作许可性质门控；「可以」不升格为「应当」羁束义务，一至三名为法条明文数量由外部核定、不臆造名额审批。与同款前段首席代表羁束义务分列，互不推导。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["根据业务需要", "可以设一至三名代表"] },
   fun businessNeeds oneToThreeRepresentativesPermitted representativePermissionOutcome => if (businessNeeds).and (oneToThreeRepresentativesPermitted) = .established then representativePermissionOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 有下列情形之一的，不得担任首席代表、代表 -/
@[legal_model] def art29DisqualificationGrounds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 29) "2"
       "有下列情形之一的，不得担任首席代表、代表："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，不得担任首席代表、代表"
     scopeNote := "第29条第2款为禁止规范：以有下列情形之一与不得担任首席代表、代表的被禁止事实两项合取作触发，禁止成立以被禁止事实成立为触发的恒等映射，不以 .not 倒置；镜像引文止于引导句，具体情形列举项按逐条语料与 externalFacts 披露、不虚构镜像不存在的引文字句，不臆造情形清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["第29条第2款所列不得担任首席代表、代表的法定情形之一", "不得担任首席代表、代表的相应禁止成立"] },
   fun statutoryDisqualifyingCircumstances mayNotServeAsChiefRepresentative disqualificationOutcome => if (statutoryDisqualifyingCircumstances).and (mayNotServeAsChiefRepresentative) = .established then disqualificationOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 开展临时活动的境外非政府组织，应当以经备案的名称开展活动 -/
@[legal_model] def art30FiledNameDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 30) "1"
       "开展临时活动的境外非政府组织，应当以经备案的名称开展活动。"
     methods := [.literal, .systematic]
     conclusion := "开展临时活动的境外非政府组织，应当以经备案的名称开展活动"
     scopeNote := "第30条第1款为羁束义务：以开展临时活动的境外非政府组织与应当以经备案的名称开展活动两项合取作门控；备案名称由外部核定，不臆造名称变更或超范围后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["开展临时活动的境外非政府组织", "应当以经备案的名称开展活动"] },
   fun temporaryActivityNgo usesFiledName filedNameDutyOutcome => if (temporaryActivityNgo).and (usesFiledName) = .established then filedNameDutyOutcome else .undetermined⟩

-- anti-false-negative-ok: 本条引文中的领域、方面、机关、文件材料、期限、金额、比例、情形与开放列举均属法条明文开放概念、转致内容或外部核定事实，由外部事实核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核；本声明仅核查要件触发、权限与羁束义务分列、许可审批失败关闭、法定例外与二分量独立门控、择一与开放列举边界以及主体相对性，不折算具体数值、不以裸 Nat 表达日期、不臆造机关清单或列举穷尽，不把裁量授权编码为羁束义务
/-- 境外非政府组织、中方合作单位应当于临时活动结束后三十日内将活动情况、资金使用情况等书面报送登记管理机关 -/
@[legal_model] def art30PostActivityReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-05"⟩ (.ordinary 30) "2"
       "境外非政府组织、中方合作单位应当于临时活动结束后三十日内将活动情况、资金使用情况等书面报送登记管理机关。"
     methods := [.literal, .systematic]
     conclusion := "境外非政府组织、中方合作单位应当于临时活动结束后三十日内将活动情况、资金使用情况等书面报送登记管理机关"
     scopeNote := "第30条第2款为羁束义务：以临时活动结束后三十日内与境外非政府组织、中方合作单位将活动情况、资金使用情况等书面报送登记管理机关两项合取作失败关闭门控；「等」为开放列举，三十日为法条明文日数期限，期间计算衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，不臆造报送格式或审查结论。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["于临时活动结束后三十日内", "将活动情况、资金使用情况等书面报送登记管理机关"] },
   fun withinThirtyDaysAfterActivity writtenReportOnActivityAndFunds postActivityReportDutyOutcome => if (withinThirtyDaysAfterActivity).and (writtenReportOnActivityAndFunds) = .established then postActivityReportDutyOutcome else .undetermined⟩

theorem art2_ngo_definition_states :
    art2NgoDefinition.expected .established .established .established = .established ∧
    art2NgoDefinition.expected .established .established .negated = .negated ∧
    art2NgoDefinition.expected .established .established .undetermined = .undetermined := by decide

theorem art2_ngo_definition_established_iff (legallyEstablishedOverseas : FactStatus) (nonprofitNongovernmentalOpenEnumeration : FactStatus) (statutoryNgoTermScope : FactStatus) :
    art2NgoDefinition.expected legallyEstablishedOverseas nonprofitNongovernmentalOpenEnumeration statutoryNgoTermScope = .established ↔ ((legallyEstablishedOverseas = .established ∧ nonprofitNongovernmentalOpenEnumeration = .established) ∧ statutoryNgoTermScope = .established) := by
  cases legallyEstablishedOverseas <;> cases nonprofitNongovernmentalOpenEnumeration <;> cases statutoryNgoTermScope <;> decide

theorem art2_ngo_definition_negated_iff (legallyEstablishedOverseas : FactStatus) (nonprofitNongovernmentalOpenEnumeration : FactStatus) (statutoryNgoTermScope : FactStatus) :
    art2NgoDefinition.expected legallyEstablishedOverseas nonprofitNongovernmentalOpenEnumeration statutoryNgoTermScope = .negated ↔ ((legallyEstablishedOverseas = .established ∧ nonprofitNongovernmentalOpenEnumeration = .established) ∧ statutoryNgoTermScope = .negated) := by
  cases legallyEstablishedOverseas <;> cases nonprofitNongovernmentalOpenEnumeration <;> cases statutoryNgoTermScope <;> decide

theorem art2_ngo_definition_gate_undetermined_witness :
    art2NgoDefinition.expected .undetermined .established .established = .undetermined ∧
    art2NgoDefinition.expected .established .undetermined .established = .undetermined ∧
    art2NgoDefinition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art2_ngo_definition_provision_article : art2NgoDefinition.provision.article = .ordinary 2 := by decide

theorem art3_permitted_public_welfare_activity_states :
    art3PermittedPublicWelfareActivity.expected .established .established .established = .established ∧
    art3PermittedPublicWelfareActivity.expected .established .established .negated = .negated ∧
    art3PermittedPublicWelfareActivity.expected .established .established .undetermined = .undetermined := by decide

theorem art3_permitted_public_welfare_activity_established_iff (accordingToThisLaw : FactStatus) (publicWelfareFieldOpenEnumeration : FactStatus) (mayConductBeneficialActivity : FactStatus) :
    art3PermittedPublicWelfareActivity.expected accordingToThisLaw publicWelfareFieldOpenEnumeration mayConductBeneficialActivity = .established ↔ ((accordingToThisLaw = .established ∧ publicWelfareFieldOpenEnumeration = .established) ∧ mayConductBeneficialActivity = .established) := by
  cases accordingToThisLaw <;> cases publicWelfareFieldOpenEnumeration <;> cases mayConductBeneficialActivity <;> decide

theorem art3_permitted_public_welfare_activity_negated_iff (accordingToThisLaw : FactStatus) (publicWelfareFieldOpenEnumeration : FactStatus) (mayConductBeneficialActivity : FactStatus) :
    art3PermittedPublicWelfareActivity.expected accordingToThisLaw publicWelfareFieldOpenEnumeration mayConductBeneficialActivity = .negated ↔ ((accordingToThisLaw = .established ∧ publicWelfareFieldOpenEnumeration = .established) ∧ mayConductBeneficialActivity = .negated) := by
  cases accordingToThisLaw <;> cases publicWelfareFieldOpenEnumeration <;> cases mayConductBeneficialActivity <;> decide

theorem art3_permitted_public_welfare_activity_gate_undetermined_witness :
    art3PermittedPublicWelfareActivity.expected .undetermined .established .established = .undetermined ∧
    art3PermittedPublicWelfareActivity.expected .established .undetermined .established = .undetermined ∧
    art3PermittedPublicWelfareActivity.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art3_permitted_public_welfare_activity_provision_article : art3PermittedPublicWelfareActivity.provision.article = .ordinary 3 := by decide

theorem art4_lawful_activity_protected_states :
    art4LawfulActivityProtected.expected .established .established .established = .established ∧
    art4LawfulActivityProtected.expected .established .established .negated = .negated ∧
    art4LawfulActivityProtected.expected .established .established .undetermined = .undetermined := by decide

theorem art4_lawful_activity_protected_established_iff (activitiesInChina : FactStatus) (lawfullyConducted : FactStatus) (protectedByLaw : FactStatus) :
    art4LawfulActivityProtected.expected activitiesInChina lawfullyConducted protectedByLaw = .established ↔ ((activitiesInChina = .established ∧ lawfullyConducted = .established) ∧ protectedByLaw = .established) := by
  cases activitiesInChina <;> cases lawfullyConducted <;> cases protectedByLaw <;> decide

theorem art4_lawful_activity_protected_negated_iff (activitiesInChina : FactStatus) (lawfullyConducted : FactStatus) (protectedByLaw : FactStatus) :
    art4LawfulActivityProtected.expected activitiesInChina lawfullyConducted protectedByLaw = .negated ↔ ((activitiesInChina = .established ∧ lawfullyConducted = .established) ∧ protectedByLaw = .negated) := by
  cases activitiesInChina <;> cases lawfullyConducted <;> cases protectedByLaw <;> decide

theorem art4_lawful_activity_protected_gate_undetermined_witness :
    art4LawfulActivityProtected.expected .undetermined .established .established = .undetermined ∧
    art4LawfulActivityProtected.expected .established .undetermined .established = .undetermined ∧
    art4LawfulActivityProtected.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art4_lawful_activity_protected_provision_article : art4LawfulActivityProtected.provision.article = .ordinary 4 := by decide

theorem art5_compliance_duty_states :
    art5ComplianceDuty.expected .established .established .established = .established ∧
    art5ComplianceDuty.expected .established .established .negated = .negated ∧
    art5ComplianceDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art5_compliance_duty_established_iff (activitiesInChina : FactStatus) (compliesWithChineseLaw : FactStatus) (complianceAndNonHarmDuty : FactStatus) :
    art5ComplianceDuty.expected activitiesInChina compliesWithChineseLaw complianceAndNonHarmDuty = .established ↔ ((activitiesInChina = .established ∧ compliesWithChineseLaw = .established) ∧ complianceAndNonHarmDuty = .established) := by
  cases activitiesInChina <;> cases compliesWithChineseLaw <;> cases complianceAndNonHarmDuty <;> decide

theorem art5_compliance_duty_negated_iff (activitiesInChina : FactStatus) (compliesWithChineseLaw : FactStatus) (complianceAndNonHarmDuty : FactStatus) :
    art5ComplianceDuty.expected activitiesInChina compliesWithChineseLaw complianceAndNonHarmDuty = .negated ↔ ((activitiesInChina = .established ∧ compliesWithChineseLaw = .established) ∧ complianceAndNonHarmDuty = .negated) := by
  cases activitiesInChina <;> cases compliesWithChineseLaw <;> cases complianceAndNonHarmDuty <;> decide

theorem art5_compliance_duty_gate_undetermined_witness :
    art5ComplianceDuty.expected .undetermined .established .established = .undetermined ∧
    art5ComplianceDuty.expected .established .undetermined .established = .undetermined ∧
    art5ComplianceDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_compliance_duty_provision_article : art5ComplianceDuty.provision.article = .ordinary 5 := by decide

theorem art5_prohibited_activities_states :
    art5ProhibitedActivities.expected .established .established .established = .established ∧
    art5ProhibitedActivities.expected .established .established .negated = .negated ∧
    art5ProhibitedActivities.expected .established .established .undetermined = .undetermined := by decide

theorem art5_prohibited_activities_established_iff (activitiesInChina : FactStatus) (forProfitPoliticalOrIllegalReligiousFunding : FactStatus) (prohibitionBars : FactStatus) :
    art5ProhibitedActivities.expected activitiesInChina forProfitPoliticalOrIllegalReligiousFunding prohibitionBars = .established ↔ ((activitiesInChina = .established ∧ forProfitPoliticalOrIllegalReligiousFunding = .established) ∧ prohibitionBars = .established) := by
  cases activitiesInChina <;> cases forProfitPoliticalOrIllegalReligiousFunding <;> cases prohibitionBars <;> decide

theorem art5_prohibited_activities_negated_iff (activitiesInChina : FactStatus) (forProfitPoliticalOrIllegalReligiousFunding : FactStatus) (prohibitionBars : FactStatus) :
    art5ProhibitedActivities.expected activitiesInChina forProfitPoliticalOrIllegalReligiousFunding prohibitionBars = .negated ↔ ((activitiesInChina = .established ∧ forProfitPoliticalOrIllegalReligiousFunding = .established) ∧ prohibitionBars = .negated) := by
  cases activitiesInChina <;> cases forProfitPoliticalOrIllegalReligiousFunding <;> cases prohibitionBars <;> decide

theorem art5_prohibited_activities_gate_undetermined_witness :
    art5ProhibitedActivities.expected .undetermined .established .established = .undetermined ∧
    art5ProhibitedActivities.expected .established .undetermined .established = .undetermined ∧
    art5ProhibitedActivities.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art5_prohibited_activities_provision_article : art5ProhibitedActivities.provision.article = .ordinary 5 := by decide

theorem art6_registration_authority_states :
    art6RegistrationAuthority.expected .established .established = .established ∧
    art6RegistrationAuthority.expected .established .negated = .negated ∧
    art6RegistrationAuthority.expected .established .undetermined = .undetermined := by decide

theorem art6_registration_authority_established_iff (stateCouncilAndProvincialPublicSecurity : FactStatus) (registrationAuthorityScope : FactStatus) :
    art6RegistrationAuthority.expected stateCouncilAndProvincialPublicSecurity registrationAuthorityScope = .established ↔ (stateCouncilAndProvincialPublicSecurity = .established ∧ registrationAuthorityScope = .established) := by
  cases stateCouncilAndProvincialPublicSecurity <;> cases registrationAuthorityScope <;> decide

theorem art6_registration_authority_negated_iff (stateCouncilAndProvincialPublicSecurity : FactStatus) (registrationAuthorityScope : FactStatus) :
    art6RegistrationAuthority.expected stateCouncilAndProvincialPublicSecurity registrationAuthorityScope = .negated ↔ (stateCouncilAndProvincialPublicSecurity = .established ∧ registrationAuthorityScope = .negated) := by
  cases stateCouncilAndProvincialPublicSecurity <;> cases registrationAuthorityScope <;> decide

theorem art6_registration_authority_gate_undetermined_witness :
    art6RegistrationAuthority.expected .undetermined .established = .undetermined := by decide

theorem art6_registration_authority_provision_article : art6RegistrationAuthority.provision.article = .ordinary 6 := by decide

theorem art6_competent_authority_states :
    art6CompetentAuthority.expected .established .established = .established ∧
    art6CompetentAuthority.expected .established .negated = .negated ∧
    art6CompetentAuthority.expected .established .undetermined = .undetermined := by decide

theorem art6_competent_authority_established_iff (stateCouncilAndProvincialUnits : FactStatus) (correspondingCompetentUnitScope : FactStatus) :
    art6CompetentAuthority.expected stateCouncilAndProvincialUnits correspondingCompetentUnitScope = .established ↔ (stateCouncilAndProvincialUnits = .established ∧ correspondingCompetentUnitScope = .established) := by
  cases stateCouncilAndProvincialUnits <;> cases correspondingCompetentUnitScope <;> decide

theorem art6_competent_authority_negated_iff (stateCouncilAndProvincialUnits : FactStatus) (correspondingCompetentUnitScope : FactStatus) :
    art6CompetentAuthority.expected stateCouncilAndProvincialUnits correspondingCompetentUnitScope = .negated ↔ (stateCouncilAndProvincialUnits = .established ∧ correspondingCompetentUnitScope = .negated) := by
  cases stateCouncilAndProvincialUnits <;> cases correspondingCompetentUnitScope <;> decide

theorem art6_competent_authority_gate_undetermined_witness :
    art6CompetentAuthority.expected .undetermined .established = .undetermined := by decide

theorem art6_competent_authority_provision_article : art6CompetentAuthority.provision.article = .ordinary 6 := by decide

theorem art7_supervision_authority_states :
    art7SupervisionAuthority.expected .established .established .established = .established ∧
    art7SupervisionAuthority.expected .established .established .negated = .negated ∧
    art7SupervisionAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art7_supervision_authority_established_iff (countyLevelPublicSecurityAndDepartments : FactStatus) (withinRespectiveDuties : FactStatus) (supervisionAndServiceAuthority : FactStatus) :
    art7SupervisionAuthority.expected countyLevelPublicSecurityAndDepartments withinRespectiveDuties supervisionAndServiceAuthority = .established ↔ ((countyLevelPublicSecurityAndDepartments = .established ∧ withinRespectiveDuties = .established) ∧ supervisionAndServiceAuthority = .established) := by
  cases countyLevelPublicSecurityAndDepartments <;> cases withinRespectiveDuties <;> cases supervisionAndServiceAuthority <;> decide

theorem art7_supervision_authority_negated_iff (countyLevelPublicSecurityAndDepartments : FactStatus) (withinRespectiveDuties : FactStatus) (supervisionAndServiceAuthority : FactStatus) :
    art7SupervisionAuthority.expected countyLevelPublicSecurityAndDepartments withinRespectiveDuties supervisionAndServiceAuthority = .negated ↔ ((countyLevelPublicSecurityAndDepartments = .established ∧ withinRespectiveDuties = .established) ∧ supervisionAndServiceAuthority = .negated) := by
  cases countyLevelPublicSecurityAndDepartments <;> cases withinRespectiveDuties <;> cases supervisionAndServiceAuthority <;> decide

theorem art7_supervision_authority_gate_undetermined_witness :
    art7SupervisionAuthority.expected .undetermined .established .established = .undetermined ∧
    art7SupervisionAuthority.expected .established .undetermined .established = .undetermined ∧
    art7SupervisionAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art7_supervision_authority_provision_article : art7SupervisionAuthority.provision.article = .ordinary 7 := by decide

theorem art7_coordination_mechanism_states :
    art7CoordinationMechanism.expected .established .established .established = .established ∧
    art7CoordinationMechanism.expected .established .established .negated = .negated ∧
    art7CoordinationMechanism.expected .established .established .undetermined = .undetermined := by decide

theorem art7_coordination_mechanism_established_iff (stateEstablishesMechanism : FactStatus) (majorIssuesInSupervision : FactStatus) (coordinationMechanismRemit : FactStatus) :
    art7CoordinationMechanism.expected stateEstablishesMechanism majorIssuesInSupervision coordinationMechanismRemit = .established ↔ ((stateEstablishesMechanism = .established ∧ majorIssuesInSupervision = .established) ∧ coordinationMechanismRemit = .established) := by
  cases stateEstablishesMechanism <;> cases majorIssuesInSupervision <;> cases coordinationMechanismRemit <;> decide

theorem art7_coordination_mechanism_negated_iff (stateEstablishesMechanism : FactStatus) (majorIssuesInSupervision : FactStatus) (coordinationMechanismRemit : FactStatus) :
    art7CoordinationMechanism.expected stateEstablishesMechanism majorIssuesInSupervision coordinationMechanismRemit = .negated ↔ ((stateEstablishesMechanism = .established ∧ majorIssuesInSupervision = .established) ∧ coordinationMechanismRemit = .negated) := by
  cases stateEstablishesMechanism <;> cases majorIssuesInSupervision <;> cases coordinationMechanismRemit <;> decide

theorem art7_coordination_mechanism_gate_undetermined_witness :
    art7CoordinationMechanism.expected .established .undetermined .established = .undetermined ∧
    art7CoordinationMechanism.expected .undetermined .established .established = .undetermined ∧
    art7CoordinationMechanism.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art7_coordination_mechanism_provision_article : art7CoordinationMechanism.provision.article = .ordinary 7 := by decide

theorem art9_registration_or_filing_duty_states :
    art9RegistrationOrFilingDuty.expected .established .established .established = .established ∧
    art9RegistrationOrFilingDuty.expected .established .established .negated = .negated ∧
    art9RegistrationOrFilingDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art9_registration_or_filing_duty_established_iff (activitiesInChina : FactStatus) (registrationOrTemporaryActivityFiling : FactStatus) (lawfulRegistrationFilingDuty : FactStatus) :
    art9RegistrationOrFilingDuty.expected activitiesInChina registrationOrTemporaryActivityFiling lawfulRegistrationFilingDuty = .established ↔ ((activitiesInChina = .established ∧ registrationOrTemporaryActivityFiling = .established) ∧ lawfulRegistrationFilingDuty = .established) := by
  cases activitiesInChina <;> cases registrationOrTemporaryActivityFiling <;> cases lawfulRegistrationFilingDuty <;> decide

theorem art9_registration_or_filing_duty_negated_iff (activitiesInChina : FactStatus) (registrationOrTemporaryActivityFiling : FactStatus) (lawfulRegistrationFilingDuty : FactStatus) :
    art9RegistrationOrFilingDuty.expected activitiesInChina registrationOrTemporaryActivityFiling lawfulRegistrationFilingDuty = .negated ↔ ((activitiesInChina = .established ∧ registrationOrTemporaryActivityFiling = .established) ∧ lawfulRegistrationFilingDuty = .negated) := by
  cases activitiesInChina <;> cases registrationOrTemporaryActivityFiling <;> cases lawfulRegistrationFilingDuty <;> decide

theorem art9_registration_or_filing_duty_gate_undetermined_witness :
    art9RegistrationOrFilingDuty.expected .undetermined .established .established = .undetermined ∧
    art9RegistrationOrFilingDuty.expected .established .undetermined .established = .undetermined ∧
    art9RegistrationOrFilingDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_registration_or_filing_duty_provision_article : art9RegistrationOrFilingDuty.provision.article = .ordinary 9 := by decide

theorem art9_prohibition_without_registration_states :
    art9ProhibitionWithoutRegistration.expected .established .established .established = .established ∧
    art9ProhibitionWithoutRegistration.expected .established .established .negated = .negated ∧
    art9ProhibitionWithoutRegistration.expected .established .established .undetermined = .undetermined := by decide

theorem art9_prohibition_without_registration_established_iff (noRegistrationAndNoFiling : FactStatus) (conductOrEntrustConductInChina : FactStatus) (prohibitionBars : FactStatus) :
    art9ProhibitionWithoutRegistration.expected noRegistrationAndNoFiling conductOrEntrustConductInChina prohibitionBars = .established ↔ ((noRegistrationAndNoFiling = .established ∧ conductOrEntrustConductInChina = .established) ∧ prohibitionBars = .established) := by
  cases noRegistrationAndNoFiling <;> cases conductOrEntrustConductInChina <;> cases prohibitionBars <;> decide

theorem art9_prohibition_without_registration_negated_iff (noRegistrationAndNoFiling : FactStatus) (conductOrEntrustConductInChina : FactStatus) (prohibitionBars : FactStatus) :
    art9ProhibitionWithoutRegistration.expected noRegistrationAndNoFiling conductOrEntrustConductInChina prohibitionBars = .negated ↔ ((noRegistrationAndNoFiling = .established ∧ conductOrEntrustConductInChina = .established) ∧ prohibitionBars = .negated) := by
  cases noRegistrationAndNoFiling <;> cases conductOrEntrustConductInChina <;> cases prohibitionBars <;> decide

theorem art9_prohibition_without_registration_gate_undetermined_witness :
    art9ProhibitionWithoutRegistration.expected .established .undetermined .established = .undetermined ∧
    art9ProhibitionWithoutRegistration.expected .undetermined .established .established = .undetermined ∧
    art9ProhibitionWithoutRegistration.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_prohibition_without_registration_provision_article : art9ProhibitionWithoutRegistration.provision.article = .ordinary 9 := by decide

theorem art10_representation_office_application_states :
    art10RepresentationOfficeApplication.expected .established .established .established = .established ∧
    art10RepresentationOfficeApplication.expected .established .established .negated = .negated ∧
    art10RepresentationOfficeApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art10_representation_office_application_established_iff (statutoryConditionsMet : FactStatus) (scopeRegionAndActivityNeeds : FactStatus) (mayApplyForRegistration : FactStatus) :
    art10RepresentationOfficeApplication.expected statutoryConditionsMet scopeRegionAndActivityNeeds mayApplyForRegistration = .established ↔ ((statutoryConditionsMet = .established ∧ scopeRegionAndActivityNeeds = .established) ∧ mayApplyForRegistration = .established) := by
  cases statutoryConditionsMet <;> cases scopeRegionAndActivityNeeds <;> cases mayApplyForRegistration <;> decide

theorem art10_representation_office_application_negated_iff (statutoryConditionsMet : FactStatus) (scopeRegionAndActivityNeeds : FactStatus) (mayApplyForRegistration : FactStatus) :
    art10RepresentationOfficeApplication.expected statutoryConditionsMet scopeRegionAndActivityNeeds mayApplyForRegistration = .negated ↔ ((statutoryConditionsMet = .established ∧ scopeRegionAndActivityNeeds = .established) ∧ mayApplyForRegistration = .negated) := by
  cases statutoryConditionsMet <;> cases scopeRegionAndActivityNeeds <;> cases mayApplyForRegistration <;> decide

theorem art10_representation_office_application_gate_undetermined_witness :
    art10RepresentationOfficeApplication.expected .established .undetermined .established = .undetermined ∧
    art10RepresentationOfficeApplication.expected .undetermined .established .established = .undetermined ∧
    art10RepresentationOfficeApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art10_representation_office_application_provision_article : art10RepresentationOfficeApplication.provision.article = .ordinary 10 := by decide

theorem art11_competent_unit_consent_states :
    art11CompetentUnitConsent.expected .established .established .established = .established ∧
    art11CompetentUnitConsent.expected .established .established .negated = .negated ∧
    art11CompetentUnitConsent.expected .established .established .undetermined = .undetermined := by decide

theorem art11_competent_unit_consent_established_iff (appliesForRegistration : FactStatus) (competentUnitConsent : FactStatus) (consentRequiredForApplication : FactStatus) :
    art11CompetentUnitConsent.expected appliesForRegistration competentUnitConsent consentRequiredForApplication = .established ↔ ((appliesForRegistration = .established ∧ competentUnitConsent = .established) ∧ consentRequiredForApplication = .established) := by
  cases appliesForRegistration <;> cases competentUnitConsent <;> cases consentRequiredForApplication <;> decide

theorem art11_competent_unit_consent_negated_iff (appliesForRegistration : FactStatus) (competentUnitConsent : FactStatus) (consentRequiredForApplication : FactStatus) :
    art11CompetentUnitConsent.expected appliesForRegistration competentUnitConsent consentRequiredForApplication = .negated ↔ ((appliesForRegistration = .established ∧ competentUnitConsent = .established) ∧ consentRequiredForApplication = .negated) := by
  cases appliesForRegistration <;> cases competentUnitConsent <;> cases consentRequiredForApplication <;> decide

theorem art11_competent_unit_consent_gate_undetermined_witness :
    art11CompetentUnitConsent.expected .undetermined .established .established = .undetermined ∧
    art11CompetentUnitConsent.expected .established .undetermined .established = .undetermined ∧
    art11CompetentUnitConsent.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art11_competent_unit_consent_provision_article : art11CompetentUnitConsent.provision.article = .ordinary 11 := by decide

theorem art11_competent_unit_directory_states :
    art11CompetentUnitDirectory.expected .established .established = .established ∧
    art11CompetentUnitDirectory.expected .established .negated = .negated ∧
    art11CompetentUnitDirectory.expected .established .undetermined = .undetermined := by decide

theorem art11_competent_unit_directory_established_iff (jointlyWithRelevantDepartments : FactStatus) (directoryPublicationProcedure : FactStatus) :
    art11CompetentUnitDirectory.expected jointlyWithRelevantDepartments directoryPublicationProcedure = .established ↔ (jointlyWithRelevantDepartments = .established ∧ directoryPublicationProcedure = .established) := by
  cases jointlyWithRelevantDepartments <;> cases directoryPublicationProcedure <;> decide

theorem art11_competent_unit_directory_negated_iff (jointlyWithRelevantDepartments : FactStatus) (directoryPublicationProcedure : FactStatus) :
    art11CompetentUnitDirectory.expected jointlyWithRelevantDepartments directoryPublicationProcedure = .negated ↔ (jointlyWithRelevantDepartments = .established ∧ directoryPublicationProcedure = .negated) := by
  cases jointlyWithRelevantDepartments <;> cases directoryPublicationProcedure <;> decide

theorem art11_competent_unit_directory_gate_undetermined_witness :
    art11CompetentUnitDirectory.expected .undetermined .established = .undetermined := by decide

theorem art11_competent_unit_directory_provision_article : art11CompetentUnitDirectory.provision.article = .ordinary 11 := by decide

theorem art12_thirty_day_application_states :
    art12ThirtyDayApplication.expected .established .established .established = .established ∧
    art12ThirtyDayApplication.expected .established .established .negated = .negated ∧
    art12ThirtyDayApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art12_thirty_day_application_established_iff (withinThirtyDaysOfConsent : FactStatus) (submitsRequiredDocuments : FactStatus) (applicationDutySatisfied : FactStatus) :
    art12ThirtyDayApplication.expected withinThirtyDaysOfConsent submitsRequiredDocuments applicationDutySatisfied = .established ↔ ((withinThirtyDaysOfConsent = .established ∧ submitsRequiredDocuments = .established) ∧ applicationDutySatisfied = .established) := by
  cases withinThirtyDaysOfConsent <;> cases submitsRequiredDocuments <;> cases applicationDutySatisfied <;> decide

theorem art12_thirty_day_application_negated_iff (withinThirtyDaysOfConsent : FactStatus) (submitsRequiredDocuments : FactStatus) (applicationDutySatisfied : FactStatus) :
    art12ThirtyDayApplication.expected withinThirtyDaysOfConsent submitsRequiredDocuments applicationDutySatisfied = .negated ↔ ((withinThirtyDaysOfConsent = .established ∧ submitsRequiredDocuments = .established) ∧ applicationDutySatisfied = .negated) := by
  cases withinThirtyDaysOfConsent <;> cases submitsRequiredDocuments <;> cases applicationDutySatisfied <;> decide

theorem art12_thirty_day_application_gate_undetermined_witness :
    art12ThirtyDayApplication.expected .established .undetermined .established = .undetermined ∧
    art12ThirtyDayApplication.expected .undetermined .established .established = .undetermined ∧
    art12ThirtyDayApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_thirty_day_application_provision_article : art12ThirtyDayApplication.provision.article = .ordinary 12 := by decide

theorem art12_review_and_expert_evaluation_states :
    art12ReviewAndExpertEvaluation.expected .established .established .established = .established ∧
    art12ReviewAndExpertEvaluation.expected .established .established .negated = .negated ∧
    art12ReviewAndExpertEvaluation.expected .established .established .undetermined = .undetermined := by decide

theorem art12_review_and_expert_evaluation_established_iff (registrationAuthorityReview : FactStatus) (expertEvaluationAsNeeded : FactStatus) (reviewAuthorityOutcome : FactStatus) :
    art12ReviewAndExpertEvaluation.expected registrationAuthorityReview expertEvaluationAsNeeded reviewAuthorityOutcome = .established ↔ ((registrationAuthorityReview = .established ∧ expertEvaluationAsNeeded = .established) ∧ reviewAuthorityOutcome = .established) := by
  cases registrationAuthorityReview <;> cases expertEvaluationAsNeeded <;> cases reviewAuthorityOutcome <;> decide

theorem art12_review_and_expert_evaluation_negated_iff (registrationAuthorityReview : FactStatus) (expertEvaluationAsNeeded : FactStatus) (reviewAuthorityOutcome : FactStatus) :
    art12ReviewAndExpertEvaluation.expected registrationAuthorityReview expertEvaluationAsNeeded reviewAuthorityOutcome = .negated ↔ ((registrationAuthorityReview = .established ∧ expertEvaluationAsNeeded = .established) ∧ reviewAuthorityOutcome = .negated) := by
  cases registrationAuthorityReview <;> cases expertEvaluationAsNeeded <;> cases reviewAuthorityOutcome <;> decide

theorem art12_review_and_expert_evaluation_gate_undetermined_witness :
    art12ReviewAndExpertEvaluation.expected .established .undetermined .established = .undetermined ∧
    art12ReviewAndExpertEvaluation.expected .undetermined .established .established = .undetermined ∧
    art12ReviewAndExpertEvaluation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_review_and_expert_evaluation_provision_article : art12ReviewAndExpertEvaluation.provision.article = .ordinary 12 := by decide

theorem art12_sixty_day_decision_states :
    art12SixtyDayDecision.expected .established .established .established = .established ∧
    art12SixtyDayDecision.expected .established .established .negated = .negated ∧
    art12SixtyDayDecision.expected .established .established .undetermined = .undetermined := by decide

theorem art12_sixty_day_decision_established_iff (withinSixtyDaysOfAcceptance : FactStatus) (grantOrRefuseDecision : FactStatus) (decisionProcedureOutcome : FactStatus) :
    art12SixtyDayDecision.expected withinSixtyDaysOfAcceptance grantOrRefuseDecision decisionProcedureOutcome = .established ↔ ((withinSixtyDaysOfAcceptance = .established ∧ grantOrRefuseDecision = .established) ∧ decisionProcedureOutcome = .established) := by
  cases withinSixtyDaysOfAcceptance <;> cases grantOrRefuseDecision <;> cases decisionProcedureOutcome <;> decide

theorem art12_sixty_day_decision_negated_iff (withinSixtyDaysOfAcceptance : FactStatus) (grantOrRefuseDecision : FactStatus) (decisionProcedureOutcome : FactStatus) :
    art12SixtyDayDecision.expected withinSixtyDaysOfAcceptance grantOrRefuseDecision decisionProcedureOutcome = .negated ↔ ((withinSixtyDaysOfAcceptance = .established ∧ grantOrRefuseDecision = .established) ∧ decisionProcedureOutcome = .negated) := by
  cases withinSixtyDaysOfAcceptance <;> cases grantOrRefuseDecision <;> cases decisionProcedureOutcome <;> decide

theorem art12_sixty_day_decision_gate_undetermined_witness :
    art12SixtyDayDecision.expected .established .undetermined .established = .undetermined ∧
    art12SixtyDayDecision.expected .undetermined .established .established = .undetermined ∧
    art12SixtyDayDecision.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art12_sixty_day_decision_provision_article : art12SixtyDayDecision.provision.article = .ordinary 12 := by decide

theorem art13_certificate_and_announcement_states :
    art13CertificateAndAnnouncement.expected .established .established .established = .established ∧
    art13CertificateAndAnnouncement.expected .established .established .negated = .negated ∧
    art13CertificateAndAnnouncement.expected .established .established .undetermined = .undetermined := by decide

theorem art13_certificate_and_announcement_established_iff (registrationGranted : FactStatus) (certificateAndPublicAnnouncement : FactStatus) (certificateProcedureOutcome : FactStatus) :
    art13CertificateAndAnnouncement.expected registrationGranted certificateAndPublicAnnouncement certificateProcedureOutcome = .established ↔ ((registrationGranted = .established ∧ certificateAndPublicAnnouncement = .established) ∧ certificateProcedureOutcome = .established) := by
  cases registrationGranted <;> cases certificateAndPublicAnnouncement <;> cases certificateProcedureOutcome <;> decide

theorem art13_certificate_and_announcement_negated_iff (registrationGranted : FactStatus) (certificateAndPublicAnnouncement : FactStatus) (certificateProcedureOutcome : FactStatus) :
    art13CertificateAndAnnouncement.expected registrationGranted certificateAndPublicAnnouncement certificateProcedureOutcome = .negated ↔ ((registrationGranted = .established ∧ certificateAndPublicAnnouncement = .established) ∧ certificateProcedureOutcome = .negated) := by
  cases registrationGranted <;> cases certificateAndPublicAnnouncement <;> cases certificateProcedureOutcome <;> decide

theorem art13_certificate_and_announcement_gate_undetermined_witness :
    art13CertificateAndAnnouncement.expected .established .undetermined .established = .undetermined ∧
    art13CertificateAndAnnouncement.expected .undetermined .established .established = .undetermined ∧
    art13CertificateAndAnnouncement.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art13_certificate_and_announcement_provision_article : art13CertificateAndAnnouncement.provision.article = .ordinary 13 := by decide

theorem art13_registration_items_definition_states :
    art13RegistrationItemsDefinition.expected .established .established = .established ∧
    art13RegistrationItemsDefinition.expected .established .negated = .negated ∧
    art13RegistrationItemsDefinition.expected .established .undetermined = .undetermined := by decide

theorem art13_registration_items_definition_established_iff (sixRegistrationItems : FactStatus) (statutoryRegistrationItemsScope : FactStatus) :
    art13RegistrationItemsDefinition.expected sixRegistrationItems statutoryRegistrationItemsScope = .established ↔ (sixRegistrationItems = .established ∧ statutoryRegistrationItemsScope = .established) := by
  cases sixRegistrationItems <;> cases statutoryRegistrationItemsScope <;> decide

theorem art13_registration_items_definition_negated_iff (sixRegistrationItems : FactStatus) (statutoryRegistrationItemsScope : FactStatus) :
    art13RegistrationItemsDefinition.expected sixRegistrationItems statutoryRegistrationItemsScope = .negated ↔ (sixRegistrationItems = .established ∧ statutoryRegistrationItemsScope = .negated) := by
  cases sixRegistrationItems <;> cases statutoryRegistrationItemsScope <;> decide

theorem art13_registration_items_definition_gate_undetermined_witness :
    art13RegistrationItemsDefinition.expected .undetermined .established = .undetermined := by decide

theorem art13_registration_items_definition_provision_article : art13RegistrationItemsDefinition.provision.article = .ordinary 13 := by decide

theorem art13_post_certificate_duties_states :
    art13PostCertificateDuties.expected .established .established .established = .established ∧
    art13PostCertificateDuties.expected .established .established .negated = .negated ∧
    art13PostCertificateDuties.expected .established .established .undetermined = .undetermined := by decide

theorem art13_post_certificate_duties_established_iff (holdsRegistrationCertificate : FactStatus) (taxSealBankAndFilingDuties : FactStatus) (postCertificateDutyOutcome : FactStatus) :
    art13PostCertificateDuties.expected holdsRegistrationCertificate taxSealBankAndFilingDuties postCertificateDutyOutcome = .established ↔ ((holdsRegistrationCertificate = .established ∧ taxSealBankAndFilingDuties = .established) ∧ postCertificateDutyOutcome = .established) := by
  cases holdsRegistrationCertificate <;> cases taxSealBankAndFilingDuties <;> cases postCertificateDutyOutcome <;> decide

theorem art13_post_certificate_duties_negated_iff (holdsRegistrationCertificate : FactStatus) (taxSealBankAndFilingDuties : FactStatus) (postCertificateDutyOutcome : FactStatus) :
    art13PostCertificateDuties.expected holdsRegistrationCertificate taxSealBankAndFilingDuties postCertificateDutyOutcome = .negated ↔ ((holdsRegistrationCertificate = .established ∧ taxSealBankAndFilingDuties = .established) ∧ postCertificateDutyOutcome = .negated) := by
  cases holdsRegistrationCertificate <;> cases taxSealBankAndFilingDuties <;> cases postCertificateDutyOutcome <;> decide

theorem art13_post_certificate_duties_gate_undetermined_witness :
    art13PostCertificateDuties.expected .undetermined .established .established = .undetermined ∧
    art13PostCertificateDuties.expected .established .undetermined .established = .undetermined ∧
    art13PostCertificateDuties.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art13_post_certificate_duties_provision_article : art13PostCertificateDuties.provision.article = .ordinary 13 := by decide

theorem art14_change_registration_states :
    art14ChangeRegistration.expected .established .established .established = .established ∧
    art14ChangeRegistration.expected .established .established .negated = .negated ∧
    art14ChangeRegistration.expected .established .established .undetermined = .undetermined := by decide

theorem art14_change_registration_established_iff (needsToChangeRegistrationItems : FactStatus) (withinThirtyDaysOfConsent : FactStatus) (changeApplicationDuty : FactStatus) :
    art14ChangeRegistration.expected needsToChangeRegistrationItems withinThirtyDaysOfConsent changeApplicationDuty = .established ↔ ((needsToChangeRegistrationItems = .established ∧ withinThirtyDaysOfConsent = .established) ∧ changeApplicationDuty = .established) := by
  cases needsToChangeRegistrationItems <;> cases withinThirtyDaysOfConsent <;> cases changeApplicationDuty <;> decide

theorem art14_change_registration_negated_iff (needsToChangeRegistrationItems : FactStatus) (withinThirtyDaysOfConsent : FactStatus) (changeApplicationDuty : FactStatus) :
    art14ChangeRegistration.expected needsToChangeRegistrationItems withinThirtyDaysOfConsent changeApplicationDuty = .negated ↔ ((needsToChangeRegistrationItems = .established ∧ withinThirtyDaysOfConsent = .established) ∧ changeApplicationDuty = .negated) := by
  cases needsToChangeRegistrationItems <;> cases withinThirtyDaysOfConsent <;> cases changeApplicationDuty <;> decide

theorem art14_change_registration_gate_undetermined_witness :
    art14ChangeRegistration.expected .undetermined .established .established = .undetermined ∧
    art14ChangeRegistration.expected .established .undetermined .established = .undetermined ∧
    art14ChangeRegistration.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art14_change_registration_provision_article : art14ChangeRegistration.provision.article = .ordinary 14 := by decide

theorem art15_cancellation_grounds_states :
    art15CancellationGrounds.expected .established .established .established = .established ∧
    art15CancellationGrounds.expected .established .established .negated = .negated ∧
    art15CancellationGrounds.expected .established .established .undetermined = .undetermined := by decide

theorem art15_cancellation_grounds_established_iff (statutoryCancellationGround : FactStatus) (cancellationAndAnnouncement : FactStatus) (cancellationProcedureOutcome : FactStatus) :
    art15CancellationGrounds.expected statutoryCancellationGround cancellationAndAnnouncement cancellationProcedureOutcome = .established ↔ ((statutoryCancellationGround = .established ∧ cancellationAndAnnouncement = .established) ∧ cancellationProcedureOutcome = .established) := by
  cases statutoryCancellationGround <;> cases cancellationAndAnnouncement <;> cases cancellationProcedureOutcome <;> decide

theorem art15_cancellation_grounds_negated_iff (statutoryCancellationGround : FactStatus) (cancellationAndAnnouncement : FactStatus) (cancellationProcedureOutcome : FactStatus) :
    art15CancellationGrounds.expected statutoryCancellationGround cancellationAndAnnouncement cancellationProcedureOutcome = .negated ↔ ((statutoryCancellationGround = .established ∧ cancellationAndAnnouncement = .established) ∧ cancellationProcedureOutcome = .negated) := by
  cases statutoryCancellationGround <;> cases cancellationAndAnnouncement <;> cases cancellationProcedureOutcome <;> decide

theorem art15_cancellation_grounds_gate_undetermined_witness :
    art15CancellationGrounds.expected .established .undetermined .established = .undetermined ∧
    art15CancellationGrounds.expected .undetermined .established .established = .undetermined ∧
    art15CancellationGrounds.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_cancellation_grounds_provision_article : art15CancellationGrounds.provision.article = .ordinary 15 := by decide

theorem art15_winding_up_and_no_legal_personality_states :
    art15WindingUpAndNoLegalPersonality.expected .established .established .established = .established ∧
    art15WindingUpAndNoLegalPersonality.expected .established .established .negated = .negated ∧
    art15WindingUpAndNoLegalPersonality.expected .established .established .undetermined = .undetermined := by decide

theorem art15_winding_up_and_no_legal_personality_established_iff (afterCancellation : FactStatus) (settlesAftermathAndLiabilityAttribution : FactStatus) (windingUpOutcome : FactStatus) :
    art15WindingUpAndNoLegalPersonality.expected afterCancellation settlesAftermathAndLiabilityAttribution windingUpOutcome = .established ↔ ((afterCancellation = .established ∧ settlesAftermathAndLiabilityAttribution = .established) ∧ windingUpOutcome = .established) := by
  cases afterCancellation <;> cases settlesAftermathAndLiabilityAttribution <;> cases windingUpOutcome <;> decide

theorem art15_winding_up_and_no_legal_personality_negated_iff (afterCancellation : FactStatus) (settlesAftermathAndLiabilityAttribution : FactStatus) (windingUpOutcome : FactStatus) :
    art15WindingUpAndNoLegalPersonality.expected afterCancellation settlesAftermathAndLiabilityAttribution windingUpOutcome = .negated ↔ ((afterCancellation = .established ∧ settlesAftermathAndLiabilityAttribution = .established) ∧ windingUpOutcome = .negated) := by
  cases afterCancellation <;> cases settlesAftermathAndLiabilityAttribution <;> cases windingUpOutcome <;> decide

theorem art15_winding_up_and_no_legal_personality_gate_undetermined_witness :
    art15WindingUpAndNoLegalPersonality.expected .undetermined .established .established = .undetermined ∧
    art15WindingUpAndNoLegalPersonality.expected .established .undetermined .established = .undetermined ∧
    art15WindingUpAndNoLegalPersonality.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_winding_up_and_no_legal_personality_provision_article : art15WindingUpAndNoLegalPersonality.provision.article = .ordinary 15 := by decide

theorem art16_cooperation_with_chinese_partner_states :
    art16CooperationWithChinesePartner.expected .established .established .established = .established ∧
    art16CooperationWithChinesePartner.expected .established .established .negated = .negated ∧
    art16CooperationWithChinesePartner.expected .established .established .undetermined = .undetermined := by decide

theorem art16_cooperation_with_chinese_partner_established_iff (noRepresentativeOfficeInChina : FactStatus) (temporaryActivityWithChinesePartner : FactStatus) (cooperationDuty : FactStatus) :
    art16CooperationWithChinesePartner.expected noRepresentativeOfficeInChina temporaryActivityWithChinesePartner cooperationDuty = .established ↔ ((noRepresentativeOfficeInChina = .established ∧ temporaryActivityWithChinesePartner = .established) ∧ cooperationDuty = .established) := by
  cases noRepresentativeOfficeInChina <;> cases temporaryActivityWithChinesePartner <;> cases cooperationDuty <;> decide

theorem art16_cooperation_with_chinese_partner_negated_iff (noRepresentativeOfficeInChina : FactStatus) (temporaryActivityWithChinesePartner : FactStatus) (cooperationDuty : FactStatus) :
    art16CooperationWithChinesePartner.expected noRepresentativeOfficeInChina temporaryActivityWithChinesePartner cooperationDuty = .negated ↔ ((noRepresentativeOfficeInChina = .established ∧ temporaryActivityWithChinesePartner = .established) ∧ cooperationDuty = .negated) := by
  cases noRepresentativeOfficeInChina <;> cases temporaryActivityWithChinesePartner <;> cases cooperationDuty <;> decide

theorem art16_cooperation_with_chinese_partner_gate_undetermined_witness :
    art16CooperationWithChinesePartner.expected .undetermined .established .established = .undetermined ∧
    art16CooperationWithChinesePartner.expected .established .undetermined .established = .undetermined ∧
    art16CooperationWithChinesePartner.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_cooperation_with_chinese_partner_provision_article : art16CooperationWithChinesePartner.provision.article = .ordinary 16 := by decide

theorem art17_approval_and_advance_filing_states :
    art17ApprovalAndAdvanceFiling.expected .established .established .established = .established ∧
    art17ApprovalAndAdvanceFiling.expected .established .established .negated = .negated ∧
    art17ApprovalAndAdvanceFiling.expected .established .established .undetermined = .undetermined := by decide

theorem art17_approval_and_advance_filing_established_iff (prescribedApprovalProcedures : FactStatus) (filingFifteenDaysBeforeActivity : FactStatus) (advanceFilingDuty : FactStatus) :
    art17ApprovalAndAdvanceFiling.expected prescribedApprovalProcedures filingFifteenDaysBeforeActivity advanceFilingDuty = .established ↔ ((prescribedApprovalProcedures = .established ∧ filingFifteenDaysBeforeActivity = .established) ∧ advanceFilingDuty = .established) := by
  cases prescribedApprovalProcedures <;> cases filingFifteenDaysBeforeActivity <;> cases advanceFilingDuty <;> decide

theorem art17_approval_and_advance_filing_negated_iff (prescribedApprovalProcedures : FactStatus) (filingFifteenDaysBeforeActivity : FactStatus) (advanceFilingDuty : FactStatus) :
    art17ApprovalAndAdvanceFiling.expected prescribedApprovalProcedures filingFifteenDaysBeforeActivity advanceFilingDuty = .negated ↔ ((prescribedApprovalProcedures = .established ∧ filingFifteenDaysBeforeActivity = .established) ∧ advanceFilingDuty = .negated) := by
  cases prescribedApprovalProcedures <;> cases filingFifteenDaysBeforeActivity <;> cases advanceFilingDuty <;> decide

theorem art17_approval_and_advance_filing_gate_undetermined_witness :
    art17ApprovalAndAdvanceFiling.expected .established .undetermined .established = .undetermined ∧
    art17ApprovalAndAdvanceFiling.expected .undetermined .established .established = .undetermined ∧
    art17ApprovalAndAdvanceFiling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_approval_and_advance_filing_provision_article : art17ApprovalAndAdvanceFiling.provision.article = .ordinary 17 := by decide

theorem art17_filing_documents_states :
    art17FilingDocuments.expected .established .established .established = .established ∧
    art17FilingDocuments.expected .established .established .negated = .negated ∧
    art17FilingDocuments.expected .established .established .undetermined = .undetermined := by decide

theorem art17_filing_documents_established_iff (filingSubmission : FactStatus) (sixDocumentCategories : FactStatus) (filingDocumentRequirement : FactStatus) :
    art17FilingDocuments.expected filingSubmission sixDocumentCategories filingDocumentRequirement = .established ↔ ((filingSubmission = .established ∧ sixDocumentCategories = .established) ∧ filingDocumentRequirement = .established) := by
  cases filingSubmission <;> cases sixDocumentCategories <;> cases filingDocumentRequirement <;> decide

theorem art17_filing_documents_negated_iff (filingSubmission : FactStatus) (sixDocumentCategories : FactStatus) (filingDocumentRequirement : FactStatus) :
    art17FilingDocuments.expected filingSubmission sixDocumentCategories filingDocumentRequirement = .negated ↔ ((filingSubmission = .established ∧ sixDocumentCategories = .established) ∧ filingDocumentRequirement = .negated) := by
  cases filingSubmission <;> cases sixDocumentCategories <;> cases filingDocumentRequirement <;> decide

theorem art17_filing_documents_gate_undetermined_witness :
    art17FilingDocuments.expected .undetermined .established .established = .undetermined ∧
    art17FilingDocuments.expected .established .undetermined .established = .undetermined ∧
    art17FilingDocuments.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_filing_documents_provision_article : art17FilingDocuments.provision.article = .ordinary 17 := by decide

theorem art17_emergency_exemption_states :
    art17EmergencyExemption.expected .established .established .established = .established ∧
    art17EmergencyExemption.expected .established .established .negated = .negated ∧
    art17EmergencyExemption.expected .established .established .undetermined = .undetermined := by decide

theorem art17_emergency_exemption_established_iff (emergencyDisasterRescue : FactStatus) (filingTimeLimitNotApplied : FactStatus) (emergencyExemptionOutcome : FactStatus) :
    art17EmergencyExemption.expected emergencyDisasterRescue filingTimeLimitNotApplied emergencyExemptionOutcome = .established ↔ ((emergencyDisasterRescue = .established ∧ filingTimeLimitNotApplied = .established) ∧ emergencyExemptionOutcome = .established) := by
  cases emergencyDisasterRescue <;> cases filingTimeLimitNotApplied <;> cases emergencyExemptionOutcome <;> decide

theorem art17_emergency_exemption_negated_iff (emergencyDisasterRescue : FactStatus) (filingTimeLimitNotApplied : FactStatus) (emergencyExemptionOutcome : FactStatus) :
    art17EmergencyExemption.expected emergencyDisasterRescue filingTimeLimitNotApplied emergencyExemptionOutcome = .negated ↔ ((emergencyDisasterRescue = .established ∧ filingTimeLimitNotApplied = .established) ∧ emergencyExemptionOutcome = .negated) := by
  cases emergencyDisasterRescue <;> cases filingTimeLimitNotApplied <;> cases emergencyExemptionOutcome <;> decide

theorem art17_emergency_exemption_gate_undetermined_witness :
    art17EmergencyExemption.expected .undetermined .established .established = .undetermined ∧
    art17EmergencyExemption.expected .established .undetermined .established = .undetermined ∧
    art17EmergencyExemption.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_emergency_exemption_provision_article : art17EmergencyExemption.provision.article = .ordinary 17 := by decide

theorem art17_one_year_limit_and_refiling_states :
    art17OneYearLimitAndRefiling.expected .established .established .established = .established ∧
    art17OneYearLimitAndRefiling.expected .established .established .negated = .negated ∧
    art17OneYearLimitAndRefiling.expected .established .established .undetermined = .undetermined := by decide

theorem art17_one_year_limit_and_refiling_established_iff (temporaryActivityWithinOneYear : FactStatus) (needsExtension : FactStatus) (refilingDuty : FactStatus) :
    art17OneYearLimitAndRefiling.expected temporaryActivityWithinOneYear needsExtension refilingDuty = .established ↔ ((temporaryActivityWithinOneYear = .established ∧ needsExtension = .established) ∧ refilingDuty = .established) := by
  cases temporaryActivityWithinOneYear <;> cases needsExtension <;> cases refilingDuty <;> decide

theorem art17_one_year_limit_and_refiling_negated_iff (temporaryActivityWithinOneYear : FactStatus) (needsExtension : FactStatus) (refilingDuty : FactStatus) :
    art17OneYearLimitAndRefiling.expected temporaryActivityWithinOneYear needsExtension refilingDuty = .negated ↔ ((temporaryActivityWithinOneYear = .established ∧ needsExtension = .established) ∧ refilingDuty = .negated) := by
  cases temporaryActivityWithinOneYear <;> cases needsExtension <;> cases refilingDuty <;> decide

theorem art17_one_year_limit_and_refiling_gate_undetermined_witness :
    art17OneYearLimitAndRefiling.expected .established .undetermined .established = .undetermined ∧
    art17OneYearLimitAndRefiling.expected .undetermined .established .established = .undetermined ∧
    art17OneYearLimitAndRefiling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_one_year_limit_and_refiling_provision_article : art17OneYearLimitAndRefiling.provision.article = .ordinary 17 := by decide

theorem art17_non_conformity_stop_notice_states :
    art17NonConformityStopNotice.expected .established .established .established = .established ∧
    art17NonConformityStopNotice.expected .established .established .negated = .negated ∧
    art17NonConformityStopNotice.expected .established .established .undetermined = .undetermined := by decide

theorem art17_non_conformity_stop_notice_established_iff (authorityFindsNonConformityWithArt5 : FactStatus) (notifyPartnerToStop : FactStatus) (stopNoticeProcedureOutcome : FactStatus) :
    art17NonConformityStopNotice.expected authorityFindsNonConformityWithArt5 notifyPartnerToStop stopNoticeProcedureOutcome = .established ↔ ((authorityFindsNonConformityWithArt5 = .established ∧ notifyPartnerToStop = .established) ∧ stopNoticeProcedureOutcome = .established) := by
  cases authorityFindsNonConformityWithArt5 <;> cases notifyPartnerToStop <;> cases stopNoticeProcedureOutcome <;> decide

theorem art17_non_conformity_stop_notice_negated_iff (authorityFindsNonConformityWithArt5 : FactStatus) (notifyPartnerToStop : FactStatus) (stopNoticeProcedureOutcome : FactStatus) :
    art17NonConformityStopNotice.expected authorityFindsNonConformityWithArt5 notifyPartnerToStop stopNoticeProcedureOutcome = .negated ↔ ((authorityFindsNonConformityWithArt5 = .established ∧ notifyPartnerToStop = .established) ∧ stopNoticeProcedureOutcome = .negated) := by
  cases authorityFindsNonConformityWithArt5 <;> cases notifyPartnerToStop <;> cases stopNoticeProcedureOutcome <;> decide

theorem art17_non_conformity_stop_notice_gate_undetermined_witness :
    art17NonConformityStopNotice.expected .undetermined .established .established = .undetermined ∧
    art17NonConformityStopNotice.expected .established .undetermined .established = .undetermined ∧
    art17NonConformityStopNotice.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_non_conformity_stop_notice_provision_article : art17NonConformityStopNotice.provision.article = .ordinary 17 := by decide

theorem art18_registered_scope_duty_states :
    art18RegisteredScopeDuty.expected .established .established .established = .established ∧
    art18RegisteredScopeDuty.expected .established .established .negated = .negated ∧
    art18RegisteredScopeDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art18_registered_scope_duty_established_iff (registeredNameAndScope : FactStatus) (activitiesWithinRegisteredRegion : FactStatus) (registeredScopeDutyOutcome : FactStatus) :
    art18RegisteredScopeDuty.expected registeredNameAndScope activitiesWithinRegisteredRegion registeredScopeDutyOutcome = .established ↔ ((registeredNameAndScope = .established ∧ activitiesWithinRegisteredRegion = .established) ∧ registeredScopeDutyOutcome = .established) := by
  cases registeredNameAndScope <;> cases activitiesWithinRegisteredRegion <;> cases registeredScopeDutyOutcome <;> decide

theorem art18_registered_scope_duty_negated_iff (registeredNameAndScope : FactStatus) (activitiesWithinRegisteredRegion : FactStatus) (registeredScopeDutyOutcome : FactStatus) :
    art18RegisteredScopeDuty.expected registeredNameAndScope activitiesWithinRegisteredRegion registeredScopeDutyOutcome = .negated ↔ ((registeredNameAndScope = .established ∧ activitiesWithinRegisteredRegion = .established) ∧ registeredScopeDutyOutcome = .negated) := by
  cases registeredNameAndScope <;> cases activitiesWithinRegisteredRegion <;> cases registeredScopeDutyOutcome <;> decide

theorem art18_registered_scope_duty_gate_undetermined_witness :
    art18RegisteredScopeDuty.expected .established .undetermined .established = .undetermined ∧
    art18RegisteredScopeDuty.expected .undetermined .established .established = .undetermined ∧
    art18RegisteredScopeDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art18_registered_scope_duty_provision_article : art18RegisteredScopeDuty.provision.article = .ordinary 18 := by decide

theorem art18_branch_prohibition_with_exception_states :
    (art18BranchProhibitionWithException.expected .established .established .established).1 = .established ∧ (art18BranchProhibitionWithException.expected .established .established .established).2 = .established ∧
    (art18BranchProhibitionWithException.expected .established .negated .established).1 = .negated ∧ (art18BranchProhibitionWithException.expected .established .negated .established).2 = .established ∧
    (art18BranchProhibitionWithException.expected .established .undetermined .established).1 = .undetermined ∧ (art18BranchProhibitionWithException.expected .established .undetermined .established).2 = .established ∧
    (art18BranchProhibitionWithException.expected .established .established .undetermined).1 = .established ∧ (art18BranchProhibitionWithException.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art18_branch_prohibition_with_exception_components_distinct :
    (art18BranchProhibitionWithException.expected .established .established .negated).1 = .established ∧ (art18BranchProhibitionWithException.expected .established .established .negated).2 = .negated := by decide

theorem art18_branch_prohibition_with_exception_gate_undetermined_witness :
    (art18BranchProhibitionWithException.expected .undetermined .established .established).1 = .undetermined ∧ (art18BranchProhibitionWithException.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art18_branch_prohibition_with_exception_provision_article : art18BranchProhibitionWithException.provision.article = .ordinary 18 := by decide

theorem art19_annual_plan_filing_states :
    art19AnnualPlanFiling.expected .established .established .established = .established ∧
    art19AnnualPlanFiling.expected .established .established .negated = .negated ∧
    art19AnnualPlanFiling.expected .established .established .undetermined = .undetermined := by decide

theorem art19_annual_plan_filing_established_iff (annualPlanBeforeDec31 : FactStatus) (consentAndTenDayFiling : FactStatus) (annualPlanFilingDutyOutcome : FactStatus) :
    art19AnnualPlanFiling.expected annualPlanBeforeDec31 consentAndTenDayFiling annualPlanFilingDutyOutcome = .established ↔ ((annualPlanBeforeDec31 = .established ∧ consentAndTenDayFiling = .established) ∧ annualPlanFilingDutyOutcome = .established) := by
  cases annualPlanBeforeDec31 <;> cases consentAndTenDayFiling <;> cases annualPlanFilingDutyOutcome <;> decide

theorem art19_annual_plan_filing_negated_iff (annualPlanBeforeDec31 : FactStatus) (consentAndTenDayFiling : FactStatus) (annualPlanFilingDutyOutcome : FactStatus) :
    art19AnnualPlanFiling.expected annualPlanBeforeDec31 consentAndTenDayFiling annualPlanFilingDutyOutcome = .negated ↔ ((annualPlanBeforeDec31 = .established ∧ consentAndTenDayFiling = .established) ∧ annualPlanFilingDutyOutcome = .negated) := by
  cases annualPlanBeforeDec31 <;> cases consentAndTenDayFiling <;> cases annualPlanFilingDutyOutcome <;> decide

theorem art19_annual_plan_filing_gate_undetermined_witness :
    art19AnnualPlanFiling.expected .undetermined .established .established = .undetermined ∧
    art19AnnualPlanFiling.expected .established .undetermined .established = .undetermined ∧
    art19AnnualPlanFiling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_annual_plan_filing_provision_article : art19AnnualPlanFiling.provision.article = .ordinary 19 := by decide

theorem art19_plan_adjustment_filing_states :
    art19PlanAdjustmentFiling.expected .established .established .established = .established ∧
    art19PlanAdjustmentFiling.expected .established .established .negated = .negated ∧
    art19PlanAdjustmentFiling.expected .established .established .undetermined = .undetermined := by decide

theorem art19_plan_adjustment_filing_established_iff (specialCircumstancesAdjustment : FactStatus) (timelyFilingOfAdjustment : FactStatus) (adjustmentFilingDutyOutcome : FactStatus) :
    art19PlanAdjustmentFiling.expected specialCircumstancesAdjustment timelyFilingOfAdjustment adjustmentFilingDutyOutcome = .established ↔ ((specialCircumstancesAdjustment = .established ∧ timelyFilingOfAdjustment = .established) ∧ adjustmentFilingDutyOutcome = .established) := by
  cases specialCircumstancesAdjustment <;> cases timelyFilingOfAdjustment <;> cases adjustmentFilingDutyOutcome <;> decide

theorem art19_plan_adjustment_filing_negated_iff (specialCircumstancesAdjustment : FactStatus) (timelyFilingOfAdjustment : FactStatus) (adjustmentFilingDutyOutcome : FactStatus) :
    art19PlanAdjustmentFiling.expected specialCircumstancesAdjustment timelyFilingOfAdjustment adjustmentFilingDutyOutcome = .negated ↔ ((specialCircumstancesAdjustment = .established ∧ timelyFilingOfAdjustment = .established) ∧ adjustmentFilingDutyOutcome = .negated) := by
  cases specialCircumstancesAdjustment <;> cases timelyFilingOfAdjustment <;> cases adjustmentFilingDutyOutcome <;> decide

theorem art19_plan_adjustment_filing_gate_undetermined_witness :
    art19PlanAdjustmentFiling.expected .undetermined .established .established = .undetermined ∧
    art19PlanAdjustmentFiling.expected .established .undetermined .established = .undetermined ∧
    art19PlanAdjustmentFiling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_plan_adjustment_filing_provision_article : art19PlanAdjustmentFiling.provision.article = .ordinary 19 := by decide

theorem art20_no_unlawful_conditions_states :
    art20NoUnlawfulConditions.expected .established .established .established = .established ∧
    art20NoUnlawfulConditions.expected .established .established .negated = .negated ∧
    art20NoUnlawfulConditions.expected .established .established .undetermined = .undetermined := by decide

theorem art20_no_unlawful_conditions_established_iff (activitiesInChina : FactStatus) (conditionsContraveningChineseLaws : FactStatus) (prohibitionBars : FactStatus) :
    art20NoUnlawfulConditions.expected activitiesInChina conditionsContraveningChineseLaws prohibitionBars = .established ↔ ((activitiesInChina = .established ∧ conditionsContraveningChineseLaws = .established) ∧ prohibitionBars = .established) := by
  cases activitiesInChina <;> cases conditionsContraveningChineseLaws <;> cases prohibitionBars <;> decide

theorem art20_no_unlawful_conditions_negated_iff (activitiesInChina : FactStatus) (conditionsContraveningChineseLaws : FactStatus) (prohibitionBars : FactStatus) :
    art20NoUnlawfulConditions.expected activitiesInChina conditionsContraveningChineseLaws prohibitionBars = .negated ↔ ((activitiesInChina = .established ∧ conditionsContraveningChineseLaws = .established) ∧ prohibitionBars = .negated) := by
  cases activitiesInChina <;> cases conditionsContraveningChineseLaws <;> cases prohibitionBars <;> decide

theorem art20_no_unlawful_conditions_gate_undetermined_witness :
    art20NoUnlawfulConditions.expected .undetermined .established .established = .undetermined ∧
    art20NoUnlawfulConditions.expected .established .undetermined .established = .undetermined ∧
    art20NoUnlawfulConditions.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art20_no_unlawful_conditions_provision_article : art20NoUnlawfulConditions.provision.article = .ordinary 20 := by decide

theorem art21_funding_sources_definition_states :
    art21FundingSourcesDefinition.expected .established .established = .established ∧
    art21FundingSourcesDefinition.expected .established .negated = .negated ∧
    art21FundingSourcesDefinition.expected .established .undetermined = .undetermined := by decide

theorem art21_funding_sources_definition_established_iff (threeStatutoryFundingCategories : FactStatus) (statutoryFundingScope : FactStatus) :
    art21FundingSourcesDefinition.expected threeStatutoryFundingCategories statutoryFundingScope = .established ↔ (threeStatutoryFundingCategories = .established ∧ statutoryFundingScope = .established) := by
  cases threeStatutoryFundingCategories <;> cases statutoryFundingScope <;> decide

theorem art21_funding_sources_definition_negated_iff (threeStatutoryFundingCategories : FactStatus) (statutoryFundingScope : FactStatus) :
    art21FundingSourcesDefinition.expected threeStatutoryFundingCategories statutoryFundingScope = .negated ↔ (threeStatutoryFundingCategories = .established ∧ statutoryFundingScope = .negated) := by
  cases threeStatutoryFundingCategories <;> cases statutoryFundingScope <;> decide

theorem art21_funding_sources_definition_gate_undetermined_witness :
    art21FundingSourcesDefinition.expected .undetermined .established = .undetermined := by decide

theorem art21_funding_sources_definition_provision_article : art21FundingSourcesDefinition.provision.article = .ordinary 21 := by decide

theorem art21_other_funds_prohibition_states :
    art21OtherFundsProhibition.expected .established .established .established = .established ∧
    art21OtherFundsProhibition.expected .established .established .negated = .negated ∧
    art21OtherFundsProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art21_other_funds_prohibition_established_iff (fundsOutsidePrecedingParagraph : FactStatus) (acquisitionOrUseProhibited : FactStatus) (prohibitionBars : FactStatus) :
    art21OtherFundsProhibition.expected fundsOutsidePrecedingParagraph acquisitionOrUseProhibited prohibitionBars = .established ↔ ((fundsOutsidePrecedingParagraph = .established ∧ acquisitionOrUseProhibited = .established) ∧ prohibitionBars = .established) := by
  cases fundsOutsidePrecedingParagraph <;> cases acquisitionOrUseProhibited <;> cases prohibitionBars <;> decide

theorem art21_other_funds_prohibition_negated_iff (fundsOutsidePrecedingParagraph : FactStatus) (acquisitionOrUseProhibited : FactStatus) (prohibitionBars : FactStatus) :
    art21OtherFundsProhibition.expected fundsOutsidePrecedingParagraph acquisitionOrUseProhibited prohibitionBars = .negated ↔ ((fundsOutsidePrecedingParagraph = .established ∧ acquisitionOrUseProhibited = .established) ∧ prohibitionBars = .negated) := by
  cases fundsOutsidePrecedingParagraph <;> cases acquisitionOrUseProhibited <;> cases prohibitionBars <;> decide

theorem art21_other_funds_prohibition_gate_undetermined_witness :
    art21OtherFundsProhibition.expected .established .undetermined .established = .undetermined ∧
    art21OtherFundsProhibition.expected .undetermined .established .established = .undetermined ∧
    art21OtherFundsProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art21_other_funds_prohibition_provision_article : art21OtherFundsProhibition.provision.article = .ordinary 21 := by decide

theorem art21_fundraising_prohibition_states :
    art21FundraisingProhibition.expected .established .established .established = .established ∧
    art21FundraisingProhibition.expected .established .established .negated = .negated ∧
    art21FundraisingProhibition.expected .established .established .undetermined = .undetermined := by decide

theorem art21_fundraising_prohibition_established_iff (ngoOrRepresentativeOffice : FactStatus) (fundraisingInChina : FactStatus) (prohibitionBars : FactStatus) :
    art21FundraisingProhibition.expected ngoOrRepresentativeOffice fundraisingInChina prohibitionBars = .established ↔ ((ngoOrRepresentativeOffice = .established ∧ fundraisingInChina = .established) ∧ prohibitionBars = .established) := by
  cases ngoOrRepresentativeOffice <;> cases fundraisingInChina <;> cases prohibitionBars <;> decide

theorem art21_fundraising_prohibition_negated_iff (ngoOrRepresentativeOffice : FactStatus) (fundraisingInChina : FactStatus) (prohibitionBars : FactStatus) :
    art21FundraisingProhibition.expected ngoOrRepresentativeOffice fundraisingInChina prohibitionBars = .negated ↔ ((ngoOrRepresentativeOffice = .established ∧ fundraisingInChina = .established) ∧ prohibitionBars = .negated) := by
  cases ngoOrRepresentativeOffice <;> cases fundraisingInChina <;> cases prohibitionBars <;> decide

theorem art21_fundraising_prohibition_gate_undetermined_witness :
    art21FundraisingProhibition.expected .established .undetermined .established = .undetermined ∧
    art21FundraisingProhibition.expected .undetermined .established .established = .undetermined ∧
    art21FundraisingProhibition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art21_fundraising_prohibition_provision_article : art21FundraisingProhibition.provision.article = .ordinary 21 := by decide

theorem art25_foreign_exchange_compliance_states :
    art25ForeignExchangeCompliance.expected .established .established .established = .established ∧
    art25ForeignExchangeCompliance.expected .established .established .negated = .negated ∧
    art25ForeignExchangeCompliance.expected .established .established .undetermined = .undetermined := by decide

theorem art25_foreign_exchange_compliance_established_iff (activitiesInChina : FactStatus) (foreignExchangeRulesCompliance : FactStatus) (foreignExchangeDutyOutcome : FactStatus) :
    art25ForeignExchangeCompliance.expected activitiesInChina foreignExchangeRulesCompliance foreignExchangeDutyOutcome = .established ↔ ((activitiesInChina = .established ∧ foreignExchangeRulesCompliance = .established) ∧ foreignExchangeDutyOutcome = .established) := by
  cases activitiesInChina <;> cases foreignExchangeRulesCompliance <;> cases foreignExchangeDutyOutcome <;> decide

theorem art25_foreign_exchange_compliance_negated_iff (activitiesInChina : FactStatus) (foreignExchangeRulesCompliance : FactStatus) (foreignExchangeDutyOutcome : FactStatus) :
    art25ForeignExchangeCompliance.expected activitiesInChina foreignExchangeRulesCompliance foreignExchangeDutyOutcome = .negated ↔ ((activitiesInChina = .established ∧ foreignExchangeRulesCompliance = .established) ∧ foreignExchangeDutyOutcome = .negated) := by
  cases activitiesInChina <;> cases foreignExchangeRulesCompliance <;> cases foreignExchangeDutyOutcome <;> decide

theorem art25_foreign_exchange_compliance_gate_undetermined_witness :
    art25ForeignExchangeCompliance.expected .undetermined .established .established = .undetermined ∧
    art25ForeignExchangeCompliance.expected .established .undetermined .established = .undetermined ∧
    art25ForeignExchangeCompliance.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art25_foreign_exchange_compliance_provision_article : art25ForeignExchangeCompliance.provision.article = .ordinary 25 := by decide

theorem art26_tax_duties_states :
    art26TaxDuties.expected .established .established .established = .established ∧
    art26TaxDuties.expected .established .established .negated = .negated ∧
    art26TaxDuties.expected .established .established .undetermined = .undetermined := by decide

theorem art26_tax_duties_established_iff (representativeOffice : FactStatus) (taxRegistrationDeclarationAndPayment : FactStatus) (taxDutyOutcome : FactStatus) :
    art26TaxDuties.expected representativeOffice taxRegistrationDeclarationAndPayment taxDutyOutcome = .established ↔ ((representativeOffice = .established ∧ taxRegistrationDeclarationAndPayment = .established) ∧ taxDutyOutcome = .established) := by
  cases representativeOffice <;> cases taxRegistrationDeclarationAndPayment <;> cases taxDutyOutcome <;> decide

theorem art26_tax_duties_negated_iff (representativeOffice : FactStatus) (taxRegistrationDeclarationAndPayment : FactStatus) (taxDutyOutcome : FactStatus) :
    art26TaxDuties.expected representativeOffice taxRegistrationDeclarationAndPayment taxDutyOutcome = .negated ↔ ((representativeOffice = .established ∧ taxRegistrationDeclarationAndPayment = .established) ∧ taxDutyOutcome = .negated) := by
  cases representativeOffice <;> cases taxRegistrationDeclarationAndPayment <;> cases taxDutyOutcome <;> decide

theorem art26_tax_duties_gate_undetermined_witness :
    art26TaxDuties.expected .undetermined .established .established = .undetermined ∧
    art26TaxDuties.expected .established .undetermined .established = .undetermined ∧
    art26TaxDuties.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art26_tax_duties_provision_article : art26TaxDuties.provision.article = .ordinary 26 := by decide

theorem art27_staff_employment_filing_states :
    art27StaffEmploymentFiling.expected .established .established .established = .established ∧
    art27StaffEmploymentFiling.expected .established .established .negated = .negated ∧
    art27StaffEmploymentFiling.expected .established .established .undetermined = .undetermined := by decide

theorem art27_staff_employment_filing_established_iff (employsStaffInChina : FactStatus) (compliesWithLawsAndReportsStaffInfo : FactStatus) (staffFilingDutyOutcome : FactStatus) :
    art27StaffEmploymentFiling.expected employsStaffInChina compliesWithLawsAndReportsStaffInfo staffFilingDutyOutcome = .established ↔ ((employsStaffInChina = .established ∧ compliesWithLawsAndReportsStaffInfo = .established) ∧ staffFilingDutyOutcome = .established) := by
  cases employsStaffInChina <;> cases compliesWithLawsAndReportsStaffInfo <;> cases staffFilingDutyOutcome <;> decide

theorem art27_staff_employment_filing_negated_iff (employsStaffInChina : FactStatus) (compliesWithLawsAndReportsStaffInfo : FactStatus) (staffFilingDutyOutcome : FactStatus) :
    art27StaffEmploymentFiling.expected employsStaffInChina compliesWithLawsAndReportsStaffInfo staffFilingDutyOutcome = .negated ↔ ((employsStaffInChina = .established ∧ compliesWithLawsAndReportsStaffInfo = .established) ∧ staffFilingDutyOutcome = .negated) := by
  cases employsStaffInChina <;> cases compliesWithLawsAndReportsStaffInfo <;> cases staffFilingDutyOutcome <;> decide

theorem art27_staff_employment_filing_gate_undetermined_witness :
    art27StaffEmploymentFiling.expected .established .undetermined .established = .undetermined ∧
    art27StaffEmploymentFiling.expected .undetermined .established .established = .undetermined ∧
    art27StaffEmploymentFiling.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art27_staff_employment_filing_provision_article : art27StaffEmploymentFiling.provision.article = .ordinary 27 := by decide

theorem art28_membership_prohibition_with_exception_states :
    (art28MembershipProhibitionWithException.expected .established .established .established .established).1 = .established ∧ (art28MembershipProhibitionWithException.expected .established .established .established .established).2 = .established ∧
    (art28MembershipProhibitionWithException.expected .established .established .negated .established).1 = .negated ∧ (art28MembershipProhibitionWithException.expected .established .established .negated .established).2 = .established ∧
    (art28MembershipProhibitionWithException.expected .established .established .undetermined .established).1 = .undetermined ∧ (art28MembershipProhibitionWithException.expected .established .established .undetermined .established).2 = .established ∧
    (art28MembershipProhibitionWithException.expected .established .established .established .undetermined).1 = .established ∧ (art28MembershipProhibitionWithException.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art28_membership_prohibition_with_exception_components_distinct :
    (art28MembershipProhibitionWithException.expected .established .established .established .negated).1 = .established ∧ (art28MembershipProhibitionWithException.expected .established .established .established .negated).2 = .negated := by decide

theorem art28_membership_prohibition_with_exception_gate_undetermined_witness :
    (art28MembershipProhibitionWithException.expected .established .undetermined .established .established).1 = .undetermined ∧ (art28MembershipProhibitionWithException.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art28MembershipProhibitionWithException.expected .undetermined .established .established .established).1 = .undetermined ∧ (art28MembershipProhibitionWithException.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art28MembershipProhibitionWithException.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art28MembershipProhibitionWithException.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art28_membership_prohibition_with_exception_provision_article : art28MembershipProhibitionWithException.provision.article = .ordinary 28 := by decide

theorem art29_chief_representative_states :
    art29ChiefRepresentative.expected .established .established .established = .established ∧
    art29ChiefRepresentative.expected .established .established .negated = .negated ∧
    art29ChiefRepresentative.expected .established .established .undetermined = .undetermined := by decide

theorem art29_chief_representative_established_iff (representativeOffice : FactStatus) (oneChiefRepresentativeRequired : FactStatus) (chiefRepresentativeDutyOutcome : FactStatus) :
    art29ChiefRepresentative.expected representativeOffice oneChiefRepresentativeRequired chiefRepresentativeDutyOutcome = .established ↔ ((representativeOffice = .established ∧ oneChiefRepresentativeRequired = .established) ∧ chiefRepresentativeDutyOutcome = .established) := by
  cases representativeOffice <;> cases oneChiefRepresentativeRequired <;> cases chiefRepresentativeDutyOutcome <;> decide

theorem art29_chief_representative_negated_iff (representativeOffice : FactStatus) (oneChiefRepresentativeRequired : FactStatus) (chiefRepresentativeDutyOutcome : FactStatus) :
    art29ChiefRepresentative.expected representativeOffice oneChiefRepresentativeRequired chiefRepresentativeDutyOutcome = .negated ↔ ((representativeOffice = .established ∧ oneChiefRepresentativeRequired = .established) ∧ chiefRepresentativeDutyOutcome = .negated) := by
  cases representativeOffice <;> cases oneChiefRepresentativeRequired <;> cases chiefRepresentativeDutyOutcome <;> decide

theorem art29_chief_representative_gate_undetermined_witness :
    art29ChiefRepresentative.expected .established .undetermined .established = .undetermined ∧
    art29ChiefRepresentative.expected .undetermined .established .established = .undetermined ∧
    art29ChiefRepresentative.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_chief_representative_provision_article : art29ChiefRepresentative.provision.article = .ordinary 29 := by decide

theorem art29_representative_permission_states :
    art29RepresentativePermission.expected .established .established .established = .established ∧
    art29RepresentativePermission.expected .established .established .negated = .negated ∧
    art29RepresentativePermission.expected .established .established .undetermined = .undetermined := by decide

theorem art29_representative_permission_established_iff (businessNeeds : FactStatus) (oneToThreeRepresentativesPermitted : FactStatus) (representativePermissionOutcome : FactStatus) :
    art29RepresentativePermission.expected businessNeeds oneToThreeRepresentativesPermitted representativePermissionOutcome = .established ↔ ((businessNeeds = .established ∧ oneToThreeRepresentativesPermitted = .established) ∧ representativePermissionOutcome = .established) := by
  cases businessNeeds <;> cases oneToThreeRepresentativesPermitted <;> cases representativePermissionOutcome <;> decide

theorem art29_representative_permission_negated_iff (businessNeeds : FactStatus) (oneToThreeRepresentativesPermitted : FactStatus) (representativePermissionOutcome : FactStatus) :
    art29RepresentativePermission.expected businessNeeds oneToThreeRepresentativesPermitted representativePermissionOutcome = .negated ↔ ((businessNeeds = .established ∧ oneToThreeRepresentativesPermitted = .established) ∧ representativePermissionOutcome = .negated) := by
  cases businessNeeds <;> cases oneToThreeRepresentativesPermitted <;> cases representativePermissionOutcome <;> decide

theorem art29_representative_permission_gate_undetermined_witness :
    art29RepresentativePermission.expected .undetermined .established .established = .undetermined ∧
    art29RepresentativePermission.expected .established .undetermined .established = .undetermined ∧
    art29RepresentativePermission.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_representative_permission_provision_article : art29RepresentativePermission.provision.article = .ordinary 29 := by decide

theorem art29_disqualification_grounds_states :
    art29DisqualificationGrounds.expected .established .established .established = .established ∧
    art29DisqualificationGrounds.expected .established .established .negated = .negated ∧
    art29DisqualificationGrounds.expected .established .established .undetermined = .undetermined := by decide

theorem art29_disqualification_grounds_established_iff (statutoryDisqualifyingCircumstances : FactStatus) (mayNotServeAsChiefRepresentative : FactStatus) (disqualificationOutcome : FactStatus) :
    art29DisqualificationGrounds.expected statutoryDisqualifyingCircumstances mayNotServeAsChiefRepresentative disqualificationOutcome = .established ↔ ((statutoryDisqualifyingCircumstances = .established ∧ mayNotServeAsChiefRepresentative = .established) ∧ disqualificationOutcome = .established) := by
  cases statutoryDisqualifyingCircumstances <;> cases mayNotServeAsChiefRepresentative <;> cases disqualificationOutcome <;> decide

theorem art29_disqualification_grounds_negated_iff (statutoryDisqualifyingCircumstances : FactStatus) (mayNotServeAsChiefRepresentative : FactStatus) (disqualificationOutcome : FactStatus) :
    art29DisqualificationGrounds.expected statutoryDisqualifyingCircumstances mayNotServeAsChiefRepresentative disqualificationOutcome = .negated ↔ ((statutoryDisqualifyingCircumstances = .established ∧ mayNotServeAsChiefRepresentative = .established) ∧ disqualificationOutcome = .negated) := by
  cases statutoryDisqualifyingCircumstances <;> cases mayNotServeAsChiefRepresentative <;> cases disqualificationOutcome <;> decide

theorem art29_disqualification_grounds_gate_undetermined_witness :
    art29DisqualificationGrounds.expected .established .undetermined .established = .undetermined ∧
    art29DisqualificationGrounds.expected .undetermined .established .established = .undetermined ∧
    art29DisqualificationGrounds.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art29_disqualification_grounds_provision_article : art29DisqualificationGrounds.provision.article = .ordinary 29 := by decide

theorem art30_filed_name_duty_states :
    art30FiledNameDuty.expected .established .established .established = .established ∧
    art30FiledNameDuty.expected .established .established .negated = .negated ∧
    art30FiledNameDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art30_filed_name_duty_established_iff (temporaryActivityNgo : FactStatus) (usesFiledName : FactStatus) (filedNameDutyOutcome : FactStatus) :
    art30FiledNameDuty.expected temporaryActivityNgo usesFiledName filedNameDutyOutcome = .established ↔ ((temporaryActivityNgo = .established ∧ usesFiledName = .established) ∧ filedNameDutyOutcome = .established) := by
  cases temporaryActivityNgo <;> cases usesFiledName <;> cases filedNameDutyOutcome <;> decide

theorem art30_filed_name_duty_negated_iff (temporaryActivityNgo : FactStatus) (usesFiledName : FactStatus) (filedNameDutyOutcome : FactStatus) :
    art30FiledNameDuty.expected temporaryActivityNgo usesFiledName filedNameDutyOutcome = .negated ↔ ((temporaryActivityNgo = .established ∧ usesFiledName = .established) ∧ filedNameDutyOutcome = .negated) := by
  cases temporaryActivityNgo <;> cases usesFiledName <;> cases filedNameDutyOutcome <;> decide

theorem art30_filed_name_duty_gate_undetermined_witness :
    art30FiledNameDuty.expected .undetermined .established .established = .undetermined ∧
    art30FiledNameDuty.expected .established .undetermined .established = .undetermined ∧
    art30FiledNameDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_filed_name_duty_provision_article : art30FiledNameDuty.provision.article = .ordinary 30 := by decide

theorem art30_post_activity_report_states :
    art30PostActivityReport.expected .established .established .established = .established ∧
    art30PostActivityReport.expected .established .established .negated = .negated ∧
    art30PostActivityReport.expected .established .established .undetermined = .undetermined := by decide

theorem art30_post_activity_report_established_iff (withinThirtyDaysAfterActivity : FactStatus) (writtenReportOnActivityAndFunds : FactStatus) (postActivityReportDutyOutcome : FactStatus) :
    art30PostActivityReport.expected withinThirtyDaysAfterActivity writtenReportOnActivityAndFunds postActivityReportDutyOutcome = .established ↔ ((withinThirtyDaysAfterActivity = .established ∧ writtenReportOnActivityAndFunds = .established) ∧ postActivityReportDutyOutcome = .established) := by
  cases withinThirtyDaysAfterActivity <;> cases writtenReportOnActivityAndFunds <;> cases postActivityReportDutyOutcome <;> decide

theorem art30_post_activity_report_negated_iff (withinThirtyDaysAfterActivity : FactStatus) (writtenReportOnActivityAndFunds : FactStatus) (postActivityReportDutyOutcome : FactStatus) :
    art30PostActivityReport.expected withinThirtyDaysAfterActivity writtenReportOnActivityAndFunds postActivityReportDutyOutcome = .negated ↔ ((withinThirtyDaysAfterActivity = .established ∧ writtenReportOnActivityAndFunds = .established) ∧ postActivityReportDutyOutcome = .negated) := by
  cases withinThirtyDaysAfterActivity <;> cases writtenReportOnActivityAndFunds <;> cases postActivityReportDutyOutcome <;> decide

theorem art30_post_activity_report_gate_undetermined_witness :
    art30PostActivityReport.expected .undetermined .established .established = .undetermined ∧
    art30PostActivityReport.expected .established .undetermined .established = .undetermined ∧
    art30PostActivityReport.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_post_activity_report_provision_article : art30PostActivityReport.provision.article = .ordinary 30 := by decide

end CnLaw.Semantics.Social.ForeignNgo.RegistrationAndActivityNorms
