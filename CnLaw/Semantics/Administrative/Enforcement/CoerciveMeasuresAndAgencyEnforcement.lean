import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政强制法》第26—36、38—42、44—50条 · 行政强制措施实施程序后续与行政机关强制执行程序
2011-06-30 第十一届全国人民代表大会常务委员会第二十一次会议通过，2012-01-01 施行，共 7 章 71 条，施行以来未修正。
版别键取施行日 2012-01-01，与同目录既有 ExecutionLimits 等模块的 inEdition 绑定一致；
corpus/national/cn_04_057/source.json（edition 2011-06-30、effective 2012-01-01、
kind consolidated_edition、mirror_commit 8cfb75cf）及 reports/national_300_skeleton_index.json 一致；
本区间无条号位移，旧版条号陷阱已排除。
官方法条全文（国家法律法规数据库 flk.npc.gov.cn 现行有效文本、中国人大网公布文本）与仓库固定镜像
CnLawNational.N.Administrative.S057（122 款规范节点／156 条霍菲尔德规范，i_46—i_88 对应 s_26—s_50，
47 条目标逐字引文）及 corpus/national/cn_04_057/articles 逐条语料三方双向核对；
source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Enforcement，覆盖第26—36、38—42、44—50条共23条：
查封扣押财物保管与第三人保管、查清事实与处理决定、解除查封扣押、冻结实施主体与数额、冻结程序与金融机构义务、
冻结决定书与期限、解除冻结、行政机关强制执行权、催告、陈述申辩、送达、中止与终结执行、执行回转、执行协议、
违法建筑强制拆除、加处罚款或者滞纳金、加处超三十日后的强制执行、划拨、拍卖、款项归属、代履行。
同法既有登记分片覆盖第37、43、51、61条；第37、43条已登记故从本专题剔除，第51条为同目录既有登记条款、
第61条及第52—71条在审或既有专题均不在本区间；在审专题仅主张第1—17条（#4103）、第25条（#2653）、
第18/24条（#2649）与第52—60、62—71条（#4160），本区间零重叠。

镜像引文 i_50#1、i_60#1、i_70#1、i_72#1 止于引导句冒号，i_57#2 与 i_64#1 为镜像拼合的列举项，
其列举项文字在逐条语料、externalFacts 与双语映射披露，不虚构镜像不存在的引文字句，
也不把列举项建成有限枚举。
第26、28、31、32、33、38、39、41、42、46、47、49条的二分量或嵌套二分量输出逐分量锁死；
禁止规范以被禁止事实成立为触发作恒等映射、不以 .not 倒置；第32条第1款「法律另有规定的除外」、
第39条第2款中止情形未消失与第41条不能恢复原状或者退还财物以明确否定作必要条件（本专题 .not 用法），
法定例外、但书与择一授权作独立门控或独立分量、不否定一般规则。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 强克莱尼三值表达：合取由 negated
主导、析取由 established 主导，未核实事实保持 undetermined。「可以」裁量授权与「应当」羁束义务
分列；禁止与排除性定义不以取反倒置含义，排除以失败关闭门控表达；法定例外与但书作独立门控、不否定一般规则；
授权、批准、受理与必要条作失败关闭门控，必要条未获确证（未定或明确否定）时返回未定、不越级；
开放列举与兜底由外部事实核定，不臆断穷尽；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
场所与客体清单、法定情形与列举项、机关清单、决定书与催告书载明事项、公共利益与补救措施、违法建筑与限期、
加处标准与上限、款项去向与截留形式、代履行法定条件与后果等开放列举、开放概念与转致内容
均由外部核定；期限数值、金额与倍数经外部核定并衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，本模块不硬编码
天数、月数、年数、金额、比例或周期，不以裸 Nat 表达日期；按反假阴性门禁语法以具体理由透明豁免，
声明体与防御措辞一律不改，豁免在预检输出中以 WAIVED 呈递独立审查者核验。

信源状态：官方现行全文 + 仓库固定镜像 CnLawNational.N.Administrative.S057 +
corpus/national/cn_04_057/articles 逐条语料三方双向逐字核定；法大大睿契法律检索工具在本轮
运行前探测未检出可用连接，故未使用；gov.cn/npc.gov.cn 旧公报链跳转首页时回退固定镜像与逐条
语料并在此披露；未使用任何案号识别工具认定案号真实性；仅引法定原文，未复制受版权保护的释义或评注。
-/

namespace CnLaw.Semantics.Administrative.Enforcement.CoerciveMeasuresAndAgencyEnforcement
open CnLaw CnLaw.Organization

/-- 对查封、扣押的场所、设施或者财物，行政机关应当妥善保管，不得使用或者损毁；造成损失的，应当承担赔偿责任 -/
@[legal_model] def art26CustodyDutyAndCompensation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 26) "1"
       "对查封、扣押的场所、设施或者财物，行政机关应当妥善保管，不得使用或者损毁；造成损失的，应当承担赔偿责任。"
     methods := [.literal, .systematic]
     conclusion := "对查封、扣押的场所、设施或者财物，行政机关应当妥善保管，不得使用或者损毁；造成损失的，应当承担赔偿责任"
     scopeNote := "「对查封、扣押的场所、设施或者财物，行政机关应当妥善保管，不得使用或者损毁；造成损失的，应当承担赔偿责任」按二分量逐分量锁死：查封扣押财物保管情形门控独立触发妥善保管与不得使用或者损毁的羁束义务，同一情形与造成损失两项合取作失败关闭门控独立触发赔偿责任。禁止以被禁止事实成立为触发作恒等映射、不以 .not 倒置；场所、设施或者财物清单为开放列举由外部核定，损失认定与赔偿范围为外部核定与转致，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对查封、扣押的场所、设施或者财物", "行政机关应当妥善保管", "不得使用或者损毁", "造成损失的", "应当承担赔偿责任"] },
   fun seizedOrDetainedPropertyCustodyCase causedLoss properCustodyNoUseOrDamageBindingDuty compensationLiability => (if seizedOrDetainedPropertyCustodyCase = .established then properCustodyNoUseOrDamageBindingDuty else .undetermined, if (seizedOrDetainedPropertyCustodyCase).and (causedLoss) = .established then compensationLiability else .undetermined)⟩

/-- 对查封的场所、设施或者财物，行政机关可以委托第三人保管 -/
@[legal_model] def art26ThirdPartyCustodyEntrustment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 26) "2"
       "对查封的场所、设施或者财物，行政机关可以委托第三人保管"
     methods := [.literal, .systematic]
     conclusion := "对查封的场所、设施或者财物，行政机关可以委托第三人保管"
     scopeNote := "「对查封的场所、设施或者财物，行政机关可以委托第三人保管」为裁量授权，以查封财物保管情形作失败关闭门控；授权不编码为羁束义务，第三人资格与委托范围为开放概念由外部核定，不外推为保管责任转移。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对查封的场所、设施或者财物", "行政机关可以委托第三人保管"] },
   fun seizedPropertyCustodyCase mayEntrustThirdPartyCustody => if seizedPropertyCustodyCase = .established then mayEntrustThirdPartyCustody else .undetermined⟩

/-- 第三人不得损毁或者擅自转移、处置 -/
@[legal_model] def art26ThirdPartyDamageProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 26) "2"
       "第三人不得损毁或者擅自转移、处置。"
     methods := [.literal, .systematic]
     conclusion := "第三人不得损毁或者擅自转移、处置"
     scopeNote := "「第三人不得损毁或者擅自转移、处置」为禁止规范，以第三人保管情形作失败关闭门控，以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；损毁与擅自转移、处置作 established 主导择一由外部核定，不臆断互斥或穷尽，不外推为处罚后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["第三人", "不得损毁", "擅自转移、处置"] },
   fun thirdPartyCustodyCase thirdPartyDamageOrUnauthorisedTransferOrDisposal => if thirdPartyCustodyCase = .established then thirdPartyDamageOrUnauthorisedTransferOrDisposal else .undetermined⟩

/-- 因第三人的原因造成的损失，行政机关先行赔付后，有权向第三人追偿 -/
@[legal_model] def art26PriorCompensationAndRecourse : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 26) "2"
       "因第三人的原因造成的损失，行政机关先行赔付后，有权向第三人追偿。"
     methods := [.literal, .systematic]
     conclusion := "因第三人的原因造成的损失，行政机关先行赔付后，有权向第三人追偿"
     scopeNote := "「因第三人的原因造成的损失，行政机关先行赔付后，有权向第三人追偿」按二分量逐分量锁死：因第三人原因造成损失门控独立触发行政机关先行赔付，同一情形与先行赔付两项合取作失败关闭门控独立触发向第三人追偿的权利；追偿权为权利性规范不编码为羁束义务，先行赔付与追偿顺位不倒置，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["因第三人的原因造成的损失", "行政机关先行赔付后", "有权向第三人追偿"] },
   fun lossCausedByThirdParty agencyPriorCompensation rightOfRecourseAgainstThirdParty => (if lossCausedByThirdParty = .established then agencyPriorCompensation else .undetermined, if (lossCausedByThirdParty).and (agencyPriorCompensation) = .established then rightOfRecourseAgainstThirdParty else .undetermined)⟩

/-- 因查封、扣押发生的保管费用由行政机关承担 -/
@[legal_model] def art26CustodyCostBearing : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 26) "3"
       "因查封、扣押发生的保管费用由行政机关承担。"
     methods := [.literal, .systematic]
     conclusion := "因查封、扣押发生的保管费用由行政机关承担"
     scopeNote := "「因查封、扣押发生的保管费用由行政机关承担」以因查封扣押发生保管费用作失败关闭门控，触发由行政机关承担的羁束性费用归属规范；费用数额与项目为开放概念由外部核定，不折算具体金额，不外推为第三人或当事人承担。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["因查封、扣押发生的保管费用", "由行政机关承担"] },
   fun custodyCostIncurredBySeizureOrDetention custodyCostBorneByAgency => if custodyCostIncurredBySeizureOrDetention = .established then custodyCostBorneByAgency else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 行政机关采取查封、扣押措施后，应当及时查清事实，在本法第二十五条规定的期限内作出处理决定 -/
@[legal_model] def art27TimelyFactFindingAndDisposition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 27) "1"
       "行政机关采取查封、扣押措施后，应当及时查清事实，在本法第二十五条规定的期限内作出处理决定。"
     methods := [.literal, .systematic]
     conclusion := "行政机关采取查封、扣押措施后，应当及时查清事实，在本法第二十五条规定的期限内作出处理决定"
     scopeNote := "「行政机关采取查封、扣押措施后，应当及时查清事实，在本法第二十五条规定的期限内作出处理决定」以采取查封、扣押措施后作失败关闭门控，触发及时查清事实与在法定限期内作出处理决定两项并列羁束义务；第二十五条期限与「及时」为转致与开放概念由外部核定，不外推为超期后果或财物归属。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关采取查封、扣押措施后", "应当及时查清事实", "在本法第二十五条规定的期限内作出处理决定"] },
   fun seizureOrDetentionTaken timelyFactFindingAndDispositionWithinStatutoryPeriod => if seizureOrDetentionTaken = .established then timelyFactFindingAndDispositionWithinStatutoryPeriod else .undetermined⟩

/-- 对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定 -/
@[legal_model] def art27ConfiscationOfIllegalProperty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 27) "1"
       "对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定。"
     methods := [.literal, .systematic]
     conclusion := "对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定"
     scopeNote := "第27条后段第一类处理分支「对违法事实清楚，依法应当没收的非法财物予以没收」以违法事实清楚且依法应当没收作失败关闭门控，独立触发没收非法财物的羁束性处理规范；与依法销毁、解除查封扣押两分支按要件分列、不互推，违法事实清楚与依法应当没收为开放概念与转致由外部核定，不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对违法事实清楚，依法应当没收的非法财物予以没收"] },
   fun illegalFactsClearAndConfiscationDue confiscationOfIllegalProperty => if illegalFactsClearAndConfiscationDue = .established then confiscationOfIllegalProperty else .undetermined⟩

/-- 对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定 -/
@[legal_model] def art27LawfulDestruction : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 27) "1"
       "对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定。"
     methods := [.literal, .systematic]
     conclusion := "对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定"
     scopeNote := "第27条后段第二类处理分支「法律、行政法规规定应当销毁的，依法销毁」以法律、行政法规规定应当销毁作失败关闭门控，独立触发依法销毁的羁束性处理规范；与没收非法财物、解除查封扣押两分支按要件分列、不互推，法律行政法规规定为转致由外部核定，不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律、行政法规规定应当销毁的，依法销毁"] },
   fun destructionPrescribedByLawOrRegulation lawfulDestruction => if destructionPrescribedByLawOrRegulation = .established then lawfulDestruction else .undetermined⟩

/-- 对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定 -/
@[legal_model] def art27ReleaseDecisionBranch : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 27) "1"
       "对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定。"
     methods := [.literal, .systematic]
     conclusion := "对违法事实清楚，依法应当没收的非法财物予以没收；法律、行政法规规定应当销毁的，依法销毁；应当解除查封、扣押的，作出解除查封、扣押的决定"
     scopeNote := "第27条后段第三类处理分支「应当解除查封、扣押的，作出解除查封、扣押的决定」以应当解除查封扣押作失败关闭门控，独立触发作出解除查封扣押决定的羁束性处理规范；与没收非法财物、依法销毁两分支按要件分列、不互推，应当解除的认定为开放概念由外部核定，不建有限枚举。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["应当解除查封、扣押的，作出解除查封、扣押的决定"] },
   fun releaseOfSeizureOrDetentionDue decisionToReleaseSeizureOrDetention => if releaseOfSeizureOrDetentionDue = .established then decisionToReleaseSeizureOrDetention else .undetermined⟩

/-- 有下列情形之一的，行政机关应当及时作出解除查封、扣押决定 -/
@[legal_model] def art28ReleaseDecisionOnEnumeratedGround : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 28) "1"
       "有下列情形之一的，行政机关应当及时作出解除查封、扣押决定："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，行政机关应当及时作出解除查封、扣押决定"
     scopeNote := "「有下列情形之一的，行政机关应当及时作出解除查封、扣押决定」以法定解除情形之一成立作失败关闭门控，触发及时作出解除查封、扣押决定的羁束义务；镜像引文止于引导句冒号，法定情形清单在逐条语料与 externalFacts 披露、不虚构，作开放列举由外部核定、不建有限枚举，「及时」为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有下列情形之一的", "行政机关应当及时作出解除查封、扣押决定", "第28条第1款五项情形见逐条语料，镜像引文止于引导句"] },
   fun statutoryReleaseGroundEstablished timelyDecisionToReleaseSeizureOrDetention => if statutoryReleaseGroundEstablished = .established then timelyDecisionToReleaseSeizureOrDetention else .undetermined⟩

/-- 解除查封、扣押应当立即退还财物；已将鲜活物品或者其他不易保管的财物拍卖或者变卖的，退还拍卖或者变卖所得款项 -/
@[legal_model] def art28ImmediateReturnAndProceeds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 28) "2"
       "解除查封、扣押应当立即退还财物；已将鲜活物品或者其他不易保管的财物拍卖或者变卖的，退还拍卖或者变卖所得款项。"
     methods := [.literal, .systematic]
     conclusion := "解除查封、扣押应当立即退还财物；已将鲜活物品或者其他不易保管的财物拍卖或者变卖的，退还拍卖或者变卖所得款项"
     scopeNote := "「解除查封、扣押应当立即退还财物；已将鲜活物品或者其他不易保管的财物拍卖或者变卖的，退还拍卖或者变卖所得款项」按二分量逐分量锁死：解除查封扣押门控独立触发立即退还财物的羁束义务，同一情形与鲜活物品或者其他不易保管财物已拍卖或变卖两项合取作失败关闭门控独立触发退还拍卖或变卖所得款项；鲜活物品与不易保管财物为开放列举由外部核定，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["解除查封、扣押应当立即退还财物", "已将鲜活物品或者其他不易保管的财物拍卖或者变卖的", "退还拍卖或者变卖所得款项"] },
   fun releaseOfSeizureOrDetentionDecided perishableOrHardToKeepPropertyAuctionedOrSold immediateReturnOfProperty returnOfAuctionOrSaleProceeds => (if releaseOfSeizureOrDetentionDecided = .established then immediateReturnOfProperty else .undetermined, if (releaseOfSeizureOrDetentionDecided).and (perishableOrHardToKeepPropertyAuctionedOrSold) = .established then returnOfAuctionOrSaleProceeds else .undetermined)⟩

/-- 变卖价格明显低于市场价格，给当事人造成损失的，应当给予补偿 -/
@[legal_model] def art28LowSalePriceCompensation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 28) "2"
       "变卖价格明显低于市场价格，给当事人造成损失的，应当给予补偿。"
     methods := [.literal, .systematic]
     conclusion := "变卖价格明显低于市场价格，给当事人造成损失的，应当给予补偿"
     scopeNote := "「变卖价格明显低于市场价格，给当事人造成损失的，应当给予补偿」以变卖价格明显低于市场价格与给当事人造成损失两项合取作失败关闭门控，触发给予补偿的羁束义务；明显低于与市场价格为开放概念由外部核定，补偿范围与标准为转致由外部核定，不折算具体金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["变卖价格明显低于市场价格", "给当事人造成损失的", "应当给予补偿"] },
   fun salePriceClearlyBelowMarketPrice lossToParty dutyToCompensate => if (salePriceClearlyBelowMarketPrice).and (lossToParty) = .established then dutyToCompensate else .undetermined⟩

/-- 冻结存款、汇款应当由法律规定的行政机关实施 -/
@[legal_model] def art29FreezeByStatutoryAgency : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 29) "1"
       "冻结存款、汇款应当由法律规定的行政机关实施"
     methods := [.literal, .systematic]
     conclusion := "冻结存款、汇款应当由法律规定的行政机关实施"
     scopeNote := "「冻结存款、汇款应当由法律规定的行政机关实施」以冻结存款、汇款作失败关闭门控，触发由法律规定的行政机关实施的羁束性主体规范；法律规定的行政机关为转致与开放概念由外部核定，不臆造具体机关清单，不外推为授权其他组织。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["冻结存款、汇款", "应当由法律规定的行政机关实施"] },
   fun freezeOfDepositsOrRemittances implementedByAgencyPrescribedByLaw => if freezeOfDepositsOrRemittances = .established then implementedByAgencyPrescribedByLaw else .undetermined⟩

/-- 不得委托给其他行政机关或者组织 -/
@[legal_model] def art29NoDelegationAndNoOtherFreeze : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 29) "1"
       "不得委托给其他行政机关或者组织"
     methods := [.literal, .systematic]
     conclusion := "不得委托给其他行政机关或者组织"
     scopeNote := "第29条第1款两项禁止分列并按二分量逐分量锁死：「不得委托给其他行政机关或者组织」与「其他任何行政机关或者组织不得冻结存款、汇款」各自以冻结权主体情形作失败关闭门控，均以被禁止事实成立为触发作恒等映射、不以 .not 倒置；两项按委托与自行冻结分列、不互推，其他行政机关或者组织为开放列举由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["不得委托给其他行政机关或者组织", "其他任何行政机关或者组织不得冻结存款、汇款"] },
   fun freezeAuthorityOfStatutoryAgency noDelegationToOtherAgencyOrOrganisation noFreezeByAnyOtherAgencyOrOrganisation => (if freezeAuthorityOfStatutoryAgency = .established then noDelegationToOtherAgencyOrOrganisation else .undetermined, if freezeAuthorityOfStatutoryAgency = .established then noFreezeByAnyOtherAgencyOrOrganisation else .undetermined)⟩

/-- 冻结存款、汇款的数额应当与违法行为涉及的金额相当 -/
@[legal_model] def art29AmountProportionality : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 29) "2"
       "冻结存款、汇款的数额应当与违法行为涉及的金额相当"
     methods := [.literal, .systematic]
     conclusion := "冻结存款、汇款的数额应当与违法行为涉及的金额相当"
     scopeNote := "「冻结存款、汇款的数额应当与违法行为涉及的金额相当」以决定冻结存款、汇款作失败关闭门控，触发数额与违法行为涉及金额相当的羁束性比例规范；相当为开放概念、违法行为涉及金额为金额数值，均由外部核定，不折算具体金额或比例，不以裸 Nat 表达金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["冻结存款、汇款的数额", "应当与违法行为涉及的金额相当"] },
   fun freezeOfDepositsOrRemittancesDecided amountCommensurateWithAmountInvolvedInViolation => if freezeOfDepositsOrRemittancesDecided = .established then amountCommensurateWithAmountInvolvedInViolation else .undetermined⟩

/-- 已被其他国家机关依法冻结的，不得重复冻结 -/
@[legal_model] def art29NoRepeatedFreeze : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 29) "2"
       "已被其他国家机关依法冻结的，不得重复冻结。"
     methods := [.literal, .systematic]
     conclusion := "已被其他国家机关依法冻结的，不得重复冻结"
     scopeNote := "「已被其他国家机关依法冻结的，不得重复冻结」为禁止规范，以已被其他国家机关依法冻结作失败关闭门控，以被禁止事实成立为触发作恒等映射、不以 .not 倒置；其他国家机关与依法冻结为转致与开放概念由外部核定，不外推为解除在先冻结。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["已被其他国家机关依法冻结的", "不得重复冻结"] },
   fun alreadyLawfullyFrozenByOtherStateOrgan noRepeatedFreezeProhibition => if alreadyLawfullyFrozenByOtherStateOrgan = .established then noRepeatedFreezeProhibition else .undetermined⟩

/-- 行政机关依照法律规定决定实施冻结存款、汇款的，应当履行本法第十八条第一项、第二项、第三项、第七项规定的程序，并向金融机构交付冻结通知书 -/
@[legal_model] def art30FreezeProcedureAndNotice : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 30) "1"
       "行政机关依照法律规定决定实施冻结存款、汇款的，应当履行本法第十八条第一项、第二项、第三项、第七项规定的程序，并向金融机构交付冻结通知书。"
     methods := [.literal, .systematic]
     conclusion := "行政机关依照法律规定决定实施冻结存款、汇款的，应当履行本法第十八条第一项、第二项、第三项、第七项规定的程序，并向金融机构交付冻结通知书"
     scopeNote := "「行政机关依照法律规定决定实施冻结存款、汇款的，应当履行本法第十八条第一项、第二项、第三项、第七项规定的程序，并向金融机构交付冻结通知书」以依照法律规定决定实施冻结与履行第18条所列程序两项合取作失败关闭门控，触发向金融机构交付冻结通知书的羁束性程序义务；第18条所列四项程序为转致由外部核定，不建有限枚举，不臆造程序内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关依照法律规定决定实施冻结存款、汇款的", "应当履行本法第十八条第一项、第二项、第三项、第七项规定的程序", "并向金融机构交付冻结通知书"] },
   fun freezeDecidedAccordingToLaw proceduresOfArticle18ItemsObserved freezeNoticeDeliveredToFinancialInstitution => if (freezeDecidedAccordingToLaw).and (proceduresOfArticle18ItemsObserved) = .established then freezeNoticeDeliveredToFinancialInstitution else .undetermined⟩

/-- 金融机构接到行政机关依法作出的冻结通知书后，应当立即予以冻结，不得拖延，不得在冻结前向当事人泄露信息 -/
@[legal_model] def art30FinancialInstitutionImmediateFreezeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 30) "2"
       "金融机构接到行政机关依法作出的冻结通知书后，应当立即予以冻结，不得拖延，不得在冻结前向当事人泄露信息。"
     methods := [.literal, .systematic]
     conclusion := "金融机构接到行政机关依法作出的冻结通知书后，应当立即予以冻结，不得拖延，不得在冻结前向当事人泄露信息"
     scopeNote := "「金融机构接到行政机关依法作出的冻结通知书后，应当立即予以冻结，不得拖延，不得在冻结前向当事人泄露信息」以接到依法作出的冻结通知书作失败关闭门控，触发立即冻结与不得拖延、不得在冻结前泄露信息三项并列羁束义务；禁止以被禁止事实成立为触发作恒等映射、不以 .not 倒置，「立即」为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["金融机构接到行政机关依法作出的冻结通知书后", "应当立即予以冻结", "不得拖延", "不得在冻结前向当事人泄露信息"] },
   fun lawfulFreezeNoticeReceived immediateFreezeNoDelayAndNoDisclosureBeforeFreeze => if lawfulFreezeNoticeReceived = .established then immediateFreezeNoDelayAndNoDisclosureBeforeFreeze else .undetermined⟩

/-- 法律规定以外的行政机关或者组织要求冻结当事人存款、汇款的，金融机构应当拒绝 -/
@[legal_model] def art30RefusalOfUnlawfulFreezeRequest : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 30) "3"
       "法律规定以外的行政机关或者组织要求冻结当事人存款、汇款的，金融机构应当拒绝。"
     methods := [.literal, .systematic]
     conclusion := "法律规定以外的行政机关或者组织要求冻结当事人存款、汇款的，金融机构应当拒绝"
     scopeNote := "「法律规定以外的行政机关或者组织要求冻结当事人存款、汇款的，金融机构应当拒绝」以法律规定以外的行政机关或者组织要求冻结作失败关闭门控，触发金融机构应当拒绝的羁束义务；法律规定以外为转致与开放概念由外部核定，不臆造机关清单，不外推为对合法冻结通知书的拒绝。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律规定以外的行政机关或者组织要求冻结当事人存款、汇款的", "金融机构应当拒绝"] },
   fun requestByAgencyOrOrganisationNotPrescribedByLaw financialInstitutionShallRefuse => if requestByAgencyOrOrganisationNotPrescribedByLaw = .established then financialInstitutionShallRefuse else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 依照法律规定冻结存款、汇款的，作出决定的行政机关应当在三日内向当事人交付冻结决定书 -/
@[legal_model] def art31FreezeDecisionDelivery : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 31) "1"
       "依照法律规定冻结存款、汇款的，作出决定的行政机关应当在三日内向当事人交付冻结决定书。"
     methods := [.literal, .systematic]
     conclusion := "依照法律规定冻结存款、汇款的，作出决定的行政机关应当在三日内向当事人交付冻结决定书"
     scopeNote := "「依照法律规定冻结存款、汇款的，作出决定的行政机关应当在三日内向当事人交付冻结决定书」以依照法律规定冻结作失败关闭门控，触发三日内交付冻结决定书的羁束性程序义务；三日为法条明文期限数值由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期，不外推为逾期后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依照法律规定冻结存款、汇款的", "作出决定的行政机关应当在三日内向当事人交付冻结决定书"] },
   fun freezeDecidedAccordingToLaw deliveryOfFreezeDecisionWithinThreeDays => if freezeDecidedAccordingToLaw = .established then deliveryOfFreezeDecisionWithinThreeDays else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 冻结决定书应当载明下列事项：（一）当事人的姓名或者名称、地址；（二）冻结的理由、依据和期限；（三）冻结的账号和数额；（四）申请行政复议或者提起行政诉讼的途径和期限；（五）行政机关的名称、印章和日期 -/
@[legal_model] def art31FreezeDecisionContents : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 31) "1"
       "冻结决定书应当载明下列事项：（一）当事人的姓名或者名称、地址；（二）冻结的理由、依据和期限；（三）冻结的账号和数额；（四）申请行政复议或者提起行政诉讼的途径和期限；（五）行政机关的名称、印章和日期。"
     methods := [.literal, .systematic]
     conclusion := "冻结决定书应当载明下列事项：（一）当事人的姓名或者名称、地址；（二）冻结的理由、依据和期限；（三）冻结的账号和数额；（四）申请行政复议或者提起行政诉讼的途径和期限；（五）行政机关的名称、印章和日期"
     scopeNote := "「冻结决定书应当载明下列事项」以作出冻结决定书作失败关闭门控，触发载明法定事项的羁束义务；镜像引文为拼合的列举项，第（一）至（五）项在逐条语料与 externalFacts 披露、不虚构，作开放列举由外部核定、不建有限枚举，其中冻结的期限、账号和数额及复议诉讼途径和期限为转致与期限数值由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["冻结决定书应当载明下列事项", "（一）当事人的姓名或者名称、地址", "（二）冻结的理由、依据和期限", "（三）冻结的账号和数额", "（四）申请行政复议或者提起行政诉讼的途径和期限", "（五）行政机关的名称、印章和日期"] },
   fun freezeDecisionToBeIssued statutoryItemsToBeStatedInFreezeDecision => if freezeDecisionToBeIssued = .established then statutoryItemsToBeStatedInFreezeDecision else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 自冻结存款、汇款之日起三十日内，行政机关应当作出处理决定或者作出解除冻结决定；情况复杂的，经行政机关负责人批准，可以延长，但是延长期限不得超过三十日。法律另有规定的除外 -/
@[legal_model] def art32FreezeDispositionPeriod : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 32) "1"
       "自冻结存款、汇款之日起三十日内，行政机关应当作出处理决定或者作出解除冻结决定；情况复杂的，经行政机关负责人批准，可以延长，但是延长期限不得超过三十日。法律另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "自冻结存款、汇款之日起三十日内，行政机关应当作出处理决定或者作出解除冻结决定；情况复杂的，经行政机关负责人批准，可以延长，但是延长期限不得超过三十日。法律另有规定的除外"
     scopeNote := "「自冻结存款、汇款之日起三十日内，行政机关应当作出处理决定或者作出解除冻结决定；情况复杂的，经行政机关负责人批准，可以延长，但是延长期限不得超过三十日。法律另有规定的除外」按二分量逐分量锁死：冻结生效门控独立触发三十日内作出处理决定或者解除冻结决定的羁束义务，冻结生效、情况复杂经负责人批准与法律未另有规定三项合取作失败关闭门控独立触发可以延长且延长期限不得超过三十日的裁量授权；「法律另有规定的除外」以明确否定作必要条件（本专题唯一 .not 用法）作独立门控、不否定一般规则，三十日为期限数值由外部核定并衔接 CnLaw.Kernel.TimePeriod，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["自冻结存款、汇款之日起三十日内", "行政机关应当作出处理决定或者作出解除冻结决定", "情况复杂的，经行政机关负责人批准", "可以延长，但是延长期限不得超过三十日", "法律另有规定的除外"] },
   fun freezeOfDepositsOrRemittancesEffective complexCaseWithApprovalOfAgencyHead lawProvidesOtherwise dispositionOrReleaseDecisionWithinThirtyDays extensionNotExceedingThirtyDays => (if freezeOfDepositsOrRemittancesEffective = .established then dispositionOrReleaseDecisionWithinThirtyDays else .undetermined, if ((freezeOfDepositsOrRemittancesEffective).and (complexCaseWithApprovalOfAgencyHead)).and ((lawProvidesOtherwise).not) = .established then extensionNotExceedingThirtyDays else .undetermined)⟩

/-- 延长冻结的决定应当及时书面告知当事人，并说明理由 -/
@[legal_model] def art32ExtensionNoticeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 32) "2"
       "延长冻结的决定应当及时书面告知当事人，并说明理由。"
     methods := [.literal, .systematic]
     conclusion := "延长冻结的决定应当及时书面告知当事人，并说明理由"
     scopeNote := "「延长冻结的决定应当及时书面告知当事人，并说明理由」以作出延长冻结决定作失败关闭门控，触发及时书面告知当事人与说明理由两项并列羁束义务；「及时」为开放概念由外部核定，书面告知形式与理由内容为转致由外部核定，不臆造告知期限。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["延长冻结的决定", "应当及时书面告知当事人", "并说明理由"] },
   fun extensionOfFreezeDecided timelyWrittenNoticeToPartyAndStatementOfReasons => if extensionOfFreezeDecided = .established then timelyWrittenNoticeToPartyAndStatementOfReasons else .undetermined⟩

/-- 有下列情形之一的，行政机关应当及时作出解除冻结决定 -/
@[legal_model] def art33ReleaseOfFreezeOnEnumeratedGround : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 33) "1"
       "有下列情形之一的，行政机关应当及时作出解除冻结决定："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，行政机关应当及时作出解除冻结决定"
     scopeNote := "「有下列情形之一的，行政机关应当及时作出解除冻结决定」以法定解除情形之一成立作失败关闭门控，触发及时作出解除冻结决定的羁束义务；镜像引文止于引导句冒号，法定情形清单在逐条语料与 externalFacts 披露、不虚构，作开放列举由外部核定、不建有限枚举，「及时」为开放概念由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有下列情形之一的", "行政机关应当及时作出解除冻结决定", "第33条第1款四项情形见逐条语料，镜像引文止于引导句"] },
   fun statutoryFreezeReleaseGroundEstablished timelyDecisionToReleaseFreeze => if statutoryFreezeReleaseGroundEstablished = .established then timelyDecisionToReleaseFreeze else .undetermined⟩

/-- 行政机关作出解除冻结决定的，应当及时通知金融机构和当事人 -/
@[legal_model] def art33NotificationAndImmediateRelease : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 33) "2"
       "行政机关作出解除冻结决定的，应当及时通知金融机构和当事人。"
     methods := [.literal, .systematic]
     conclusion := "行政机关作出解除冻结决定的，应当及时通知金融机构和当事人"
     scopeNote := "「行政机关作出解除冻结决定的，应当及时通知金融机构和当事人」「金融机构接到通知后，应当立即解除冻结」按二分量逐分量锁死：作出解除冻结决定门控独立触发及时通知金融机构和当事人的羁束义务，同一情形按第2款独立触发金融机构接到通知后立即解除冻结的羁束义务；「及时」与「立即」为开放概念由外部核定，两分量按主体分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关作出解除冻结决定的", "应当及时通知金融机构和当事人", "金融机构接到通知后，应当立即解除冻结"] },
   fun decisionToReleaseFreezeMade timelyNoticeToFinancialInstitutionAndParty immediateReleaseByFinancialInstitution => (if decisionToReleaseFreezeMade = .established then timelyNoticeToFinancialInstitutionAndParty else .undetermined, if decisionToReleaseFreezeMade = .established then immediateReleaseByFinancialInstitution else .undetermined)⟩

/-- 行政机关逾期未作出处理决定或者解除冻结决定的，金融机构应当自冻结期满之日起解除冻结 -/
@[legal_model] def art33AutomaticReleaseOnExpiry : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 33) "3"
       "行政机关逾期未作出处理决定或者解除冻结决定的，金融机构应当自冻结期满之日起解除冻结。"
     methods := [.literal, .systematic]
     conclusion := "行政机关逾期未作出处理决定或者解除冻结决定的，金融机构应当自冻结期满之日起解除冻结"
     scopeNote := "「行政机关逾期未作出处理决定或者解除冻结决定的，金融机构应当自冻结期满之日起解除冻结」以行政机关逾期未作出处理决定或者解除冻结决定作失败关闭门控，触发金融机构自冻结期满之日起解除冻结的羁束义务；逾期与冻结期满之日为期限数值与起算锚点由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不外推为行政机关补作决定的后果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关逾期未作出处理决定或者解除冻结决定的", "金融机构应当自冻结期满之日起解除冻结"] },
   fun agencyOverdueWithoutDispositionOrReleaseDecision financialInstitutionReleasesFreezeOnExpiry => if agencyOverdueWithoutDispositionOrReleaseDecision = .established then financialInstitutionReleasesFreezeOnExpiry else .undetermined⟩

/-- 行政机关依法作出行政决定后，当事人在行政机关决定的期限内不履行义务的，具有行政强制执行权的行政机关依照本章规定强制执行 -/
@[legal_model] def art34AgencyEnforcementPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 34) "1"
       "行政机关依法作出行政决定后，当事人在行政机关决定的期限内不履行义务的，具有行政强制执行权的行政机关依照本章规定强制执行。"
     methods := [.literal, .systematic]
     conclusion := "行政机关依法作出行政决定后，当事人在行政机关决定的期限内不履行义务的，具有行政强制执行权的行政机关依照本章规定强制执行"
     scopeNote := "「行政机关依法作出行政决定后，当事人在行政机关决定的期限内不履行义务的，具有行政强制执行权的行政机关依照本章规定强制执行」以依法作出行政决定、当事人在决定期限内不履行义务与具有行政强制执行权三项合取作失败关闭门控，触发依照本章规定强制执行的羁束性授权规范；本章规定为转致由外部核定，行政强制执行权的授予为开放概念由外部核定，不臆造机关清单或程序内容。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关依法作出行政决定后", "当事人在行政机关决定的期限内不履行义务的", "具有行政强制执行权的行政机关", "依照本章规定强制执行"] },
   fun administrativeDecisionLawfullyMade partyFailsToPerformWithinDecidedPeriod agencyHasAdministrativeEnforcementPower enforcementAccordingToThisChapter => if ((administrativeDecisionLawfullyMade).and (partyFailsToPerformWithinDecidedPeriod)).and (agencyHasAdministrativeEnforcementPower) = .established then enforcementAccordingToThisChapter else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 行政机关作出强制执行决定前，应当事先催告当事人履行义务。催告应当以书面形式作出，并载明下列事项：（一）履行义务的期限；（二）履行义务的方式；（三）涉及金钱给付的，应当有明确的金额和给付方式；（四）当事人依法享有的陈述权和申辩权 -/
@[legal_model] def art35PriorUrgingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 35) "1"
       "行政机关作出强制执行决定前，应当事先催告当事人履行义务。催告应当以书面形式作出，并载明下列事项：（一）履行义务的期限；（二）履行义务的方式；（三）涉及金钱给付的，应当有明确的金额和给付方式；（四）当事人依法享有的陈述权和申辩权。"
     methods := [.literal, .systematic]
     conclusion := "行政机关作出强制执行决定前，应当事先催告当事人履行义务。催告应当以书面形式作出，并载明下列事项：（一）履行义务的期限；（二）履行义务的方式；（三）涉及金钱给付的，应当有明确的金额和给付方式；（四）当事人依法享有的陈述权和申辩权"
     scopeNote := "「行政机关作出强制执行决定前，应当事先催告当事人履行义务。催告应当以书面形式作出，并载明下列事项」以作出强制执行决定前作失败关闭门控，触发事先书面催告并载明法定事项的羁束义务；镜像引文为拼合的列举项，第（一）至（四）项在逐条语料与 externalFacts 披露、不虚构，作开放列举由外部核定、不建有限枚举，其中履行义务的期限与涉及金钱给付的明确金额和给付方式为期限数值与金额数值由外部核定并衔接 CnLaw.Kernel.TimePeriod。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关作出强制执行决定前", "应当事先催告当事人履行义务", "催告应当以书面形式作出", "（一）履行义务的期限", "（二）履行义务的方式", "（三）涉及金钱给付的，应当有明确的金额和给付方式", "（四）当事人依法享有的陈述权和申辩权"] },
   fun beforeMakingEnforcementDecision priorWrittenUrgingWithStatutoryItems => if beforeMakingEnforcementDecision = .established then priorWrittenUrgingWithStatutoryItems else .undetermined⟩

/-- 当事人收到催告书后有权进行陈述和申辩 -/
@[legal_model] def art36RightToStatementAndDefence : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 36) "1"
       "当事人收到催告书后有权进行陈述和申辩。"
     methods := [.literal, .systematic]
     conclusion := "当事人收到催告书后有权进行陈述和申辩"
     scopeNote := "「当事人收到催告书后有权进行陈述和申辩」以收到催告书作失败关闭门控，触发进行陈述和申辩的权利性规范；权利不编码为羁束义务，陈述申辩的方式与范围为开放概念由外部核定，不外推为行政机关必须采纳。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["当事人收到催告书后", "有权进行陈述和申辩"] },
   fun partyReceivedUrgingNotice rightToStatementAndDefence => if partyReceivedUrgingNotice = .established then rightToStatementAndDefence else .undetermined⟩

/-- 行政机关应当充分听取当事人的意见，对当事人提出的事实、理由和证据，应当进行记录、复核。当事人提出的事实、理由或者证据成立的，行政机关应当采纳 -/
@[legal_model] def art36HearingRecordingReviewAndAdoption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 36) "1"
       "行政机关应当充分听取当事人的意见，对当事人提出的事实、理由和证据，应当进行记录、复核。当事人提出的事实、理由或者证据成立的，行政机关应当采纳。"
     methods := [.literal, .systematic]
     conclusion := "行政机关应当充分听取当事人的意见，对当事人提出的事实、理由和证据，应当进行记录、复核。当事人提出的事实、理由或者证据成立的，行政机关应当采纳"
     scopeNote := "「行政机关应当充分听取当事人的意见，对当事人提出的事实、理由和证据，应当进行记录、复核。当事人提出的事实、理由或者证据成立的，行政机关应当采纳」按二分量逐分量锁死：当事人提出事实理由或证据门控独立触发充分听取意见与记录复核的羁束义务，同一情形与事实理由或者证据成立两项合取作失败关闭门控独立触发应当采纳的羁束义务；成立与否为开放概念由外部核定，二分量不互推，不外推为未成立时的处理结果。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关应当充分听取当事人的意见", "对当事人提出的事实、理由和证据，应当进行记录、复核", "当事人提出的事实、理由或者证据成立的", "行政机关应当采纳"] },
   fun partySubmittedFactsReasonsOrEvidence factsReasonsOrEvidenceFounded hearingRecordingAndReviewDuty dutyToAdoptFoundedSubmission => (if partySubmittedFactsReasonsOrEvidence = .established then hearingRecordingAndReviewDuty else .undetermined, if (partySubmittedFactsReasonsOrEvidence).and (factsReasonsOrEvidenceFounded) = .established then dutyToAdoptFoundedSubmission else .undetermined)⟩

/-- 催告书、行政强制执行决定书应当直接送达当事人。当事人拒绝接收或者无法直接送达当事人的，应当依照《中华人民共和国民事诉讼法》的有关规定送达 -/
@[legal_model] def art38ServiceOfUrgingAndDecision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 38) "1"
       "催告书、行政强制执行决定书应当直接送达当事人。当事人拒绝接收或者无法直接送达当事人的，应当依照《中华人民共和国民事诉讼法》的有关规定送达。"
     methods := [.literal, .systematic]
     conclusion := "催告书、行政强制执行决定书应当直接送达当事人。当事人拒绝接收或者无法直接送达当事人的，应当依照《中华人民共和国民事诉讼法》的有关规定送达"
     scopeNote := "「催告书、行政强制执行决定书应当直接送达当事人。当事人拒绝接收或者无法直接送达当事人的，应当依照《中华人民共和国民事诉讼法》的有关规定送达」按二分量逐分量锁死：文书应送达门控独立触发直接送达当事人的羁束义务，同一情形与当事人拒绝接收或者无法直接送达两项合取作失败关闭门控独立触发依照民事诉讼法有关规定送达的转致性羁束义务；送达程序为转致由外部核定，二分量不互推，不臆造送达方式清单。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["催告书、行政强制执行决定书应当直接送达当事人", "当事人拒绝接收或者无法直接送达当事人的", "应当依照《中华人民共和国民事诉讼法》的有关规定送达"] },
   fun urgingNoticeOrEnforcementDecisionToBeServed partyRefusesOrCannotBeServedDirectly directServiceToParty serviceAccordingToCivilProcedureLaw => (if urgingNoticeOrEnforcementDecisionToBeServed = .established then directServiceToParty else .undetermined, if (urgingNoticeOrEnforcementDecisionToBeServed).and (partyRefusesOrCannotBeServedDirectly) = .established then serviceAccordingToCivilProcedureLaw else .undetermined)⟩

/-- 有下列情形之一的，中止执行 -/
@[legal_model] def art39SuspensionOnEnumeratedGround : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 39) "1"
       "有下列情形之一的，中止执行："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，中止执行"
     scopeNote := "「有下列情形之一的，中止执行」以法定中止情形之一成立作失败关闭门控，触发中止执行的程序性规范；镜像引文止于引导句冒号，法定情形清单在逐条语料与 externalFacts 披露、不虚构，作开放列举由外部核定、不建有限枚举，中止执行的效力为转致由外部核定。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有下列情形之一的", "中止执行", "第39条第1款四项情形见逐条语料，镜像引文止于引导句"] },
   fun statutorySuspensionGroundEstablished suspensionOfEnforcement => if statutorySuspensionGroundEstablished = .established then suspensionOfEnforcement else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 中止执行的情形消失后，行政机关应当恢复执行。对没有明显社会危害，当事人确无能力履行，中止执行满三年未恢复执行的，行政机关不再执行 -/
@[legal_model] def art39ResumptionAndThreeYearCessation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 39) "2"
       "中止执行的情形消失后，行政机关应当恢复执行。对没有明显社会危害，当事人确无能力履行，中止执行满三年未恢复执行的，行政机关不再执行。"
     methods := [.literal, .systematic]
     conclusion := "中止执行的情形消失后，行政机关应当恢复执行。对没有明显社会危害，当事人确无能力履行，中止执行满三年未恢复执行的，行政机关不再执行"
     scopeNote := "「中止执行的情形消失后，行政机关应当恢复执行。对没有明显社会危害，当事人确无能力履行，中止执行满三年未恢复执行的，行政机关不再执行」按二分量逐分量锁死：中止情形消失门控独立触发应当恢复执行的羁束义务；没有明显社会危害且当事人确无能力履行、中止执行满三年未恢复执行与中止情形未消失三项合取作失败关闭门控独立触发不再执行的规范，其中「中止情形未消失」以明确否定作必要条件（本专题 .not 用法之一）、不否定一般规则。三年为法条明文公历年数由外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，不以裸 Nat 表达日期或硬编码天数，没有明显社会危害与确无能力履行为开放概念由外部核定，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["中止执行的情形消失后", "行政机关应当恢复执行", "对没有明显社会危害，当事人确无能力履行", "中止执行满三年未恢复执行的", "行政机关不再执行"] },
   fun suspensionGroundDisappeared noObviousSocialHarmAndPartyUnableToPerform suspensionThreeYearsWithoutResumption dutyToResumeEnforcement agencyNoLongerEnforces => (if suspensionGroundDisappeared = .established then dutyToResumeEnforcement else .undetermined, if ((noObviousSocialHarmAndPartyUnableToPerform).and (suspensionThreeYearsWithoutResumption)).and ((suspensionGroundDisappeared).not) = .established then agencyNoLongerEnforces else .undetermined)⟩

/-- 有下列情形之一的，终结执行 -/
@[legal_model] def art40TerminationOnEnumeratedGround : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 40) "1"
       "有下列情形之一的，终结执行："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，终结执行"
     scopeNote := "「有下列情形之一的，终结执行」以法定终结情形之一成立作失败关闭门控，触发终结执行的程序性规范；镜像引文止于引导句冒号，法定情形清单在逐条语料与 externalFacts 披露、不虚构，作开放列举由外部核定、不建有限枚举，终结执行与中止执行按情形分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["有下列情形之一的", "终结执行", "第40条五项情形见逐条语料，镜像引文止于引导句"] },
   fun statutoryTerminationGroundEstablished terminationOfEnforcement => if statutoryTerminationGroundEstablished = .established then terminationOfEnforcement else .undetermined⟩

/-- 在执行中或者执行完毕后，据以执行的行政决定被撤销、变更，或者执行错误的，应当恢复原状或者退还财物；不能恢复原状或者退还财物的，依法给予赔偿 -/
@[legal_model] def art41RestitutionOrCompensation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 41) "1"
       "在执行中或者执行完毕后，据以执行的行政决定被撤销、变更，或者执行错误的，应当恢复原状或者退还财物；不能恢复原状或者退还财物的，依法给予赔偿。"
     methods := [.literal, .systematic]
     conclusion := "在执行中或者执行完毕后，据以执行的行政决定被撤销、变更，或者执行错误的，应当恢复原状或者退还财物；不能恢复原状或者退还财物的，依法给予赔偿"
     scopeNote := "「在执行中或者执行完毕后，据以执行的行政决定被撤销、变更，或者执行错误的，应当恢复原状或者退还财物；不能恢复原状或者退还财物的，依法给予赔偿」按二分量逐分量锁死：行政决定被撤销、变更或者执行错误门控独立触发恢复原状或者退还财物的羁束义务，同一情形与不能恢复原状或者退还财物（以明确否定作必要条件，本专题 .not 用法之一）两项合取作失败关闭门控独立触发依法给予赔偿的转致性责任规范；撤销变更与执行错误为开放列举由外部核定，赔偿范围为转致由外部核定，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["在执行中或者执行完毕后", "据以执行的行政决定被撤销、变更，或者执行错误的", "应当恢复原状或者退还财物", "不能恢复原状或者退还财物的", "依法给予赔偿"] },
   fun enforcingDecisionRevokedOrModifiedOrEnforcementErroneous restorationOrReturnPossible restorationOfOriginalStateOrReturnOfProperty lawfulCompensationWhenRestorationImpossible => (if enforcingDecisionRevokedOrModifiedOrEnforcementErroneous = .established then restorationOfOriginalStateOrReturnOfProperty else .undetermined, if (enforcingDecisionRevokedOrModifiedOrEnforcementErroneous).and ((restorationOrReturnPossible).not) = .established then lawfulCompensationWhenRestorationImpossible else .undetermined)⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 实施行政强制执行，行政机关可以在不损害公共利益和他人合法权益的情况下，与当事人达成执行协议。执行协议可以约定分阶段履行；当事人采取补救措施的，可以减免加处的罚款或者滞纳金 -/
@[legal_model] def art42ExecutionAgreementAndMitigation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 42) "1"
       "实施行政强制执行，行政机关可以在不损害公共利益和他人合法权益的情况下，与当事人达成执行协议。执行协议可以约定分阶段履行；当事人采取补救措施的，可以减免加处的罚款或者滞纳金。"
     methods := [.literal, .systematic]
     conclusion := "实施行政强制执行，行政机关可以在不损害公共利益和他人合法权益的情况下，与当事人达成执行协议。执行协议可以约定分阶段履行；当事人采取补救措施的，可以减免加处的罚款或者滞纳金"
     scopeNote := "「实施行政强制执行，行政机关可以在不损害公共利益和他人合法权益的情况下，与当事人达成执行协议。执行协议可以约定分阶段履行；当事人采取补救措施的，可以减免加处的罚款或者滞纳金」按二分量逐分量锁死：不损害公共利益和他人合法权益作失败关闭门控独立触发可以达成执行协议并约定分阶段履行的裁量授权，同一情形与当事人采取补救措施两项合取作失败关闭门控独立触发可以减免加处的罚款或者滞纳金的裁量授权；公共利益与他人合法权益、补救措施为开放概念由外部核定，减免的加处罚款或者滞纳金为金额数值由外部核定并衔接 CnLaw.Kernel.TimePeriod，授权不编码为义务，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["实施行政强制执行", "行政机关可以在不损害公共利益和他人合法权益的情况下，与当事人达成执行协议", "执行协议可以约定分阶段履行", "当事人采取补救措施的", "可以减免加处的罚款或者滞纳金"] },
   fun noHarmToPublicInterestAndOthersRights partyTakesRemedialMeasures mayConcludeExecutionAgreementWithStagedPerformance mayReduceAdditionalFineOrLateFee => (if noHarmToPublicInterestAndOthersRights = .established then mayConcludeExecutionAgreementWithStagedPerformance else .undetermined, if (noHarmToPublicInterestAndOthersRights).and (partyTakesRemedialMeasures) = .established then mayReduceAdditionalFineOrLateFee else .undetermined)⟩

/-- 执行协议应当履行。当事人不履行执行协议的，行政机关应当恢复强制执行 -/
@[legal_model] def art42PerformanceAndResumption : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 42) "2"
       "执行协议应当履行。当事人不履行执行协议的，行政机关应当恢复强制执行。"
     methods := [.literal, .systematic]
     conclusion := "执行协议应当履行。当事人不履行执行协议的，行政机关应当恢复强制执行"
     scopeNote := "「执行协议应当履行。当事人不履行执行协议的，行政机关应当恢复强制执行」按二分量逐分量锁死：执行协议成立门控独立触发应当履行的羁束义务，同一情形与当事人不履行执行协议两项合取作失败关闭门控独立触发应当恢复强制执行的羁束义务；两分量按履行与违约后果分列、不互推，不臆造协议内容或恢复执行的程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["执行协议应当履行", "当事人不履行执行协议的", "行政机关应当恢复强制执行"] },
   fun executionAgreementConcluded partyFailsToPerformExecutionAgreement executionAgreementShallBePerformed agencyShallResumeCompulsoryEnforcement => (if executionAgreementConcluded = .established then executionAgreementShallBePerformed else .undetermined, if (executionAgreementConcluded).and (partyFailsToPerformExecutionAgreement) = .established then agencyShallResumeCompulsoryEnforcement else .undetermined)⟩

/-- 对违法的建筑物、构筑物、设施等需要强制拆除的，应当由行政机关予以公告，限期当事人自行拆除 -/
@[legal_model] def art44AnnouncementAndSelfDemolition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 44) "1"
       "对违法的建筑物、构筑物、设施等需要强制拆除的，应当由行政机关予以公告，限期当事人自行拆除。"
     methods := [.literal, .systematic]
     conclusion := "对违法的建筑物、构筑物、设施等需要强制拆除的，应当由行政机关予以公告，限期当事人自行拆除"
     scopeNote := "「对违法的建筑物、构筑物、设施等需要强制拆除的，应当由行政机关予以公告，限期当事人自行拆除」以违法建筑物构筑物设施等需要强制拆除作失败关闭门控，触发予以公告与限期当事人自行拆除两项并列羁束义务；违法建筑与限期为开放概念与期限数值由外部核定并衔接 CnLaw.Kernel.TimePeriod，不以裸 Nat 表达日期，不臆造公告方式或期限长度。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["对违法的建筑物、构筑物、设施等需要强制拆除的", "应当由行政机关予以公告", "限期当事人自行拆除"] },
   fun unlawfulBuildingStructureOrFacilityToBeDemolished agencyAnnouncementAndTimeLimitForSelfDemolition => if unlawfulBuildingStructureOrFacilityToBeDemolished = .established then agencyAnnouncementAndTimeLimitForSelfDemolition else .undetermined⟩

/-- 当事人在法定期限内不申请行政复议或者提起行政诉讼，又不拆除的，行政机关可以依法强制拆除 -/
@[legal_model] def art44LawfulForcedDemolition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 44) "1"
       "当事人在法定期限内不申请行政复议或者提起行政诉讼，又不拆除的，行政机关可以依法强制拆除。"
     methods := [.literal, .systematic]
     conclusion := "当事人在法定期限内不申请行政复议或者提起行政诉讼，又不拆除的，行政机关可以依法强制拆除"
     scopeNote := "「当事人在法定期限内不申请行政复议或者提起行政诉讼，又不拆除的，行政机关可以依法强制拆除」以法定期限内不申请行政复议或者提起行政诉讼与又不拆除两项合取作失败关闭门控，触发可以依法强制拆除的裁量授权；法定期限为期限数值由外部核定并衔接 CnLaw.Kernel.TimePeriod，依法为转致由外部核定，授权不编码为羁束义务，不外推为未届满即可拆除。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["当事人在法定期限内不申请行政复议或者提起行政诉讼", "又不拆除的", "行政机关可以依法强制拆除"] },
   fun noReconsiderationOrLitigationWithinStatutoryPeriod partyStillDoesNotDemolish mayDemolishAccordingToLaw => if (noReconsiderationOrLitigationWithinStatutoryPeriod).and (partyStillDoesNotDemolish) = .established then mayDemolishAccordingToLaw else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 行政机关依法作出金钱给付义务的行政决定，当事人逾期不履行的，行政机关可以依法加处罚款或者滞纳金。加处罚款或者滞纳金的标准应当告知当事人 -/
@[legal_model] def art45AdditionalFineOrLateFeeAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 45) "1"
       "行政机关依法作出金钱给付义务的行政决定，当事人逾期不履行的，行政机关可以依法加处罚款或者滞纳金。加处罚款或者滞纳金的标准应当告知当事人。"
     methods := [.literal, .systematic]
     conclusion := "行政机关依法作出金钱给付义务的行政决定，当事人逾期不履行的，行政机关可以依法加处罚款或者滞纳金。加处罚款或者滞纳金的标准应当告知当事人"
     scopeNote := "「行政机关依法作出金钱给付义务的行政决定，当事人逾期不履行的，行政机关可以依法加处罚款或者滞纳金。加处罚款或者滞纳金的标准应当告知当事人」以依法作出金钱给付义务行政决定、当事人逾期不履行与标准应当告知当事人三项合取作失败关闭门控，触发可以依法加处罚款或者滞纳金的裁量授权；加处罚款或者滞纳金择一由外部核定，标准为金额或比例数值由外部核定，授权不编码为羁束义务，不折算具体金额。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关依法作出金钱给付义务的行政决定", "当事人逾期不履行的", "行政机关可以依法加处罚款或者滞纳金", "加处罚款或者滞纳金的标准应当告知当事人"] },
   fun monetaryPaymentObligationDecisionLawfullyMade partyOverdueWithoutPerformance standardDisclosedToParty mayImposeAdditionalFineOrLateFee => if ((monetaryPaymentObligationDecisionLawfullyMade).and (partyOverdueWithoutPerformance)).and (standardDisclosedToParty) = .established then mayImposeAdditionalFineOrLateFee else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 加处罚款或者滞纳金的数额不得超出金钱给付义务的数额 -/
@[legal_model] def art45AdditionalAmountCeiling : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 45) "2"
       "加处罚款或者滞纳金的数额不得超出金钱给付义务的数额。"
     methods := [.literal, .systematic]
     conclusion := "加处罚款或者滞纳金的数额不得超出金钱给付义务的数额"
     scopeNote := "「加处罚款或者滞纳金的数额不得超出金钱给付义务的数额」为禁止性上限规范，以加处罚款或者滞纳金已实施作失败关闭门控，以被禁止事实成立为触发作恒等映射、不以 .not 倒置含义；上限数额比较为金额数值由外部核定，本模型不折算具体金额、不臆造计算口径或例外。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["加处罚款或者滞纳金的数额", "不得超出金钱给付义务的数额"] },
   fun additionalFineOrLateFeeImposed amountNotExceedingMonetaryPaymentObligation => if additionalFineOrLateFeeImposed = .established then amountNotExceedingMonetaryPaymentObligation else .undetermined⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 行政机关依照本法第四十五条规定实施加处罚款或者滞纳金超过三十日，经催告当事人仍不履行的，具有行政强制执行权的行政机关可以强制执行 -/
@[legal_model] def art46EnforcementAfterThirtyDaysOfAdditionalCharge : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 46) "1"
       "行政机关依照本法第四十五条规定实施加处罚款或者滞纳金超过三十日，经催告当事人仍不履行的，具有行政强制执行权的行政机关可以强制执行。"
     methods := [.literal, .systematic]
     conclusion := "行政机关依照本法第四十五条规定实施加处罚款或者滞纳金超过三十日，经催告当事人仍不履行的，具有行政强制执行权的行政机关可以强制执行"
     scopeNote := "「行政机关依照本法第四十五条规定实施加处罚款或者滞纳金超过三十日，经催告当事人仍不履行的，具有行政强制执行权的行政机关可以强制执行」以依照第45条实施加处超过三十日、经催告仍不履行与具有行政强制执行权三项合取作失败关闭门控，触发可以强制执行的裁量授权；三十日为期限数值、加处金额为金额数值，均由外部核定并衔接 CnLaw.Kernel.TimePeriod，第45条为转致由外部核定，授权不编码为羁束义务。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关依照本法第四十五条规定实施加处罚款或者滞纳金超过三十日", "经催告当事人仍不履行的", "具有行政强制执行权的行政机关", "可以强制执行"] },
   fun additionalFineOrLateFeeOverThirtyDaysAccordingToArticle45 partyStillFailsAfterUrging agencyHasAdministrativeEnforcementPower mayEnforce => if ((additionalFineOrLateFeeOverThirtyDaysAccordingToArticle45).and (partyStillFailsAfterUrging)).and (agencyHasAdministrativeEnforcementPower) = .established then mayEnforce else .undetermined⟩

/-- 行政机关实施强制执行前，需要采取查封、扣押、冻结措施的，依照本法第三章规定办理 -/
@[legal_model] def art46MeasuresReferralAndCourtApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 46) "2"
       "行政机关实施强制执行前，需要采取查封、扣押、冻结措施的，依照本法第三章规定办理。"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施强制执行前，需要采取查封、扣押、冻结措施的，依照本法第三章规定办理"
     scopeNote := "第46条第2、3款分列并按二分量逐分量锁死：实施强制执行前需要采取查封、扣押、冻结措施门控独立触发依照本法第三章规定办理的转致性程序规范；没有行政强制执行权的行政机关门控独立触发应当申请人民法院强制执行的羁束义务。第3款但书拍卖抵缴罚款另建独立模型、不与本分量混同；第三章规定与人民法院申请程序为转致由外部核定，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关实施强制执行前，需要采取查封、扣押、冻结措施的", "依照本法第三章规定办理", "没有行政强制执行权的行政机关应当申请人民法院强制执行"] },
   fun beforeEnforcementMeasuresOfSeizureDetentionOrFreezeNeeded agencyLacksAdministrativeEnforcementPower handledAccordingToChapterThree agencyShallApplyToCourtForEnforcement => (if beforeEnforcementMeasuresOfSeizureDetentionOrFreezeNeeded = .established then handledAccordingToChapterThree else .undetermined, if agencyLacksAdministrativeEnforcementPower = .established then agencyShallApplyToCourtForEnforcement else .undetermined)⟩

-- anti-false-negative-ok: 该条法条明文按日/按年/按金额或倍数起算的期限、金额或倍数数值经外部核定并衔接 CnLaw.Kernel.TimePeriod 公历期间内核，本声明仅核查要件触发、授权与羁束义务分列、择一与开放列举边界及处理方式的未定边界，日数、年数、金额与倍数不作定性判断也不折算为月年近似或具体金额
/-- 但是，当事人在法定期限内不申请行政复议或者提起行政诉讼，经催告仍不履行的，在实施行政管理过程中已经采取查封、扣押措施的行政机关，可以将查封、扣押的财物依法拍卖抵缴罚款 -/
@[legal_model] def art46ProvisoAuctionToOffsetFine : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 46) "3"
       "但是，当事人在法定期限内不申请行政复议或者提起行政诉讼，经催告仍不履行的，在实施行政管理过程中已经采取查封、扣押措施的行政机关，可以将查封、扣押的财物依法拍卖抵缴罚款。"
     methods := [.literal, .systematic]
     conclusion := "但是，当事人在法定期限内不申请行政复议或者提起行政诉讼，经催告仍不履行的，在实施行政管理过程中已经采取查封、扣押措施的行政机关，可以将查封、扣押的财物依法拍卖抵缴罚款"
     scopeNote := "「但是，当事人在法定期限内不申请行政复议或者提起行政诉讼，经催告仍不履行的，在实施行政管理过程中已经采取查封、扣押措施的行政机关，可以将查封、扣押的财物依法拍卖抵缴罚款」为第46条第3款但书的独立裁量授权，以法定期限内不申请复议或诉讼、经催告仍不履行与实施行政管理过程中已采取查封扣押措施三项合取作失败关闭门控；但书作为独立门控不否定一般规则、不以 .not 倒置，依法拍卖与抵缴罚款为转致与金额数值由外部核定，授权不编码为羁束义务，不外推为无执行权机关取得一般强制执行权。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["当事人在法定期限内不申请行政复议或者提起行政诉讼", "经催告仍不履行的", "在实施行政管理过程中已经采取查封、扣押措施的行政机关", "可以将查封、扣押的财物依法拍卖抵缴罚款"] },
   fun noReconsiderationOrLitigationWithinStatutoryPeriod partyStillFailsAfterUrging seizureOrDetentionAlreadyTakenDuringAdministration mayAuctionSeizedPropertyToOffsetFine => if ((noReconsiderationOrLitigationWithinStatutoryPeriod).and (partyStillFailsAfterUrging)).and (seizureOrDetentionAlreadyTakenDuringAdministration) = .established then mayAuctionSeizedPropertyToOffsetFine else .undetermined⟩

/-- 划拨存款、汇款应当由法律规定的行政机关决定，并书面通知金融机构 -/
@[legal_model] def art47TransferDecisionAndFinancialInstitutionDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 47) "1"
       "划拨存款、汇款应当由法律规定的行政机关决定，并书面通知金融机构。"
     methods := [.literal, .systematic]
     conclusion := "划拨存款、汇款应当由法律规定的行政机关决定，并书面通知金融机构"
     scopeNote := "「划拨存款、汇款应当由法律规定的行政机关决定，并书面通知金融机构」「金融机构接到行政机关依法作出划拨存款、汇款的决定后，应当立即划拨」按二分量逐分量锁死：法律规定的行政机关决定划拨门控独立触发书面通知金融机构的羁束义务，同一情形按第1款后段独立触发金融机构接到决定后立即划拨的羁束义务；法律规定的行政机关为转致与开放概念由外部核定，「立即」为开放概念由外部核定，二分量按主体分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["划拨存款、汇款应当由法律规定的行政机关决定", "并书面通知金融机构", "金融机构接到行政机关依法作出划拨存款、汇款的决定后", "应当立即划拨"] },
   fun transferOfDepositsOrRemittancesDecidedByStatutoryAgency writtenNoticeToFinancialInstitution immediateTransferByFinancialInstitution => (if transferOfDepositsOrRemittancesDecidedByStatutoryAgency = .established then writtenNoticeToFinancialInstitution else .undetermined, if transferOfDepositsOrRemittancesDecidedByStatutoryAgency = .established then immediateTransferByFinancialInstitution else .undetermined)⟩

/-- 法律规定以外的行政机关或者组织要求划拨当事人存款、汇款的，金融机构应当拒绝 -/
@[legal_model] def art47RefusalOfUnlawfulTransferRequest : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 47) "2"
       "法律规定以外的行政机关或者组织要求划拨当事人存款、汇款的，金融机构应当拒绝。"
     methods := [.literal, .systematic]
     conclusion := "法律规定以外的行政机关或者组织要求划拨当事人存款、汇款的，金融机构应当拒绝"
     scopeNote := "「法律规定以外的行政机关或者组织要求划拨当事人存款、汇款的，金融机构应当拒绝」以法律规定以外的行政机关或者组织要求划拨作失败关闭门控，触发金融机构应当拒绝的羁束义务；法律规定以外为转致与开放概念由外部核定，不臆造机关清单，不外推为对合法划拨决定的拒绝，与第30条第3款冻结拒绝按措施类型分列、不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["法律规定以外的行政机关或者组织要求划拨当事人存款、汇款的", "金融机构应当拒绝"] },
   fun requestByAgencyOrOrganisationNotPrescribedByLaw financialInstitutionShallRefuseTransfer => if requestByAgencyOrOrganisationNotPrescribedByLaw = .established then financialInstitutionShallRefuseTransfer else .undetermined⟩

/-- 依法拍卖财物，由行政机关委托拍卖机构依照《中华人民共和国拍卖法》的规定办理 -/
@[legal_model] def art48AuctionThroughAuctionHouse : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 48) "1"
       "依法拍卖财物，由行政机关委托拍卖机构依照《中华人民共和国拍卖法》的规定办理。"
     methods := [.literal, .systematic]
     conclusion := "依法拍卖财物，由行政机关委托拍卖机构依照《中华人民共和国拍卖法》的规定办理"
     scopeNote := "「依法拍卖财物，由行政机关委托拍卖机构依照《中华人民共和国拍卖法》的规定办理」以依法拍卖财物作失败关闭门控，触发委托拍卖机构依照拍卖法规定办理的羁束性程序规范；拍卖法规定为转致由外部核定，不臆造拍卖机构清单或程序内容，不外推为拍卖所得款项归属。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["依法拍卖财物", "由行政机关委托拍卖机构依照《中华人民共和国拍卖法》的规定办理"] },
   fun lawfulAuctionOfProperty entrustAuctionHouseAccordingToAuctionLaw => if lawfulAuctionOfProperty = .established then entrustAuctionHouseAccordingToAuctionLaw else .undetermined⟩

/-- 划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户 -/
@[legal_model] def art49ProceedsDestinationAndInterceptionProhibition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 49) "1"
       "划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户。"
     methods := [.literal, .systematic]
     conclusion := "划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户"
     scopeNote := "「划拨的存款、汇款以及拍卖和依法处理所得的款项应当上缴国库或者划入财政专户」「任何行政机关或者个人不得以任何形式截留、私分或者变相私分」按二分量逐分量锁死：款项范围门控独立触发上缴国库或者划入财政专户作 established 主导择一析取的羁束义务，同一门控独立触发以被禁止事实成立为触发作恒等映射、不以 .not 倒置的禁止规范；款项清单、上缴或划入择一去向与截留私分形式为开放列举由外部核定，二分量不互推。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["划拨的存款、汇款以及拍卖和依法处理所得的款项", "应当上缴国库或者划入财政专户", "任何行政机关或者个人不得以任何形式截留、私分或者变相私分"] },
   fun proceedsFromTransferOrAuctionOrLawfulDisposal turnOverToStateTreasuryOrFiscalSpecialAccount noInterceptionPrivateDivisionOrDisguisedPrivateDivision => (if proceedsFromTransferOrAuctionOrLawfulDisposal = .established then turnOverToStateTreasuryOrFiscalSpecialAccount else .undetermined, if proceedsFromTransferOrAuctionOrLawfulDisposal = .established then noInterceptionPrivateDivisionOrDisguisedPrivateDivision else .undetermined)⟩

/-- 行政机关可以代履行，或者委托没有利害关系的第三人代履行 -/
@[legal_model] def art50SubstitutePerformanceAuthorisation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_057", "2012-01-01"⟩ (.ordinary 50) "1"
       "行政机关可以代履行，或者委托没有利害关系的第三人代履行。"
     methods := [.literal, .systematic]
     conclusion := "行政机关可以代履行，或者委托没有利害关系的第三人代履行"
     scopeNote := "「行政机关可以代履行，或者委托没有利害关系的第三人代履行」以第50条前段法定条件（依法作出要求履行排除妨碍、恢复原状等义务的行政决定、当事人逾期不履行、经催告仍不履行、后果已经或者将危害交通安全、造成环境污染或者破坏自然资源）成立作失败关闭门控，触发可以代履行或者委托没有利害关系的第三人代履行作 established 主导择一析取的裁量授权；法定条件与后果为开放列举、开放概念由外部核定，不建有限枚举，授权不编码为羁束义务，不臆造代履行费用或程序。 开放列举、转致与开放概念由外部事实核定，禁止与排除性定义不以 .not 倒置含义，必要条未获确证（未定或明确否定）时返回未定、不越级；术语相对性按法按条按款限定作用域，不臆造天数、月数、年数、金额、比例、机关清单或期限数值，期限数值衔接 CnLaw.Kernel.TimePeriod 的公历期间内核，日期不以裸 Nat 表达。"
     externalFacts := ["行政机关依法作出要求当事人履行排除妨碍、恢复原状等义务的行政决定", "当事人逾期不履行，经催告仍不履行", "其后果已经或者将危害交通安全、造成环境污染或者破坏自然资源的", "行政机关可以代履行", "或者委托没有利害关系的第三人代履行"] },
   fun statutoryConditionsForSubstitutePerformanceEstablished agencyMayPerformOrEntrustDisinterestedThirdParty => if statutoryConditionsForSubstitutePerformanceEstablished = .established then agencyMayPerformOrEntrustDisinterestedThirdParty else .undetermined⟩

theorem art26_custody_duty_and_compensation_states :
    (art26CustodyDutyAndCompensation.expected .established .established .established .established).1 = .established ∧ (art26CustodyDutyAndCompensation.expected .established .established .established .established).2 = .established ∧
    (art26CustodyDutyAndCompensation.expected .established .established .negated .established).1 = .negated ∧ (art26CustodyDutyAndCompensation.expected .established .established .negated .established).2 = .established ∧
    (art26CustodyDutyAndCompensation.expected .established .established .undetermined .established).1 = .undetermined ∧ (art26CustodyDutyAndCompensation.expected .established .established .undetermined .established).2 = .established ∧
    (art26CustodyDutyAndCompensation.expected .established .established .established .undetermined).1 = .established ∧ (art26CustodyDutyAndCompensation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art26_custody_duty_and_compensation_components_distinct :
    (art26CustodyDutyAndCompensation.expected .established .established .established .negated).1 = .established ∧ (art26CustodyDutyAndCompensation.expected .established .established .established .negated).2 = .negated := by decide

theorem art26_custody_duty_and_compensation_gate_undetermined_witness :
    (art26CustodyDutyAndCompensation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art26CustodyDutyAndCompensation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art26CustodyDutyAndCompensation.expected .established .undetermined .established .established).1 = .established ∧ (art26CustodyDutyAndCompensation.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art26CustodyDutyAndCompensation.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art26CustodyDutyAndCompensation.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art26_custody_duty_and_compensation_provision_article : art26CustodyDutyAndCompensation.provision.article = .ordinary 26 := by decide

theorem art26_third_party_custody_entrustment_states :
    art26ThirdPartyCustodyEntrustment.expected .established .established = .established ∧
    art26ThirdPartyCustodyEntrustment.expected .established .negated = .negated ∧
    art26ThirdPartyCustodyEntrustment.expected .established .undetermined = .undetermined := by decide

theorem art26_third_party_custody_entrustment_established_iff (seizedPropertyCustodyCase : FactStatus) (mayEntrustThirdPartyCustody : FactStatus) :
    art26ThirdPartyCustodyEntrustment.expected seizedPropertyCustodyCase mayEntrustThirdPartyCustody = .established ↔ (seizedPropertyCustodyCase = .established ∧ mayEntrustThirdPartyCustody = .established) := by
  cases seizedPropertyCustodyCase <;> cases mayEntrustThirdPartyCustody <;> decide

theorem art26_third_party_custody_entrustment_negated_iff (seizedPropertyCustodyCase : FactStatus) (mayEntrustThirdPartyCustody : FactStatus) :
    art26ThirdPartyCustodyEntrustment.expected seizedPropertyCustodyCase mayEntrustThirdPartyCustody = .negated ↔ (seizedPropertyCustodyCase = .established ∧ mayEntrustThirdPartyCustody = .negated) := by
  cases seizedPropertyCustodyCase <;> cases mayEntrustThirdPartyCustody <;> decide

theorem art26_third_party_custody_entrustment_gate_undetermined_witness :
    art26ThirdPartyCustodyEntrustment.expected .undetermined .established = .undetermined := by decide

theorem art26_third_party_custody_entrustment_provision_article : art26ThirdPartyCustodyEntrustment.provision.article = .ordinary 26 := by decide

theorem art26_third_party_damage_prohibition_states :
    art26ThirdPartyDamageProhibition.expected .established .established = .established ∧
    art26ThirdPartyDamageProhibition.expected .established .negated = .negated ∧
    art26ThirdPartyDamageProhibition.expected .established .undetermined = .undetermined := by decide

theorem art26_third_party_damage_prohibition_established_iff (thirdPartyCustodyCase : FactStatus) (thirdPartyDamageOrUnauthorisedTransferOrDisposal : FactStatus) :
    art26ThirdPartyDamageProhibition.expected thirdPartyCustodyCase thirdPartyDamageOrUnauthorisedTransferOrDisposal = .established ↔ (thirdPartyCustodyCase = .established ∧ thirdPartyDamageOrUnauthorisedTransferOrDisposal = .established) := by
  cases thirdPartyCustodyCase <;> cases thirdPartyDamageOrUnauthorisedTransferOrDisposal <;> decide

theorem art26_third_party_damage_prohibition_negated_iff (thirdPartyCustodyCase : FactStatus) (thirdPartyDamageOrUnauthorisedTransferOrDisposal : FactStatus) :
    art26ThirdPartyDamageProhibition.expected thirdPartyCustodyCase thirdPartyDamageOrUnauthorisedTransferOrDisposal = .negated ↔ (thirdPartyCustodyCase = .established ∧ thirdPartyDamageOrUnauthorisedTransferOrDisposal = .negated) := by
  cases thirdPartyCustodyCase <;> cases thirdPartyDamageOrUnauthorisedTransferOrDisposal <;> decide

theorem art26_third_party_damage_prohibition_gate_undetermined_witness :
    art26ThirdPartyDamageProhibition.expected .undetermined .established = .undetermined := by decide

theorem art26_third_party_damage_prohibition_provision_article : art26ThirdPartyDamageProhibition.provision.article = .ordinary 26 := by decide

theorem art26_prior_compensation_and_recourse_states :
    (art26PriorCompensationAndRecourse.expected .established .established .established).1 = .established ∧ (art26PriorCompensationAndRecourse.expected .established .established .established).2 = .established ∧
    (art26PriorCompensationAndRecourse.expected .established .negated .established).1 = .negated ∧ (art26PriorCompensationAndRecourse.expected .established .negated .established).2 = .undetermined ∧
    (art26PriorCompensationAndRecourse.expected .established .undetermined .established).1 = .undetermined ∧ (art26PriorCompensationAndRecourse.expected .established .undetermined .established).2 = .undetermined ∧
    (art26PriorCompensationAndRecourse.expected .established .established .undetermined).1 = .established ∧ (art26PriorCompensationAndRecourse.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art26_prior_compensation_and_recourse_components_distinct :
    (art26PriorCompensationAndRecourse.expected .established .established .negated).1 = .established ∧ (art26PriorCompensationAndRecourse.expected .established .established .negated).2 = .negated := by decide

theorem art26_prior_compensation_and_recourse_gate_undetermined_witness :
    (art26PriorCompensationAndRecourse.expected .undetermined .established .established).1 = .undetermined ∧ (art26PriorCompensationAndRecourse.expected .undetermined .established .established).2 = .undetermined ∧
    (art26PriorCompensationAndRecourse.expected .established .undetermined .established).1 = .undetermined ∧ (art26PriorCompensationAndRecourse.expected .established .undetermined .established).2 = .undetermined ∧
    (art26PriorCompensationAndRecourse.expected .undetermined .undetermined .established).1 = .undetermined ∧ (art26PriorCompensationAndRecourse.expected .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art26_prior_compensation_and_recourse_provision_article : art26PriorCompensationAndRecourse.provision.article = .ordinary 26 := by decide

theorem art26_custody_cost_bearing_states :
    art26CustodyCostBearing.expected .established .established = .established ∧
    art26CustodyCostBearing.expected .established .negated = .negated ∧
    art26CustodyCostBearing.expected .established .undetermined = .undetermined := by decide

theorem art26_custody_cost_bearing_established_iff (custodyCostIncurredBySeizureOrDetention : FactStatus) (custodyCostBorneByAgency : FactStatus) :
    art26CustodyCostBearing.expected custodyCostIncurredBySeizureOrDetention custodyCostBorneByAgency = .established ↔ (custodyCostIncurredBySeizureOrDetention = .established ∧ custodyCostBorneByAgency = .established) := by
  cases custodyCostIncurredBySeizureOrDetention <;> cases custodyCostBorneByAgency <;> decide

theorem art26_custody_cost_bearing_negated_iff (custodyCostIncurredBySeizureOrDetention : FactStatus) (custodyCostBorneByAgency : FactStatus) :
    art26CustodyCostBearing.expected custodyCostIncurredBySeizureOrDetention custodyCostBorneByAgency = .negated ↔ (custodyCostIncurredBySeizureOrDetention = .established ∧ custodyCostBorneByAgency = .negated) := by
  cases custodyCostIncurredBySeizureOrDetention <;> cases custodyCostBorneByAgency <;> decide

theorem art26_custody_cost_bearing_gate_undetermined_witness :
    art26CustodyCostBearing.expected .undetermined .established = .undetermined := by decide

theorem art26_custody_cost_bearing_provision_article : art26CustodyCostBearing.provision.article = .ordinary 26 := by decide

theorem art27_timely_fact_finding_and_disposition_states :
    art27TimelyFactFindingAndDisposition.expected .established .established = .established ∧
    art27TimelyFactFindingAndDisposition.expected .established .negated = .negated ∧
    art27TimelyFactFindingAndDisposition.expected .established .undetermined = .undetermined := by decide

theorem art27_timely_fact_finding_and_disposition_established_iff (seizureOrDetentionTaken : FactStatus) (timelyFactFindingAndDispositionWithinStatutoryPeriod : FactStatus) :
    art27TimelyFactFindingAndDisposition.expected seizureOrDetentionTaken timelyFactFindingAndDispositionWithinStatutoryPeriod = .established ↔ (seizureOrDetentionTaken = .established ∧ timelyFactFindingAndDispositionWithinStatutoryPeriod = .established) := by
  cases seizureOrDetentionTaken <;> cases timelyFactFindingAndDispositionWithinStatutoryPeriod <;> decide

theorem art27_timely_fact_finding_and_disposition_negated_iff (seizureOrDetentionTaken : FactStatus) (timelyFactFindingAndDispositionWithinStatutoryPeriod : FactStatus) :
    art27TimelyFactFindingAndDisposition.expected seizureOrDetentionTaken timelyFactFindingAndDispositionWithinStatutoryPeriod = .negated ↔ (seizureOrDetentionTaken = .established ∧ timelyFactFindingAndDispositionWithinStatutoryPeriod = .negated) := by
  cases seizureOrDetentionTaken <;> cases timelyFactFindingAndDispositionWithinStatutoryPeriod <;> decide

theorem art27_timely_fact_finding_and_disposition_gate_undetermined_witness :
    art27TimelyFactFindingAndDisposition.expected .undetermined .established = .undetermined := by decide

theorem art27_timely_fact_finding_and_disposition_provision_article : art27TimelyFactFindingAndDisposition.provision.article = .ordinary 27 := by decide

theorem art27_confiscation_of_illegal_property_states :
    art27ConfiscationOfIllegalProperty.expected .established .established = .established ∧
    art27ConfiscationOfIllegalProperty.expected .established .negated = .negated ∧
    art27ConfiscationOfIllegalProperty.expected .established .undetermined = .undetermined := by decide

theorem art27_confiscation_of_illegal_property_established_iff (illegalFactsClearAndConfiscationDue : FactStatus) (confiscationOfIllegalProperty : FactStatus) :
    art27ConfiscationOfIllegalProperty.expected illegalFactsClearAndConfiscationDue confiscationOfIllegalProperty = .established ↔ (illegalFactsClearAndConfiscationDue = .established ∧ confiscationOfIllegalProperty = .established) := by
  cases illegalFactsClearAndConfiscationDue <;> cases confiscationOfIllegalProperty <;> decide

theorem art27_confiscation_of_illegal_property_negated_iff (illegalFactsClearAndConfiscationDue : FactStatus) (confiscationOfIllegalProperty : FactStatus) :
    art27ConfiscationOfIllegalProperty.expected illegalFactsClearAndConfiscationDue confiscationOfIllegalProperty = .negated ↔ (illegalFactsClearAndConfiscationDue = .established ∧ confiscationOfIllegalProperty = .negated) := by
  cases illegalFactsClearAndConfiscationDue <;> cases confiscationOfIllegalProperty <;> decide

theorem art27_confiscation_of_illegal_property_gate_undetermined_witness :
    art27ConfiscationOfIllegalProperty.expected .undetermined .established = .undetermined := by decide

theorem art27_confiscation_of_illegal_property_provision_article : art27ConfiscationOfIllegalProperty.provision.article = .ordinary 27 := by decide

theorem art27_lawful_destruction_states :
    art27LawfulDestruction.expected .established .established = .established ∧
    art27LawfulDestruction.expected .established .negated = .negated ∧
    art27LawfulDestruction.expected .established .undetermined = .undetermined := by decide

theorem art27_lawful_destruction_established_iff (destructionPrescribedByLawOrRegulation : FactStatus) (lawfulDestruction : FactStatus) :
    art27LawfulDestruction.expected destructionPrescribedByLawOrRegulation lawfulDestruction = .established ↔ (destructionPrescribedByLawOrRegulation = .established ∧ lawfulDestruction = .established) := by
  cases destructionPrescribedByLawOrRegulation <;> cases lawfulDestruction <;> decide

theorem art27_lawful_destruction_negated_iff (destructionPrescribedByLawOrRegulation : FactStatus) (lawfulDestruction : FactStatus) :
    art27LawfulDestruction.expected destructionPrescribedByLawOrRegulation lawfulDestruction = .negated ↔ (destructionPrescribedByLawOrRegulation = .established ∧ lawfulDestruction = .negated) := by
  cases destructionPrescribedByLawOrRegulation <;> cases lawfulDestruction <;> decide

theorem art27_lawful_destruction_gate_undetermined_witness :
    art27LawfulDestruction.expected .undetermined .established = .undetermined := by decide

theorem art27_lawful_destruction_provision_article : art27LawfulDestruction.provision.article = .ordinary 27 := by decide

theorem art27_release_decision_branch_states :
    art27ReleaseDecisionBranch.expected .established .established = .established ∧
    art27ReleaseDecisionBranch.expected .established .negated = .negated ∧
    art27ReleaseDecisionBranch.expected .established .undetermined = .undetermined := by decide

theorem art27_release_decision_branch_established_iff (releaseOfSeizureOrDetentionDue : FactStatus) (decisionToReleaseSeizureOrDetention : FactStatus) :
    art27ReleaseDecisionBranch.expected releaseOfSeizureOrDetentionDue decisionToReleaseSeizureOrDetention = .established ↔ (releaseOfSeizureOrDetentionDue = .established ∧ decisionToReleaseSeizureOrDetention = .established) := by
  cases releaseOfSeizureOrDetentionDue <;> cases decisionToReleaseSeizureOrDetention <;> decide

theorem art27_release_decision_branch_negated_iff (releaseOfSeizureOrDetentionDue : FactStatus) (decisionToReleaseSeizureOrDetention : FactStatus) :
    art27ReleaseDecisionBranch.expected releaseOfSeizureOrDetentionDue decisionToReleaseSeizureOrDetention = .negated ↔ (releaseOfSeizureOrDetentionDue = .established ∧ decisionToReleaseSeizureOrDetention = .negated) := by
  cases releaseOfSeizureOrDetentionDue <;> cases decisionToReleaseSeizureOrDetention <;> decide

theorem art27_release_decision_branch_gate_undetermined_witness :
    art27ReleaseDecisionBranch.expected .undetermined .established = .undetermined := by decide

theorem art27_release_decision_branch_provision_article : art27ReleaseDecisionBranch.provision.article = .ordinary 27 := by decide

theorem art28_release_decision_on_enumerated_ground_states :
    art28ReleaseDecisionOnEnumeratedGround.expected .established .established = .established ∧
    art28ReleaseDecisionOnEnumeratedGround.expected .established .negated = .negated ∧
    art28ReleaseDecisionOnEnumeratedGround.expected .established .undetermined = .undetermined := by decide

theorem art28_release_decision_on_enumerated_ground_established_iff (statutoryReleaseGroundEstablished : FactStatus) (timelyDecisionToReleaseSeizureOrDetention : FactStatus) :
    art28ReleaseDecisionOnEnumeratedGround.expected statutoryReleaseGroundEstablished timelyDecisionToReleaseSeizureOrDetention = .established ↔ (statutoryReleaseGroundEstablished = .established ∧ timelyDecisionToReleaseSeizureOrDetention = .established) := by
  cases statutoryReleaseGroundEstablished <;> cases timelyDecisionToReleaseSeizureOrDetention <;> decide

theorem art28_release_decision_on_enumerated_ground_negated_iff (statutoryReleaseGroundEstablished : FactStatus) (timelyDecisionToReleaseSeizureOrDetention : FactStatus) :
    art28ReleaseDecisionOnEnumeratedGround.expected statutoryReleaseGroundEstablished timelyDecisionToReleaseSeizureOrDetention = .negated ↔ (statutoryReleaseGroundEstablished = .established ∧ timelyDecisionToReleaseSeizureOrDetention = .negated) := by
  cases statutoryReleaseGroundEstablished <;> cases timelyDecisionToReleaseSeizureOrDetention <;> decide

theorem art28_release_decision_on_enumerated_ground_gate_undetermined_witness :
    art28ReleaseDecisionOnEnumeratedGround.expected .undetermined .established = .undetermined := by decide

theorem art28_release_decision_on_enumerated_ground_provision_article : art28ReleaseDecisionOnEnumeratedGround.provision.article = .ordinary 28 := by decide

theorem art28_immediate_return_and_proceeds_states :
    (art28ImmediateReturnAndProceeds.expected .established .established .established .established).1 = .established ∧ (art28ImmediateReturnAndProceeds.expected .established .established .established .established).2 = .established ∧
    (art28ImmediateReturnAndProceeds.expected .established .established .negated .established).1 = .negated ∧ (art28ImmediateReturnAndProceeds.expected .established .established .negated .established).2 = .established ∧
    (art28ImmediateReturnAndProceeds.expected .established .established .undetermined .established).1 = .undetermined ∧ (art28ImmediateReturnAndProceeds.expected .established .established .undetermined .established).2 = .established ∧
    (art28ImmediateReturnAndProceeds.expected .established .established .established .undetermined).1 = .established ∧ (art28ImmediateReturnAndProceeds.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art28_immediate_return_and_proceeds_components_distinct :
    (art28ImmediateReturnAndProceeds.expected .established .established .established .negated).1 = .established ∧ (art28ImmediateReturnAndProceeds.expected .established .established .established .negated).2 = .negated := by decide

theorem art28_immediate_return_and_proceeds_gate_undetermined_witness :
    (art28ImmediateReturnAndProceeds.expected .undetermined .established .established .established).1 = .undetermined ∧ (art28ImmediateReturnAndProceeds.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art28ImmediateReturnAndProceeds.expected .established .undetermined .established .established).1 = .established ∧ (art28ImmediateReturnAndProceeds.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art28ImmediateReturnAndProceeds.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art28ImmediateReturnAndProceeds.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art28_immediate_return_and_proceeds_provision_article : art28ImmediateReturnAndProceeds.provision.article = .ordinary 28 := by decide

theorem art28_low_sale_price_compensation_states :
    art28LowSalePriceCompensation.expected .established .established .established = .established ∧
    art28LowSalePriceCompensation.expected .established .established .negated = .negated ∧
    art28LowSalePriceCompensation.expected .established .established .undetermined = .undetermined := by decide

theorem art28_low_sale_price_compensation_established_iff (salePriceClearlyBelowMarketPrice : FactStatus) (lossToParty : FactStatus) (dutyToCompensate : FactStatus) :
    art28LowSalePriceCompensation.expected salePriceClearlyBelowMarketPrice lossToParty dutyToCompensate = .established ↔ ((salePriceClearlyBelowMarketPrice = .established ∧ lossToParty = .established) ∧ dutyToCompensate = .established) := by
  cases salePriceClearlyBelowMarketPrice <;> cases lossToParty <;> cases dutyToCompensate <;> decide

theorem art28_low_sale_price_compensation_negated_iff (salePriceClearlyBelowMarketPrice : FactStatus) (lossToParty : FactStatus) (dutyToCompensate : FactStatus) :
    art28LowSalePriceCompensation.expected salePriceClearlyBelowMarketPrice lossToParty dutyToCompensate = .negated ↔ ((salePriceClearlyBelowMarketPrice = .established ∧ lossToParty = .established) ∧ dutyToCompensate = .negated) := by
  cases salePriceClearlyBelowMarketPrice <;> cases lossToParty <;> cases dutyToCompensate <;> decide

theorem art28_low_sale_price_compensation_gate_undetermined_witness :
    art28LowSalePriceCompensation.expected .established .undetermined .established = .undetermined ∧
    art28LowSalePriceCompensation.expected .undetermined .established .established = .undetermined ∧
    art28LowSalePriceCompensation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art28_low_sale_price_compensation_provision_article : art28LowSalePriceCompensation.provision.article = .ordinary 28 := by decide

theorem art29_freeze_by_statutory_agency_states :
    art29FreezeByStatutoryAgency.expected .established .established = .established ∧
    art29FreezeByStatutoryAgency.expected .established .negated = .negated ∧
    art29FreezeByStatutoryAgency.expected .established .undetermined = .undetermined := by decide

theorem art29_freeze_by_statutory_agency_established_iff (freezeOfDepositsOrRemittances : FactStatus) (implementedByAgencyPrescribedByLaw : FactStatus) :
    art29FreezeByStatutoryAgency.expected freezeOfDepositsOrRemittances implementedByAgencyPrescribedByLaw = .established ↔ (freezeOfDepositsOrRemittances = .established ∧ implementedByAgencyPrescribedByLaw = .established) := by
  cases freezeOfDepositsOrRemittances <;> cases implementedByAgencyPrescribedByLaw <;> decide

theorem art29_freeze_by_statutory_agency_negated_iff (freezeOfDepositsOrRemittances : FactStatus) (implementedByAgencyPrescribedByLaw : FactStatus) :
    art29FreezeByStatutoryAgency.expected freezeOfDepositsOrRemittances implementedByAgencyPrescribedByLaw = .negated ↔ (freezeOfDepositsOrRemittances = .established ∧ implementedByAgencyPrescribedByLaw = .negated) := by
  cases freezeOfDepositsOrRemittances <;> cases implementedByAgencyPrescribedByLaw <;> decide

theorem art29_freeze_by_statutory_agency_gate_undetermined_witness :
    art29FreezeByStatutoryAgency.expected .undetermined .established = .undetermined := by decide

theorem art29_freeze_by_statutory_agency_provision_article : art29FreezeByStatutoryAgency.provision.article = .ordinary 29 := by decide

theorem art29_no_delegation_and_no_other_freeze_states :
    (art29NoDelegationAndNoOtherFreeze.expected .established .established .established).1 = .established ∧ (art29NoDelegationAndNoOtherFreeze.expected .established .established .established).2 = .established ∧
    (art29NoDelegationAndNoOtherFreeze.expected .established .negated .established).1 = .negated ∧ (art29NoDelegationAndNoOtherFreeze.expected .established .negated .established).2 = .established ∧
    (art29NoDelegationAndNoOtherFreeze.expected .established .undetermined .established).1 = .undetermined ∧ (art29NoDelegationAndNoOtherFreeze.expected .established .undetermined .established).2 = .established ∧
    (art29NoDelegationAndNoOtherFreeze.expected .established .established .undetermined).1 = .established ∧ (art29NoDelegationAndNoOtherFreeze.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art29_no_delegation_and_no_other_freeze_components_distinct :
    (art29NoDelegationAndNoOtherFreeze.expected .established .established .negated).1 = .established ∧ (art29NoDelegationAndNoOtherFreeze.expected .established .established .negated).2 = .negated := by decide

theorem art29_no_delegation_and_no_other_freeze_gate_undetermined_witness :
    (art29NoDelegationAndNoOtherFreeze.expected .undetermined .established .established).1 = .undetermined ∧ (art29NoDelegationAndNoOtherFreeze.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art29_no_delegation_and_no_other_freeze_provision_article : art29NoDelegationAndNoOtherFreeze.provision.article = .ordinary 29 := by decide

theorem art29_amount_proportionality_states :
    art29AmountProportionality.expected .established .established = .established ∧
    art29AmountProportionality.expected .established .negated = .negated ∧
    art29AmountProportionality.expected .established .undetermined = .undetermined := by decide

theorem art29_amount_proportionality_established_iff (freezeOfDepositsOrRemittancesDecided : FactStatus) (amountCommensurateWithAmountInvolvedInViolation : FactStatus) :
    art29AmountProportionality.expected freezeOfDepositsOrRemittancesDecided amountCommensurateWithAmountInvolvedInViolation = .established ↔ (freezeOfDepositsOrRemittancesDecided = .established ∧ amountCommensurateWithAmountInvolvedInViolation = .established) := by
  cases freezeOfDepositsOrRemittancesDecided <;> cases amountCommensurateWithAmountInvolvedInViolation <;> decide

theorem art29_amount_proportionality_negated_iff (freezeOfDepositsOrRemittancesDecided : FactStatus) (amountCommensurateWithAmountInvolvedInViolation : FactStatus) :
    art29AmountProportionality.expected freezeOfDepositsOrRemittancesDecided amountCommensurateWithAmountInvolvedInViolation = .negated ↔ (freezeOfDepositsOrRemittancesDecided = .established ∧ amountCommensurateWithAmountInvolvedInViolation = .negated) := by
  cases freezeOfDepositsOrRemittancesDecided <;> cases amountCommensurateWithAmountInvolvedInViolation <;> decide

theorem art29_amount_proportionality_gate_undetermined_witness :
    art29AmountProportionality.expected .undetermined .established = .undetermined := by decide

theorem art29_amount_proportionality_provision_article : art29AmountProportionality.provision.article = .ordinary 29 := by decide

theorem art29_no_repeated_freeze_states :
    art29NoRepeatedFreeze.expected .established .established = .established ∧
    art29NoRepeatedFreeze.expected .established .negated = .negated ∧
    art29NoRepeatedFreeze.expected .established .undetermined = .undetermined := by decide

theorem art29_no_repeated_freeze_established_iff (alreadyLawfullyFrozenByOtherStateOrgan : FactStatus) (noRepeatedFreezeProhibition : FactStatus) :
    art29NoRepeatedFreeze.expected alreadyLawfullyFrozenByOtherStateOrgan noRepeatedFreezeProhibition = .established ↔ (alreadyLawfullyFrozenByOtherStateOrgan = .established ∧ noRepeatedFreezeProhibition = .established) := by
  cases alreadyLawfullyFrozenByOtherStateOrgan <;> cases noRepeatedFreezeProhibition <;> decide

theorem art29_no_repeated_freeze_negated_iff (alreadyLawfullyFrozenByOtherStateOrgan : FactStatus) (noRepeatedFreezeProhibition : FactStatus) :
    art29NoRepeatedFreeze.expected alreadyLawfullyFrozenByOtherStateOrgan noRepeatedFreezeProhibition = .negated ↔ (alreadyLawfullyFrozenByOtherStateOrgan = .established ∧ noRepeatedFreezeProhibition = .negated) := by
  cases alreadyLawfullyFrozenByOtherStateOrgan <;> cases noRepeatedFreezeProhibition <;> decide

theorem art29_no_repeated_freeze_gate_undetermined_witness :
    art29NoRepeatedFreeze.expected .undetermined .established = .undetermined := by decide

theorem art29_no_repeated_freeze_provision_article : art29NoRepeatedFreeze.provision.article = .ordinary 29 := by decide

theorem art30_freeze_procedure_and_notice_states :
    art30FreezeProcedureAndNotice.expected .established .established .established = .established ∧
    art30FreezeProcedureAndNotice.expected .established .established .negated = .negated ∧
    art30FreezeProcedureAndNotice.expected .established .established .undetermined = .undetermined := by decide

theorem art30_freeze_procedure_and_notice_established_iff (freezeDecidedAccordingToLaw : FactStatus) (proceduresOfArticle18ItemsObserved : FactStatus) (freezeNoticeDeliveredToFinancialInstitution : FactStatus) :
    art30FreezeProcedureAndNotice.expected freezeDecidedAccordingToLaw proceduresOfArticle18ItemsObserved freezeNoticeDeliveredToFinancialInstitution = .established ↔ ((freezeDecidedAccordingToLaw = .established ∧ proceduresOfArticle18ItemsObserved = .established) ∧ freezeNoticeDeliveredToFinancialInstitution = .established) := by
  cases freezeDecidedAccordingToLaw <;> cases proceduresOfArticle18ItemsObserved <;> cases freezeNoticeDeliveredToFinancialInstitution <;> decide

theorem art30_freeze_procedure_and_notice_negated_iff (freezeDecidedAccordingToLaw : FactStatus) (proceduresOfArticle18ItemsObserved : FactStatus) (freezeNoticeDeliveredToFinancialInstitution : FactStatus) :
    art30FreezeProcedureAndNotice.expected freezeDecidedAccordingToLaw proceduresOfArticle18ItemsObserved freezeNoticeDeliveredToFinancialInstitution = .negated ↔ ((freezeDecidedAccordingToLaw = .established ∧ proceduresOfArticle18ItemsObserved = .established) ∧ freezeNoticeDeliveredToFinancialInstitution = .negated) := by
  cases freezeDecidedAccordingToLaw <;> cases proceduresOfArticle18ItemsObserved <;> cases freezeNoticeDeliveredToFinancialInstitution <;> decide

theorem art30_freeze_procedure_and_notice_gate_undetermined_witness :
    art30FreezeProcedureAndNotice.expected .undetermined .established .established = .undetermined ∧
    art30FreezeProcedureAndNotice.expected .established .undetermined .established = .undetermined ∧
    art30FreezeProcedureAndNotice.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art30_freeze_procedure_and_notice_provision_article : art30FreezeProcedureAndNotice.provision.article = .ordinary 30 := by decide

theorem art30_financial_institution_immediate_freeze_duty_states :
    art30FinancialInstitutionImmediateFreezeDuty.expected .established .established = .established ∧
    art30FinancialInstitutionImmediateFreezeDuty.expected .established .negated = .negated ∧
    art30FinancialInstitutionImmediateFreezeDuty.expected .established .undetermined = .undetermined := by decide

theorem art30_financial_institution_immediate_freeze_duty_established_iff (lawfulFreezeNoticeReceived : FactStatus) (immediateFreezeNoDelayAndNoDisclosureBeforeFreeze : FactStatus) :
    art30FinancialInstitutionImmediateFreezeDuty.expected lawfulFreezeNoticeReceived immediateFreezeNoDelayAndNoDisclosureBeforeFreeze = .established ↔ (lawfulFreezeNoticeReceived = .established ∧ immediateFreezeNoDelayAndNoDisclosureBeforeFreeze = .established) := by
  cases lawfulFreezeNoticeReceived <;> cases immediateFreezeNoDelayAndNoDisclosureBeforeFreeze <;> decide

theorem art30_financial_institution_immediate_freeze_duty_negated_iff (lawfulFreezeNoticeReceived : FactStatus) (immediateFreezeNoDelayAndNoDisclosureBeforeFreeze : FactStatus) :
    art30FinancialInstitutionImmediateFreezeDuty.expected lawfulFreezeNoticeReceived immediateFreezeNoDelayAndNoDisclosureBeforeFreeze = .negated ↔ (lawfulFreezeNoticeReceived = .established ∧ immediateFreezeNoDelayAndNoDisclosureBeforeFreeze = .negated) := by
  cases lawfulFreezeNoticeReceived <;> cases immediateFreezeNoDelayAndNoDisclosureBeforeFreeze <;> decide

theorem art30_financial_institution_immediate_freeze_duty_gate_undetermined_witness :
    art30FinancialInstitutionImmediateFreezeDuty.expected .undetermined .established = .undetermined := by decide

theorem art30_financial_institution_immediate_freeze_duty_provision_article : art30FinancialInstitutionImmediateFreezeDuty.provision.article = .ordinary 30 := by decide

theorem art30_refusal_of_unlawful_freeze_request_states :
    art30RefusalOfUnlawfulFreezeRequest.expected .established .established = .established ∧
    art30RefusalOfUnlawfulFreezeRequest.expected .established .negated = .negated ∧
    art30RefusalOfUnlawfulFreezeRequest.expected .established .undetermined = .undetermined := by decide

theorem art30_refusal_of_unlawful_freeze_request_established_iff (requestByAgencyOrOrganisationNotPrescribedByLaw : FactStatus) (financialInstitutionShallRefuse : FactStatus) :
    art30RefusalOfUnlawfulFreezeRequest.expected requestByAgencyOrOrganisationNotPrescribedByLaw financialInstitutionShallRefuse = .established ↔ (requestByAgencyOrOrganisationNotPrescribedByLaw = .established ∧ financialInstitutionShallRefuse = .established) := by
  cases requestByAgencyOrOrganisationNotPrescribedByLaw <;> cases financialInstitutionShallRefuse <;> decide

theorem art30_refusal_of_unlawful_freeze_request_negated_iff (requestByAgencyOrOrganisationNotPrescribedByLaw : FactStatus) (financialInstitutionShallRefuse : FactStatus) :
    art30RefusalOfUnlawfulFreezeRequest.expected requestByAgencyOrOrganisationNotPrescribedByLaw financialInstitutionShallRefuse = .negated ↔ (requestByAgencyOrOrganisationNotPrescribedByLaw = .established ∧ financialInstitutionShallRefuse = .negated) := by
  cases requestByAgencyOrOrganisationNotPrescribedByLaw <;> cases financialInstitutionShallRefuse <;> decide

theorem art30_refusal_of_unlawful_freeze_request_gate_undetermined_witness :
    art30RefusalOfUnlawfulFreezeRequest.expected .undetermined .established = .undetermined := by decide

theorem art30_refusal_of_unlawful_freeze_request_provision_article : art30RefusalOfUnlawfulFreezeRequest.provision.article = .ordinary 30 := by decide

theorem art31_freeze_decision_delivery_states :
    art31FreezeDecisionDelivery.expected .established .established = .established ∧
    art31FreezeDecisionDelivery.expected .established .negated = .negated ∧
    art31FreezeDecisionDelivery.expected .established .undetermined = .undetermined := by decide

theorem art31_freeze_decision_delivery_established_iff (freezeDecidedAccordingToLaw : FactStatus) (deliveryOfFreezeDecisionWithinThreeDays : FactStatus) :
    art31FreezeDecisionDelivery.expected freezeDecidedAccordingToLaw deliveryOfFreezeDecisionWithinThreeDays = .established ↔ (freezeDecidedAccordingToLaw = .established ∧ deliveryOfFreezeDecisionWithinThreeDays = .established) := by
  cases freezeDecidedAccordingToLaw <;> cases deliveryOfFreezeDecisionWithinThreeDays <;> decide

theorem art31_freeze_decision_delivery_negated_iff (freezeDecidedAccordingToLaw : FactStatus) (deliveryOfFreezeDecisionWithinThreeDays : FactStatus) :
    art31FreezeDecisionDelivery.expected freezeDecidedAccordingToLaw deliveryOfFreezeDecisionWithinThreeDays = .negated ↔ (freezeDecidedAccordingToLaw = .established ∧ deliveryOfFreezeDecisionWithinThreeDays = .negated) := by
  cases freezeDecidedAccordingToLaw <;> cases deliveryOfFreezeDecisionWithinThreeDays <;> decide

theorem art31_freeze_decision_delivery_gate_undetermined_witness :
    art31FreezeDecisionDelivery.expected .undetermined .established = .undetermined := by decide

theorem art31_freeze_decision_delivery_provision_article : art31FreezeDecisionDelivery.provision.article = .ordinary 31 := by decide

theorem art31_freeze_decision_contents_states :
    art31FreezeDecisionContents.expected .established .established = .established ∧
    art31FreezeDecisionContents.expected .established .negated = .negated ∧
    art31FreezeDecisionContents.expected .established .undetermined = .undetermined := by decide

theorem art31_freeze_decision_contents_established_iff (freezeDecisionToBeIssued : FactStatus) (statutoryItemsToBeStatedInFreezeDecision : FactStatus) :
    art31FreezeDecisionContents.expected freezeDecisionToBeIssued statutoryItemsToBeStatedInFreezeDecision = .established ↔ (freezeDecisionToBeIssued = .established ∧ statutoryItemsToBeStatedInFreezeDecision = .established) := by
  cases freezeDecisionToBeIssued <;> cases statutoryItemsToBeStatedInFreezeDecision <;> decide

theorem art31_freeze_decision_contents_negated_iff (freezeDecisionToBeIssued : FactStatus) (statutoryItemsToBeStatedInFreezeDecision : FactStatus) :
    art31FreezeDecisionContents.expected freezeDecisionToBeIssued statutoryItemsToBeStatedInFreezeDecision = .negated ↔ (freezeDecisionToBeIssued = .established ∧ statutoryItemsToBeStatedInFreezeDecision = .negated) := by
  cases freezeDecisionToBeIssued <;> cases statutoryItemsToBeStatedInFreezeDecision <;> decide

theorem art31_freeze_decision_contents_gate_undetermined_witness :
    art31FreezeDecisionContents.expected .undetermined .established = .undetermined := by decide

theorem art31_freeze_decision_contents_provision_article : art31FreezeDecisionContents.provision.article = .ordinary 31 := by decide

theorem art32_freeze_disposition_period_states :
    (art32FreezeDispositionPeriod.expected .established .established .established .established .established).1 = .established ∧ (art32FreezeDispositionPeriod.expected .established .established .established .established .established).2 = .undetermined ∧
    (art32FreezeDispositionPeriod.expected .established .established .established .negated .established).1 = .negated ∧ (art32FreezeDispositionPeriod.expected .established .established .established .negated .established).2 = .undetermined ∧
    (art32FreezeDispositionPeriod.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art32FreezeDispositionPeriod.expected .established .established .established .undetermined .established).2 = .undetermined ∧
    (art32FreezeDispositionPeriod.expected .established .established .established .established .undetermined).1 = .established ∧ (art32FreezeDispositionPeriod.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art32_freeze_disposition_period_components_distinct :
    (art32FreezeDispositionPeriod.expected .established .established .established .established .established).1 = .established ∧ (art32FreezeDispositionPeriod.expected .established .established .established .established .established).2 = .undetermined := by decide

theorem art32_freeze_disposition_period_gate_undetermined_witness :
    (art32FreezeDispositionPeriod.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art32FreezeDispositionPeriod.expected .undetermined .established .established .established .established).2 = .undetermined ∧
    (art32FreezeDispositionPeriod.expected .established .undetermined .established .established .established).1 = .established ∧ (art32FreezeDispositionPeriod.expected .established .undetermined .established .established .established).2 = .undetermined ∧
    (art32FreezeDispositionPeriod.expected .established .established .undetermined .established .established).1 = .established ∧ (art32FreezeDispositionPeriod.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art32FreezeDispositionPeriod.expected .undetermined .undetermined .undetermined .established .established).1 = .undetermined ∧ (art32FreezeDispositionPeriod.expected .undetermined .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art32_freeze_disposition_period_provision_article : art32FreezeDispositionPeriod.provision.article = .ordinary 32 := by decide

theorem art32_extension_notice_duty_states :
    art32ExtensionNoticeDuty.expected .established .established = .established ∧
    art32ExtensionNoticeDuty.expected .established .negated = .negated ∧
    art32ExtensionNoticeDuty.expected .established .undetermined = .undetermined := by decide

theorem art32_extension_notice_duty_established_iff (extensionOfFreezeDecided : FactStatus) (timelyWrittenNoticeToPartyAndStatementOfReasons : FactStatus) :
    art32ExtensionNoticeDuty.expected extensionOfFreezeDecided timelyWrittenNoticeToPartyAndStatementOfReasons = .established ↔ (extensionOfFreezeDecided = .established ∧ timelyWrittenNoticeToPartyAndStatementOfReasons = .established) := by
  cases extensionOfFreezeDecided <;> cases timelyWrittenNoticeToPartyAndStatementOfReasons <;> decide

theorem art32_extension_notice_duty_negated_iff (extensionOfFreezeDecided : FactStatus) (timelyWrittenNoticeToPartyAndStatementOfReasons : FactStatus) :
    art32ExtensionNoticeDuty.expected extensionOfFreezeDecided timelyWrittenNoticeToPartyAndStatementOfReasons = .negated ↔ (extensionOfFreezeDecided = .established ∧ timelyWrittenNoticeToPartyAndStatementOfReasons = .negated) := by
  cases extensionOfFreezeDecided <;> cases timelyWrittenNoticeToPartyAndStatementOfReasons <;> decide

theorem art32_extension_notice_duty_gate_undetermined_witness :
    art32ExtensionNoticeDuty.expected .undetermined .established = .undetermined := by decide

theorem art32_extension_notice_duty_provision_article : art32ExtensionNoticeDuty.provision.article = .ordinary 32 := by decide

theorem art33_release_of_freeze_on_enumerated_ground_states :
    art33ReleaseOfFreezeOnEnumeratedGround.expected .established .established = .established ∧
    art33ReleaseOfFreezeOnEnumeratedGround.expected .established .negated = .negated ∧
    art33ReleaseOfFreezeOnEnumeratedGround.expected .established .undetermined = .undetermined := by decide

theorem art33_release_of_freeze_on_enumerated_ground_established_iff (statutoryFreezeReleaseGroundEstablished : FactStatus) (timelyDecisionToReleaseFreeze : FactStatus) :
    art33ReleaseOfFreezeOnEnumeratedGround.expected statutoryFreezeReleaseGroundEstablished timelyDecisionToReleaseFreeze = .established ↔ (statutoryFreezeReleaseGroundEstablished = .established ∧ timelyDecisionToReleaseFreeze = .established) := by
  cases statutoryFreezeReleaseGroundEstablished <;> cases timelyDecisionToReleaseFreeze <;> decide

theorem art33_release_of_freeze_on_enumerated_ground_negated_iff (statutoryFreezeReleaseGroundEstablished : FactStatus) (timelyDecisionToReleaseFreeze : FactStatus) :
    art33ReleaseOfFreezeOnEnumeratedGround.expected statutoryFreezeReleaseGroundEstablished timelyDecisionToReleaseFreeze = .negated ↔ (statutoryFreezeReleaseGroundEstablished = .established ∧ timelyDecisionToReleaseFreeze = .negated) := by
  cases statutoryFreezeReleaseGroundEstablished <;> cases timelyDecisionToReleaseFreeze <;> decide

theorem art33_release_of_freeze_on_enumerated_ground_gate_undetermined_witness :
    art33ReleaseOfFreezeOnEnumeratedGround.expected .undetermined .established = .undetermined := by decide

theorem art33_release_of_freeze_on_enumerated_ground_provision_article : art33ReleaseOfFreezeOnEnumeratedGround.provision.article = .ordinary 33 := by decide

theorem art33_notification_and_immediate_release_states :
    (art33NotificationAndImmediateRelease.expected .established .established .established).1 = .established ∧ (art33NotificationAndImmediateRelease.expected .established .established .established).2 = .established ∧
    (art33NotificationAndImmediateRelease.expected .established .negated .established).1 = .negated ∧ (art33NotificationAndImmediateRelease.expected .established .negated .established).2 = .established ∧
    (art33NotificationAndImmediateRelease.expected .established .undetermined .established).1 = .undetermined ∧ (art33NotificationAndImmediateRelease.expected .established .undetermined .established).2 = .established ∧
    (art33NotificationAndImmediateRelease.expected .established .established .undetermined).1 = .established ∧ (art33NotificationAndImmediateRelease.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art33_notification_and_immediate_release_components_distinct :
    (art33NotificationAndImmediateRelease.expected .established .established .negated).1 = .established ∧ (art33NotificationAndImmediateRelease.expected .established .established .negated).2 = .negated := by decide

theorem art33_notification_and_immediate_release_gate_undetermined_witness :
    (art33NotificationAndImmediateRelease.expected .undetermined .established .established).1 = .undetermined ∧ (art33NotificationAndImmediateRelease.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art33_notification_and_immediate_release_provision_article : art33NotificationAndImmediateRelease.provision.article = .ordinary 33 := by decide

theorem art33_automatic_release_on_expiry_states :
    art33AutomaticReleaseOnExpiry.expected .established .established = .established ∧
    art33AutomaticReleaseOnExpiry.expected .established .negated = .negated ∧
    art33AutomaticReleaseOnExpiry.expected .established .undetermined = .undetermined := by decide

theorem art33_automatic_release_on_expiry_established_iff (agencyOverdueWithoutDispositionOrReleaseDecision : FactStatus) (financialInstitutionReleasesFreezeOnExpiry : FactStatus) :
    art33AutomaticReleaseOnExpiry.expected agencyOverdueWithoutDispositionOrReleaseDecision financialInstitutionReleasesFreezeOnExpiry = .established ↔ (agencyOverdueWithoutDispositionOrReleaseDecision = .established ∧ financialInstitutionReleasesFreezeOnExpiry = .established) := by
  cases agencyOverdueWithoutDispositionOrReleaseDecision <;> cases financialInstitutionReleasesFreezeOnExpiry <;> decide

theorem art33_automatic_release_on_expiry_negated_iff (agencyOverdueWithoutDispositionOrReleaseDecision : FactStatus) (financialInstitutionReleasesFreezeOnExpiry : FactStatus) :
    art33AutomaticReleaseOnExpiry.expected agencyOverdueWithoutDispositionOrReleaseDecision financialInstitutionReleasesFreezeOnExpiry = .negated ↔ (agencyOverdueWithoutDispositionOrReleaseDecision = .established ∧ financialInstitutionReleasesFreezeOnExpiry = .negated) := by
  cases agencyOverdueWithoutDispositionOrReleaseDecision <;> cases financialInstitutionReleasesFreezeOnExpiry <;> decide

theorem art33_automatic_release_on_expiry_gate_undetermined_witness :
    art33AutomaticReleaseOnExpiry.expected .undetermined .established = .undetermined := by decide

theorem art33_automatic_release_on_expiry_provision_article : art33AutomaticReleaseOnExpiry.provision.article = .ordinary 33 := by decide

theorem art34_agency_enforcement_power_states :
    art34AgencyEnforcementPower.expected .established .established .established .established = .established ∧
    art34AgencyEnforcementPower.expected .established .established .established .negated = .negated ∧
    art34AgencyEnforcementPower.expected .established .established .established .undetermined = .undetermined := by decide

theorem art34_agency_enforcement_power_established_iff (administrativeDecisionLawfullyMade : FactStatus) (partyFailsToPerformWithinDecidedPeriod : FactStatus) (agencyHasAdministrativeEnforcementPower : FactStatus) (enforcementAccordingToThisChapter : FactStatus) :
    art34AgencyEnforcementPower.expected administrativeDecisionLawfullyMade partyFailsToPerformWithinDecidedPeriod agencyHasAdministrativeEnforcementPower enforcementAccordingToThisChapter = .established ↔ (((administrativeDecisionLawfullyMade = .established ∧ partyFailsToPerformWithinDecidedPeriod = .established) ∧ agencyHasAdministrativeEnforcementPower = .established) ∧ enforcementAccordingToThisChapter = .established) := by
  cases administrativeDecisionLawfullyMade <;> cases partyFailsToPerformWithinDecidedPeriod <;> cases agencyHasAdministrativeEnforcementPower <;> cases enforcementAccordingToThisChapter <;> decide

theorem art34_agency_enforcement_power_gate_undetermined_witness :
    art34AgencyEnforcementPower.expected .undetermined .established .established .established = .undetermined ∧
    art34AgencyEnforcementPower.expected .established .established .undetermined .established = .undetermined ∧
    art34AgencyEnforcementPower.expected .established .undetermined .established .established = .undetermined ∧
    art34AgencyEnforcementPower.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art34_agency_enforcement_power_provision_article : art34AgencyEnforcementPower.provision.article = .ordinary 34 := by decide

theorem art35_prior_urging_duty_states :
    art35PriorUrgingDuty.expected .established .established = .established ∧
    art35PriorUrgingDuty.expected .established .negated = .negated ∧
    art35PriorUrgingDuty.expected .established .undetermined = .undetermined := by decide

theorem art35_prior_urging_duty_established_iff (beforeMakingEnforcementDecision : FactStatus) (priorWrittenUrgingWithStatutoryItems : FactStatus) :
    art35PriorUrgingDuty.expected beforeMakingEnforcementDecision priorWrittenUrgingWithStatutoryItems = .established ↔ (beforeMakingEnforcementDecision = .established ∧ priorWrittenUrgingWithStatutoryItems = .established) := by
  cases beforeMakingEnforcementDecision <;> cases priorWrittenUrgingWithStatutoryItems <;> decide

theorem art35_prior_urging_duty_negated_iff (beforeMakingEnforcementDecision : FactStatus) (priorWrittenUrgingWithStatutoryItems : FactStatus) :
    art35PriorUrgingDuty.expected beforeMakingEnforcementDecision priorWrittenUrgingWithStatutoryItems = .negated ↔ (beforeMakingEnforcementDecision = .established ∧ priorWrittenUrgingWithStatutoryItems = .negated) := by
  cases beforeMakingEnforcementDecision <;> cases priorWrittenUrgingWithStatutoryItems <;> decide

theorem art35_prior_urging_duty_gate_undetermined_witness :
    art35PriorUrgingDuty.expected .undetermined .established = .undetermined := by decide

theorem art35_prior_urging_duty_provision_article : art35PriorUrgingDuty.provision.article = .ordinary 35 := by decide

theorem art36_right_to_statement_and_defence_states :
    art36RightToStatementAndDefence.expected .established .established = .established ∧
    art36RightToStatementAndDefence.expected .established .negated = .negated ∧
    art36RightToStatementAndDefence.expected .established .undetermined = .undetermined := by decide

theorem art36_right_to_statement_and_defence_established_iff (partyReceivedUrgingNotice : FactStatus) (rightToStatementAndDefence : FactStatus) :
    art36RightToStatementAndDefence.expected partyReceivedUrgingNotice rightToStatementAndDefence = .established ↔ (partyReceivedUrgingNotice = .established ∧ rightToStatementAndDefence = .established) := by
  cases partyReceivedUrgingNotice <;> cases rightToStatementAndDefence <;> decide

theorem art36_right_to_statement_and_defence_negated_iff (partyReceivedUrgingNotice : FactStatus) (rightToStatementAndDefence : FactStatus) :
    art36RightToStatementAndDefence.expected partyReceivedUrgingNotice rightToStatementAndDefence = .negated ↔ (partyReceivedUrgingNotice = .established ∧ rightToStatementAndDefence = .negated) := by
  cases partyReceivedUrgingNotice <;> cases rightToStatementAndDefence <;> decide

theorem art36_right_to_statement_and_defence_gate_undetermined_witness :
    art36RightToStatementAndDefence.expected .undetermined .established = .undetermined := by decide

theorem art36_right_to_statement_and_defence_provision_article : art36RightToStatementAndDefence.provision.article = .ordinary 36 := by decide

theorem art36_hearing_recording_review_and_adoption_states :
    (art36HearingRecordingReviewAndAdoption.expected .established .established .established .established).1 = .established ∧ (art36HearingRecordingReviewAndAdoption.expected .established .established .established .established).2 = .established ∧
    (art36HearingRecordingReviewAndAdoption.expected .established .established .negated .established).1 = .negated ∧ (art36HearingRecordingReviewAndAdoption.expected .established .established .negated .established).2 = .established ∧
    (art36HearingRecordingReviewAndAdoption.expected .established .established .undetermined .established).1 = .undetermined ∧ (art36HearingRecordingReviewAndAdoption.expected .established .established .undetermined .established).2 = .established ∧
    (art36HearingRecordingReviewAndAdoption.expected .established .established .established .undetermined).1 = .established ∧ (art36HearingRecordingReviewAndAdoption.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art36_hearing_recording_review_and_adoption_components_distinct :
    (art36HearingRecordingReviewAndAdoption.expected .established .established .established .negated).1 = .established ∧ (art36HearingRecordingReviewAndAdoption.expected .established .established .established .negated).2 = .negated := by decide

theorem art36_hearing_recording_review_and_adoption_gate_undetermined_witness :
    (art36HearingRecordingReviewAndAdoption.expected .undetermined .established .established .established).1 = .undetermined ∧ (art36HearingRecordingReviewAndAdoption.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art36HearingRecordingReviewAndAdoption.expected .established .undetermined .established .established).1 = .established ∧ (art36HearingRecordingReviewAndAdoption.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art36HearingRecordingReviewAndAdoption.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art36HearingRecordingReviewAndAdoption.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art36_hearing_recording_review_and_adoption_provision_article : art36HearingRecordingReviewAndAdoption.provision.article = .ordinary 36 := by decide

theorem art38_service_of_urging_and_decision_states :
    (art38ServiceOfUrgingAndDecision.expected .established .established .established .established).1 = .established ∧ (art38ServiceOfUrgingAndDecision.expected .established .established .established .established).2 = .established ∧
    (art38ServiceOfUrgingAndDecision.expected .established .established .negated .established).1 = .negated ∧ (art38ServiceOfUrgingAndDecision.expected .established .established .negated .established).2 = .established ∧
    (art38ServiceOfUrgingAndDecision.expected .established .established .undetermined .established).1 = .undetermined ∧ (art38ServiceOfUrgingAndDecision.expected .established .established .undetermined .established).2 = .established ∧
    (art38ServiceOfUrgingAndDecision.expected .established .established .established .undetermined).1 = .established ∧ (art38ServiceOfUrgingAndDecision.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art38_service_of_urging_and_decision_components_distinct :
    (art38ServiceOfUrgingAndDecision.expected .established .established .established .negated).1 = .established ∧ (art38ServiceOfUrgingAndDecision.expected .established .established .established .negated).2 = .negated := by decide

theorem art38_service_of_urging_and_decision_gate_undetermined_witness :
    (art38ServiceOfUrgingAndDecision.expected .undetermined .established .established .established).1 = .undetermined ∧ (art38ServiceOfUrgingAndDecision.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art38ServiceOfUrgingAndDecision.expected .established .undetermined .established .established).1 = .established ∧ (art38ServiceOfUrgingAndDecision.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art38ServiceOfUrgingAndDecision.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art38ServiceOfUrgingAndDecision.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art38_service_of_urging_and_decision_provision_article : art38ServiceOfUrgingAndDecision.provision.article = .ordinary 38 := by decide

theorem art39_suspension_on_enumerated_ground_states :
    art39SuspensionOnEnumeratedGround.expected .established .established = .established ∧
    art39SuspensionOnEnumeratedGround.expected .established .negated = .negated ∧
    art39SuspensionOnEnumeratedGround.expected .established .undetermined = .undetermined := by decide

theorem art39_suspension_on_enumerated_ground_established_iff (statutorySuspensionGroundEstablished : FactStatus) (suspensionOfEnforcement : FactStatus) :
    art39SuspensionOnEnumeratedGround.expected statutorySuspensionGroundEstablished suspensionOfEnforcement = .established ↔ (statutorySuspensionGroundEstablished = .established ∧ suspensionOfEnforcement = .established) := by
  cases statutorySuspensionGroundEstablished <;> cases suspensionOfEnforcement <;> decide

theorem art39_suspension_on_enumerated_ground_negated_iff (statutorySuspensionGroundEstablished : FactStatus) (suspensionOfEnforcement : FactStatus) :
    art39SuspensionOnEnumeratedGround.expected statutorySuspensionGroundEstablished suspensionOfEnforcement = .negated ↔ (statutorySuspensionGroundEstablished = .established ∧ suspensionOfEnforcement = .negated) := by
  cases statutorySuspensionGroundEstablished <;> cases suspensionOfEnforcement <;> decide

theorem art39_suspension_on_enumerated_ground_gate_undetermined_witness :
    art39SuspensionOnEnumeratedGround.expected .undetermined .established = .undetermined := by decide

theorem art39_suspension_on_enumerated_ground_provision_article : art39SuspensionOnEnumeratedGround.provision.article = .ordinary 39 := by decide

theorem art39_resumption_and_three_year_cessation_states :
    (art39ResumptionAndThreeYearCessation.expected .established .established .established .established .established).1 = .established ∧ (art39ResumptionAndThreeYearCessation.expected .established .established .established .established .established).2 = .undetermined ∧
    (art39ResumptionAndThreeYearCessation.expected .established .established .established .negated .established).1 = .negated ∧ (art39ResumptionAndThreeYearCessation.expected .established .established .established .negated .established).2 = .undetermined ∧
    (art39ResumptionAndThreeYearCessation.expected .established .established .established .undetermined .established).1 = .undetermined ∧ (art39ResumptionAndThreeYearCessation.expected .established .established .established .undetermined .established).2 = .undetermined ∧
    (art39ResumptionAndThreeYearCessation.expected .established .established .established .established .undetermined).1 = .established ∧ (art39ResumptionAndThreeYearCessation.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art39_resumption_and_three_year_cessation_components_distinct :
    (art39ResumptionAndThreeYearCessation.expected .established .established .established .established .established).1 = .established ∧ (art39ResumptionAndThreeYearCessation.expected .established .established .established .established .established).2 = .undetermined := by decide

theorem art39_resumption_and_three_year_cessation_gate_undetermined_witness :
    (art39ResumptionAndThreeYearCessation.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art39ResumptionAndThreeYearCessation.expected .undetermined .established .established .established .established).2 = .undetermined ∧
    (art39ResumptionAndThreeYearCessation.expected .established .undetermined .established .established .established).1 = .established ∧ (art39ResumptionAndThreeYearCessation.expected .established .undetermined .established .established .established).2 = .undetermined ∧
    (art39ResumptionAndThreeYearCessation.expected .established .established .undetermined .established .established).1 = .established ∧ (art39ResumptionAndThreeYearCessation.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art39ResumptionAndThreeYearCessation.expected .undetermined .undetermined .undetermined .established .established).1 = .undetermined ∧ (art39ResumptionAndThreeYearCessation.expected .undetermined .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art39_resumption_and_three_year_cessation_provision_article : art39ResumptionAndThreeYearCessation.provision.article = .ordinary 39 := by decide

theorem art40_termination_on_enumerated_ground_states :
    art40TerminationOnEnumeratedGround.expected .established .established = .established ∧
    art40TerminationOnEnumeratedGround.expected .established .negated = .negated ∧
    art40TerminationOnEnumeratedGround.expected .established .undetermined = .undetermined := by decide

theorem art40_termination_on_enumerated_ground_established_iff (statutoryTerminationGroundEstablished : FactStatus) (terminationOfEnforcement : FactStatus) :
    art40TerminationOnEnumeratedGround.expected statutoryTerminationGroundEstablished terminationOfEnforcement = .established ↔ (statutoryTerminationGroundEstablished = .established ∧ terminationOfEnforcement = .established) := by
  cases statutoryTerminationGroundEstablished <;> cases terminationOfEnforcement <;> decide

theorem art40_termination_on_enumerated_ground_negated_iff (statutoryTerminationGroundEstablished : FactStatus) (terminationOfEnforcement : FactStatus) :
    art40TerminationOnEnumeratedGround.expected statutoryTerminationGroundEstablished terminationOfEnforcement = .negated ↔ (statutoryTerminationGroundEstablished = .established ∧ terminationOfEnforcement = .negated) := by
  cases statutoryTerminationGroundEstablished <;> cases terminationOfEnforcement <;> decide

theorem art40_termination_on_enumerated_ground_gate_undetermined_witness :
    art40TerminationOnEnumeratedGround.expected .undetermined .established = .undetermined := by decide

theorem art40_termination_on_enumerated_ground_provision_article : art40TerminationOnEnumeratedGround.provision.article = .ordinary 40 := by decide

theorem art41_restitution_or_compensation_states :
    (art41RestitutionOrCompensation.expected .established .established .established .established).1 = .established ∧ (art41RestitutionOrCompensation.expected .established .established .established .established).2 = .undetermined ∧
    (art41RestitutionOrCompensation.expected .established .established .negated .established).1 = .negated ∧ (art41RestitutionOrCompensation.expected .established .established .negated .established).2 = .undetermined ∧
    (art41RestitutionOrCompensation.expected .established .established .undetermined .established).1 = .undetermined ∧ (art41RestitutionOrCompensation.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art41RestitutionOrCompensation.expected .established .established .established .undetermined).1 = .established ∧ (art41RestitutionOrCompensation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art41_restitution_or_compensation_components_distinct :
    (art41RestitutionOrCompensation.expected .established .established .established .established).1 = .established ∧ (art41RestitutionOrCompensation.expected .established .established .established .established).2 = .undetermined := by decide

theorem art41_restitution_or_compensation_gate_undetermined_witness :
    (art41RestitutionOrCompensation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art41RestitutionOrCompensation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art41RestitutionOrCompensation.expected .established .undetermined .established .established).1 = .established ∧ (art41RestitutionOrCompensation.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art41RestitutionOrCompensation.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art41RestitutionOrCompensation.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art41_restitution_or_compensation_provision_article : art41RestitutionOrCompensation.provision.article = .ordinary 41 := by decide

theorem art42_execution_agreement_and_mitigation_states :
    (art42ExecutionAgreementAndMitigation.expected .established .established .established .established).1 = .established ∧ (art42ExecutionAgreementAndMitigation.expected .established .established .established .established).2 = .established ∧
    (art42ExecutionAgreementAndMitigation.expected .established .established .negated .established).1 = .negated ∧ (art42ExecutionAgreementAndMitigation.expected .established .established .negated .established).2 = .established ∧
    (art42ExecutionAgreementAndMitigation.expected .established .established .undetermined .established).1 = .undetermined ∧ (art42ExecutionAgreementAndMitigation.expected .established .established .undetermined .established).2 = .established ∧
    (art42ExecutionAgreementAndMitigation.expected .established .established .established .undetermined).1 = .established ∧ (art42ExecutionAgreementAndMitigation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art42_execution_agreement_and_mitigation_components_distinct :
    (art42ExecutionAgreementAndMitigation.expected .established .established .established .negated).1 = .established ∧ (art42ExecutionAgreementAndMitigation.expected .established .established .established .negated).2 = .negated := by decide

theorem art42_execution_agreement_and_mitigation_gate_undetermined_witness :
    (art42ExecutionAgreementAndMitigation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art42ExecutionAgreementAndMitigation.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art42ExecutionAgreementAndMitigation.expected .established .undetermined .established .established).1 = .established ∧ (art42ExecutionAgreementAndMitigation.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art42ExecutionAgreementAndMitigation.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art42ExecutionAgreementAndMitigation.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art42_execution_agreement_and_mitigation_provision_article : art42ExecutionAgreementAndMitigation.provision.article = .ordinary 42 := by decide

theorem art42_performance_and_resumption_states :
    (art42PerformanceAndResumption.expected .established .established .established .established).1 = .established ∧ (art42PerformanceAndResumption.expected .established .established .established .established).2 = .established ∧
    (art42PerformanceAndResumption.expected .established .established .negated .established).1 = .negated ∧ (art42PerformanceAndResumption.expected .established .established .negated .established).2 = .established ∧
    (art42PerformanceAndResumption.expected .established .established .undetermined .established).1 = .undetermined ∧ (art42PerformanceAndResumption.expected .established .established .undetermined .established).2 = .established ∧
    (art42PerformanceAndResumption.expected .established .established .established .undetermined).1 = .established ∧ (art42PerformanceAndResumption.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art42_performance_and_resumption_components_distinct :
    (art42PerformanceAndResumption.expected .established .established .established .negated).1 = .established ∧ (art42PerformanceAndResumption.expected .established .established .established .negated).2 = .negated := by decide

theorem art42_performance_and_resumption_gate_undetermined_witness :
    (art42PerformanceAndResumption.expected .undetermined .established .established .established).1 = .undetermined ∧ (art42PerformanceAndResumption.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art42PerformanceAndResumption.expected .established .undetermined .established .established).1 = .established ∧ (art42PerformanceAndResumption.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art42PerformanceAndResumption.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art42PerformanceAndResumption.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art42_performance_and_resumption_provision_article : art42PerformanceAndResumption.provision.article = .ordinary 42 := by decide

theorem art44_announcement_and_self_demolition_states :
    art44AnnouncementAndSelfDemolition.expected .established .established = .established ∧
    art44AnnouncementAndSelfDemolition.expected .established .negated = .negated ∧
    art44AnnouncementAndSelfDemolition.expected .established .undetermined = .undetermined := by decide

theorem art44_announcement_and_self_demolition_established_iff (unlawfulBuildingStructureOrFacilityToBeDemolished : FactStatus) (agencyAnnouncementAndTimeLimitForSelfDemolition : FactStatus) :
    art44AnnouncementAndSelfDemolition.expected unlawfulBuildingStructureOrFacilityToBeDemolished agencyAnnouncementAndTimeLimitForSelfDemolition = .established ↔ (unlawfulBuildingStructureOrFacilityToBeDemolished = .established ∧ agencyAnnouncementAndTimeLimitForSelfDemolition = .established) := by
  cases unlawfulBuildingStructureOrFacilityToBeDemolished <;> cases agencyAnnouncementAndTimeLimitForSelfDemolition <;> decide

theorem art44_announcement_and_self_demolition_negated_iff (unlawfulBuildingStructureOrFacilityToBeDemolished : FactStatus) (agencyAnnouncementAndTimeLimitForSelfDemolition : FactStatus) :
    art44AnnouncementAndSelfDemolition.expected unlawfulBuildingStructureOrFacilityToBeDemolished agencyAnnouncementAndTimeLimitForSelfDemolition = .negated ↔ (unlawfulBuildingStructureOrFacilityToBeDemolished = .established ∧ agencyAnnouncementAndTimeLimitForSelfDemolition = .negated) := by
  cases unlawfulBuildingStructureOrFacilityToBeDemolished <;> cases agencyAnnouncementAndTimeLimitForSelfDemolition <;> decide

theorem art44_announcement_and_self_demolition_gate_undetermined_witness :
    art44AnnouncementAndSelfDemolition.expected .undetermined .established = .undetermined := by decide

theorem art44_announcement_and_self_demolition_provision_article : art44AnnouncementAndSelfDemolition.provision.article = .ordinary 44 := by decide

theorem art44_lawful_forced_demolition_states :
    art44LawfulForcedDemolition.expected .established .established .established = .established ∧
    art44LawfulForcedDemolition.expected .established .established .negated = .negated ∧
    art44LawfulForcedDemolition.expected .established .established .undetermined = .undetermined := by decide

theorem art44_lawful_forced_demolition_established_iff (noReconsiderationOrLitigationWithinStatutoryPeriod : FactStatus) (partyStillDoesNotDemolish : FactStatus) (mayDemolishAccordingToLaw : FactStatus) :
    art44LawfulForcedDemolition.expected noReconsiderationOrLitigationWithinStatutoryPeriod partyStillDoesNotDemolish mayDemolishAccordingToLaw = .established ↔ ((noReconsiderationOrLitigationWithinStatutoryPeriod = .established ∧ partyStillDoesNotDemolish = .established) ∧ mayDemolishAccordingToLaw = .established) := by
  cases noReconsiderationOrLitigationWithinStatutoryPeriod <;> cases partyStillDoesNotDemolish <;> cases mayDemolishAccordingToLaw <;> decide

theorem art44_lawful_forced_demolition_negated_iff (noReconsiderationOrLitigationWithinStatutoryPeriod : FactStatus) (partyStillDoesNotDemolish : FactStatus) (mayDemolishAccordingToLaw : FactStatus) :
    art44LawfulForcedDemolition.expected noReconsiderationOrLitigationWithinStatutoryPeriod partyStillDoesNotDemolish mayDemolishAccordingToLaw = .negated ↔ ((noReconsiderationOrLitigationWithinStatutoryPeriod = .established ∧ partyStillDoesNotDemolish = .established) ∧ mayDemolishAccordingToLaw = .negated) := by
  cases noReconsiderationOrLitigationWithinStatutoryPeriod <;> cases partyStillDoesNotDemolish <;> cases mayDemolishAccordingToLaw <;> decide

theorem art44_lawful_forced_demolition_gate_undetermined_witness :
    art44LawfulForcedDemolition.expected .undetermined .established .established = .undetermined ∧
    art44LawfulForcedDemolition.expected .established .undetermined .established = .undetermined ∧
    art44LawfulForcedDemolition.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art44_lawful_forced_demolition_provision_article : art44LawfulForcedDemolition.provision.article = .ordinary 44 := by decide

theorem art45_additional_fine_or_late_fee_authorisation_states :
    art45AdditionalFineOrLateFeeAuthorisation.expected .established .established .established .established = .established ∧
    art45AdditionalFineOrLateFeeAuthorisation.expected .established .established .established .negated = .negated ∧
    art45AdditionalFineOrLateFeeAuthorisation.expected .established .established .established .undetermined = .undetermined := by decide

theorem art45_additional_fine_or_late_fee_authorisation_established_iff (monetaryPaymentObligationDecisionLawfullyMade : FactStatus) (partyOverdueWithoutPerformance : FactStatus) (standardDisclosedToParty : FactStatus) (mayImposeAdditionalFineOrLateFee : FactStatus) :
    art45AdditionalFineOrLateFeeAuthorisation.expected monetaryPaymentObligationDecisionLawfullyMade partyOverdueWithoutPerformance standardDisclosedToParty mayImposeAdditionalFineOrLateFee = .established ↔ (((monetaryPaymentObligationDecisionLawfullyMade = .established ∧ partyOverdueWithoutPerformance = .established) ∧ standardDisclosedToParty = .established) ∧ mayImposeAdditionalFineOrLateFee = .established) := by
  cases monetaryPaymentObligationDecisionLawfullyMade <;> cases partyOverdueWithoutPerformance <;> cases standardDisclosedToParty <;> cases mayImposeAdditionalFineOrLateFee <;> decide

theorem art45_additional_fine_or_late_fee_authorisation_gate_undetermined_witness :
    art45AdditionalFineOrLateFeeAuthorisation.expected .undetermined .established .established .established = .undetermined ∧
    art45AdditionalFineOrLateFeeAuthorisation.expected .established .undetermined .established .established = .undetermined ∧
    art45AdditionalFineOrLateFeeAuthorisation.expected .established .established .undetermined .established = .undetermined ∧
    art45AdditionalFineOrLateFeeAuthorisation.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art45_additional_fine_or_late_fee_authorisation_provision_article : art45AdditionalFineOrLateFeeAuthorisation.provision.article = .ordinary 45 := by decide

theorem art45_additional_amount_ceiling_states :
    art45AdditionalAmountCeiling.expected .established .established = .established ∧
    art45AdditionalAmountCeiling.expected .established .negated = .negated ∧
    art45AdditionalAmountCeiling.expected .established .undetermined = .undetermined := by decide

theorem art45_additional_amount_ceiling_established_iff (additionalFineOrLateFeeImposed : FactStatus) (amountNotExceedingMonetaryPaymentObligation : FactStatus) :
    art45AdditionalAmountCeiling.expected additionalFineOrLateFeeImposed amountNotExceedingMonetaryPaymentObligation = .established ↔ (additionalFineOrLateFeeImposed = .established ∧ amountNotExceedingMonetaryPaymentObligation = .established) := by
  cases additionalFineOrLateFeeImposed <;> cases amountNotExceedingMonetaryPaymentObligation <;> decide

theorem art45_additional_amount_ceiling_negated_iff (additionalFineOrLateFeeImposed : FactStatus) (amountNotExceedingMonetaryPaymentObligation : FactStatus) :
    art45AdditionalAmountCeiling.expected additionalFineOrLateFeeImposed amountNotExceedingMonetaryPaymentObligation = .negated ↔ (additionalFineOrLateFeeImposed = .established ∧ amountNotExceedingMonetaryPaymentObligation = .negated) := by
  cases additionalFineOrLateFeeImposed <;> cases amountNotExceedingMonetaryPaymentObligation <;> decide

theorem art45_additional_amount_ceiling_gate_undetermined_witness :
    art45AdditionalAmountCeiling.expected .undetermined .established = .undetermined := by decide

theorem art45_additional_amount_ceiling_provision_article : art45AdditionalAmountCeiling.provision.article = .ordinary 45 := by decide

theorem art46_enforcement_after_thirty_days_of_additional_charge_states :
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .established .established .established .established = .established ∧
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .established .established .established .negated = .negated ∧
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .established .established .established .undetermined = .undetermined := by decide

theorem art46_enforcement_after_thirty_days_of_additional_charge_established_iff (additionalFineOrLateFeeOverThirtyDaysAccordingToArticle45 : FactStatus) (partyStillFailsAfterUrging : FactStatus) (agencyHasAdministrativeEnforcementPower : FactStatus) (mayEnforce : FactStatus) :
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected additionalFineOrLateFeeOverThirtyDaysAccordingToArticle45 partyStillFailsAfterUrging agencyHasAdministrativeEnforcementPower mayEnforce = .established ↔ (((additionalFineOrLateFeeOverThirtyDaysAccordingToArticle45 = .established ∧ partyStillFailsAfterUrging = .established) ∧ agencyHasAdministrativeEnforcementPower = .established) ∧ mayEnforce = .established) := by
  cases additionalFineOrLateFeeOverThirtyDaysAccordingToArticle45 <;> cases partyStillFailsAfterUrging <;> cases agencyHasAdministrativeEnforcementPower <;> cases mayEnforce <;> decide

theorem art46_enforcement_after_thirty_days_of_additional_charge_gate_undetermined_witness :
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .undetermined .established .established .established = .undetermined ∧
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .established .established .undetermined .established = .undetermined ∧
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .established .undetermined .established .established = .undetermined ∧
    art46EnforcementAfterThirtyDaysOfAdditionalCharge.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art46_enforcement_after_thirty_days_of_additional_charge_provision_article : art46EnforcementAfterThirtyDaysOfAdditionalCharge.provision.article = .ordinary 46 := by decide

theorem art46_measures_referral_and_court_application_states :
    (art46MeasuresReferralAndCourtApplication.expected .established .established .established .established).1 = .established ∧ (art46MeasuresReferralAndCourtApplication.expected .established .established .established .established).2 = .established ∧
    (art46MeasuresReferralAndCourtApplication.expected .established .established .negated .established).1 = .negated ∧ (art46MeasuresReferralAndCourtApplication.expected .established .established .negated .established).2 = .established ∧
    (art46MeasuresReferralAndCourtApplication.expected .established .established .undetermined .established).1 = .undetermined ∧ (art46MeasuresReferralAndCourtApplication.expected .established .established .undetermined .established).2 = .established ∧
    (art46MeasuresReferralAndCourtApplication.expected .established .established .established .undetermined).1 = .established ∧ (art46MeasuresReferralAndCourtApplication.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art46_measures_referral_and_court_application_components_distinct :
    (art46MeasuresReferralAndCourtApplication.expected .established .established .established .negated).1 = .established ∧ (art46MeasuresReferralAndCourtApplication.expected .established .established .established .negated).2 = .negated := by decide

theorem art46_measures_referral_and_court_application_gate_undetermined_witness :
    (art46MeasuresReferralAndCourtApplication.expected .undetermined .established .established .established).1 = .undetermined ∧ (art46MeasuresReferralAndCourtApplication.expected .undetermined .established .established .established).2 = .established ∧
    (art46MeasuresReferralAndCourtApplication.expected .established .undetermined .established .established).1 = .established ∧ (art46MeasuresReferralAndCourtApplication.expected .established .undetermined .established .established).2 = .undetermined := by decide

theorem art46_measures_referral_and_court_application_provision_article : art46MeasuresReferralAndCourtApplication.provision.article = .ordinary 46 := by decide

theorem art46_proviso_auction_to_offset_fine_states :
    art46ProvisoAuctionToOffsetFine.expected .established .established .established .established = .established ∧
    art46ProvisoAuctionToOffsetFine.expected .established .established .established .negated = .negated ∧
    art46ProvisoAuctionToOffsetFine.expected .established .established .established .undetermined = .undetermined := by decide

theorem art46_proviso_auction_to_offset_fine_established_iff (noReconsiderationOrLitigationWithinStatutoryPeriod : FactStatus) (partyStillFailsAfterUrging : FactStatus) (seizureOrDetentionAlreadyTakenDuringAdministration : FactStatus) (mayAuctionSeizedPropertyToOffsetFine : FactStatus) :
    art46ProvisoAuctionToOffsetFine.expected noReconsiderationOrLitigationWithinStatutoryPeriod partyStillFailsAfterUrging seizureOrDetentionAlreadyTakenDuringAdministration mayAuctionSeizedPropertyToOffsetFine = .established ↔ (((noReconsiderationOrLitigationWithinStatutoryPeriod = .established ∧ partyStillFailsAfterUrging = .established) ∧ seizureOrDetentionAlreadyTakenDuringAdministration = .established) ∧ mayAuctionSeizedPropertyToOffsetFine = .established) := by
  cases noReconsiderationOrLitigationWithinStatutoryPeriod <;> cases partyStillFailsAfterUrging <;> cases seizureOrDetentionAlreadyTakenDuringAdministration <;> cases mayAuctionSeizedPropertyToOffsetFine <;> decide

theorem art46_proviso_auction_to_offset_fine_gate_undetermined_witness :
    art46ProvisoAuctionToOffsetFine.expected .undetermined .established .established .established = .undetermined ∧
    art46ProvisoAuctionToOffsetFine.expected .established .undetermined .established .established = .undetermined ∧
    art46ProvisoAuctionToOffsetFine.expected .established .established .undetermined .established = .undetermined ∧
    art46ProvisoAuctionToOffsetFine.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art46_proviso_auction_to_offset_fine_provision_article : art46ProvisoAuctionToOffsetFine.provision.article = .ordinary 46 := by decide

theorem art47_transfer_decision_and_financial_institution_duty_states :
    (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .established .established).1 = .established ∧ (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .established .established).2 = .established ∧
    (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .negated .established).1 = .negated ∧ (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .negated .established).2 = .established ∧
    (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .undetermined .established).1 = .undetermined ∧ (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .undetermined .established).2 = .established ∧
    (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .established .undetermined).1 = .established ∧ (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art47_transfer_decision_and_financial_institution_duty_components_distinct :
    (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .established .negated).1 = .established ∧ (art47TransferDecisionAndFinancialInstitutionDuty.expected .established .established .negated).2 = .negated := by decide

theorem art47_transfer_decision_and_financial_institution_duty_gate_undetermined_witness :
    (art47TransferDecisionAndFinancialInstitutionDuty.expected .undetermined .established .established).1 = .undetermined ∧ (art47TransferDecisionAndFinancialInstitutionDuty.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art47_transfer_decision_and_financial_institution_duty_provision_article : art47TransferDecisionAndFinancialInstitutionDuty.provision.article = .ordinary 47 := by decide

theorem art47_refusal_of_unlawful_transfer_request_states :
    art47RefusalOfUnlawfulTransferRequest.expected .established .established = .established ∧
    art47RefusalOfUnlawfulTransferRequest.expected .established .negated = .negated ∧
    art47RefusalOfUnlawfulTransferRequest.expected .established .undetermined = .undetermined := by decide

theorem art47_refusal_of_unlawful_transfer_request_established_iff (requestByAgencyOrOrganisationNotPrescribedByLaw : FactStatus) (financialInstitutionShallRefuseTransfer : FactStatus) :
    art47RefusalOfUnlawfulTransferRequest.expected requestByAgencyOrOrganisationNotPrescribedByLaw financialInstitutionShallRefuseTransfer = .established ↔ (requestByAgencyOrOrganisationNotPrescribedByLaw = .established ∧ financialInstitutionShallRefuseTransfer = .established) := by
  cases requestByAgencyOrOrganisationNotPrescribedByLaw <;> cases financialInstitutionShallRefuseTransfer <;> decide

theorem art47_refusal_of_unlawful_transfer_request_negated_iff (requestByAgencyOrOrganisationNotPrescribedByLaw : FactStatus) (financialInstitutionShallRefuseTransfer : FactStatus) :
    art47RefusalOfUnlawfulTransferRequest.expected requestByAgencyOrOrganisationNotPrescribedByLaw financialInstitutionShallRefuseTransfer = .negated ↔ (requestByAgencyOrOrganisationNotPrescribedByLaw = .established ∧ financialInstitutionShallRefuseTransfer = .negated) := by
  cases requestByAgencyOrOrganisationNotPrescribedByLaw <;> cases financialInstitutionShallRefuseTransfer <;> decide

theorem art47_refusal_of_unlawful_transfer_request_gate_undetermined_witness :
    art47RefusalOfUnlawfulTransferRequest.expected .undetermined .established = .undetermined := by decide

theorem art47_refusal_of_unlawful_transfer_request_provision_article : art47RefusalOfUnlawfulTransferRequest.provision.article = .ordinary 47 := by decide

theorem art48_auction_through_auction_house_states :
    art48AuctionThroughAuctionHouse.expected .established .established = .established ∧
    art48AuctionThroughAuctionHouse.expected .established .negated = .negated ∧
    art48AuctionThroughAuctionHouse.expected .established .undetermined = .undetermined := by decide

theorem art48_auction_through_auction_house_established_iff (lawfulAuctionOfProperty : FactStatus) (entrustAuctionHouseAccordingToAuctionLaw : FactStatus) :
    art48AuctionThroughAuctionHouse.expected lawfulAuctionOfProperty entrustAuctionHouseAccordingToAuctionLaw = .established ↔ (lawfulAuctionOfProperty = .established ∧ entrustAuctionHouseAccordingToAuctionLaw = .established) := by
  cases lawfulAuctionOfProperty <;> cases entrustAuctionHouseAccordingToAuctionLaw <;> decide

theorem art48_auction_through_auction_house_negated_iff (lawfulAuctionOfProperty : FactStatus) (entrustAuctionHouseAccordingToAuctionLaw : FactStatus) :
    art48AuctionThroughAuctionHouse.expected lawfulAuctionOfProperty entrustAuctionHouseAccordingToAuctionLaw = .negated ↔ (lawfulAuctionOfProperty = .established ∧ entrustAuctionHouseAccordingToAuctionLaw = .negated) := by
  cases lawfulAuctionOfProperty <;> cases entrustAuctionHouseAccordingToAuctionLaw <;> decide

theorem art48_auction_through_auction_house_gate_undetermined_witness :
    art48AuctionThroughAuctionHouse.expected .undetermined .established = .undetermined := by decide

theorem art48_auction_through_auction_house_provision_article : art48AuctionThroughAuctionHouse.provision.article = .ordinary 48 := by decide

theorem art49_proceeds_destination_and_interception_prohibition_states :
    (art49ProceedsDestinationAndInterceptionProhibition.expected .established .established .established).1 = .established ∧ (art49ProceedsDestinationAndInterceptionProhibition.expected .established .established .established).2 = .established ∧
    (art49ProceedsDestinationAndInterceptionProhibition.expected .established .negated .established).1 = .negated ∧ (art49ProceedsDestinationAndInterceptionProhibition.expected .established .negated .established).2 = .established ∧
    (art49ProceedsDestinationAndInterceptionProhibition.expected .established .undetermined .established).1 = .undetermined ∧ (art49ProceedsDestinationAndInterceptionProhibition.expected .established .undetermined .established).2 = .established ∧
    (art49ProceedsDestinationAndInterceptionProhibition.expected .established .established .undetermined).1 = .established ∧ (art49ProceedsDestinationAndInterceptionProhibition.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art49_proceeds_destination_and_interception_prohibition_components_distinct :
    (art49ProceedsDestinationAndInterceptionProhibition.expected .established .established .negated).1 = .established ∧ (art49ProceedsDestinationAndInterceptionProhibition.expected .established .established .negated).2 = .negated := by decide

theorem art49_proceeds_destination_and_interception_prohibition_gate_undetermined_witness :
    (art49ProceedsDestinationAndInterceptionProhibition.expected .undetermined .established .established).1 = .undetermined ∧ (art49ProceedsDestinationAndInterceptionProhibition.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art49_proceeds_destination_and_interception_prohibition_provision_article : art49ProceedsDestinationAndInterceptionProhibition.provision.article = .ordinary 49 := by decide

theorem art50_substitute_performance_authorisation_states :
    art50SubstitutePerformanceAuthorisation.expected .established .established = .established ∧
    art50SubstitutePerformanceAuthorisation.expected .established .negated = .negated ∧
    art50SubstitutePerformanceAuthorisation.expected .established .undetermined = .undetermined := by decide

theorem art50_substitute_performance_authorisation_established_iff (statutoryConditionsForSubstitutePerformanceEstablished : FactStatus) (agencyMayPerformOrEntrustDisinterestedThirdParty : FactStatus) :
    art50SubstitutePerformanceAuthorisation.expected statutoryConditionsForSubstitutePerformanceEstablished agencyMayPerformOrEntrustDisinterestedThirdParty = .established ↔ (statutoryConditionsForSubstitutePerformanceEstablished = .established ∧ agencyMayPerformOrEntrustDisinterestedThirdParty = .established) := by
  cases statutoryConditionsForSubstitutePerformanceEstablished <;> cases agencyMayPerformOrEntrustDisinterestedThirdParty <;> decide

theorem art50_substitute_performance_authorisation_negated_iff (statutoryConditionsForSubstitutePerformanceEstablished : FactStatus) (agencyMayPerformOrEntrustDisinterestedThirdParty : FactStatus) :
    art50SubstitutePerformanceAuthorisation.expected statutoryConditionsForSubstitutePerformanceEstablished agencyMayPerformOrEntrustDisinterestedThirdParty = .negated ↔ (statutoryConditionsForSubstitutePerformanceEstablished = .established ∧ agencyMayPerformOrEntrustDisinterestedThirdParty = .negated) := by
  cases statutoryConditionsForSubstitutePerformanceEstablished <;> cases agencyMayPerformOrEntrustDisinterestedThirdParty <;> decide

theorem art50_substitute_performance_authorisation_gate_undetermined_witness :
    art50SubstitutePerformanceAuthorisation.expected .undetermined .established = .undetermined := by decide

theorem art50_substitute_performance_authorisation_provision_article : art50SubstitutePerformanceAuthorisation.provision.article = .ordinary 50 := by decide

end CnLaw.Semantics.Administrative.Enforcement.CoerciveMeasuresAndAgencyEnforcement
