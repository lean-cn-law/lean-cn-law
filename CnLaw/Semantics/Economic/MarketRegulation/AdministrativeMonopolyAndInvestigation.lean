import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反垄断法》第39—55条 · 滥用行政权力排除限制竞争与对涉嫌垄断行为的调查
2007-08-30 通过，2022-06-24 第二次修正（主席令第一一六号），2022-08-01 施行，共70条。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S041（i_58—i_80 对应 s_39—s_55）
及 corpus/national/cn_05_041/articles 逐条双向核对；第39—55条在2022年修正中无条号位移。

本模块落入既有权威目录 CnLaw/Semantics/Economic/MarketRegulation，覆盖第五章第39—45条
七类滥用行政权力禁止行为，以及第六章第46—55条调查职权、举报与保密、五类措施与批准程序、
执法人员与笔录要求、保密义务、配合与不得拒绝阻碍、陈述意见与核实、处理决定与公布、
中止调查与承诺监督终止恢复、行政垄断调查配合、约谈裁量授权。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范与豁免后果不以 .not 倒置，许可、批准、认定与期间事实作必要条失败关闭，
开放列举与兜底由外部事实核定，范围外保持未定。第53条「反垄断执法机构认可的期限」由外部核定，
本模块不硬编码公历月、年天数近似；罚款档次（第56—63条）不在本专题范围。
-/

namespace CnLaw.Semantics.Economic.MarketRegulation.AdministrativeMonopolyAndInvestigation
open CnLaw CnLaw.Organization

/-- 行政机关及法律法规授权组织滥用行政权力，限定或者变相限定单位、个人经营购买使用其指定经营者提供的商品，构成第39条禁止行为。 -/
@[legal_model] def art39DesignatedDealing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 39) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，限定或者变相限定单位或者个人经营、购买、使用其指定的经营者提供的商品。"
     methods := [.literal, .systematic]
     conclusion := "行政机关及法律法规授权组织滥用行政权力，限定或者变相限定单位、个人经营购买使用其指定经营者提供的商品，构成第39条禁止行为。"
     scopeNote := "禁止规范以「滥用行政权力」与「限定或者变相限定」为构成要件作恒等映射，不以 .not 倒置；「限定」「变相限定」择一 or 主导，经营、购买、使用及商品对象由外部事实核定；主体限于本条所列组织，其他主体不编码为禁止。"
     externalFacts := ["是否为行政机关或法律、法规授权的具有管理公共事务职能的组织", "是否滥用行政权力", "是否限定单位或者个人经营、购买、使用其指定的经营者提供的商品", "是否变相限定上述事项"] },
   fun scope abuse designated varied => if scope = .established then (abuse).and ((designated).or (varied)) else .undetermined⟩

/-- 通过与经营者签订合作协议、备忘录等方式妨碍其他经营者进入相关市场或实行不平等待遇并排除、限制竞争，构成第40条禁止行为。 -/
@[legal_model] def art40AgreementBarrier : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 40) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，通过与经营者签订合作协议、备忘录等方式，妨碍其他经营者进入相关市场或者对其他经营者实行不平等待遇，排除、限制竞争。"
     methods := [.literal, .systematic]
     conclusion := "通过与经营者签订合作协议、备忘录等方式妨碍其他经营者进入相关市场或实行不平等待遇并排除、限制竞争，构成第40条禁止行为。"
     scopeNote := "「等方式」为开放列举，合作协议、备忘录仅为例示，不收窄为封闭穷尽集；「妨碍进入相关市场」「实行不平等待遇」择一 or 主导；禁止规范恒等映射不倒置，排除、限制竞争目的由外部核定。"
     externalFacts := ["是否属于本条所列组织", "是否滥用行政权力", "是否通过与经营者签订合作协议、备忘录等方式实施", "是否妨碍其他经营者进入相关市场", "是否对其他经营者实行不平等待遇并排除、限制竞争"] },
   fun scope abuse agreementMeans marketEntry unequalTreatment => if scope = .established then (abuse).and ((agreementMeans).and ((marketEntry).or (unequalTreatment))) else .undetermined⟩

/-- 滥用行政权力实施第41条所列行为、妨碍商品在地区之间自由流通的，构成禁止行为，五项情形择一即可触发。 -/
@[legal_model] def art41FreeCirculation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 41) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，实施下列行为，妨碍商品在地区之间的自由流通："
     methods := [.literal, .systematic]
     conclusion := "滥用行政权力实施第41条所列行为、妨碍商品在地区之间自由流通的，构成禁止行为，五项情形择一即可触发。"
     scopeNote := "镜像仅存引导句记录，五项列举按官方逐条全文核对并由外部事实核定；第（五）项「妨碍商品在地区之间自由流通的其他行为」为开放兜底，不硬编码为封闭必选合取；禁止规范恒等映射不倒置。"
     externalFacts := ["是否属于本条所列组织", "是否滥用行政权力", "是否实施第41条五项情形之一（含第（五）项其他行为）"] },
   fun scope abuse oneOfFive => if scope = .established then (abuse).and (oneOfFive) else .undetermined⟩

/-- 以设定歧视性资质要求、评审标准或者不依法发布信息等方式，排斥或者限制经营者参加招标投标及其他经营活动的，构成第42条禁止行为。 -/
@[legal_model] def art42TenderExclusion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 42) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，以设定歧视性资质要求、评审标准或者不依法发布信息等方式，排斥或者限制经营者参加招标投标以及其他经营活动。"
     methods := [.literal, .systematic]
     conclusion := "以设定歧视性资质要求、评审标准或者不依法发布信息等方式，排斥或者限制经营者参加招标投标及其他经营活动的，构成第42条禁止行为。"
     scopeNote := "「等方式」为开放列举不臆断穷尽；「排斥」「限制」择一 or 主导；「招标投标以及其他经营活动」为开放范围由外部核定；禁止规范恒等映射不倒置。"
     externalFacts := ["是否属于本条所列组织", "是否滥用行政权力", "是否以设定歧视性资质要求、评审标准或者不依法发布信息等方式实施", "是否排斥经营者参加招标投标以及其他经营活动", "是否限制经营者参加招标投标以及其他经营活动"] },
   fun scope abuse means exclude restrict => if scope = .established then (abuse).and ((means).and ((exclude).or (restrict))) else .undetermined⟩

/-- 采取与本地经营者不平等待遇等方式，排斥、限制、强制或者变相强制外地经营者在本地投资或者设立分支机构的，构成第43条禁止行为。 -/
@[legal_model] def art43BranchInvestment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 43) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，采取与本地经营者不平等待遇等方式，排斥、限制、强制或者变相强制外地经营者在本地投资或者设立分支机构。"
     methods := [.literal, .systematic]
     conclusion := "采取与本地经营者不平等待遇等方式，排斥、限制、强制或者变相强制外地经营者在本地投资或者设立分支机构的，构成第43条禁止行为。"
     scopeNote := "「等方式」开放列举；「排斥、限制、强制或者变相强制」四类行为择一 or 主导，「在本地投资」「设立分支机构」择一 or 主导，均不合并为单一谓词；禁止规范恒等映射不倒置。"
     externalFacts := ["是否属于本条所列组织", "是否滥用行政权力", "是否采取与本地经营者不平等待遇等方式", "是否属排斥、限制、强制或者变相强制四者之一", "是否针对在本地投资或者设立分支机构二者之一"] },
   fun scope abuse means fourModes twoObjects => if scope = .established then (abuse).and ((means).and ((fourModes).and (twoObjects))) else .undetermined⟩

/-- 强制或者变相强制经营者从事本法规定的垄断行为，构成第44条禁止行为。 -/
@[legal_model] def art44CompelledMonopoly : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 44) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，强制或者变相强制经营者从事本法规定的垄断行为。"
     methods := [.literal, .systematic]
     conclusion := "强制或者变相强制经营者从事本法规定的垄断行为，构成第44条禁止行为。"
     scopeNote := "「强制」「变相强制」择一 or 主导；「本法规定的垄断行为」为跨条转致，具体范围由外部核定，不臆造本法其他条款构成要件；禁止规范恒等映射不倒置。"
     externalFacts := ["是否属于本条所列组织", "是否滥用行政权力", "是否强制经营者", "是否变相强制经营者", "所涉行为是否属于本法规定的垄断行为"] },
   fun scope abuse compelled varied monopolyConduct => if scope = .established then (abuse).and (((compelled).or (varied)).and (monopolyConduct)) else .undetermined⟩

/-- 滥用行政权力制定含有排除、限制竞争内容的规定，构成第45条禁止行为。 -/
@[legal_model] def art45RestrictionRules : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 45) "1"
       "行政机关和法律、法规授权的具有管理公共事务职能的组织不得滥用行政权力，制定含有排除、限制竞争内容的规定。"
     methods := [.literal, .systematic]
     conclusion := "滥用行政权力制定含有排除、限制竞争内容的规定，构成第45条禁止行为。"
     scopeNote := "「排除」「限制」竞争内容择一 or 主导；「规定」的形式与效力层级由外部事实核定，不与本法第39—44条的具体行为方式合并为单一谓词；禁止规范恒等映射不倒置。"
     externalFacts := ["是否属于本条所列组织", "是否滥用行政权力", "所制定规定是否含有排除竞争内容", "所制定规定是否含有限制竞争内容"] },
   fun scope abuse exclusion restriction => if scope = .established then (abuse).and ((exclusion).or (restriction)) else .undetermined⟩

/-- 反垄断执法机构依法对涉嫌垄断行为进行调查，为第46条第一款法定职权。 -/
@[legal_model] def art46InvestigationPower : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 46) "1"
       "反垄断执法机构依法对涉嫌垄断行为进行调查。"
     methods := [.literal, .systematic]
     conclusion := "反垄断执法机构依法对涉嫌垄断行为进行调查，为第46条第一款法定职权。"
     scopeNote := "「涉嫌垄断行为」为适用必要条，未核定或不成立时保持未定，不编码为禁止调查；职权行使恒等映射，不推导为羁束义务；「依法」限定由外部核定。"
     externalFacts := ["是否存在涉嫌垄断行为", "反垄断执法机构是否依法进行调查"] },
   fun suspected investigation => if suspected = .established then investigation else .undetermined⟩

/-- 对涉嫌垄断行为，任何单位和个人有权向反垄断执法机构举报。 -/
@[legal_model] def art46ReportingRight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 46) "2"
       "对涉嫌垄断行为，任何单位和个人有权向反垄断执法机构举报。"
     methods := [.literal, .systematic]
     conclusion := "对涉嫌垄断行为，任何单位和个人有权向反垄断执法机构举报。"
     scopeNote := "「有权」为权利而非义务，恒等映射不倒置；「任何单位和个人」主体范围由外部核定，不收窄为特定举报人；与第46条第二款后段保密义务分列。"
     externalFacts := ["是否存在涉嫌垄断行为", "举报主体是否属于任何单位和个人", "是否向反垄断执法机构举报"] },
   fun suspected anyPerson report => if suspected = .established then if anyPerson = .established then report else .undetermined else .undetermined⟩

/-- 反垄断执法机构应当为举报人保密，属第46条第二款后段羁束义务。 -/
@[legal_model] def art46ReporterConfidentiality : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 46) "2"
       "反垄断执法机构应当为举报人保密。"
     methods := [.literal, .systematic]
     conclusion := "反垄断执法机构应当为举报人保密，属第46条第二款后段羁束义务。"
     scopeNote := "羁束义务以举报成立为必要条，未触发时保持未定；「举报人」为本条特定主体，与第49条「商业秘密、个人隐私和个人信息」保密义务分属不同规范，不合并为单一全局谓词。"
     externalFacts := ["是否已有举报人向反垄断执法机构举报", "反垄断执法机构是否为举报人保密"] },
   fun reported confidentiality => if reported = .established then confidentiality else .undetermined⟩

/-- 举报采用书面形式并提供相关事实和证据的，反垄断执法机构应当进行必要的调查。 -/
@[legal_model] def art46WrittenReportDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 46) "3"
       "举报采用书面形式并提供相关事实和证据的，反垄断执法机构应当进行必要的调查。"
     methods := [.literal, .systematic]
     conclusion := "举报采用书面形式并提供相关事实和证据的，反垄断执法机构应当进行必要的调查。"
     scopeNote := "书面、事实和证据、必要调查三项合取失败关闭；「应当」为羁束义务，与第46条第一款职权、第47条「可以」裁量措施分列；必要调查的范围由外部核定。"
     externalFacts := ["举报是否采用书面形式并提供相关事实和证据", "所附相关事实和证据是否齐备", "反垄断执法机构是否进行必要的调查"] },
   fun written factsEvidence necessaryInvestigation => ((written).and (factsEvidence)).and (necessaryInvestigation)⟩

/-- 反垄断执法机构调查涉嫌垄断行为，可以采取第47条第一款所列五类措施，属裁量授权。 -/
@[legal_model] def art47MeasureAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 47) "1"
       "反垄断执法机构调查涉嫌垄断行为，可以采取下列措施："
     methods := [.literal, .systematic]
     conclusion := "反垄断执法机构调查涉嫌垄断行为，可以采取第47条第一款所列五类措施，属裁量授权。"
     scopeNote := "「可以」为裁量授权而非羁束义务，不推导必须采取；镜像仅存引导句记录，五类措施按官方逐条全文核对并由外部事实核定，含「等文件、资料」开放表述不臆断穷尽；第（五）项查询银行账户与其他措施择一 or 主导。"
     externalFacts := ["反垄断执法机构是否在调查涉嫌垄断行为", "是否属于第47条第一款五类措施之一"] },
   fun investigating oneOfFiveMeasures => if investigating = .established then oneOfFiveMeasures else .undetermined⟩

/-- 采取第47条第一款规定的措施，应当向反垄断执法机构主要负责人书面报告并经批准。 -/
@[legal_model] def art47MeasureApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 47) "2"
       "采取前款规定的措施，应当向反垄断执法机构主要负责人书面报告，并经批准。"
     methods := [.literal, .systematic]
     conclusion := "采取第47条第一款规定的措施，应当向反垄断执法机构主要负责人书面报告并经批准。"
     scopeNote := "书面报告与批准为采取措施的法定必要条，合取失败关闭；未报告或未经批准时不编码为「允许采取措施」，亦不以 .not 倒置；程序性羁束义务与第47条第一款裁量授权分列。"
     externalFacts := ["是否向反垄断执法机构主要负责人书面报告", "是否经批准", "是否采取前款规定的措施"] },
   fun writtenReport approved measureTaken => ((writtenReport).and (approved)).and (measureTaken)⟩

/-- 反垄断执法机构调查涉嫌垄断行为，执法人员不得少于二人，并应当出示执法证件。 -/
@[legal_model] def art48TwoOfficers : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 48) "1"
       "反垄断执法机构调查涉嫌垄断行为，执法人员不得少于二人，并应当出示执法证件。"
     methods := [.literal, .systematic]
     conclusion := "反垄断执法机构调查涉嫌垄断行为，执法人员不得少于二人，并应当出示执法证件。"
     scopeNote := "「不得少于二人」与「出示执法证件」为并列羁束义务，缺一即不成立；人数门槛由外部核定，本模块不硬编码整数除法或人数枚举；与第48条第二款笔录义务分列。"
     externalFacts := ["是否在调查涉嫌垄断行为", "执法人员是否不少于二人", "是否出示执法证件"] },
   fun investigating atLeastTwo certificate => (if investigating = .established then atLeastTwo else .undetermined).and (certificate)⟩

/-- 执法人员进行询问和调查，应当制作笔录，并由被询问人或者被调查人签字。 -/
@[legal_model] def art48InterviewRecord : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 48) "2"
       "执法人员进行询问和调查，应当制作笔录，并由被询问人或者被调查人签字。"
     methods := [.literal, .systematic]
     conclusion := "执法人员进行询问和调查，应当制作笔录，并由被询问人或者被调查人签字。"
     scopeNote := "询问和调查、制作笔录、签字三项合取锁死；「被询问人或者被调查人」择一由外部核定，不合并为单一主体；羁束义务恒等映射不倒置。"
     externalFacts := ["执法人员进行询问和调查", "是否制作笔录", "笔录是否由被询问人或者被调查人签字"] },
   fun inquiry recordMade signed => ((inquiry).and (recordMade)).and (signed)⟩

/-- 反垄断执法机构及其工作人员对执法过程中知悉的商业秘密、个人隐私和个人信息依法负有保密义务。 -/
@[legal_model] def art49ConfidentialityDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 49) "1"
       "反垄断执法机构及其工作人员对执法过程中知悉的商业秘密、个人隐私和个人信息依法负有保密义务。"
     methods := [.literal, .systematic]
     conclusion := "反垄断执法机构及其工作人员对执法过程中知悉的商业秘密、个人隐私和个人信息依法负有保密义务。"
     scopeNote := "「执法过程中知悉」为必要条；商业秘密、个人隐私和个人信息三类客体择一 or 主导，不合并为单一谓词，且「依法」限定由外部核定；与第46条举报人保密义务按主体相对性分列。"
     externalFacts := ["是否为执法过程中知悉", "所涉信息是否属于商业秘密、个人隐私或者个人信息", "反垄断执法机构及其工作人员是否依法履行保密义务"] },
   fun inProcess threeCategories confidentiality => (if inProcess = .established then threeCategories else .undetermined).and (confidentiality)⟩

/-- 第50条两分量分列：被调查者应当配合反垄断执法机构依法履行职责；不得拒绝、阻碍调查为禁止规范。 -/
@[legal_model] def art50CooperationAndNonObstruction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 50) "1"
       "被调查的经营者、利害关系人或者其他有关单位或者个人应当配合反垄断执法机构依法履行职责"
     methods := [.literal, .systematic]
     conclusion := "第50条两分量分列：被调查者应当配合反垄断执法机构依法履行职责；不得拒绝、阻碍调查为禁止规范。"
     scopeNote := "第一分量为羁束配合义务，第二分量为「拒绝、阻碍」禁止规范恒等映射，不以 .not 倒置；两分量逐分量锁死，不得由一项推出另一项；主体「被调查的经营者、利害关系人或者其他有关单位或者个人」开放列举由外部核定，与第54条行政垄断调查配合义务分属不同程序阶段。"
     externalFacts := ["是否属于被调查的经营者、利害关系人或者其他有关单位或者个人", "是否配合反垄断执法机构依法履行职责", "是否拒绝、阻碍反垄断执法机构的调查"] },
   fun scope cooperate refuseOrObstruct => (if scope = .established then cooperate else .undetermined, if scope = .established then refuseOrObstruct else .undetermined)⟩

/-- 第51条两分量分列：被调查的经营者、利害关系人有权陈述意见；反垄断执法机构应当核实其提出的事实、理由和证据。 -/
@[legal_model] def art51StatementAndVerification : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 51) "1"
       "被调查的经营者、利害关系人有权陈述意见。"
     methods := [.literal, .systematic]
     conclusion := "第51条两分量分列：被调查的经营者、利害关系人有权陈述意见；反垄断执法机构应当核实其提出的事实、理由和证据。"
     scopeNote := "第一分量为权利恒等映射，第二分量为羁束核实义务，两分量不互推；「事实、理由和证据」三类材料由外部核定，不臆断穷尽；「有权」不推导为必须陈述。"
     externalFacts := ["是否属于被调查的经营者、利害关系人", "是否有权陈述意见", "反垄断执法机构是否核实其提出的事实、理由和证据"] },
   fun scope statementRight verification => (if scope = .established then statementRight else .undetermined, if scope = .established then verification else .undetermined)⟩

/-- 第52条两分量分列：调查核实后认为构成垄断行为的应当依法作出处理决定；作出决定后可以向社会公布。 -/
@[legal_model] def art52DecisionAndPublication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 52) "1"
       "反垄断执法机构对涉嫌垄断行为调查核实后，认为构成垄断行为的，应当依法作出处理决定"
     methods := [.literal, .systematic]
     conclusion := "第52条两分量分列：调查核实后认为构成垄断行为的应当依法作出处理决定；作出决定后可以向社会公布。"
     scopeNote := "第一分量为羁束义务，以调查核实、认为构成垄断行为、依法作出处理决定三项合取失败关闭；第二分量「可以」为裁量授权，以决定作出为必要条，不推导必须公布；不构成垄断行为时仅第一分量不触发，范围外保持未定，不编码为禁止作出任何决定。"
     externalFacts := ["是否对涉嫌垄断行为调查核实", "是否认为构成垄断行为", "是否依法作出处理决定", "是否向社会公布"] },
   fun investigated constitutesMonopoly decision publication => (((investigated).and (constitutesMonopoly)).and (decision), if decision = .established then publication else .undetermined)⟩

/-- 被调查的经营者承诺在认可的期限内采取具体措施消除行为后果的，反垄断执法机构可以决定中止调查。 -/
@[legal_model] def art53SuspensionDiscretion : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 53) "1"
       "被调查的经营者承诺在反垄断执法机构认可的期限内采取具体措施消除该行为后果的，反垄断执法机构可以决定中止调查。"
     methods := [.literal, .systematic]
     conclusion := "被调查的经营者承诺在认可的期限内采取具体措施消除行为后果的，反垄断执法机构可以决定中止调查。"
     scopeNote := "承诺、认可期限、具体措施、消除行为后果为四项必要条合取失败关闭；「可以决定中止调查」为裁量授权而非羁束义务；「反垄断执法机构认可的期限」由外部核定，不硬编码天数。"
     externalFacts := ["被调查的经营者是否作出承诺", "是否在反垄断执法机构认可的期限内", "是否承诺采取具体措施", "是否消除该行为后果", "反垄断执法机构是否可以决定中止调查"] },
   fun undertaking recognisedPeriod specificMeasures eliminateConsequences suspend => ((((undertaking).and (recognisedPeriod)).and (specificMeasures)).and (eliminateConsequences)).and (suspend)⟩

/-- 中止调查的决定应当载明被调查的经营者承诺的具体内容。 -/
@[legal_model] def art53SuspensionContent : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 53) "1"
       "中止调查的决定应当载明被调查的经营者承诺的具体内容。"
     methods := [.literal, .systematic]
     conclusion := "中止调查的决定应当载明被调查的经营者承诺的具体内容。"
     scopeNote := "羁束义务以中止调查决定作出为必要条，未作出时保持未定；「承诺的具体内容」由外部核定，不与第53条第二款监督义务合并。"
     externalFacts := ["反垄断执法机构是否决定中止调查", "中止调查的决定是否载明被调查的经营者承诺的具体内容"] },
   fun suspended recordedContent => if suspended = .established then recordedContent else .undetermined⟩

/-- 第53条第二款两分量分列：决定中止调查的应当监督承诺履行情况；经营者履行承诺的可以决定终止调查。 -/
@[legal_model] def art53SupervisionAndTermination : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 53) "2"
       "反垄断执法机构决定中止调查的，应当对经营者履行承诺的情况进行监督。"
     methods := [.literal, .systematic]
     conclusion := "第53条第二款两分量分列：决定中止调查的应当监督承诺履行情况；经营者履行承诺的可以决定终止调查。"
     scopeNote := "第一分量为羁束监督义务，以中止调查决定为必要条；第二分量「可以决定终止调查」为裁量授权，以履行承诺为必要条，不推导必须终止；两分量逐分量锁死，与第53条第三款「应当恢复调查」分列。"
     externalFacts := ["是否决定中止调查", "是否对经营者履行承诺的情况进行监督", "经营者是否履行承诺", "反垄断执法机构是否可以决定终止调查"] },
   fun suspended supervision performed termination => (if suspended = .established then supervision else .undetermined, if performed = .established then termination else .undetermined)⟩

/-- 第53条第三款三项情形择一即应当恢复调查。 -/
@[legal_model] def art53ResumeGrounds : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 53) "3"
       "有下列情形之一的，反垄断执法机构应当恢复调查："
     methods := [.literal, .systematic]
     conclusion := "第53条第三款三项情形择一即应当恢复调查。"
     scopeNote := "镜像仅存引导句记录，三项情形按官方逐条全文核对并由外部事实核定；三项择一 or 主导，不硬编码为封闭必选合取；「应当恢复调查」为羁束义务，与第53条第二款「可以决定终止调查」裁量授权分列，不互推。"
     externalFacts := ["是否属于未履行承诺、作出中止调查决定所依据的事实发生重大变化、中止调查决定基于不完整或者不真实信息三者之一", "反垄断执法机构是否应当恢复调查"] },
   fun oneOfThree resume => (oneOfThree).and (resume)⟩

/-- 反垄断执法机构依法对涉嫌滥用行政权力排除、限制竞争的行为进行调查，有关单位或者个人应当配合。 -/
@[legal_model] def art54AdminMonopolyCooperation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 54) "1"
       "反垄断执法机构依法对涉嫌滥用行政权力排除、限制竞争的行为进行调查，有关单位或者个人应当配合。"
     methods := [.literal, .systematic]
     conclusion := "反垄断执法机构依法对涉嫌滥用行政权力排除、限制竞争的行为进行调查，有关单位或者个人应当配合。"
     scopeNote := "「应当配合」为羁束义务，以依法调查涉嫌滥用行政权力排除、限制竞争的行为为必要条，未触发时保持未定；本条「有关单位或者个人」与第50条被调查主体的术语相对性分列，不合并为全局谓词；不编码为第39—45条禁止规范的构成要件。"
     externalFacts := ["是否依法对涉嫌滥用行政权力排除、限制竞争的行为进行调查", "有关单位或者个人是否配合"] },
   fun investigatingAdmin cooperate => if investigatingAdmin = .established then cooperate else .undetermined⟩

/-- 经营者、行政机关和法律法规授权组织涉嫌违反本法规定的，反垄断执法机构可以对其法定代表人或者负责人进行约谈并要求提出改进措施。 -/
@[legal_model] def art55InterviewAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_041", "2022-08-01"⟩ (.ordinary 55) "1"
       "经营者、行政机关和法律、法规授权的具有管理公共事务职能的组织，涉嫌违反本法规定的，反垄断执法机构可以对其法定代表人或者负责人进行约谈，要求其提出改进措施。"
     methods := [.literal, .systematic]
     conclusion := "经营者、行政机关和法律法规授权组织涉嫌违反本法规定的，反垄断执法机构可以对其法定代表人或者负责人进行约谈并要求提出改进措施。"
     scopeNote := "「可以」为裁量授权而非羁束义务；三类主体择一、法定代表人或负责人择一均由外部事实核定，按术语相对性限定本条；「涉嫌违反本法规定」为必要条失败关闭，未核定不编码为可以约谈；「要求其提出改进措施」为约谈内容的羁束组成部分，不与约谈授权互推。"
     externalFacts := ["是否涉嫌违反本法规定", "是否属于经营者、行政机关和法律、法规授权的具有管理公共事务职能的组织之一", "是否针对其法定代表人或者负责人", "是否要求其提出改进措施"] },
   fun suspectedViolation oneOfThreeSubjects legalRepOrHead improvementMeasures => (((suspectedViolation).and (oneOfThreeSubjects)).and (legalRepOrHead)).and (improvementMeasures)⟩

theorem art39_designated_dealing_states :
    art39DesignatedDealing.expected .established .established .established .established = .established ∧
    art39DesignatedDealing.expected .established .established .negated .negated = .negated ∧
    art39DesignatedDealing.expected .established .established .negated .undetermined = .undetermined ∧
    art39DesignatedDealing.expected .established .established .established .undetermined = .established := by decide

theorem art39_designated_dealing_established_iff (scope : FactStatus) (abuse : FactStatus) (designated : FactStatus) (varied : FactStatus) :
    art39DesignatedDealing.expected scope abuse designated varied = .established ↔ (scope = .established ∧ (abuse = .established ∧ (designated = .established ∨ varied = .established))) := by
  cases scope <;> cases abuse <;> cases designated <;> cases varied <;> decide

theorem art39_designated_dealing_gate_undetermined_witness :
    art39DesignatedDealing.expected .undetermined .established .established .established = .undetermined := by decide

theorem art39_designated_dealing_provision_article : art39DesignatedDealing.provision.article = .ordinary 39 := by decide

theorem art40_agreement_barrier_states :
    art40AgreementBarrier.expected .established .established .established .established .established = .established ∧
    art40AgreementBarrier.expected .established .established .established .negated .negated = .negated ∧
    art40AgreementBarrier.expected .established .established .established .negated .undetermined = .undetermined ∧
    art40AgreementBarrier.expected .established .established .established .established .undetermined = .established := by decide

theorem art40_agreement_barrier_gate_undetermined_witness :
    art40AgreementBarrier.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art40_agreement_barrier_provision_article : art40AgreementBarrier.provision.article = .ordinary 40 := by decide

theorem art41_free_circulation_states :
    art41FreeCirculation.expected .established .established .established = .established ∧
    art41FreeCirculation.expected .established .established .negated = .negated ∧
    art41FreeCirculation.expected .established .established .undetermined = .undetermined := by decide

theorem art41_free_circulation_established_iff (scope : FactStatus) (abuse : FactStatus) (oneOfFive : FactStatus) :
    art41FreeCirculation.expected scope abuse oneOfFive = .established ↔ (scope = .established ∧ (abuse = .established ∧ oneOfFive = .established)) := by
  cases scope <;> cases abuse <;> cases oneOfFive <;> decide

theorem art41_free_circulation_negated_iff (scope : FactStatus) (abuse : FactStatus) (oneOfFive : FactStatus) :
    art41FreeCirculation.expected scope abuse oneOfFive = .negated ↔ (scope = .established ∧ (abuse = .negated ∨ oneOfFive = .negated)) := by
  cases scope <;> cases abuse <;> cases oneOfFive <;> decide

theorem art41_free_circulation_gate_undetermined_witness :
    art41FreeCirculation.expected .undetermined .established .established = .undetermined := by decide

theorem art41_free_circulation_provision_article : art41FreeCirculation.provision.article = .ordinary 41 := by decide

theorem art42_tender_exclusion_states :
    art42TenderExclusion.expected .established .established .established .established .established = .established ∧
    art42TenderExclusion.expected .established .established .established .negated .negated = .negated ∧
    art42TenderExclusion.expected .established .established .established .negated .undetermined = .undetermined ∧
    art42TenderExclusion.expected .established .established .established .established .undetermined = .established := by decide

theorem art42_tender_exclusion_gate_undetermined_witness :
    art42TenderExclusion.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art42_tender_exclusion_provision_article : art42TenderExclusion.provision.article = .ordinary 42 := by decide

theorem art43_branch_investment_states :
    art43BranchInvestment.expected .established .established .established .established .established = .established ∧
    art43BranchInvestment.expected .established .established .established .established .negated = .negated ∧
    art43BranchInvestment.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art43_branch_investment_gate_undetermined_witness :
    art43BranchInvestment.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art43_branch_investment_provision_article : art43BranchInvestment.provision.article = .ordinary 43 := by decide

theorem art44_compelled_monopoly_states :
    art44CompelledMonopoly.expected .established .established .established .established .established = .established ∧
    art44CompelledMonopoly.expected .established .established .established .established .negated = .negated ∧
    art44CompelledMonopoly.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art44_compelled_monopoly_gate_undetermined_witness :
    art44CompelledMonopoly.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art44_compelled_monopoly_provision_article : art44CompelledMonopoly.provision.article = .ordinary 44 := by decide

theorem art45_restriction_rules_states :
    art45RestrictionRules.expected .established .established .established .established = .established ∧
    art45RestrictionRules.expected .established .established .negated .negated = .negated ∧
    art45RestrictionRules.expected .established .established .negated .undetermined = .undetermined ∧
    art45RestrictionRules.expected .established .established .established .undetermined = .established := by decide

theorem art45_restriction_rules_established_iff (scope : FactStatus) (abuse : FactStatus) (exclusion : FactStatus) (restriction : FactStatus) :
    art45RestrictionRules.expected scope abuse exclusion restriction = .established ↔ (scope = .established ∧ (abuse = .established ∧ (exclusion = .established ∨ restriction = .established))) := by
  cases scope <;> cases abuse <;> cases exclusion <;> cases restriction <;> decide

theorem art45_restriction_rules_gate_undetermined_witness :
    art45RestrictionRules.expected .undetermined .established .established .established = .undetermined := by decide

theorem art45_restriction_rules_provision_article : art45RestrictionRules.provision.article = .ordinary 45 := by decide

theorem art46_investigation_power_states :
    art46InvestigationPower.expected .established .established = .established ∧
    art46InvestigationPower.expected .established .negated = .negated ∧
    art46InvestigationPower.expected .established .undetermined = .undetermined := by decide

theorem art46_investigation_power_established_iff (suspected : FactStatus) (investigation : FactStatus) :
    art46InvestigationPower.expected suspected investigation = .established ↔ (suspected = .established ∧ investigation = .established) := by
  cases suspected <;> cases investigation <;> decide

theorem art46_investigation_power_negated_iff (suspected : FactStatus) (investigation : FactStatus) :
    art46InvestigationPower.expected suspected investigation = .negated ↔ (suspected = .established ∧ investigation = .negated) := by
  cases suspected <;> cases investigation <;> decide

theorem art46_investigation_power_gate_undetermined_witness :
    art46InvestigationPower.expected .undetermined .established = .undetermined := by decide

theorem art46_investigation_power_provision_article : art46InvestigationPower.provision.article = .ordinary 46 := by decide

theorem art46_reporting_right_states :
    art46ReportingRight.expected .established .established .established = .established ∧
    art46ReportingRight.expected .established .established .negated = .negated ∧
    art46ReportingRight.expected .established .established .undetermined = .undetermined := by decide

theorem art46_reporting_right_established_iff (suspected : FactStatus) (anyPerson : FactStatus) (report : FactStatus) :
    art46ReportingRight.expected suspected anyPerson report = .established ↔ (suspected = .established ∧ (anyPerson = .established ∧ report = .established)) := by
  cases suspected <;> cases anyPerson <;> cases report <;> decide

theorem art46_reporting_right_negated_iff (suspected : FactStatus) (anyPerson : FactStatus) (report : FactStatus) :
    art46ReportingRight.expected suspected anyPerson report = .negated ↔ (suspected = .established ∧ (anyPerson = .established ∧ report = .negated)) := by
  cases suspected <;> cases anyPerson <;> cases report <;> decide

theorem art46_reporting_right_gate_undetermined_witness :
    art46ReportingRight.expected .established .undetermined .established = .undetermined ∧
    art46ReportingRight.expected .undetermined .established .established = .undetermined := by decide

theorem art46_reporting_right_provision_article : art46ReportingRight.provision.article = .ordinary 46 := by decide

theorem art46_reporter_confidentiality_states :
    art46ReporterConfidentiality.expected .established .established = .established ∧
    art46ReporterConfidentiality.expected .established .negated = .negated ∧
    art46ReporterConfidentiality.expected .established .undetermined = .undetermined := by decide

theorem art46_reporter_confidentiality_established_iff (reported : FactStatus) (confidentiality : FactStatus) :
    art46ReporterConfidentiality.expected reported confidentiality = .established ↔ (reported = .established ∧ confidentiality = .established) := by
  cases reported <;> cases confidentiality <;> decide

theorem art46_reporter_confidentiality_negated_iff (reported : FactStatus) (confidentiality : FactStatus) :
    art46ReporterConfidentiality.expected reported confidentiality = .negated ↔ (reported = .established ∧ confidentiality = .negated) := by
  cases reported <;> cases confidentiality <;> decide

theorem art46_reporter_confidentiality_gate_undetermined_witness :
    art46ReporterConfidentiality.expected .undetermined .established = .undetermined := by decide

theorem art46_reporter_confidentiality_provision_article : art46ReporterConfidentiality.provision.article = .ordinary 46 := by decide

theorem art46_written_report_duty_states :
    art46WrittenReportDuty.expected .established .established .established = .established ∧
    art46WrittenReportDuty.expected .established .established .negated = .negated ∧
    art46WrittenReportDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art46_written_report_duty_established_iff (written : FactStatus) (factsEvidence : FactStatus) (necessaryInvestigation : FactStatus) :
    art46WrittenReportDuty.expected written factsEvidence necessaryInvestigation = .established ↔ ((written = .established ∧ factsEvidence = .established) ∧ necessaryInvestigation = .established) := by
  cases written <;> cases factsEvidence <;> cases necessaryInvestigation <;> decide

theorem art46_written_report_duty_negated_iff (written : FactStatus) (factsEvidence : FactStatus) (necessaryInvestigation : FactStatus) :
    art46WrittenReportDuty.expected written factsEvidence necessaryInvestigation = .negated ↔ ((written = .negated ∨ factsEvidence = .negated) ∨ necessaryInvestigation = .negated) := by
  cases written <;> cases factsEvidence <;> cases necessaryInvestigation <;> decide

theorem art46_written_report_duty_provision_article : art46WrittenReportDuty.provision.article = .ordinary 46 := by decide

theorem art47_measure_authority_states :
    art47MeasureAuthority.expected .established .established = .established ∧
    art47MeasureAuthority.expected .established .negated = .negated ∧
    art47MeasureAuthority.expected .established .undetermined = .undetermined := by decide

theorem art47_measure_authority_established_iff (investigating : FactStatus) (oneOfFiveMeasures : FactStatus) :
    art47MeasureAuthority.expected investigating oneOfFiveMeasures = .established ↔ (investigating = .established ∧ oneOfFiveMeasures = .established) := by
  cases investigating <;> cases oneOfFiveMeasures <;> decide

theorem art47_measure_authority_negated_iff (investigating : FactStatus) (oneOfFiveMeasures : FactStatus) :
    art47MeasureAuthority.expected investigating oneOfFiveMeasures = .negated ↔ (investigating = .established ∧ oneOfFiveMeasures = .negated) := by
  cases investigating <;> cases oneOfFiveMeasures <;> decide

theorem art47_measure_authority_gate_undetermined_witness :
    art47MeasureAuthority.expected .undetermined .established = .undetermined := by decide

theorem art47_measure_authority_provision_article : art47MeasureAuthority.provision.article = .ordinary 47 := by decide

theorem art47_measure_approval_states :
    art47MeasureApproval.expected .established .established .established = .established ∧
    art47MeasureApproval.expected .established .established .negated = .negated ∧
    art47MeasureApproval.expected .established .established .undetermined = .undetermined := by decide

theorem art47_measure_approval_established_iff (writtenReport : FactStatus) (approved : FactStatus) (measureTaken : FactStatus) :
    art47MeasureApproval.expected writtenReport approved measureTaken = .established ↔ ((writtenReport = .established ∧ approved = .established) ∧ measureTaken = .established) := by
  cases writtenReport <;> cases approved <;> cases measureTaken <;> decide

theorem art47_measure_approval_negated_iff (writtenReport : FactStatus) (approved : FactStatus) (measureTaken : FactStatus) :
    art47MeasureApproval.expected writtenReport approved measureTaken = .negated ↔ ((writtenReport = .negated ∨ approved = .negated) ∨ measureTaken = .negated) := by
  cases writtenReport <;> cases approved <;> cases measureTaken <;> decide

theorem art47_measure_approval_provision_article : art47MeasureApproval.provision.article = .ordinary 47 := by decide

theorem art48_two_officers_states :
    art48TwoOfficers.expected .established .established .established = .established ∧
    art48TwoOfficers.expected .established .established .negated = .negated ∧
    art48TwoOfficers.expected .established .established .undetermined = .undetermined := by decide

theorem art48_two_officers_established_iff (investigating : FactStatus) (atLeastTwo : FactStatus) (certificate : FactStatus) :
    art48TwoOfficers.expected investigating atLeastTwo certificate = .established ↔ ((investigating = .established ∧ atLeastTwo = .established) ∧ certificate = .established) := by
  cases investigating <;> cases atLeastTwo <;> cases certificate <;> decide

theorem art48_two_officers_negated_iff (investigating : FactStatus) (atLeastTwo : FactStatus) (certificate : FactStatus) :
    art48TwoOfficers.expected investigating atLeastTwo certificate = .negated ↔ ((investigating = .established ∧ atLeastTwo = .negated) ∨ certificate = .negated) := by
  cases investigating <;> cases atLeastTwo <;> cases certificate <;> decide

theorem art48_two_officers_gate_undetermined_witness :
    art48TwoOfficers.expected .undetermined .established .established = .undetermined := by decide

theorem art48_two_officers_provision_article : art48TwoOfficers.provision.article = .ordinary 48 := by decide

theorem art48_interview_record_states :
    art48InterviewRecord.expected .established .established .established = .established ∧
    art48InterviewRecord.expected .established .established .negated = .negated ∧
    art48InterviewRecord.expected .established .established .undetermined = .undetermined := by decide

theorem art48_interview_record_established_iff (inquiry : FactStatus) (recordMade : FactStatus) (signed : FactStatus) :
    art48InterviewRecord.expected inquiry recordMade signed = .established ↔ ((inquiry = .established ∧ recordMade = .established) ∧ signed = .established) := by
  cases inquiry <;> cases recordMade <;> cases signed <;> decide

theorem art48_interview_record_negated_iff (inquiry : FactStatus) (recordMade : FactStatus) (signed : FactStatus) :
    art48InterviewRecord.expected inquiry recordMade signed = .negated ↔ ((inquiry = .negated ∨ recordMade = .negated) ∨ signed = .negated) := by
  cases inquiry <;> cases recordMade <;> cases signed <;> decide

theorem art48_interview_record_provision_article : art48InterviewRecord.provision.article = .ordinary 48 := by decide

theorem art49_confidentiality_duty_states :
    art49ConfidentialityDuty.expected .established .established .established = .established ∧
    art49ConfidentialityDuty.expected .established .established .negated = .negated ∧
    art49ConfidentialityDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art49_confidentiality_duty_established_iff (inProcess : FactStatus) (threeCategories : FactStatus) (confidentiality : FactStatus) :
    art49ConfidentialityDuty.expected inProcess threeCategories confidentiality = .established ↔ ((inProcess = .established ∧ threeCategories = .established) ∧ confidentiality = .established) := by
  cases inProcess <;> cases threeCategories <;> cases confidentiality <;> decide

theorem art49_confidentiality_duty_negated_iff (inProcess : FactStatus) (threeCategories : FactStatus) (confidentiality : FactStatus) :
    art49ConfidentialityDuty.expected inProcess threeCategories confidentiality = .negated ↔ ((inProcess = .established ∧ threeCategories = .negated) ∨ confidentiality = .negated) := by
  cases inProcess <;> cases threeCategories <;> cases confidentiality <;> decide

theorem art49_confidentiality_duty_gate_undetermined_witness :
    art49ConfidentialityDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art49_confidentiality_duty_provision_article : art49ConfidentialityDuty.provision.article = .ordinary 49 := by decide

theorem art50_cooperation_and_non_obstruction_states :
    (art50CooperationAndNonObstruction.expected .established .established .established).1 = .established ∧ (art50CooperationAndNonObstruction.expected .established .established .established).2 = .established ∧
    (art50CooperationAndNonObstruction.expected .established .negated .established).1 = .negated ∧ (art50CooperationAndNonObstruction.expected .established .negated .established).2 = .established ∧
    (art50CooperationAndNonObstruction.expected .established .undetermined .established).1 = .undetermined ∧ (art50CooperationAndNonObstruction.expected .established .undetermined .established).2 = .established ∧
    (art50CooperationAndNonObstruction.expected .established .established .undetermined).1 = .established ∧ (art50CooperationAndNonObstruction.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art50_cooperation_and_non_obstruction_components_distinct :
    (art50CooperationAndNonObstruction.expected .established .established .negated).1 = .established ∧ (art50CooperationAndNonObstruction.expected .established .established .negated).2 = .negated := by decide

theorem art50_cooperation_and_non_obstruction_gate_undetermined_witness :
    (art50CooperationAndNonObstruction.expected .undetermined .established .established).1 = .undetermined ∧ (art50CooperationAndNonObstruction.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art50_cooperation_and_non_obstruction_provision_article : art50CooperationAndNonObstruction.provision.article = .ordinary 50 := by decide

theorem art51_statement_and_verification_states :
    (art51StatementAndVerification.expected .established .established .established).1 = .established ∧ (art51StatementAndVerification.expected .established .established .established).2 = .established ∧
    (art51StatementAndVerification.expected .established .negated .established).1 = .negated ∧ (art51StatementAndVerification.expected .established .negated .established).2 = .established ∧
    (art51StatementAndVerification.expected .established .undetermined .established).1 = .undetermined ∧ (art51StatementAndVerification.expected .established .undetermined .established).2 = .established ∧
    (art51StatementAndVerification.expected .established .established .undetermined).1 = .established ∧ (art51StatementAndVerification.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art51_statement_and_verification_components_distinct :
    (art51StatementAndVerification.expected .established .established .negated).1 = .established ∧ (art51StatementAndVerification.expected .established .established .negated).2 = .negated := by decide

theorem art51_statement_and_verification_gate_undetermined_witness :
    (art51StatementAndVerification.expected .undetermined .established .established).1 = .undetermined ∧ (art51StatementAndVerification.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art51_statement_and_verification_provision_article : art51StatementAndVerification.provision.article = .ordinary 51 := by decide

theorem art52_decision_and_publication_states :
    (art52DecisionAndPublication.expected .established .established .established .established).1 = .established ∧ (art52DecisionAndPublication.expected .established .established .established .established).2 = .established ∧
    (art52DecisionAndPublication.expected .established .established .negated .established).1 = .negated ∧ (art52DecisionAndPublication.expected .established .established .negated .established).2 = .undetermined ∧
    (art52DecisionAndPublication.expected .established .established .undetermined .established).1 = .undetermined ∧ (art52DecisionAndPublication.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art52DecisionAndPublication.expected .established .established .established .undetermined).1 = .established ∧ (art52DecisionAndPublication.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art52_decision_and_publication_components_distinct :
    (art52DecisionAndPublication.expected .established .established .established .negated).1 = .established ∧ (art52DecisionAndPublication.expected .established .established .established .negated).2 = .negated := by decide

theorem art52_decision_and_publication_gate_undetermined_witness :
    (art52DecisionAndPublication.expected .established .established .undetermined .established).1 = .undetermined ∧ (art52DecisionAndPublication.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art52_decision_and_publication_provision_article : art52DecisionAndPublication.provision.article = .ordinary 52 := by decide

theorem art53_suspension_discretion_states :
    art53SuspensionDiscretion.expected .established .established .established .established .established = .established ∧
    art53SuspensionDiscretion.expected .established .established .established .established .negated = .negated ∧
    art53SuspensionDiscretion.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art53_suspension_discretion_provision_article : art53SuspensionDiscretion.provision.article = .ordinary 53 := by decide

theorem art53_suspension_content_states :
    art53SuspensionContent.expected .established .established = .established ∧
    art53SuspensionContent.expected .established .negated = .negated ∧
    art53SuspensionContent.expected .established .undetermined = .undetermined := by decide

theorem art53_suspension_content_established_iff (suspended : FactStatus) (recordedContent : FactStatus) :
    art53SuspensionContent.expected suspended recordedContent = .established ↔ (suspended = .established ∧ recordedContent = .established) := by
  cases suspended <;> cases recordedContent <;> decide

theorem art53_suspension_content_negated_iff (suspended : FactStatus) (recordedContent : FactStatus) :
    art53SuspensionContent.expected suspended recordedContent = .negated ↔ (suspended = .established ∧ recordedContent = .negated) := by
  cases suspended <;> cases recordedContent <;> decide

theorem art53_suspension_content_gate_undetermined_witness :
    art53SuspensionContent.expected .undetermined .established = .undetermined := by decide

theorem art53_suspension_content_provision_article : art53SuspensionContent.provision.article = .ordinary 53 := by decide

theorem art53_supervision_and_termination_states :
    (art53SupervisionAndTermination.expected .established .established .established .established).1 = .established ∧ (art53SupervisionAndTermination.expected .established .established .established .established).2 = .established ∧
    (art53SupervisionAndTermination.expected .established .negated .established .established).1 = .negated ∧ (art53SupervisionAndTermination.expected .established .negated .established .established).2 = .established ∧
    (art53SupervisionAndTermination.expected .established .undetermined .established .established).1 = .undetermined ∧ (art53SupervisionAndTermination.expected .established .undetermined .established .established).2 = .established ∧
    (art53SupervisionAndTermination.expected .established .established .established .undetermined).1 = .established ∧ (art53SupervisionAndTermination.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art53_supervision_and_termination_components_distinct :
    (art53SupervisionAndTermination.expected .established .established .established .negated).1 = .established ∧ (art53SupervisionAndTermination.expected .established .established .established .negated).2 = .negated := by decide

theorem art53_supervision_and_termination_gate_undetermined_witness :
    (art53SupervisionAndTermination.expected .established .established .undetermined .established).1 = .established ∧ (art53SupervisionAndTermination.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art53SupervisionAndTermination.expected .undetermined .established .established .established).1 = .undetermined ∧ (art53SupervisionAndTermination.expected .undetermined .established .established .established).2 = .established := by decide

theorem art53_supervision_and_termination_provision_article : art53SupervisionAndTermination.provision.article = .ordinary 53 := by decide

theorem art53_resume_grounds_states :
    art53ResumeGrounds.expected .established .established = .established ∧
    art53ResumeGrounds.expected .established .negated = .negated ∧
    art53ResumeGrounds.expected .established .undetermined = .undetermined := by decide

theorem art53_resume_grounds_established_iff (oneOfThree : FactStatus) (resume : FactStatus) :
    art53ResumeGrounds.expected oneOfThree resume = .established ↔ (oneOfThree = .established ∧ resume = .established) := by
  cases oneOfThree <;> cases resume <;> decide

theorem art53_resume_grounds_negated_iff (oneOfThree : FactStatus) (resume : FactStatus) :
    art53ResumeGrounds.expected oneOfThree resume = .negated ↔ (oneOfThree = .negated ∨ resume = .negated) := by
  cases oneOfThree <;> cases resume <;> decide

theorem art53_resume_grounds_provision_article : art53ResumeGrounds.provision.article = .ordinary 53 := by decide

theorem art54_admin_monopoly_cooperation_states :
    art54AdminMonopolyCooperation.expected .established .established = .established ∧
    art54AdminMonopolyCooperation.expected .established .negated = .negated ∧
    art54AdminMonopolyCooperation.expected .established .undetermined = .undetermined := by decide

theorem art54_admin_monopoly_cooperation_established_iff (investigatingAdmin : FactStatus) (cooperate : FactStatus) :
    art54AdminMonopolyCooperation.expected investigatingAdmin cooperate = .established ↔ (investigatingAdmin = .established ∧ cooperate = .established) := by
  cases investigatingAdmin <;> cases cooperate <;> decide

theorem art54_admin_monopoly_cooperation_negated_iff (investigatingAdmin : FactStatus) (cooperate : FactStatus) :
    art54AdminMonopolyCooperation.expected investigatingAdmin cooperate = .negated ↔ (investigatingAdmin = .established ∧ cooperate = .negated) := by
  cases investigatingAdmin <;> cases cooperate <;> decide

theorem art54_admin_monopoly_cooperation_gate_undetermined_witness :
    art54AdminMonopolyCooperation.expected .undetermined .established = .undetermined := by decide

theorem art54_admin_monopoly_cooperation_provision_article : art54AdminMonopolyCooperation.provision.article = .ordinary 54 := by decide

theorem art55_interview_authority_states :
    art55InterviewAuthority.expected .established .established .established .established = .established ∧
    art55InterviewAuthority.expected .established .established .established .negated = .negated ∧
    art55InterviewAuthority.expected .established .established .established .undetermined = .undetermined := by decide

theorem art55_interview_authority_established_iff (suspectedViolation : FactStatus) (oneOfThreeSubjects : FactStatus) (legalRepOrHead : FactStatus) (improvementMeasures : FactStatus) :
    art55InterviewAuthority.expected suspectedViolation oneOfThreeSubjects legalRepOrHead improvementMeasures = .established ↔ (((suspectedViolation = .established ∧ oneOfThreeSubjects = .established) ∧ legalRepOrHead = .established) ∧ improvementMeasures = .established) := by
  cases suspectedViolation <;> cases oneOfThreeSubjects <;> cases legalRepOrHead <;> cases improvementMeasures <;> decide

theorem art55_interview_authority_provision_article : art55InterviewAuthority.provision.article = .ordinary 55 := by decide

end CnLaw.Semantics.Economic.MarketRegulation.AdministrativeMonopolyAndInvestigation
