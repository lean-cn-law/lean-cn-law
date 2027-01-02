import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反洗钱法》第5—26条 · 反洗钱监督管理体制与信息义务
2006-10-31 通过，2024-11-08 第十四届全国人大常委会第十二次会议修订，2025-01-01 施行，共7章65条。
官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S039（i_5—i_44 对应 s_5—s_26）
及 corpus/national/cn_05_039/articles 逐条双向核对；本次为2024年修订后现行文本，无旧版条号位移混淆。

本模块落入既有权威目录 CnLaw/Semantics/Economic/AntiMoneyLaundering，覆盖第一章总则第5—12条
的义务主体、信息保密与用途限定、禁止与举报、域外适用，以及第二章反洗钱监督管理第13—26条
的主管部门职责与派出机构授权、金融管理部门与特定非金融机构主管部门职责分工、监测分析机构、
信息获取与通报、出入境现金申报与授权标准、受益所有人信息制度、线索移送、监督措施与约谈、
监督检查措施与批准程序及拒绝权、高风险国家或者地区、服务机构义务与主管部门指导。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，授权、批准、认定与「必要时」
作必要条失败关闭，开放列举与兜底由外部事实核定，范围外保持未定。
第18条第2款金额标准、第19条第4款受益所有人具体认定标准与第24条相应措施均为授权转致或外部核定，
本模块不硬编码金额、周期或技术清单；第3、4、9、23、25条等宣示性与倡导性条款不立语义模型，
第三章反洗钱义务（第27—42条起）不在本专题范围。
-/

namespace CnLaw.Semantics.Economic.AntiMoneyLaundering.SupervisionAndCooperation
open CnLaw CnLaw.Organization

/-- 国务院反洗钱行政主管部门负责全国反洗钱监督管理工作，国务院有关部门在各自职责范围内履行监督管理职责，两类主体分列。 -/
@[legal_model] def art5SupervisoryDivision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 5) "1"
       "国务院反洗钱行政主管部门负责全国的反洗钱监督管理工作。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门负责全国反洗钱监督管理工作，国务院有关部门在各自职责范围内履行监督管理职责，两类主体分列。"
     scopeNote := "两分量逐分量锁死：全国监督管理职权与有关部门职责范围按主体相对性分列，不合并为单一全局谓词；「各自的职责范围内」范围由外部核定，范围外保持未定。"
     externalFacts := ["是否属国务院反洗钱行政主管部门", "是否负责全国的反洗钱监督管理工作", "是否属国务院有关部门", "是否在各自职责范围内履行反洗钱监督管理职责"] },
   fun authorityScope nationalSupervision deptScope deptDuty => (if authorityScope = .established then nationalSupervision else .undetermined, if deptScope = .established then deptDuty else .undetermined)⟩

/-- 国务院反洗钱行政主管部门、国务院有关部门、监察机关和司法机关在反洗钱工作中应当相互配合。 -/
@[legal_model] def art5CooperationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 5) "2"
       "国务院反洗钱行政主管部门、国务院有关部门、监察机关和司法机关在反洗钱工作中应当相互配合。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门、国务院有关部门、监察机关和司法机关在反洗钱工作中应当相互配合。"
     scopeNote := "羁束义务以「在反洗钱工作中」主体与场域为必要条失败关闭；四类主体为开放列举由外部核定，范围外未定不编码为义务也不编码为禁止。"
     externalFacts := ["是否属本款所列机关且在反洗钱工作中", "是否相互配合"] },
   fun cooperationScope cooperation => if cooperationScope = .established then cooperation else .undetermined⟩

/-- 境内设立的金融机构与依法应履行反洗钱义务的特定非金融机构，应建立内控制度并履行各项反洗钱义务。 -/
@[legal_model] def art6ObligationSubjects : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 6) "1"
       "在中华人民共和国境内（以下简称境内）设立的金融机构和依照本法规定应当履行反洗钱义务的特定非金融机构，应当依法采取预防、监控措施，建立健全反洗钱内部控制制度，履行客户尽职调查、客户身份资料和交易记录保存、大额交易和可疑交易报告、反洗钱特别预防措施等反洗钱义务。"
     methods := [.literal, .systematic]
     conclusion := "境内设立的金融机构与依法应履行反洗钱义务的特定非金融机构，应建立内控制度并履行各项反洗钱义务。"
     scopeNote := "「客户尽职调查、客户身份资料和交易记录保存、大额交易和可疑交易报告、反洗钱特别预防措施等」为开放列举，由外部事实核定不臆断穷尽；境内设立与依法应履行义务为必要条合取失败关闭。"
     externalFacts := ["是否在境内设立且属依法应履行反洗钱义务的机构", "是否依法采取预防、监控措施并建立健全反洗钱内部控制制度", "是否履行客户尽职调查、资料保存、大额与可疑交易报告、特别预防措施等反洗钱义务"] },
   fun domesticScope internalSystem obligationsBundle => if domesticScope = .established then (internalSystem).and (obligationsBundle) else .undetermined⟩

/-- 对依法履行反洗钱职责或者义务获得的反洗钱信息应当予以保密。 -/
@[legal_model] def art7InformationConfidentiality : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 7) "1"
       "对依法履行反洗钱职责或者义务获得的客户身份资料和交易信息、反洗钱调查信息等反洗钱信息，应当予以保密；非依法律规定，不得向任何单位和个人提供。"
     methods := [.literal, .systematic]
     conclusion := "对依法履行反洗钱职责或者义务获得的反洗钱信息应当予以保密。"
     scopeNote := "保密羁束义务以「依法履行职责或者义务获得」为必要条失败关闭；客户身份资料和交易信息、反洗钱调查信息等为开放列举由外部核定。"
     externalFacts := ["信息是否系依法履行反洗钱职责或者义务获得", "是否对该反洗钱信息予以保密"] },
   fun infoScope confidentiality => if infoScope = .established then confidentiality else .undetermined⟩

/-- 非依法律规定向任何单位和个人提供反洗钱信息的，构成第7条第1款禁止的提供行为。 -/
@[legal_model] def art7DisclosureProhibition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 7) "1"
       "对依法履行反洗钱职责或者义务获得的客户身份资料和交易信息、反洗钱调查信息等反洗钱信息，应当予以保密；非依法律规定，不得向任何单位和个人提供。"
     methods := [.literal, .systematic]
     conclusion := "非依法律规定向任何单位和个人提供反洗钱信息的，构成第7条第1款禁止的提供行为。"
     scopeNote := "禁止规范作恒等映射（以「非依法律规定提供」事实成立为触发），不以 .not 倒置为「无提供反而禁止成立」；「非依法律规定」为外部核定的法定依据例外，本模块不臆造例外清单。"
     externalFacts := ["是否属本款反洗钱信息", "是否存在非依法律规定向任何单位和个人提供该信息的行为"] },
   fun infoScope provisionWithoutLegalBasis => if infoScope = .established then provisionWithoutLegalBasis else .undetermined⟩

/-- 反洗钱行政主管部门及其他负有监督管理职责部门履职获得的客户身份资料和交易信息，只能用于反洗钱监督管理和行政调查工作。 -/
@[legal_model] def art7UseLimitationAdmin : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 7) "2"
       "反洗钱行政主管部门和其他依法负有反洗钱监督管理职责的部门履行反洗钱职责获得的客户身份资料和交易信息，只能用于反洗钱监督管理和行政调查工作。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱行政主管部门及其他负有监督管理职责部门履职获得的客户身份资料和交易信息，只能用于反洗钱监督管理和行政调查工作。"
     scopeNote := "用途限定按主体相对性单列：仅适用于本款所列部门履职获得的信息，与司法机关用途限定分列不合并；「只能用于」为羁束义务恒等映射，不以 .not 倒置。"
     externalFacts := ["是否属本款部门履行反洗钱职责获得的客户身份资料和交易信息", "是否只用于反洗钱监督管理和行政调查工作"] },
   fun adminScope adminUseOnly => if adminScope = .established then adminUseOnly else .undetermined⟩

/-- 司法机关依照本法获得的客户身份资料和交易信息，只能用于反洗钱相关刑事诉讼。 -/
@[legal_model] def art7UseLimitationJudicial : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 7) "3"
       "司法机关依照本法获得的客户身份资料和交易信息，只能用于反洗钱相关刑事诉讼。"
     methods := [.literal, .systematic]
     conclusion := "司法机关依照本法获得的客户身份资料和交易信息，只能用于反洗钱相关刑事诉讼。"
     scopeNote := "与第7条第2款行政用途限定按法律术语相对性分列，不归一为全局用途谓词；「反洗钱相关刑事诉讼」范围由外部核定。"
     externalFacts := ["是否属司法机关依照本法获得的客户身份资料和交易信息", "是否只用于反洗钱相关刑事诉讼"] },
   fun judicialScope criminalUseOnly => if judicialScope = .established then criminalUseOnly else .undetermined⟩

/-- 国家有关机关使用反洗钱信息应当依法保护国家秘密、商业秘密和个人隐私、个人信息。 -/
@[legal_model] def art7StateOrgProtection : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 7) "4"
       "国家有关机关使用反洗钱信息应当依法保护国家秘密、商业秘密和个人隐私、个人信息。"
     methods := [.literal, .systematic]
     conclusion := "国家有关机关使用反洗钱信息应当依法保护国家秘密、商业秘密和个人隐私、个人信息。"
     scopeNote := "三类保护客体为并列列举由外部核定；使用主体与第7条前三款按术语相对性分列，不编码为其他各款的构成要件。"
     externalFacts := ["是否属国家有关机关使用反洗钱信息", "是否依法保护国家秘密、商业秘密和个人隐私、个人信息"] },
   fun stateOrgScope protectionDuty => if stateOrgScope = .established then protectionDuty else .undetermined⟩

/-- 任何单位和个人不得从事洗钱活动或者为洗钱活动提供便利，并应当配合依法开展的客户尽职调查。 -/
@[legal_model] def art10ProhibitionAndCooperation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 10) "1"
       "任何单位和个人不得从事洗钱活动或者为洗钱活动提供便利"
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人不得从事洗钱活动或者为洗钱活动提供便利，并应当配合依法开展的客户尽职调查。"
     scopeNote := "两分量逐分量锁死：禁止规范以「从事洗钱」「提供便利」择一 or 主导作恒等映射不倒置；配合尽调羁束义务与禁止规范分列不互推；「依法开展的客户尽职调查」由外部核定。"
     externalFacts := ["是否属任何单位和个人", "是否从事洗钱活动", "是否为洗钱活动提供便利", "是否配合金融机构和特定非金融机构依法开展的客户尽职调查"] },
   fun subjectScope laundering facilitation cooperation => (if subjectScope = .established then (laundering).or (facilitation) else .undetermined, if subjectScope = .established then cooperation else .undetermined)⟩

/-- 任何单位和个人发现洗钱活动，有权向反洗钱行政主管部门、公安机关或者其他有关国家机关举报。 -/
@[legal_model] def art11ReportingRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 11) "1"
       "任何单位和个人发现洗钱活动，有权向反洗钱行政主管部门、公安机关或者其他有关国家机关举报。"
     methods := [.literal, .systematic]
     conclusion := "任何单位和个人发现洗钱活动，有权向反洗钱行政主管部门、公安机关或者其他有关国家机关举报。"
     scopeNote := "「有权」为权利性规范恒等映射，以「发现洗钱活动」为必要条失败关闭，不推导为必须举报的义务；三类受理机关为开放列举由外部核定。"
     externalFacts := ["是否发现洗钱活动", "是否向反洗钱行政主管部门、公安机关或者其他有关国家机关举报"] },
   fun discovery reportRight => if discovery = .established then reportRight else .undetermined⟩

/-- 接受举报的机关应当对举报人和举报内容保密。 -/
@[legal_model] def art11ReporterConfidentiality : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 11) "1"
       "接受举报的机关应当对举报人和举报内容保密。"
     methods := [.literal, .systematic]
     conclusion := "接受举报的机关应当对举报人和举报内容保密。"
     scopeNote := "羁束义务以接受举报为必要条失败关闭，与第7条信息保密义务按主体与场域相对性分列；举报人及举报内容范围由外部核定。"
     externalFacts := ["是否属接受举报的机关", "是否对举报人和举报内容保密"] },
   fun acceptedReport confidentiality => if acceptedReport = .established then confidentiality else .undetermined⟩

/-- 境外的洗钱和恐怖主义融资活动危害国家主权和安全、侵犯境内主体合法权益或者扰乱境内金融秩序的，依照本法以及相关法律规定处理并追究法律责任。 -/
@[legal_model] def art12ExtraterritorialApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 12) "1"
       "在中华人民共和国境外（以下简称境外）的洗钱和恐怖主义融资活动，危害中华人民共和国主权和安全，侵犯中华人民共和国公民、法人和其他组织合法权益，或者扰乱境内金融秩序的，依照本法以及相关法律规定处理并追究法律责任。"
     methods := [.literal, .systematic]
     conclusion := "境外的洗钱和恐怖主义融资活动危害国家主权和安全、侵犯境内主体合法权益或者扰乱境内金融秩序的，依照本法以及相关法律规定处理并追究法律责任。"
     scopeNote := "三项危害情形「或者」择一 or 主导，不收窄为封闭合取；「依照本法以及相关法律规定处理」为跨法转致必要条，具体范围由外部核定不臆造；境外活动为必要条失败关闭。"
     externalFacts := ["是否属境外的洗钱和恐怖主义融资活动", "是否危害国家主权和安全", "是否侵犯中国公民、法人和其他组织合法权益", "是否扰乱境内金融秩序", "是否具备本法以及相关法律规定处理并追究法律责任的依据"] },
   fun offshoreActivity sovereigntyHarm rightsHarm financialOrderHarm legalBasis => if offshoreActivity = .established then (((sovereigntyHarm).or (rightsHarm)).or (financialOrderHarm)).and (legalBasis) else .undetermined⟩

/-- 国务院反洗钱行政主管部门组织协调全国反洗钱工作、负责资金监测、制定管理规定、监督检查与调查可疑交易活动。 -/
@[legal_model] def art13AuthorityFunctions : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 13) "1"
       "国务院反洗钱行政主管部门组织、协调全国的反洗钱工作，负责反洗钱的资金监测，制定或者会同国务院有关金融管理部门制定金融机构反洗钱管理规定，监督检查金融机构履行反洗钱义务的情况，在职责范围内调查可疑交易活动，履行法律和国务院规定的有关反洗钱的其他职责。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门组织协调全国反洗钱工作、负责资金监测、制定管理规定、监督检查与调查可疑交易活动。"
     scopeNote := "多项法定职责为开放列举（含「法律和国务院规定的有关反洗钱的其他职责」兜底），由外部事实核定不臆断穷尽；「在职责范围内」由外部核定。"
     externalFacts := ["是否属国务院反洗钱行政主管部门", "是否履行组织协调、资金监测、规定制定、监督检查、可疑交易调查等法定职责"] },
   fun authorityScope functionsBundle => if authorityScope = .established then functionsBundle else .undetermined⟩

/-- 国务院反洗钱行政主管部门的派出机构在授权范围内，对金融机构履行反洗钱义务的情况进行监督检查。 -/
@[legal_model] def art13BranchAuthorization : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 13) "2"
       "国务院反洗钱行政主管部门的派出机构在国务院反洗钱行政主管部门的授权范围内，对金融机构履行反洗钱义务的情况进行监督检查。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门的派出机构在授权范围内，对金融机构履行反洗钱义务的情况进行监督检查。"
     scopeNote := "「在国务院反洗钱行政主管部门的授权范围内」为法定必要条失败关闭，授权范围由外部核定；与第13条第1款主管部门职权按主体相对性分列。"
     externalFacts := ["是否在国务院反洗钱行政主管部门的授权范围内", "是否对金融机构履行反洗钱义务的情况进行监督检查"] },
   fun authorization supervision => if authorization = .established then supervision else .undetermined⟩

/-- 国务院有关金融管理部门参与制定所监督管理的金融机构反洗钱管理规定，履行法定其他职责。 -/
@[legal_model] def art14FinancialDeptFunctions : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 14) "1"
       "国务院有关金融管理部门参与制定所监督管理的金融机构反洗钱管理规定，履行法律和国务院规定的有关反洗钱的其他职责。"
     methods := [.literal, .systematic]
     conclusion := "国务院有关金融管理部门参与制定所监督管理的金融机构反洗钱管理规定，履行法定其他职责。"
     scopeNote := "「参与制定」与第13条第1款「制定或者会同制定」按主体职权相对性分列；「法律和国务院规定的有关反洗钱的其他职责」为开放兜底由外部核定。"
     externalFacts := ["是否属国务院有关金融管理部门", "是否参与制定所监督管理的金融机构反洗钱管理规定并履行其他法定职责"] },
   fun deptScope ruleMaking => if deptScope = .established then ruleMaking else .undetermined⟩

/-- 有关金融管理部门应当在金融机构市场准入中落实反洗钱审查要求；监督管理中发现违反规定情形的，应当移送线索并配合处理。 -/
@[legal_model] def art14MarketEntryAndReferral : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 14) "2"
       "有关金融管理部门应当在金融机构市场准入中落实反洗钱审查要求，在监督管理工作中发现金融机构违反反洗钱规定的，应当将线索移送反洗钱行政主管部门，并配合其进行处理。"
     methods := [.literal, .systematic]
     conclusion := "有关金融管理部门应当在金融机构市场准入中落实反洗钱审查要求；监督管理中发现违反规定情形的，应当移送线索并配合处理。"
     scopeNote := "两分量逐分量锁死：市场准入审查羁束义务与发现违规后的线索移送、配合处理羁束义务分列；「在监督管理工作中发现」为第二分量的必要条失败关闭。"
     externalFacts := ["是否在金融机构市场准入中", "是否落实反洗钱审查要求", "是否在监督管理工作中发现金融机构违反反洗钱规定", "是否将线索移送反洗钱行政主管部门", "是否配合其进行处理"] },
   fun marketEntry amlReview violationFound referral cooperation => (if marketEntry = .established then amlReview else .undetermined, if violationFound = .established then (referral).and (cooperation) else .undetermined)⟩

/-- 国务院有关特定非金融机构主管部门制定，或者国务院反洗钱行政主管部门会同其制定特定非金融机构反洗钱管理规定。 -/
@[legal_model] def art15SpecificNonFinancialRules : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 15) "1"
       "国务院有关特定非金融机构主管部门制定或者国务院反洗钱行政主管部门会同其制定特定非金融机构反洗钱管理规定。"
     methods := [.literal, .systematic]
     conclusion := "国务院有关特定非金融机构主管部门制定，或者国务院反洗钱行政主管部门会同其制定特定非金融机构反洗钱管理规定。"
     scopeNote := "「制定」与「会同制定」择一 or 主导，两类制定主体按职权相对性分列不与第13、14条金融机构管理规定合并；规定内容由外部核定。"
     externalFacts := ["是否属国务院有关特定非金融机构主管部门", "是否由该主管部门制定", "是否由国务院反洗钱行政主管部门会同其制定", "是否形成特定非金融机构反洗钱管理规定"] },
   fun deptScope deptAlone jointlyWithAuthority ruleMaking => if deptScope = .established then ((deptAlone).or (jointlyWithAuthority)).and (ruleMaking) else .undetermined⟩

/-- 有关特定非金融机构主管部门监督检查履行义务情况、处理监督建议，并可根据需要请求反洗钱行政主管部门协助监督检查。 -/
@[legal_model] def art15SupervisionAndAssistance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 15) "2"
       "有关特定非金融机构主管部门监督检查特定非金融机构履行反洗钱义务的情况，处理反洗钱行政主管部门提出的反洗钱监督管理建议，履行法律和国务院规定的有关反洗钱的其他职责。有关特定非金融机构主管部门根据需要，可以请求反洗钱行政主管部门协助其监督检查。"
     methods := [.literal, .systematic]
     conclusion := "有关特定非金融机构主管部门监督检查履行义务情况、处理监督建议，并可根据需要请求反洗钱行政主管部门协助监督检查。"
     scopeNote := "「根据需要」为「可以请求协助」裁量授权的必要条失败关闭；裁量授权与监督检查羁束义务分列不互推；其他法定职责为开放兜底由外部核定。"
     externalFacts := ["是否属有关特定非金融机构主管部门", "是否监督检查特定非金融机构履行反洗钱义务的情况并处理监督管理建议", "是否存在请求协助监督检查的需要", "是否请求反洗钱行政主管部门协助其监督检查"] },
   fun deptScope supervision needAssistance requestAssistance => if deptScope = .established then (supervision).and (if needAssistance = .established then requestAssistance else .undetermined) else .undetermined⟩

/-- 国务院反洗钱行政主管部门设立反洗钱监测分析机构，开展资金监测、接收分析报告、移送分析结果并按规定报告工作。 -/
@[legal_model] def art16AnalysisCenterDuties : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 16) "1"
       "国务院反洗钱行政主管部门设立反洗钱监测分析机构。反洗钱监测分析机构开展反洗钱资金监测，负责接收、分析大额交易和可疑交易报告，移送分析结果，并按照规定向国务院反洗钱行政主管部门报告工作情况，履行国务院反洗钱行政主管部门规定的其他职责。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门设立反洗钱监测分析机构，开展资金监测、接收分析报告、移送分析结果并按规定报告工作。"
     scopeNote := "设立主体与监测分析机构职责按主体相对性分列；「国务院反洗钱行政主管部门规定的其他职责」为开放兜底由外部核定，不臆造职责内容。"
     externalFacts := ["是否属国务院反洗钱行政主管部门设立的监测分析机构", "是否开展资金监测并接收分析报告、移送分析结果、按规定报告工作情况"] },
   fun centerScope monitoringDuties => if centerScope = .established then monitoringDuties else .undetermined⟩

/-- 反洗钱监测分析机构根据依法履行职责的需要，可以要求履行反洗钱义务的机构提供与大额交易和可疑交易相关的补充信息。 -/
@[legal_model] def art16SupplementalInfoRequest : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 16) "2"
       "反洗钱监测分析机构根据依法履行职责的需要，可以要求履行反洗钱义务的机构提供与大额交易和可疑交易相关的补充信息。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱监测分析机构根据依法履行职责的需要，可以要求履行反洗钱义务的机构提供与大额交易和可疑交易相关的补充信息。"
     scopeNote := "「根据依法履行职责的需要」为裁量授权必要条失败关闭；「可以」为裁量授权非羁束义务，不与第16条第3款羁束义务互推。"
     externalFacts := ["是否根据依法履行职责的需要", "是否要求履行反洗钱义务的机构提供与大额交易和可疑交易相关的补充信息"] },
   fun dutyNeed supplementalInfoRequest => if dutyNeed = .established then supplementalInfoRequest else .undetermined⟩

/-- 反洗钱监测分析机构应当健全监测分析体系、针对性开展监测分析并按规定反馈可疑交易报告使用情况。 -/
@[legal_model] def art16MonitoringSystemDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 16) "3"
       "反洗钱监测分析机构应当健全监测分析体系，根据洗钱风险状况有针对性地开展监测分析工作，按照规定向履行反洗钱义务的机构反馈可疑交易报告使用情况，不断提高监测分析水平。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱监测分析机构应当健全监测分析体系、针对性开展监测分析并按规定反馈可疑交易报告使用情况。"
     scopeNote := "两项羁束义务合取失败关闭；「根据洗钱风险状况」「按照规定」由外部核定，不硬编码风险分级或反馈期限。"
     externalFacts := ["是否属反洗钱监测分析机构", "是否健全监测分析体系并根据洗钱风险状况有针对性开展监测分析", "是否按照规定向履行反洗钱义务的机构反馈可疑交易报告使用情况"] },
   fun centerScope systemImprovement feedback => if centerScope = .established then (systemImprovement).and (feedback) else .undetermined⟩

/-- 国务院反洗钱行政主管部门为履行反洗钱职责，可以从国家有关机关获取所必需的信息，国家有关机关应当依法提供。 -/
@[legal_model] def art17InfoAcquisition : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 17) "1"
       "国务院反洗钱行政主管部门为履行反洗钱职责，可以从国家有关机关获取所必需的信息，国家有关机关应当依法提供。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门为履行反洗钱职责，可以从国家有关机关获取所必需的信息，国家有关机关应当依法提供。"
     scopeNote := "两分量逐分量锁死：主管部门「可以获取」裁量授权与国家有关机关「应当依法提供」羁束义务分列不互推；「为履行反洗钱职责」「所必需」为共同必要条失败关闭。"
     externalFacts := ["是否为履行反洗钱职责", "是否从国家有关机关获取所必需的信息", "国家有关机关是否依法提供"] },
   fun dutyPurpose necessaryInfo provisionDuty => (if dutyPurpose = .established then necessaryInfo else .undetermined, if dutyPurpose = .established then provisionDuty else .undetermined)⟩

/-- 国务院反洗钱行政主管部门应当向国家有关机关定期通报反洗钱工作情况，并依法向相关职责机关提供所必需的反洗钱信息。 -/
@[legal_model] def art17InfoSharingDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 17) "2"
       "国务院反洗钱行政主管部门应当向国家有关机关定期通报反洗钱工作情况，依法向履行与反洗钱相关的监督管理、行政调查、监察调查、刑事诉讼等职责的国家有关机关提供所必需的反洗钱信息。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门应当向国家有关机关定期通报反洗钱工作情况，并依法向相关职责机关提供所必需的反洗钱信息。"
     scopeNote := "两项羁束义务合取失败关闭；「定期」「依法」「所必需」及四类职责机关为开放表述由外部核定，不硬编码通报周期或信息清单。"
     externalFacts := ["是否属国务院反洗钱行政主管部门", "是否向国家有关机关定期通报反洗钱工作情况", "是否依法向相关监督管理、行政调查、监察调查、刑事诉讼等职责机关提供所必需的反洗钱信息"] },
   fun authorityScope periodicReport provisionToOrgs => if authorityScope = .established then (periodicReport).and (provisionToOrgs) else .undetermined⟩

/-- 出入境人员携带现金、无记名支付凭证等超过规定金额的应按规定向海关申报；海关发现超额携带的应及时向反洗钱行政主管部门通报。 -/
@[legal_model] def art18CrossBorderDeclaration : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 18) "1"
       "出入境人员携带的现金、无记名支付凭证等超过规定金额的，应当按照规定向海关申报。"
     methods := [.literal, .systematic]
     conclusion := "出入境人员携带现金、无记名支付凭证等超过规定金额的应按规定向海关申报；海关发现超额携带的应及时向反洗钱行政主管部门通报。"
     scopeNote := "两分量逐分量锁死：出入境人员申报羁束义务与海关通报羁束义务按主体相对性分列；「超过规定金额」为共同触发必要条失败关闭，金额标准由第18条第2款授权规定不臆造具体数值。"
     externalFacts := ["出入境人员携带的现金、无记名支付凭证等是否超过规定金额", "是否按照规定向海关申报", "海关是否发现个人出入境携带现金、无记名支付凭证等超过规定金额", "是否及时向反洗钱行政主管部门通报"] },
   fun exceedsThreshold declaration customsFinding notification => (if exceedsThreshold = .established then declaration else .undetermined, if customsFinding = .established then notification else .undetermined)⟩

/-- 申报范围、金额标准以及通报机制等，由国务院反洗钱行政主管部门、国务院外汇管理部门按照职责分工会同海关总署规定。 -/
@[legal_model] def art18DelegatedStandards : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 18) "2"
       "前款规定的申报范围、金额标准以及通报机制等，由国务院反洗钱行政主管部门、国务院外汇管理部门按照职责分工会同海关总署规定。"
     methods := [.literal, .systematic]
     conclusion := "申报范围、金额标准以及通报机制等，由国务院反洗钱行政主管部门、国务院外汇管理部门按照职责分工会同海关总署规定。"
     scopeNote := "授权转致条款作恒等映射，只认定「由所列部门按照职责分工会同规定」这一授权事实；申报范围、金额标准与通报机制具体内容由外部核定，本模块不臆造数值或清单。"
     externalFacts := ["是否属所列部门按照职责分工会同海关总署规定事项", "是否就申报范围、金额标准以及通报机制等作出规定"] },
   fun delegationScope standardsSetting => if delegationScope = .established then standardsSetting else .undetermined⟩

/-- 国务院反洗钱行政主管部门会同有关部门建立受益所有人信息管理制度；法人、非法人组织应保存并及时更新、如实提交受益所有人信息。 -/
@[legal_model] def art19BOISystemAndDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 19) "1"
       "国务院反洗钱行政主管部门会同国务院有关部门建立法人、非法人组织受益所有人信息管理制度。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门会同有关部门建立受益所有人信息管理制度；法人、非法人组织应保存并及时更新、如实提交受益所有人信息。"
     scopeNote := "两分量逐分量锁死：制度建立职权与法人、非法人组织信息义务按主体相对性分列；「及时」「如实」「按照规定」由外部核定，不硬编码更新期限。"
     externalFacts := ["是否属国务院反洗钱行政主管部门会同国务院有关部门", "是否建立法人、非法人组织受益所有人信息管理制度", "是否属法人、非法人组织", "是否保存并及时更新、按照规定向登记机关如实提交并及时更新受益所有人信息"] },
   fun authorityScope systemEstablishment entityScope entityDuty => (if authorityScope = .established then systemEstablishment else .undetermined, if entityScope = .established then entityDuty else .undetermined)⟩

/-- 反洗钱行政主管部门、国家有关机关为履行职责需要，可以依法使用受益所有人信息。 -/
@[legal_model] def art19BOIAuthorizedUse : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 19) "3"
       "反洗钱行政主管部门、国家有关机关为履行职责需要，可以依法使用受益所有人信息。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱行政主管部门、国家有关机关为履行职责需要，可以依法使用受益所有人信息。"
     scopeNote := "「为履行职责需要」为「可以依法使用」裁量授权必要条失败关闭；裁量授权与第19条第3款查询核对反馈义务、信息安全义务分列不互推。"
     externalFacts := ["是否为履行职责需要", "是否依法使用受益所有人信息"] },
   fun dutyNeed lawfulUse => if dutyNeed = .established then lawfulUse else .undetermined⟩

/-- 金融机构和特定非金融机构履行反洗钱义务时依法查询核对受益所有人信息，发现错误、不一致或者不完整的应按规定反馈，并依法保护信息安全。 -/
@[legal_model] def art19BOIQueryAndFeedback : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 19) "3"
       "金融机构和特定非金融机构在履行反洗钱义务时依法查询核对受益所有人信息；发现受益所有人信息错误、不一致或者不完整的，应当按照规定进行反馈。"
     methods := [.literal, .systematic]
     conclusion := "金融机构和特定非金融机构履行反洗钱义务时依法查询核对受益所有人信息，发现错误、不一致或者不完整的应按规定反馈，并依法保护信息安全。"
     scopeNote := "查询核对、反馈与信息安全三项羁束义务合取失败关闭；「发现受益所有人信息错误、不一致或者不完整」为反馈义务的必要条，三项情形择一由外部核定；信息安全为独立羁束义务不与其他义务互推。"
     externalFacts := ["是否在履行反洗钱义务时", "是否依法查询核对受益所有人信息", "是否发现受益所有人信息错误、不一致或者不完整", "是否按照规定进行反馈", "使用受益所有人信息是否依法保护信息安全"] },
   fun obligationPerformance queryCheck errorFound feedback infoSecurity => if obligationPerformance = .established then (queryCheck).and ((if errorFound = .established then feedback else .undetermined).and (infoSecurity)) else .undetermined⟩

/-- 发现涉嫌洗钱以及相关违法犯罪交易活动的，应移送线索和证据材料；接受移送的机关应按规定反馈处理结果。 -/
@[legal_model] def art20ReferralAndFeedback : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 20) "1"
       "反洗钱行政主管部门和其他依法负有反洗钱监督管理职责的部门发现涉嫌洗钱以及相关违法犯罪的交易活动，应当将线索和相关证据材料移送有管辖权的机关处理。"
     methods := [.literal, .systematic]
     conclusion := "发现涉嫌洗钱以及相关违法犯罪交易活动的，应移送线索和证据材料；接受移送的机关应按规定反馈处理结果。"
     scopeNote := "两分量逐分量锁死：移送羁束义务与反馈羁束义务按主体相对性分列；「发现涉嫌洗钱以及相关违法犯罪的交易活动」为第一分量必要条失败关闭，「按照有关规定」由外部核定。"
     externalFacts := ["是否发现涉嫌洗钱以及相关违法犯罪的交易活动", "是否将线索和相关证据材料移送有管辖权的机关处理", "是否属接受移送的机关", "是否按照有关规定反馈处理结果"] },
   fun suspectedTransaction referral receivingOrg feedback => (if suspectedTransaction = .established then referral else .undetermined, if receivingOrg = .established then feedback else .undetermined)⟩

/-- 反洗钱行政主管部门为依法履行监督管理职责，可要求金融机构报送义务履行情况、实施风险监测评估；必要时可按规定约谈相关人员。 -/
@[legal_model] def art21SupervisionMeasures : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 21) "1"
       "反洗钱行政主管部门为依法履行监督管理职责，可以要求金融机构报送履行反洗钱义务情况，对金融机构实施风险监测、评估，并就金融机构执行本法以及相关管理规定的情况进行评价。必要时可以按照规定约谈金融机构的董事、监事、高级管理人员以及反洗钱工作直接负责人，要求其就有关事项说明情况；对金融机构履行反洗钱义务存在的问题进行提示。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱行政主管部门为依法履行监督管理职责，可要求金融机构报送义务履行情况、实施风险监测评估；必要时可按规定约谈相关人员。"
     scopeNote := "「为依法履行监督管理职责」为总必要条；「必要时」为约谈裁量授权的必要条失败关闭；要求报送、风险监测评估与约谈均为「可以」裁量授权，不与第22条监督检查措施合并。"
     externalFacts := ["是否为依法履行监督管理职责", "是否要求金融机构报送履行反洗钱义务情况", "是否对金融机构实施风险监测、评估并就执行情况进行评价", "是否必要时", "是否按照规定约谈金融机构董事、监事、高级管理人员以及反洗钱工作直接负责人"] },
   fun dutyPurpose reporting riskAssessment necessity interview => if dutyPurpose = .established then (reporting).and ((riskAssessment).and (if necessity = .established then interview else .undetermined)) else .undetermined⟩

/-- 反洗钱行政主管部门进行监督检查时，可以采取进入检查、询问、查阅复制封存、检查信息系统调取保存数据等四类措施。 -/
@[legal_model] def art22InspectionMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 22) "1"
       "反洗钱行政主管部门进行监督检查时，可以采取下列措施：（一）进入金融机构进行检查；（二）询问金融机构的工作人员，要求其对有关被检查事项作出说明；（三）查阅、复制金融机构与被检查事项有关的文件、资料，对可能被转移、隐匿或者毁损的文件、资料予以封存；（四）检查金融机构的计算机网络与信息系统，调取、保存金融机构的计算机网络与信息系统中的有关数据、信息。"
     methods := [.literal, .systematic]
     conclusion := "反洗钱行政主管部门进行监督检查时，可以采取进入检查、询问、查阅复制封存、检查信息系统调取保存数据等四类措施。"
     scopeNote := "「可以采取」为裁量授权；四项措施择一 or 主导由外部事实核定，镜像仅存引导句记录不作封闭必选合取；与第22条第2款批准程序、拒绝权分列。"
     externalFacts := ["是否属反洗钱行政主管部门进行监督检查", "是否采取第22条第1款所列四项措施之一"] },
   fun inspectionScope oneOfFourMeasures => if inspectionScope = .established then oneOfFourMeasures else .undetermined⟩

/-- 进行第22条第1款监督检查，应经负责人批准、检查人员不得少于二人并出示执法证件和检查通知书。 -/
@[legal_model] def art22InspectionProcedure : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 22) "2"
       "进行前款规定的监督检查，应当经国务院反洗钱行政主管部门或者其设区的市级以上派出机构负责人批准。检查人员不得少于二人，并应当出示执法证件和检查通知书；检查人员少于二人或者未出示执法证件和检查通知书的，金融机构有权拒绝接受检查。"
     methods := [.literal, .systematic]
     conclusion := "进行第22条第1款监督检查，应经负责人批准、检查人员不得少于二人并出示执法证件和检查通知书。"
     scopeNote := "批准、人数门槛与证件通知书三项羁束义务合取失败关闭；「设区的市级以上派出机构负责人批准」层级由外部核定，不硬编码机关名录；程序义务与第1款裁量授权分列。"
     externalFacts := ["是否进行第22条第1款规定的监督检查", "是否经国务院反洗钱行政主管部门或者其设区的市级以上派出机构负责人批准", "检查人员是否不少于二人", "是否出示执法证件和检查通知书"] },
   fun inspection approval twoOfficers credentialsNotice => if inspection = .established then ((approval).and (twoOfficers)).and (credentialsNotice) else .undetermined⟩

/-- 检查人员少于二人或者未出示执法证件和检查通知书的，金融机构有权拒绝接受检查。 -/
@[legal_model] def art22RefusalRight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 22) "2"
       "检查人员少于二人或者未出示执法证件和检查通知书的，金融机构有权拒绝接受检查。"
     methods := [.literal, .systematic]
     conclusion := "检查人员少于二人或者未出示执法证件和检查通知书的，金融机构有权拒绝接受检查。"
     scopeNote := "两类程序瑕疵「或者」择一 or 主导触发拒绝权，拒绝权为权利性规范恒等映射不推导为必须拒绝的义务；「少于二人」「未出示」由外部核定。"
     externalFacts := ["检查人员是否少于二人", "是否未出示执法证件和检查通知书", "金融机构是否拒绝接受检查"] },
   fun understaffed noCredentials refusalRight => if (understaffed).or (noCredentials) = .established then refusalRight else .undetermined⟩

/-- 对存在严重洗钱风险的国家或者地区，可在征求国家有关机关意见并经国务院批准后列为洗钱高风险国家或者地区并采取相应措施。 -/
@[legal_model] def art24HighRiskJurisdiction : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 24) "1"
       "对存在严重洗钱风险的国家或者地区，国务院反洗钱行政主管部门可以在征求国家有关机关意见的基础上，经国务院批准，将其列为洗钱高风险国家或者地区，并采取相应措施。"
     methods := [.literal, .systematic]
     conclusion := "对存在严重洗钱风险的国家或者地区，可在征求国家有关机关意见并经国务院批准后列为洗钱高风险国家或者地区并采取相应措施。"
     scopeNote := "「可以」为裁量授权；「存在严重洗钱风险」「征求国家有关机关意见」「经国务院批准」为三重必要条合取失败关闭；「采取相应措施」内容由外部核定不臆造清单。"
     externalFacts := ["是否属存在严重洗钱风险的国家或者地区", "是否在征求国家有关机关意见的基础上", "是否经国务院批准", "是否将其列为洗钱高风险国家或者地区", "是否采取相应措施"] },
   fun severeRisk consultation stateCouncilApproval designation measures => if severeRisk = .established then (consultation).and ((stateCouncilApproval).and ((designation).and (measures))) else .undetermined⟩

/-- 提供反洗钱咨询、技术、专业能力评价等服务的机构及其工作人员应勤勉尽责提供服务，并依法妥善处理数据信息确保安全。 -/
@[legal_model] def art26ServiceProviderDuties : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 26) "1"
       "提供反洗钱咨询、技术、专业能力评价等服务的机构及其工作人员，应当勤勉尽责、恪尽职守地提供服务；"
     methods := [.literal, .systematic]
     conclusion := "提供反洗钱咨询、技术、专业能力评价等服务的机构及其工作人员应勤勉尽责提供服务，并依法妥善处理数据信息确保安全。"
     scopeNote := "两项羁束义务合取失败关闭；「勤勉尽责、恪尽职守」「依法妥善处理」为开放标准由外部核定，不臆造注意义务清单或技术措施。"
     externalFacts := ["是否属提供反洗钱咨询、技术、专业能力评价等服务的机构及其工作人员", "是否勤勉尽责、恪尽职守地提供服务", "对于因提供服务获得的数据、信息是否依法妥善处理确保数据、信息安全"] },
   fun serviceScope diligence dataSecurity => if serviceScope = .established then (diligence).and (dataSecurity) else .undetermined⟩

/-- 国务院反洗钱行政主管部门应当加强对反洗钱有关服务机构服务工作的指导。 -/
@[legal_model] def art26AuthorityGuidance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_039", "2025-01-01"⟩ (.ordinary 26) "2"
       "国务院反洗钱行政主管部门应当加强对上述机构开展反洗钱有关服务工作的指导。"
     methods := [.literal, .systematic]
     conclusion := "国务院反洗钱行政主管部门应当加强对反洗钱有关服务机构服务工作的指导。"
     scopeNote := "羁束义务恒等映射；与第26条第1款服务机构自身义务按主体相对性分列不互推，「加强指导」程度由外部核定。"
     externalFacts := ["是否属国务院反洗钱行政主管部门", "是否加强对上述机构开展反洗钱有关服务工作的指导"] },
   fun authorityScope guidance => if authorityScope = .established then guidance else .undetermined⟩

theorem art5_supervisory_division_states :
    (art5SupervisoryDivision.expected .established .established .established .established).1 = .established ∧ (art5SupervisoryDivision.expected .established .established .established .established).2 = .established ∧
    (art5SupervisoryDivision.expected .established .negated .established .established).1 = .negated ∧ (art5SupervisoryDivision.expected .established .negated .established .established).2 = .established ∧
    (art5SupervisoryDivision.expected .established .undetermined .established .established).1 = .undetermined ∧ (art5SupervisoryDivision.expected .established .undetermined .established .established).2 = .established ∧
    (art5SupervisoryDivision.expected .established .established .established .undetermined).1 = .established ∧ (art5SupervisoryDivision.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art5_supervisory_division_components_distinct :
    (art5SupervisoryDivision.expected .established .established .established .negated).1 = .established ∧ (art5SupervisoryDivision.expected .established .established .established .negated).2 = .negated := by decide

theorem art5_supervisory_division_gate_undetermined_witness :
    (art5SupervisoryDivision.expected .undetermined .established .established .established).1 = .undetermined ∧ (art5SupervisoryDivision.expected .undetermined .established .established .established).2 = .established ∧
    (art5SupervisoryDivision.expected .established .established .undetermined .established).1 = .established ∧ (art5SupervisoryDivision.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art5_supervisory_division_provision_article : art5SupervisoryDivision.provision.article = .ordinary 5 := by decide

theorem art5_cooperation_duty_states :
    art5CooperationDuty.expected .established .established = .established ∧
    art5CooperationDuty.expected .established .negated = .negated ∧
    art5CooperationDuty.expected .established .undetermined = .undetermined := by decide

theorem art5_cooperation_duty_established_iff (cooperationScope : FactStatus) (cooperation : FactStatus) :
    art5CooperationDuty.expected cooperationScope cooperation = .established ↔ (cooperationScope = .established ∧ cooperation = .established) := by
  cases cooperationScope <;> cases cooperation <;> decide

theorem art5_cooperation_duty_negated_iff (cooperationScope : FactStatus) (cooperation : FactStatus) :
    art5CooperationDuty.expected cooperationScope cooperation = .negated ↔ (cooperationScope = .established ∧ cooperation = .negated) := by
  cases cooperationScope <;> cases cooperation <;> decide

theorem art5_cooperation_duty_gate_undetermined_witness :
    art5CooperationDuty.expected .undetermined .established = .undetermined := by decide

theorem art5_cooperation_duty_provision_article : art5CooperationDuty.provision.article = .ordinary 5 := by decide

theorem art6_obligation_subjects_states :
    art6ObligationSubjects.expected .established .established .established = .established ∧
    art6ObligationSubjects.expected .established .established .negated = .negated ∧
    art6ObligationSubjects.expected .established .established .undetermined = .undetermined := by decide

theorem art6_obligation_subjects_established_iff (domesticScope : FactStatus) (internalSystem : FactStatus) (obligationsBundle : FactStatus) :
    art6ObligationSubjects.expected domesticScope internalSystem obligationsBundle = .established ↔ (domesticScope = .established ∧ (internalSystem = .established ∧ obligationsBundle = .established)) := by
  cases domesticScope <;> cases internalSystem <;> cases obligationsBundle <;> decide

theorem art6_obligation_subjects_negated_iff (domesticScope : FactStatus) (internalSystem : FactStatus) (obligationsBundle : FactStatus) :
    art6ObligationSubjects.expected domesticScope internalSystem obligationsBundle = .negated ↔ (domesticScope = .established ∧ (internalSystem = .negated ∨ obligationsBundle = .negated)) := by
  cases domesticScope <;> cases internalSystem <;> cases obligationsBundle <;> decide

theorem art6_obligation_subjects_gate_undetermined_witness :
    art6ObligationSubjects.expected .undetermined .established .established = .undetermined := by decide

theorem art6_obligation_subjects_provision_article : art6ObligationSubjects.provision.article = .ordinary 6 := by decide

theorem art7_information_confidentiality_states :
    art7InformationConfidentiality.expected .established .established = .established ∧
    art7InformationConfidentiality.expected .established .negated = .negated ∧
    art7InformationConfidentiality.expected .established .undetermined = .undetermined := by decide

theorem art7_information_confidentiality_established_iff (infoScope : FactStatus) (confidentiality : FactStatus) :
    art7InformationConfidentiality.expected infoScope confidentiality = .established ↔ (infoScope = .established ∧ confidentiality = .established) := by
  cases infoScope <;> cases confidentiality <;> decide

theorem art7_information_confidentiality_negated_iff (infoScope : FactStatus) (confidentiality : FactStatus) :
    art7InformationConfidentiality.expected infoScope confidentiality = .negated ↔ (infoScope = .established ∧ confidentiality = .negated) := by
  cases infoScope <;> cases confidentiality <;> decide

theorem art7_information_confidentiality_gate_undetermined_witness :
    art7InformationConfidentiality.expected .undetermined .established = .undetermined := by decide

theorem art7_information_confidentiality_provision_article : art7InformationConfidentiality.provision.article = .ordinary 7 := by decide

theorem art7_disclosure_prohibition_states :
    art7DisclosureProhibition.expected .established .established = .established ∧
    art7DisclosureProhibition.expected .established .negated = .negated ∧
    art7DisclosureProhibition.expected .established .undetermined = .undetermined := by decide

theorem art7_disclosure_prohibition_established_iff (infoScope : FactStatus) (provisionWithoutLegalBasis : FactStatus) :
    art7DisclosureProhibition.expected infoScope provisionWithoutLegalBasis = .established ↔ (infoScope = .established ∧ provisionWithoutLegalBasis = .established) := by
  cases infoScope <;> cases provisionWithoutLegalBasis <;> decide

theorem art7_disclosure_prohibition_negated_iff (infoScope : FactStatus) (provisionWithoutLegalBasis : FactStatus) :
    art7DisclosureProhibition.expected infoScope provisionWithoutLegalBasis = .negated ↔ (infoScope = .established ∧ provisionWithoutLegalBasis = .negated) := by
  cases infoScope <;> cases provisionWithoutLegalBasis <;> decide

theorem art7_disclosure_prohibition_gate_undetermined_witness :
    art7DisclosureProhibition.expected .undetermined .established = .undetermined := by decide

theorem art7_disclosure_prohibition_provision_article : art7DisclosureProhibition.provision.article = .ordinary 7 := by decide

theorem art7_use_limitation_admin_states :
    art7UseLimitationAdmin.expected .established .established = .established ∧
    art7UseLimitationAdmin.expected .established .negated = .negated ∧
    art7UseLimitationAdmin.expected .established .undetermined = .undetermined := by decide

theorem art7_use_limitation_admin_established_iff (adminScope : FactStatus) (adminUseOnly : FactStatus) :
    art7UseLimitationAdmin.expected adminScope adminUseOnly = .established ↔ (adminScope = .established ∧ adminUseOnly = .established) := by
  cases adminScope <;> cases adminUseOnly <;> decide

theorem art7_use_limitation_admin_negated_iff (adminScope : FactStatus) (adminUseOnly : FactStatus) :
    art7UseLimitationAdmin.expected adminScope adminUseOnly = .negated ↔ (adminScope = .established ∧ adminUseOnly = .negated) := by
  cases adminScope <;> cases adminUseOnly <;> decide

theorem art7_use_limitation_admin_gate_undetermined_witness :
    art7UseLimitationAdmin.expected .undetermined .established = .undetermined := by decide

theorem art7_use_limitation_admin_provision_article : art7UseLimitationAdmin.provision.article = .ordinary 7 := by decide

theorem art7_use_limitation_judicial_states :
    art7UseLimitationJudicial.expected .established .established = .established ∧
    art7UseLimitationJudicial.expected .established .negated = .negated ∧
    art7UseLimitationJudicial.expected .established .undetermined = .undetermined := by decide

theorem art7_use_limitation_judicial_established_iff (judicialScope : FactStatus) (criminalUseOnly : FactStatus) :
    art7UseLimitationJudicial.expected judicialScope criminalUseOnly = .established ↔ (judicialScope = .established ∧ criminalUseOnly = .established) := by
  cases judicialScope <;> cases criminalUseOnly <;> decide

theorem art7_use_limitation_judicial_negated_iff (judicialScope : FactStatus) (criminalUseOnly : FactStatus) :
    art7UseLimitationJudicial.expected judicialScope criminalUseOnly = .negated ↔ (judicialScope = .established ∧ criminalUseOnly = .negated) := by
  cases judicialScope <;> cases criminalUseOnly <;> decide

theorem art7_use_limitation_judicial_gate_undetermined_witness :
    art7UseLimitationJudicial.expected .undetermined .established = .undetermined := by decide

theorem art7_use_limitation_judicial_provision_article : art7UseLimitationJudicial.provision.article = .ordinary 7 := by decide

theorem art7_state_org_protection_states :
    art7StateOrgProtection.expected .established .established = .established ∧
    art7StateOrgProtection.expected .established .negated = .negated ∧
    art7StateOrgProtection.expected .established .undetermined = .undetermined := by decide

theorem art7_state_org_protection_established_iff (stateOrgScope : FactStatus) (protectionDuty : FactStatus) :
    art7StateOrgProtection.expected stateOrgScope protectionDuty = .established ↔ (stateOrgScope = .established ∧ protectionDuty = .established) := by
  cases stateOrgScope <;> cases protectionDuty <;> decide

theorem art7_state_org_protection_negated_iff (stateOrgScope : FactStatus) (protectionDuty : FactStatus) :
    art7StateOrgProtection.expected stateOrgScope protectionDuty = .negated ↔ (stateOrgScope = .established ∧ protectionDuty = .negated) := by
  cases stateOrgScope <;> cases protectionDuty <;> decide

theorem art7_state_org_protection_gate_undetermined_witness :
    art7StateOrgProtection.expected .undetermined .established = .undetermined := by decide

theorem art7_state_org_protection_provision_article : art7StateOrgProtection.provision.article = .ordinary 7 := by decide

theorem art10_prohibition_and_cooperation_states :
    (art10ProhibitionAndCooperation.expected .established .established .established .established).1 = .established ∧ (art10ProhibitionAndCooperation.expected .established .established .established .established).2 = .established ∧
    (art10ProhibitionAndCooperation.expected .established .negated .negated .established).1 = .negated ∧ (art10ProhibitionAndCooperation.expected .established .negated .negated .established).2 = .established ∧
    (art10ProhibitionAndCooperation.expected .established .negated .undetermined .established).1 = .undetermined ∧ (art10ProhibitionAndCooperation.expected .established .negated .undetermined .established).2 = .established ∧
    (art10ProhibitionAndCooperation.expected .established .established .established .undetermined).1 = .established ∧ (art10ProhibitionAndCooperation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art10_prohibition_and_cooperation_components_distinct :
    (art10ProhibitionAndCooperation.expected .established .established .established .negated).1 = .established ∧ (art10ProhibitionAndCooperation.expected .established .established .established .negated).2 = .negated := by decide

theorem art10_prohibition_and_cooperation_gate_undetermined_witness :
    (art10ProhibitionAndCooperation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art10ProhibitionAndCooperation.expected .undetermined .established .established .established).2 = .undetermined := by decide

theorem art10_prohibition_and_cooperation_provision_article : art10ProhibitionAndCooperation.provision.article = .ordinary 10 := by decide

theorem art11_reporting_right_states :
    art11ReportingRight.expected .established .established = .established ∧
    art11ReportingRight.expected .established .negated = .negated ∧
    art11ReportingRight.expected .established .undetermined = .undetermined := by decide

theorem art11_reporting_right_established_iff (discovery : FactStatus) (reportRight : FactStatus) :
    art11ReportingRight.expected discovery reportRight = .established ↔ (discovery = .established ∧ reportRight = .established) := by
  cases discovery <;> cases reportRight <;> decide

theorem art11_reporting_right_negated_iff (discovery : FactStatus) (reportRight : FactStatus) :
    art11ReportingRight.expected discovery reportRight = .negated ↔ (discovery = .established ∧ reportRight = .negated) := by
  cases discovery <;> cases reportRight <;> decide

theorem art11_reporting_right_gate_undetermined_witness :
    art11ReportingRight.expected .undetermined .established = .undetermined := by decide

theorem art11_reporting_right_provision_article : art11ReportingRight.provision.article = .ordinary 11 := by decide

theorem art11_reporter_confidentiality_states :
    art11ReporterConfidentiality.expected .established .established = .established ∧
    art11ReporterConfidentiality.expected .established .negated = .negated ∧
    art11ReporterConfidentiality.expected .established .undetermined = .undetermined := by decide

theorem art11_reporter_confidentiality_established_iff (acceptedReport : FactStatus) (confidentiality : FactStatus) :
    art11ReporterConfidentiality.expected acceptedReport confidentiality = .established ↔ (acceptedReport = .established ∧ confidentiality = .established) := by
  cases acceptedReport <;> cases confidentiality <;> decide

theorem art11_reporter_confidentiality_negated_iff (acceptedReport : FactStatus) (confidentiality : FactStatus) :
    art11ReporterConfidentiality.expected acceptedReport confidentiality = .negated ↔ (acceptedReport = .established ∧ confidentiality = .negated) := by
  cases acceptedReport <;> cases confidentiality <;> decide

theorem art11_reporter_confidentiality_gate_undetermined_witness :
    art11ReporterConfidentiality.expected .undetermined .established = .undetermined := by decide

theorem art11_reporter_confidentiality_provision_article : art11ReporterConfidentiality.provision.article = .ordinary 11 := by decide

theorem art12_extraterritorial_application_states :
    art12ExtraterritorialApplication.expected .established .established .established .established .established = .established ∧
    art12ExtraterritorialApplication.expected .established .established .established .established .negated = .negated ∧
    art12ExtraterritorialApplication.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art12_extraterritorial_application_gate_undetermined_witness :
    art12ExtraterritorialApplication.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art12_extraterritorial_application_provision_article : art12ExtraterritorialApplication.provision.article = .ordinary 12 := by decide

theorem art13_authority_functions_states :
    art13AuthorityFunctions.expected .established .established = .established ∧
    art13AuthorityFunctions.expected .established .negated = .negated ∧
    art13AuthorityFunctions.expected .established .undetermined = .undetermined := by decide

theorem art13_authority_functions_established_iff (authorityScope : FactStatus) (functionsBundle : FactStatus) :
    art13AuthorityFunctions.expected authorityScope functionsBundle = .established ↔ (authorityScope = .established ∧ functionsBundle = .established) := by
  cases authorityScope <;> cases functionsBundle <;> decide

theorem art13_authority_functions_negated_iff (authorityScope : FactStatus) (functionsBundle : FactStatus) :
    art13AuthorityFunctions.expected authorityScope functionsBundle = .negated ↔ (authorityScope = .established ∧ functionsBundle = .negated) := by
  cases authorityScope <;> cases functionsBundle <;> decide

theorem art13_authority_functions_gate_undetermined_witness :
    art13AuthorityFunctions.expected .undetermined .established = .undetermined := by decide

theorem art13_authority_functions_provision_article : art13AuthorityFunctions.provision.article = .ordinary 13 := by decide

theorem art13_branch_authorization_states :
    art13BranchAuthorization.expected .established .established = .established ∧
    art13BranchAuthorization.expected .established .negated = .negated ∧
    art13BranchAuthorization.expected .established .undetermined = .undetermined := by decide

theorem art13_branch_authorization_established_iff (authorization : FactStatus) (supervision : FactStatus) :
    art13BranchAuthorization.expected authorization supervision = .established ↔ (authorization = .established ∧ supervision = .established) := by
  cases authorization <;> cases supervision <;> decide

theorem art13_branch_authorization_negated_iff (authorization : FactStatus) (supervision : FactStatus) :
    art13BranchAuthorization.expected authorization supervision = .negated ↔ (authorization = .established ∧ supervision = .negated) := by
  cases authorization <;> cases supervision <;> decide

theorem art13_branch_authorization_gate_undetermined_witness :
    art13BranchAuthorization.expected .undetermined .established = .undetermined := by decide

theorem art13_branch_authorization_provision_article : art13BranchAuthorization.provision.article = .ordinary 13 := by decide

theorem art14_financial_dept_functions_states :
    art14FinancialDeptFunctions.expected .established .established = .established ∧
    art14FinancialDeptFunctions.expected .established .negated = .negated ∧
    art14FinancialDeptFunctions.expected .established .undetermined = .undetermined := by decide

theorem art14_financial_dept_functions_established_iff (deptScope : FactStatus) (ruleMaking : FactStatus) :
    art14FinancialDeptFunctions.expected deptScope ruleMaking = .established ↔ (deptScope = .established ∧ ruleMaking = .established) := by
  cases deptScope <;> cases ruleMaking <;> decide

theorem art14_financial_dept_functions_negated_iff (deptScope : FactStatus) (ruleMaking : FactStatus) :
    art14FinancialDeptFunctions.expected deptScope ruleMaking = .negated ↔ (deptScope = .established ∧ ruleMaking = .negated) := by
  cases deptScope <;> cases ruleMaking <;> decide

theorem art14_financial_dept_functions_gate_undetermined_witness :
    art14FinancialDeptFunctions.expected .undetermined .established = .undetermined := by decide

theorem art14_financial_dept_functions_provision_article : art14FinancialDeptFunctions.provision.article = .ordinary 14 := by decide

theorem art14_market_entry_and_referral_states :
    (art14MarketEntryAndReferral.expected .established .established .established .established .established).1 = .established ∧ (art14MarketEntryAndReferral.expected .established .established .established .established .established).2 = .established ∧
    (art14MarketEntryAndReferral.expected .established .negated .established .established .established).1 = .negated ∧ (art14MarketEntryAndReferral.expected .established .negated .established .established .established).2 = .established ∧
    (art14MarketEntryAndReferral.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art14MarketEntryAndReferral.expected .established .undetermined .established .established .established).2 = .established ∧
    (art14MarketEntryAndReferral.expected .established .established .established .established .undetermined).1 = .established ∧ (art14MarketEntryAndReferral.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art14_market_entry_and_referral_components_distinct :
    (art14MarketEntryAndReferral.expected .established .established .established .established .negated).1 = .established ∧ (art14MarketEntryAndReferral.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art14_market_entry_and_referral_gate_undetermined_witness :
    (art14MarketEntryAndReferral.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art14MarketEntryAndReferral.expected .undetermined .established .established .established .established).2 = .established ∧
    (art14MarketEntryAndReferral.expected .established .established .undetermined .established .established).1 = .established ∧ (art14MarketEntryAndReferral.expected .established .established .undetermined .established .established).2 = .undetermined := by decide

theorem art14_market_entry_and_referral_provision_article : art14MarketEntryAndReferral.provision.article = .ordinary 14 := by decide

theorem art15_specific_non_financial_rules_states :
    art15SpecificNonFinancialRules.expected .established .established .established .established = .established ∧
    art15SpecificNonFinancialRules.expected .established .established .established .negated = .negated ∧
    art15SpecificNonFinancialRules.expected .established .established .established .undetermined = .undetermined := by decide

theorem art15_specific_non_financial_rules_established_iff (deptScope : FactStatus) (deptAlone : FactStatus) (jointlyWithAuthority : FactStatus) (ruleMaking : FactStatus) :
    art15SpecificNonFinancialRules.expected deptScope deptAlone jointlyWithAuthority ruleMaking = .established ↔ (deptScope = .established ∧ ((deptAlone = .established ∨ jointlyWithAuthority = .established) ∧ ruleMaking = .established)) := by
  cases deptScope <;> cases deptAlone <;> cases jointlyWithAuthority <;> cases ruleMaking <;> decide

theorem art15_specific_non_financial_rules_gate_undetermined_witness :
    art15SpecificNonFinancialRules.expected .undetermined .established .established .established = .undetermined := by decide

theorem art15_specific_non_financial_rules_provision_article : art15SpecificNonFinancialRules.provision.article = .ordinary 15 := by decide

theorem art15_supervision_and_assistance_states :
    art15SupervisionAndAssistance.expected .established .established .established .established = .established ∧
    art15SupervisionAndAssistance.expected .established .established .established .negated = .negated ∧
    art15SupervisionAndAssistance.expected .established .established .established .undetermined = .undetermined := by decide

theorem art15_supervision_and_assistance_established_iff (deptScope : FactStatus) (supervision : FactStatus) (needAssistance : FactStatus) (requestAssistance : FactStatus) :
    art15SupervisionAndAssistance.expected deptScope supervision needAssistance requestAssistance = .established ↔ (deptScope = .established ∧ (supervision = .established ∧ (needAssistance = .established ∧ requestAssistance = .established))) := by
  cases deptScope <;> cases supervision <;> cases needAssistance <;> cases requestAssistance <;> decide

theorem art15_supervision_and_assistance_gate_undetermined_witness :
    art15SupervisionAndAssistance.expected .undetermined .established .established .established = .undetermined ∧
    art15SupervisionAndAssistance.expected .established .established .undetermined .established = .undetermined := by decide

theorem art15_supervision_and_assistance_provision_article : art15SupervisionAndAssistance.provision.article = .ordinary 15 := by decide

theorem art16_analysis_center_duties_states :
    art16AnalysisCenterDuties.expected .established .established = .established ∧
    art16AnalysisCenterDuties.expected .established .negated = .negated ∧
    art16AnalysisCenterDuties.expected .established .undetermined = .undetermined := by decide

theorem art16_analysis_center_duties_established_iff (centerScope : FactStatus) (monitoringDuties : FactStatus) :
    art16AnalysisCenterDuties.expected centerScope monitoringDuties = .established ↔ (centerScope = .established ∧ monitoringDuties = .established) := by
  cases centerScope <;> cases monitoringDuties <;> decide

theorem art16_analysis_center_duties_negated_iff (centerScope : FactStatus) (monitoringDuties : FactStatus) :
    art16AnalysisCenterDuties.expected centerScope monitoringDuties = .negated ↔ (centerScope = .established ∧ monitoringDuties = .negated) := by
  cases centerScope <;> cases monitoringDuties <;> decide

theorem art16_analysis_center_duties_gate_undetermined_witness :
    art16AnalysisCenterDuties.expected .undetermined .established = .undetermined := by decide

theorem art16_analysis_center_duties_provision_article : art16AnalysisCenterDuties.provision.article = .ordinary 16 := by decide

theorem art16_supplemental_info_request_states :
    art16SupplementalInfoRequest.expected .established .established = .established ∧
    art16SupplementalInfoRequest.expected .established .negated = .negated ∧
    art16SupplementalInfoRequest.expected .established .undetermined = .undetermined := by decide

theorem art16_supplemental_info_request_established_iff (dutyNeed : FactStatus) (supplementalInfoRequest : FactStatus) :
    art16SupplementalInfoRequest.expected dutyNeed supplementalInfoRequest = .established ↔ (dutyNeed = .established ∧ supplementalInfoRequest = .established) := by
  cases dutyNeed <;> cases supplementalInfoRequest <;> decide

theorem art16_supplemental_info_request_negated_iff (dutyNeed : FactStatus) (supplementalInfoRequest : FactStatus) :
    art16SupplementalInfoRequest.expected dutyNeed supplementalInfoRequest = .negated ↔ (dutyNeed = .established ∧ supplementalInfoRequest = .negated) := by
  cases dutyNeed <;> cases supplementalInfoRequest <;> decide

theorem art16_supplemental_info_request_gate_undetermined_witness :
    art16SupplementalInfoRequest.expected .undetermined .established = .undetermined := by decide

theorem art16_supplemental_info_request_provision_article : art16SupplementalInfoRequest.provision.article = .ordinary 16 := by decide

theorem art16_monitoring_system_duty_states :
    art16MonitoringSystemDuty.expected .established .established .established = .established ∧
    art16MonitoringSystemDuty.expected .established .established .negated = .negated ∧
    art16MonitoringSystemDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art16_monitoring_system_duty_established_iff (centerScope : FactStatus) (systemImprovement : FactStatus) (feedback : FactStatus) :
    art16MonitoringSystemDuty.expected centerScope systemImprovement feedback = .established ↔ (centerScope = .established ∧ (systemImprovement = .established ∧ feedback = .established)) := by
  cases centerScope <;> cases systemImprovement <;> cases feedback <;> decide

theorem art16_monitoring_system_duty_negated_iff (centerScope : FactStatus) (systemImprovement : FactStatus) (feedback : FactStatus) :
    art16MonitoringSystemDuty.expected centerScope systemImprovement feedback = .negated ↔ (centerScope = .established ∧ (systemImprovement = .negated ∨ feedback = .negated)) := by
  cases centerScope <;> cases systemImprovement <;> cases feedback <;> decide

theorem art16_monitoring_system_duty_gate_undetermined_witness :
    art16MonitoringSystemDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art16_monitoring_system_duty_provision_article : art16MonitoringSystemDuty.provision.article = .ordinary 16 := by decide

theorem art17_info_acquisition_states :
    (art17InfoAcquisition.expected .established .established .established).1 = .established ∧ (art17InfoAcquisition.expected .established .established .established).2 = .established ∧
    (art17InfoAcquisition.expected .established .negated .established).1 = .negated ∧ (art17InfoAcquisition.expected .established .negated .established).2 = .established ∧
    (art17InfoAcquisition.expected .established .undetermined .established).1 = .undetermined ∧ (art17InfoAcquisition.expected .established .undetermined .established).2 = .established ∧
    (art17InfoAcquisition.expected .established .established .undetermined).1 = .established ∧ (art17InfoAcquisition.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art17_info_acquisition_components_distinct :
    (art17InfoAcquisition.expected .established .established .negated).1 = .established ∧ (art17InfoAcquisition.expected .established .established .negated).2 = .negated := by decide

theorem art17_info_acquisition_gate_undetermined_witness :
    (art17InfoAcquisition.expected .undetermined .established .established).1 = .undetermined ∧ (art17InfoAcquisition.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art17_info_acquisition_provision_article : art17InfoAcquisition.provision.article = .ordinary 17 := by decide

theorem art17_info_sharing_duty_states :
    art17InfoSharingDuty.expected .established .established .established = .established ∧
    art17InfoSharingDuty.expected .established .established .negated = .negated ∧
    art17InfoSharingDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art17_info_sharing_duty_established_iff (authorityScope : FactStatus) (periodicReport : FactStatus) (provisionToOrgs : FactStatus) :
    art17InfoSharingDuty.expected authorityScope periodicReport provisionToOrgs = .established ↔ (authorityScope = .established ∧ (periodicReport = .established ∧ provisionToOrgs = .established)) := by
  cases authorityScope <;> cases periodicReport <;> cases provisionToOrgs <;> decide

theorem art17_info_sharing_duty_negated_iff (authorityScope : FactStatus) (periodicReport : FactStatus) (provisionToOrgs : FactStatus) :
    art17InfoSharingDuty.expected authorityScope periodicReport provisionToOrgs = .negated ↔ (authorityScope = .established ∧ (periodicReport = .negated ∨ provisionToOrgs = .negated)) := by
  cases authorityScope <;> cases periodicReport <;> cases provisionToOrgs <;> decide

theorem art17_info_sharing_duty_gate_undetermined_witness :
    art17InfoSharingDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art17_info_sharing_duty_provision_article : art17InfoSharingDuty.provision.article = .ordinary 17 := by decide

theorem art18_cross_border_declaration_states :
    (art18CrossBorderDeclaration.expected .established .established .established .established).1 = .established ∧ (art18CrossBorderDeclaration.expected .established .established .established .established).2 = .established ∧
    (art18CrossBorderDeclaration.expected .established .negated .established .established).1 = .negated ∧ (art18CrossBorderDeclaration.expected .established .negated .established .established).2 = .established ∧
    (art18CrossBorderDeclaration.expected .established .undetermined .established .established).1 = .undetermined ∧ (art18CrossBorderDeclaration.expected .established .undetermined .established .established).2 = .established ∧
    (art18CrossBorderDeclaration.expected .established .established .established .undetermined).1 = .established ∧ (art18CrossBorderDeclaration.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art18_cross_border_declaration_components_distinct :
    (art18CrossBorderDeclaration.expected .established .established .established .negated).1 = .established ∧ (art18CrossBorderDeclaration.expected .established .established .established .negated).2 = .negated := by decide

theorem art18_cross_border_declaration_gate_undetermined_witness :
    (art18CrossBorderDeclaration.expected .established .established .undetermined .established).1 = .established ∧ (art18CrossBorderDeclaration.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art18CrossBorderDeclaration.expected .undetermined .established .established .established).1 = .undetermined ∧ (art18CrossBorderDeclaration.expected .undetermined .established .established .established).2 = .established := by decide

theorem art18_cross_border_declaration_provision_article : art18CrossBorderDeclaration.provision.article = .ordinary 18 := by decide

theorem art18_delegated_standards_states :
    art18DelegatedStandards.expected .established .established = .established ∧
    art18DelegatedStandards.expected .established .negated = .negated ∧
    art18DelegatedStandards.expected .established .undetermined = .undetermined := by decide

theorem art18_delegated_standards_established_iff (delegationScope : FactStatus) (standardsSetting : FactStatus) :
    art18DelegatedStandards.expected delegationScope standardsSetting = .established ↔ (delegationScope = .established ∧ standardsSetting = .established) := by
  cases delegationScope <;> cases standardsSetting <;> decide

theorem art18_delegated_standards_negated_iff (delegationScope : FactStatus) (standardsSetting : FactStatus) :
    art18DelegatedStandards.expected delegationScope standardsSetting = .negated ↔ (delegationScope = .established ∧ standardsSetting = .negated) := by
  cases delegationScope <;> cases standardsSetting <;> decide

theorem art18_delegated_standards_gate_undetermined_witness :
    art18DelegatedStandards.expected .undetermined .established = .undetermined := by decide

theorem art18_delegated_standards_provision_article : art18DelegatedStandards.provision.article = .ordinary 18 := by decide

theorem art19_b_o_i_system_and_duty_states :
    (art19BOISystemAndDuty.expected .established .established .established .established).1 = .established ∧ (art19BOISystemAndDuty.expected .established .established .established .established).2 = .established ∧
    (art19BOISystemAndDuty.expected .established .negated .established .established).1 = .negated ∧ (art19BOISystemAndDuty.expected .established .negated .established .established).2 = .established ∧
    (art19BOISystemAndDuty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art19BOISystemAndDuty.expected .established .undetermined .established .established).2 = .established ∧
    (art19BOISystemAndDuty.expected .established .established .established .undetermined).1 = .established ∧ (art19BOISystemAndDuty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art19_b_o_i_system_and_duty_components_distinct :
    (art19BOISystemAndDuty.expected .established .established .established .negated).1 = .established ∧ (art19BOISystemAndDuty.expected .established .established .established .negated).2 = .negated := by decide

theorem art19_b_o_i_system_and_duty_gate_undetermined_witness :
    (art19BOISystemAndDuty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art19BOISystemAndDuty.expected .undetermined .established .established .established).2 = .established ∧
    (art19BOISystemAndDuty.expected .established .established .undetermined .established).1 = .established ∧ (art19BOISystemAndDuty.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art19_b_o_i_system_and_duty_provision_article : art19BOISystemAndDuty.provision.article = .ordinary 19 := by decide

theorem art19_b_o_i_authorized_use_states :
    art19BOIAuthorizedUse.expected .established .established = .established ∧
    art19BOIAuthorizedUse.expected .established .negated = .negated ∧
    art19BOIAuthorizedUse.expected .established .undetermined = .undetermined := by decide

theorem art19_b_o_i_authorized_use_established_iff (dutyNeed : FactStatus) (lawfulUse : FactStatus) :
    art19BOIAuthorizedUse.expected dutyNeed lawfulUse = .established ↔ (dutyNeed = .established ∧ lawfulUse = .established) := by
  cases dutyNeed <;> cases lawfulUse <;> decide

theorem art19_b_o_i_authorized_use_negated_iff (dutyNeed : FactStatus) (lawfulUse : FactStatus) :
    art19BOIAuthorizedUse.expected dutyNeed lawfulUse = .negated ↔ (dutyNeed = .established ∧ lawfulUse = .negated) := by
  cases dutyNeed <;> cases lawfulUse <;> decide

theorem art19_b_o_i_authorized_use_gate_undetermined_witness :
    art19BOIAuthorizedUse.expected .undetermined .established = .undetermined := by decide

theorem art19_b_o_i_authorized_use_provision_article : art19BOIAuthorizedUse.provision.article = .ordinary 19 := by decide

theorem art19_b_o_i_query_and_feedback_states :
    art19BOIQueryAndFeedback.expected .established .established .established .established .established = .established ∧
    art19BOIQueryAndFeedback.expected .established .established .established .established .negated = .negated ∧
    art19BOIQueryAndFeedback.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art19_b_o_i_query_and_feedback_gate_undetermined_witness :
    art19BOIQueryAndFeedback.expected .established .established .undetermined .established .established = .undetermined ∧
    art19BOIQueryAndFeedback.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art19_b_o_i_query_and_feedback_provision_article : art19BOIQueryAndFeedback.provision.article = .ordinary 19 := by decide

theorem art20_referral_and_feedback_states :
    (art20ReferralAndFeedback.expected .established .established .established .established).1 = .established ∧ (art20ReferralAndFeedback.expected .established .established .established .established).2 = .established ∧
    (art20ReferralAndFeedback.expected .established .negated .established .established).1 = .negated ∧ (art20ReferralAndFeedback.expected .established .negated .established .established).2 = .established ∧
    (art20ReferralAndFeedback.expected .established .undetermined .established .established).1 = .undetermined ∧ (art20ReferralAndFeedback.expected .established .undetermined .established .established).2 = .established ∧
    (art20ReferralAndFeedback.expected .established .established .established .undetermined).1 = .established ∧ (art20ReferralAndFeedback.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art20_referral_and_feedback_components_distinct :
    (art20ReferralAndFeedback.expected .established .established .established .negated).1 = .established ∧ (art20ReferralAndFeedback.expected .established .established .established .negated).2 = .negated := by decide

theorem art20_referral_and_feedback_gate_undetermined_witness :
    (art20ReferralAndFeedback.expected .established .established .undetermined .established).1 = .established ∧ (art20ReferralAndFeedback.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art20ReferralAndFeedback.expected .undetermined .established .established .established).1 = .undetermined ∧ (art20ReferralAndFeedback.expected .undetermined .established .established .established).2 = .established := by decide

theorem art20_referral_and_feedback_provision_article : art20ReferralAndFeedback.provision.article = .ordinary 20 := by decide

theorem art21_supervision_measures_states :
    art21SupervisionMeasures.expected .established .established .established .established .established = .established ∧
    art21SupervisionMeasures.expected .established .established .established .established .negated = .negated ∧
    art21SupervisionMeasures.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art21_supervision_measures_gate_undetermined_witness :
    art21SupervisionMeasures.expected .undetermined .established .established .established .established = .undetermined ∧
    art21SupervisionMeasures.expected .established .established .established .undetermined .established = .undetermined := by decide

theorem art21_supervision_measures_provision_article : art21SupervisionMeasures.provision.article = .ordinary 21 := by decide

theorem art22_inspection_measures_states :
    art22InspectionMeasures.expected .established .established = .established ∧
    art22InspectionMeasures.expected .established .negated = .negated ∧
    art22InspectionMeasures.expected .established .undetermined = .undetermined := by decide

theorem art22_inspection_measures_established_iff (inspectionScope : FactStatus) (oneOfFourMeasures : FactStatus) :
    art22InspectionMeasures.expected inspectionScope oneOfFourMeasures = .established ↔ (inspectionScope = .established ∧ oneOfFourMeasures = .established) := by
  cases inspectionScope <;> cases oneOfFourMeasures <;> decide

theorem art22_inspection_measures_negated_iff (inspectionScope : FactStatus) (oneOfFourMeasures : FactStatus) :
    art22InspectionMeasures.expected inspectionScope oneOfFourMeasures = .negated ↔ (inspectionScope = .established ∧ oneOfFourMeasures = .negated) := by
  cases inspectionScope <;> cases oneOfFourMeasures <;> decide

theorem art22_inspection_measures_gate_undetermined_witness :
    art22InspectionMeasures.expected .undetermined .established = .undetermined := by decide

theorem art22_inspection_measures_provision_article : art22InspectionMeasures.provision.article = .ordinary 22 := by decide

theorem art22_inspection_procedure_states :
    art22InspectionProcedure.expected .established .established .established .established = .established ∧
    art22InspectionProcedure.expected .established .established .established .negated = .negated ∧
    art22InspectionProcedure.expected .established .established .established .undetermined = .undetermined := by decide

theorem art22_inspection_procedure_established_iff (inspection : FactStatus) (approval : FactStatus) (twoOfficers : FactStatus) (credentialsNotice : FactStatus) :
    art22InspectionProcedure.expected inspection approval twoOfficers credentialsNotice = .established ↔ (inspection = .established ∧ ((approval = .established ∧ twoOfficers = .established) ∧ credentialsNotice = .established)) := by
  cases inspection <;> cases approval <;> cases twoOfficers <;> cases credentialsNotice <;> decide

theorem art22_inspection_procedure_gate_undetermined_witness :
    art22InspectionProcedure.expected .undetermined .established .established .established = .undetermined := by decide

theorem art22_inspection_procedure_provision_article : art22InspectionProcedure.provision.article = .ordinary 22 := by decide

theorem art22_refusal_right_states :
    art22RefusalRight.expected .established .established .established = .established ∧
    art22RefusalRight.expected .established .established .negated = .negated ∧
    art22RefusalRight.expected .established .established .undetermined = .undetermined := by decide

theorem art22_refusal_right_established_iff (understaffed : FactStatus) (noCredentials : FactStatus) (refusalRight : FactStatus) :
    art22RefusalRight.expected understaffed noCredentials refusalRight = .established ↔ ((understaffed = .established ∨ noCredentials = .established) ∧ refusalRight = .established) := by
  cases understaffed <;> cases noCredentials <;> cases refusalRight <;> decide

theorem art22_refusal_right_negated_iff (understaffed : FactStatus) (noCredentials : FactStatus) (refusalRight : FactStatus) :
    art22RefusalRight.expected understaffed noCredentials refusalRight = .negated ↔ ((understaffed = .established ∨ noCredentials = .established) ∧ refusalRight = .negated) := by
  cases understaffed <;> cases noCredentials <;> cases refusalRight <;> decide

theorem art22_refusal_right_provision_article : art22RefusalRight.provision.article = .ordinary 22 := by decide

theorem art24_high_risk_jurisdiction_states :
    art24HighRiskJurisdiction.expected .established .established .established .established .established = .established ∧
    art24HighRiskJurisdiction.expected .established .established .established .established .negated = .negated ∧
    art24HighRiskJurisdiction.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art24_high_risk_jurisdiction_gate_undetermined_witness :
    art24HighRiskJurisdiction.expected .undetermined .established .established .established .established = .undetermined := by decide

theorem art24_high_risk_jurisdiction_provision_article : art24HighRiskJurisdiction.provision.article = .ordinary 24 := by decide

theorem art26_service_provider_duties_states :
    art26ServiceProviderDuties.expected .established .established .established = .established ∧
    art26ServiceProviderDuties.expected .established .established .negated = .negated ∧
    art26ServiceProviderDuties.expected .established .established .undetermined = .undetermined := by decide

theorem art26_service_provider_duties_established_iff (serviceScope : FactStatus) (diligence : FactStatus) (dataSecurity : FactStatus) :
    art26ServiceProviderDuties.expected serviceScope diligence dataSecurity = .established ↔ (serviceScope = .established ∧ (diligence = .established ∧ dataSecurity = .established)) := by
  cases serviceScope <;> cases diligence <;> cases dataSecurity <;> decide

theorem art26_service_provider_duties_negated_iff (serviceScope : FactStatus) (diligence : FactStatus) (dataSecurity : FactStatus) :
    art26ServiceProviderDuties.expected serviceScope diligence dataSecurity = .negated ↔ (serviceScope = .established ∧ (diligence = .negated ∨ dataSecurity = .negated)) := by
  cases serviceScope <;> cases diligence <;> cases dataSecurity <;> decide

theorem art26_service_provider_duties_gate_undetermined_witness :
    art26ServiceProviderDuties.expected .undetermined .established .established = .undetermined := by decide

theorem art26_service_provider_duties_provision_article : art26ServiceProviderDuties.provision.article = .ordinary 26 := by decide

theorem art26_authority_guidance_states :
    art26AuthorityGuidance.expected .established .established = .established ∧
    art26AuthorityGuidance.expected .established .negated = .negated ∧
    art26AuthorityGuidance.expected .established .undetermined = .undetermined := by decide

theorem art26_authority_guidance_established_iff (authorityScope : FactStatus) (guidance : FactStatus) :
    art26AuthorityGuidance.expected authorityScope guidance = .established ↔ (authorityScope = .established ∧ guidance = .established) := by
  cases authorityScope <;> cases guidance <;> decide

theorem art26_authority_guidance_negated_iff (authorityScope : FactStatus) (guidance : FactStatus) :
    art26AuthorityGuidance.expected authorityScope guidance = .negated ↔ (authorityScope = .established ∧ guidance = .negated) := by
  cases authorityScope <;> cases guidance <;> decide

theorem art26_authority_guidance_gate_undetermined_witness :
    art26AuthorityGuidance.expected .undetermined .established = .undetermined := by decide

theorem art26_authority_guidance_provision_article : art26AuthorityGuidance.provision.article = .ordinary 26 := by decide

end CnLaw.Semantics.Economic.AntiMoneyLaundering.SupervisionAndCooperation
