import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 境外非政府组织境内活动管理法第33至38条 便利措施
2017-11-04 修正，2017-11-05 施行。2026-12-30 核对第6、31、33至38、54条及修正决定。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_9b8ae77c383e4756b8e221995d85d375.html
https://ngo.mps.gov.cn/ngo/portal/view.do?p_articleId=270012

分主体查验一般支持、指引与办事服务、优惠、年检费用和境外代表工作手续。
-/

namespace CnLaw.Semantics.Social.OverseasNGO.Facilitation
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive FacilityRule where
  | support
  | service
  | guide
  | advice
  | website
  | policy
  | inspection
  | work
  deriving Repr, DecidableEq

@[legal_model] def supportClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 33) "1"
       "国家保障和支持境外非政府组织在中国境内依法开展活动。"
     methods := [.literal]
     conclusion := "国家保障和支持境外非政府组织依法在中国境内开展活动。"
     scopeNote := "查国家保障与支持的适用范围，不直接推出某项活动已经获准。" },
    [.support]⟩

@[legal_model] def supportMapping : LegalModel.EnumerationMapping supportClause :=
  supportClause.mapSingleExplicit
    "国家保障和支持境外非政府组织在中国境内依法开展活动" [.support]

@[norm_projection] def supportProjection :
    LegalModel.EnumerationProjection supportClause :=
  supportMapping.statement .purpose "国家"
    (decode := supportMapping.decodeExact
      "保障和支持境外非政府组织在中国境内依法开展活动"
      "国家保障和支持境外非政府组织在中国境内依法开展活动")
    (wrongActors := ["境外个人"])

@[legal_model] def serviceClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 33) "1"
       "各级人民政府有关部门应当为境外非政府组织在中国境内依法开展活动提供必要的便利和服务。"
     methods := [.literal]
     conclusion := "各级人民政府有关部门为境内依法活动提供必要便利和服务。"
     scopeNote := "按具体活动的实际需要核实，不加入县级以上限制。" },
    [.service]⟩

@[legal_model] def serviceMapping : LegalModel.EnumerationMapping serviceClause :=
  serviceClause.mapSingleExplicit
    "各级人民政府有关部门应当为境外非政府组织在中国境内依法开展活动提供必要的便利和服务" [.service]

@[norm_projection] def serviceProjection :
    LegalModel.EnumerationProjection serviceClause :=
  serviceMapping.statement .duty "各级人民政府有关部门"
    (decode := serviceMapping.decodeExact
      "为境外非政府组织在中国境内依法开展活动提供必要的便利和服务"
      "各级人民政府有关部门应当为境外非政府组织在中国境内依法开展活动提供必要的便利和服务")
    (wrongActors := ["业务合作方"])

@[legal_model] def guideClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 34) "1"
       "国务院公安部门和省级人民政府公安机关会同有关部门制定境外非政府组织活动领域和项目目录，公布业务主管单位名录，为境外非政府组织开展活动提供指引。"
     methods := [.literal]
     conclusion := "国务院公安部门和省级人民政府公安机关会同有关部门制定领域和项目目录、公布业务主管单位名录并提供指引。"
     scopeNote := "核查所涉层级的指引工作，目录、名录与具体办事程序各有内容。" },
    [.guide]⟩

@[legal_model] def guideMapping : LegalModel.EnumerationMapping guideClause :=
  guideClause.mapSingleExplicit
    "国务院公安部门和省级人民政府公安机关会同有关部门制定境外非政府组织活动领域和项目目录，公布业务主管单位名录，为境外非政府组织开展活动提供指引" [.guide]

@[norm_projection] def guideProjection :
    LegalModel.EnumerationProjection guideClause :=
  guideMapping.statement .authority "国务院公安部门和省级人民政府公安机关"
    (decode := guideMapping.decodeExact
      "会同有关部门制定境外非政府组织活动领域和项目目录，公布业务主管单位名录，为境外非政府组织开展活动提供指引"
      "国务院公安部门和省级人民政府公安机关会同有关部门制定境外非政府组织活动领域和项目目录，公布业务主管单位名录，为境外非政府组织开展活动提供指引")
    (wrongActors := ["仅市级公安机关"])

@[legal_model] def adviceClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 35) "1"
       "县级以上人民政府有关部门应当依法为境外非政府组织提供政策咨询、活动指导服务。"
     methods := [.literal]
     conclusion := "县级以上人民政府有关部门依法为境外非政府组织提供政策咨询和活动指导。"
     scopeNote := "纳入县级本级，核实相关部门职掌。" },
    [.advice]⟩

@[legal_model] def adviceMapping : LegalModel.EnumerationMapping adviceClause :=
  adviceClause.mapSingleExplicit
    "县级以上人民政府有关部门应当依法为境外非政府组织提供政策咨询、活动指导服务" [.advice]

@[norm_projection] def adviceProjection :
    LegalModel.EnumerationProjection adviceClause :=
  adviceMapping.statement .duty "县级以上人民政府有关部门"
    (decode := adviceMapping.decodeExact
      "依法为境外非政府组织提供政策咨询、活动指导服务"
      "县级以上人民政府有关部门应当依法为境外非政府组织提供政策咨询、活动指导服务")
    (wrongActors := ["乡级人民政府有关部门"])

@[legal_model] def websiteClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 35) "2"
       "登记管理机关应当通过统一的网站，公布境外非政府组织申请设立代表机构以及开展临时活动备案的程序，供境外非政府组织查询。"
     methods := [.literal]
     conclusion := "登记管理机关应通过统一的网站公布设立代表机构的申请程序和临时活动备案程序，供境外非政府组织查询。"
     scopeNote := "只公布一类程序不足，另查统一网站和可查询性。" },
    [.website]⟩

@[legal_model] def websiteMapping : LegalModel.EnumerationMapping websiteClause :=
  websiteClause.mapSingleExplicit
    "登记管理机关应当通过统一的网站，公布境外非政府组织申请设立代表机构以及开展临时活动备案的程序，供境外非政府组织查询" [.website]

@[norm_projection] def websiteProjection :
    LegalModel.EnumerationProjection websiteClause :=
  websiteMapping.statement .duty "登记管理机关"
    (decode := websiteMapping.decodeExact
      "通过统一的网站，公布境外非政府组织申请设立代表机构以及开展临时活动备案的程序，供境外非政府组织查询"
      "登记管理机关应当通过统一的网站，公布境外非政府组织申请设立代表机构以及开展临时活动备案的程序，供境外非政府组织查询")
    (wrongActors := ["中方合作单位"])

@[legal_model] def policyClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 36) "1"
       "境外非政府组织代表机构依法享受税收优惠等政策。"
     methods := [.literal]
     conclusion := "境外非政府组织代表机构依法享受税收优惠等政策。"
     scopeNote := "政策类型开放。具体税种、条件和优惠幅度依相关规定另核。" },
    [.policy]⟩

@[legal_model] def policyMapping : LegalModel.EnumerationMapping policyClause :=
  policyClause.mapSingleExplicit
    "境外非政府组织代表机构依法享受税收优惠等政策" [.policy]

@[norm_projection] def policyProjection :
    LegalModel.EnumerationProjection policyClause :=
  policyMapping.statement .right "境外非政府组织代表机构"
    (decode := policyMapping.decodeExact
      "依法享受税收优惠等政策"
      "境外非政府组织代表机构依法享受税收优惠等政策")
    (wrongActors := ["任意境外个人"])

@[legal_model] def inspectionClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 37) "1"
       "对境外非政府组织代表机构进行年度检查不得收取费用。"
     methods := [.literal]
     conclusion := "对境外非政府组织代表机构进行年度检查不得收取费用。"
     scopeNote := "核实收费性质，不扩张到无关费用。" },
    [.inspection]⟩

@[legal_model] def inspectionMapping : LegalModel.EnumerationMapping inspectionClause :=
  inspectionClause.mapSingleExplicit
    "对境外非政府组织代表机构进行年度检查不得收取费用" [.inspection]

@[norm_projection] def inspectionProjection :
    LegalModel.EnumerationProjection inspectionClause :=
  inspectionMapping.statement .prohibition "年度检查机关"
    (decode := inspectionMapping.decodeExact
      "对境外非政府组织代表机构进行年度检查不得收取费用"
      "对境外非政府组织代表机构进行年度检查不得收取费用")
    (prerequisites := ["对境外非政府组织代表机构进行年度检查"])
    (wrongActors := ["外部服务提供者"])

@[legal_model] def workClause : LegalModel (List FacilityRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_025", "2017-11-04"⟩ (ArticleId.ordinary 38) "1"
       "境外非政府组织代表机构首席代表和代表中的境外人员，可以凭登记证书、代表证明文件等依法办理就业等工作手续。"
     methods := [.literal]
     conclusion := "首席代表和代表中的境外人员可以凭登记证书、代表证明文件等依法办理就业等工作手续。"
     scopeNote := "境外人员限制适用于两类代表，材料和工作手续保留等项，能办理不等于已获批准。" },
    [.work]⟩

@[legal_model] def workMapping : LegalModel.EnumerationMapping workClause :=
  workClause.mapSingleExplicit
    "境外非政府组织代表机构首席代表和代表中的境外人员，可以凭登记证书、代表证明文件等依法办理就业等工作手续" [.work]

@[norm_projection] def workProjection :
    LegalModel.EnumerationProjection workClause :=
  workMapping.statement .permission "境外非政府组织代表机构首席代表和代表中的境外人员"
    (decode := workMapping.decodeExact
      "可以凭登记证书、代表证明文件等依法办理就业等工作手续"
      "境外非政府组织代表机构首席代表和代表中的境外人员，可以凭登记证书、代表证明文件等依法办理就业等工作手续")
    (prerequisites := ["境外非政府组织代表机构首席代表和代表中的境外人员"])
    (wrongActors := ["其他一般雇员"])

example :
    [supportClause.expected, serviceClause.expected, guideClause.expected,
     adviceClause.expected, websiteClause.expected, policyClause.expected,
     inspectionClause.expected, workClause.expected].flatten =
     [.support, .service, .guide, .advice, .website,
     .policy, .inspection, .work] := rfl

/-! ## 第33条 境内依法活动的支持范围与有关部门的工作 -/

@[legal_model] structure Activity where
  overseasNGO : FactStatus
  inChina : FactStatus
  lawful : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supportScope : LegalModel (Activity → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "活动属于本条国家保障和支持的范围。"
     scopeNote := "依法开展的认定另核。不由国家支持原则反推活动合法。"
     externalFacts := ["活动主体是否境外非政府组织，是否在中国境内开展，是否依法开展。"] },
    fun a => a.overseasNGO.and (a.inChina.and a.lawful)⟩

theorem support_scope_iff (a : Activity) :
    supportScope.expected a = .established ↔
      a.overseasNGO = .established ∧ a.inChina = .established ∧ a.lawful = .established := by
  simp only [supportScope, FactStatus.and_eq_established_iff]

theorem support_scope_excluded (a : Activity) :
    supportScope.expected a = .negated ↔
      a.overseasNGO = .negated ∨ a.inChina = .negated ∨ a.lawful = .negated := by
  simp only [supportScope, FactStatus.and_eq_negated_iff]

@[legal_model] def serviceGap :
    LegalModel (Activity → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := serviceClause.reading.source
     methods := [.literal]
     conclusion := "有关政府部门对本条活动未提供必要的便利或服务。"
     scopeNote := "各级人民政府有关部门均可进入判断。只查必要范围。"
     externalFacts := ["所涉境外非政府组织的活动是否在境内依法开展，是否该级人民政府有关部门。",
       "按活动所需是否已提供必要便利、必要服务。"] },
    fun a department facilities services =>
      ((supportScope.expected a).and department).and (facilities.and services).not⟩

theorem service_gap_iff (a : Activity) (d f s : FactStatus) :
    serviceGap.expected a d f s = .established ↔
      ((a.overseasNGO = .established ∧ a.inChina = .established ∧ a.lawful = .established) ∧
        d = .established) ∧ (f = .negated ∨ s = .negated) := by
  simp only [serviceGap, support_scope_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem service_gap_excluded (a : Activity) (d f s : FactStatus) :
    serviceGap.expected a d f s = .negated ↔
      ((a.overseasNGO = .negated ∨ a.inChina = .negated ∨ a.lawful = .negated) ∨
       d = .negated) ∨ (f = .established ∧ s = .established) := by
  simp only [serviceGap, support_scope_excluded, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

/-! ## 第34条 目录、名录与指引 -/

@[legal_model] structure Guidance where
  stateCouncilPolice : FactStatus
  provincialPolice : FactStatus
  coordinated : FactStatus
  fields : FactStatus
  projects : FactStatus
  listPublished : FactStatus
  guidanceProvided : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def guidanceWork : LegalModel (Guidance → FactStatus) :=
  ⟨{ source := guideClause.reading.source
     methods := [.literal]
     conclusion := "所核公安部门或机关在相应层级会同有关部门完成目录制定、名录公布和指引工作。"
     scopeNote := "就所核层级判断。活动领域和项目可在同一目录列明，指引不限定单独成文。"
     externalFacts := ["是否国务院公安部门或省级人民政府公安机关，是否会同有关部门工作。",
       "制定的目录是否覆盖活动领域及项目，是否公布业务主管单位名录，是否为开展活动提供指引。"] },
    fun g => ((g.stateCouncilPolice.or g.provincialPolice).and g.coordinated).and
      ((g.fields.and g.projects).and (g.listPublished.and g.guidanceProvided))⟩

theorem guidance_work_iff (g : Guidance) :
    guidanceWork.expected g = .established ↔
      ((g.stateCouncilPolice = .established ∨ g.provincialPolice = .established) ∧
        g.coordinated = .established) ∧
      ((g.fields = .established ∧ g.projects = .established) ∧
       (g.listPublished = .established ∧ g.guidanceProvided = .established)) := by
  simp only [guidanceWork, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem guidance_work_excluded (g : Guidance) :
    guidanceWork.expected g = .negated ↔
      ((g.stateCouncilPolice = .negated ∧ g.provincialPolice = .negated) ∨
        g.coordinated = .negated) ∨
      ((g.fields = .negated ∨ g.projects = .negated) ∨
       (g.listPublished = .negated ∨ g.guidanceProvided = .negated)) := by
  simp only [guidanceWork, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第35条 服务层级和程序公开 -/

@[legal_model] def adviceGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := adviceClause.reading.source
     methods := [.literal]
     conclusion := "县级以上人民政府有关部门未依法为境外非政府组织提供政策咨询或活动指导服务。"
     scopeNote := "按所核部门检验，县级包括在内。不要求组织已实际开展某项活动。"
     externalFacts := ["服务对象是否境外非政府组织，是否人民政府有关部门，所属政府是否县级以上。",
       "是否依法提供政策咨询、活动指导服务。"] },
    fun ngo department countyOrAbove consultation guidance =>
      ((ngo.and department).and countyOrAbove).and (consultation.and guidance).not⟩

theorem advice_gap_iff (n d c p g : FactStatus) :
    adviceGap.expected n d c p g = .established ↔
      ((n = .established ∧ d = .established) ∧ c = .established) ∧
      (p = .negated ∨ g = .negated) := by
  simp only [adviceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem advice_gap_excluded (n d c p g : FactStatus) :
    adviceGap.expected n d c p g = .negated ↔
      ((n = .negated ∨ d = .negated) ∨ c = .negated) ∨
      (p = .established ∧ g = .established) := by
  simp only [adviceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem service_levels_differ :
    let a : Activity := ⟨.established, .established, .established⟩
    serviceGap.expected a .established .established .negated = .established ∧
    adviceGap.expected .established .established .negated .established .negated = .negated ∧
    adviceGap.expected .established .established .established .established .negated =
      .established ∧
    serviceGap.expected { a with lawful := .undetermined } .established .established .negated =
      .undetermined := by decide

@[legal_model] structure ProcedureNotice where
  unifiedSite : FactStatus
  officeApplication : FactStatus
  temporaryFiling : FactStatus
  searchable : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def publicationGap : LegalModel (FactStatus → ProcedureNotice → FactStatus) :=
  ⟨{ source := websiteClause.reading.source
     methods := [.literal]
     conclusion := "登记管理机关未按规定在统一网站公布两类程序供境外非政府组织查询。"
     scopeNote := "查询指可供查阅，不要求已经有人查询或设置特定技术功能。"
     externalFacts := ["是否登记管理机关，是否使用统一网站，是否公布申请设立代表机构及开展临时活动备案的程序。",
       "有关程序是否可供境外非政府组织查询。"] },
    fun authority p => authority.and
      ((p.unifiedSite.and p.searchable).and (p.officeApplication.and p.temporaryFiling)).not⟩

theorem publication_gap_iff (a : FactStatus) (p : ProcedureNotice) :
    publicationGap.expected a p = .established ↔
      a = .established ∧
      ((p.unifiedSite = .negated ∨ p.searchable = .negated) ∨
       (p.officeApplication = .negated ∨ p.temporaryFiling = .negated)) := by
  simp only [publicationGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem publication_gap_excluded (a : FactStatus) (p : ProcedureNotice) :
    publicationGap.expected a p = .negated ↔
      a = .negated ∨
      ((p.unifiedSite = .established ∧ p.searchable = .established) ∧
       (p.officeApplication = .established ∧ p.temporaryFiling = .established)) := by
  simp only [publicationGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem directory_does_not_replace_procedures :
    let g : Guidance :=
      ⟨.negated, .established, .established, .established, .established, .established, .established⟩
    guidanceWork.expected g = .established ∧
    guidanceWork.expected { g with coordinated := .negated } = .negated ∧
    publicationGap.expected .established ⟨.established, .established, .negated, .established⟩ =
      .established ∧
    publicationGap.expected .established ⟨.established, .established, .established, .undetermined⟩ =
      .undetermined := by decide

/-! ## 第36、37条 政策条件与年检收费 -/

@[legal_model] def policyRight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := policyClause.reading.source
     methods := [.literal]
     conclusion := "代表机构依法享受所核税收优惠或其他适用政策。"
     scopeNote := "每次只查一项政策。不直接推出免税或优惠数额。"
     externalFacts := ["是否境外非政府组织代表机构，是否税收优惠或其他适用政策，是否满足依法享受该政策的条件。"] },
    fun office tax other qualified => (office.and (tax.or other)).and qualified⟩

theorem policy_right_iff (o t p q : FactStatus) :
    policyRight.expected o t p q = .established ↔
      (o = .established ∧ (t = .established ∨ p = .established)) ∧ q = .established := by
  simp only [policyRight, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem policy_right_excluded (o t p q : FactStatus) :
    policyRight.expected o t p q = .negated ↔
      (o = .negated ∨ (t = .negated ∧ p = .negated)) ∨ q = .negated := by
  simp only [policyRight, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def feeBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := inspectionClause.reading.source
     methods := [.literal]
     conclusion := "年度检查机关对境外非政府组织代表机构进行年度检查时收取年检费用，违反禁令。"
     scopeNote := "按实质核实是否为年检收费。不以享有优惠为前提，不对第三方独立服务收费作合法性判断。"
     externalFacts := ["是否年度检查机关，对象是否境外非政府组织代表机构，是否进行年度检查，是否就年检收取费用。"] },
    fun inspector office annual charged => (inspector.and office).and (annual.and charged)⟩

theorem fee_breach_iff (i o a c : FactStatus) :
    feeBreach.expected i o a c = .established ↔
      (i = .established ∧ o = .established) ∧ (a = .established ∧ c = .established) := by
  simp only [feeBreach, FactStatus.and_eq_established_iff]

theorem fee_breach_excluded (i o a c : FactStatus) :
    feeBreach.expected i o a c = .negated ↔
      (i = .negated ∨ o = .negated) ∨ (a = .negated ∨ c = .negated) := by
  simp only [feeBreach, FactStatus.and_eq_negated_iff]

theorem no_tax_condition_for_fee_ban :
    policyRight.expected .established .established .negated .negated = .negated ∧
    policyRight.expected .established .negated .established .established = .established ∧
    feeBreach.expected .established .established .established .established = .established ∧
    feeBreach.expected .established .established .established .undetermined = .undetermined ∧
    feeBreach.expected .established .established .negated .established = .negated := by decide

/-! ## 第38条 代表中的境外人员 -/

@[legal_model] structure Application where
  chiefRepresentative : FactStatus
  representative : FactStatus
  overseasPerson : FactStatus
  employment : FactStatus
  otherWork : FactStatus
  documents : FactStatus
  lawfulProcedure : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def workAccess : LegalModel (Application → FactStatus) :=
  ⟨{ source := workClause.reading.source
     methods := [.literal]
     conclusion := "境外非政府组织代表机构首席代表或代表中的境外人员可以凭相应材料依法办理就业等工作手续。"
     scopeNote := "所涉代表身份均限于该代表机构，材料和手续类型不封闭。允许依法办理不预断审批结果。"
     externalFacts := ["是否该机构首席代表或代表，是否境外人员，是否就业或其他工作手续。",
       "登记证书、代表证明文件等适用材料是否具备，是否符合其他法定办理条件。"] },
    fun x => ((x.chiefRepresentative.or x.representative).and x.overseasPerson).and
      ((x.employment.or x.otherWork).and (x.documents.and x.lawfulProcedure))⟩

theorem work_access_iff (x : Application) :
    workAccess.expected x = .established ↔
      ((x.chiefRepresentative = .established ∨ x.representative = .established) ∧
        x.overseasPerson = .established) ∧
      ((x.employment = .established ∨ x.otherWork = .established) ∧
       (x.documents = .established ∧ x.lawfulProcedure = .established)) := by
  simp only [workAccess, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem work_access_excluded (x : Application) :
    workAccess.expected x = .negated ↔
      ((x.chiefRepresentative = .negated ∧ x.representative = .negated) ∨
        x.overseasPerson = .negated) ∨
      ((x.employment = .negated ∧ x.otherWork = .negated) ∨
       (x.documents = .negated ∨ x.lawfulProcedure = .negated)) := by
  simp only [workAccess, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem overseas_status_for_both_roles :
    let x : Application :=
      ⟨.established, .negated, .established, .negated, .established, .established, .established⟩
    workAccess.expected x = .established ∧
    workAccess.expected { x with overseasPerson := .negated } = .negated ∧
    workAccess.expected { x with chiefRepresentative := .negated, representative := .established } =
      .established ∧
    workAccess.expected { x with documents := .undetermined } = .undetermined ∧
    workAccess.expected { x with lawfulProcedure := .negated } = .negated := by decide

theorem facilitation_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_025", "2017-11-04", ArticleId.ordinary n, p⟩
    [supportClause.reading, serviceClause.reading, guideClause.reading, adviceClause.reading,
     websiteClause.reading, policyClause.reading, inspectionClause.reading, workClause.reading].map
      (·.source.provision) =
      [ref 33 "1", ref 33 "1", ref 34 "1", ref 35 "1", ref 35 "2",
       ref 36 "1", ref 37 "1", ref 38 "1"] := rfl

end CnLaw.Semantics.Social.OverseasNGO.Facilitation
