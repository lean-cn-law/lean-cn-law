import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 退役军人保障法第38至41条 就业创业服务和待遇
2020-11-11 通过，2021-01-01 施行。2026-12-30 核对法律及退役军人安置条例第85、93条。
https://dva.hlj.gov.cn/dva/c111632/202412/c00_31794448.shtml
https://www.mee.gov.cn/zcwj/gwywj/202408/t20240802_1083259.shtml

退役军人身份依本法第2条核实。残疾评定及待遇具体适用条件由外部核实。
安置条例仅用于说明另查范围，不把申领结果写成登记的当然后果。
-/

namespace CnLaw.Semantics.Social.VeteransProtection.EmploymentSupport
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive EmploymentMeasure where
  | policy
  | guidance
  | coordination
  | priority
  | placement
  | discount
  | insurance
  deriving Repr, DecidableEq

@[legal_model] def policyClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 38) "1"
       "国家采取政府推动、市场引导、社会支持相结合的方式，鼓励和扶持退役军人就业创业。"
     methods := [.literal]
     conclusion := "国家结合政府推动、市场引导、社会支持，鼓励和扶持退役军人就业创业。"
     scopeNote := "就政策组合核对，不推导个案具体补贴。" },
    [.policy]⟩

@[legal_model] def policyMapping : LegalModel.EnumerationMapping policyClause :=
  policyClause.mapSingleExplicit
    "国家采取政府推动、市场引导、社会支持相结合的方式，鼓励和扶持退役军人就业创业" [.policy]

@[norm_projection] def policyProjection :
    LegalModel.EnumerationProjection policyClause :=
  policyMapping.statement .purpose "国家"
    (decode := policyMapping.decodeExact
      "采取政府推动、市场引导、社会支持相结合的方式，鼓励和扶持退役军人就业创业"
      "国家采取政府推动、市场引导、社会支持相结合的方式，鼓励和扶持退役军人就业创业")
    (wrongActors := ["单个用人单位"])

@[legal_model] def guidanceClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 39) "1"
       "各级人民政府应当加强对退役军人就业创业的指导和服务。"
     methods := [.literal]
     conclusion := "各级人民政府应当加强对退役军人就业创业的指导和服务。"
     scopeNote := "本款不限于县级以上。" },
    [.guidance]⟩

@[legal_model] def guidanceMapping : LegalModel.EnumerationMapping guidanceClause :=
  guidanceClause.mapSingleExplicit
    "各级人民政府应当加强对退役军人就业创业的指导和服务" [.guidance]

@[norm_projection] def guidanceProjection :
    LegalModel.EnumerationProjection guidanceClause :=
  guidanceMapping.statement .duty "各级人民政府"
    (decode := guidanceMapping.decodeExact
      "加强对退役军人就业创业的指导和服务"
      "各级人民政府应当加强对退役军人就业创业的指导和服务")
    (wrongActors := ["仅为经营性人力资源服务机构"])

@[legal_model] def coordinationClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 39) "2"
       "县级以上地方人民政府退役军人工作主管部门应当加强对退役军人就业创业的宣传、组织、协调等工作，会同有关部门采取退役军人专场招聘会等形式，开展就业推荐、职业指导，帮助退役军人就业。"
     methods := [.literal]
     conclusion := "县级以上地方主管部门应加强宣传、组织、协调等工作，会同有关部门开展就业推荐和职业指导。"
     scopeNote := "专场招聘会是例示，不把实现就业当作履职的必要结果。" },
    [.coordination]⟩

@[legal_model] def coordinationMapping : LegalModel.EnumerationMapping coordinationClause :=
  coordinationClause.mapSingleExplicit
    "县级以上地方人民政府退役军人工作主管部门应当加强对退役军人就业创业的宣传、组织、协调等工作，会同有关部门采取退役军人专场招聘会等形式，开展就业推荐、职业指导，帮助退役军人就业" [.coordination]

@[norm_projection] def coordinationProjection :
    LegalModel.EnumerationProjection coordinationClause :=
  coordinationMapping.statement .duty "县级以上地方人民政府退役军人工作主管部门"
    (decode := coordinationMapping.decodeExact
      "加强对退役军人就业创业的宣传、组织、协调等工作，会同有关部门采取退役军人专场招聘会等形式，开展就业推荐、职业指导，帮助退役军人就业"
      "县级以上地方人民政府退役军人工作主管部门应当加强对退役军人就业创业的宣传、组织、协调等工作，会同有关部门采取退役军人专场招聘会等形式，开展就业推荐、职业指导，帮助退役军人就业")
    (wrongActors := ["乡级人民政府"])

@[legal_model] def priorityClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 40) "1"
       "服现役期间因战、因公、因病致残被评定残疾等级和退役后补评或者重新评定残疾等级的残疾退役军人，有劳动能力和就业意愿的，优先享受国家规定的残疾人就业优惠政策。"
     methods := [.literal]
     conclusion := "符合残疾等级评定条件且有劳动能力和就业意愿的残疾退役军人优先享受规定政策。"
     scopeNote := "优先享受不等于保证录用。核实法定评定路径。" },
    [.priority]⟩

@[legal_model] def priorityMapping : LegalModel.EnumerationMapping priorityClause :=
  priorityClause.mapSingleExplicit
    "服现役期间因战、因公、因病致残被评定残疾等级和退役后补评或者重新评定残疾等级的残疾退役军人，有劳动能力和就业意愿的，优先享受国家规定的残疾人就业优惠政策" [.priority]

@[norm_projection] def priorityProjection :
    LegalModel.EnumerationProjection priorityClause :=
  priorityMapping.statement .right "残疾退役军人"
    (decode := priorityMapping.decodeExact
      "优先享受国家规定的残疾人就业优惠政策"
      "服现役期间因战、因公、因病致残被评定残疾等级和退役后补评或者重新评定残疾等级的残疾退役军人，有劳动能力和就业意愿的，优先享受国家规定的残疾人就业优惠政策")
    (prerequisites := ["服现役期间因战、因公、因病致残被评定残疾等级和退役后补评或者重新评定残疾等级", "有劳动能力和就业意愿"])
    (wrongActors := ["未退役的现役军人"])

@[legal_model] def placementClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 41) "1"
       "公共人力资源服务机构应当免费为退役军人提供职业介绍、创业指导等服务。"
     methods := [.literal]
     conclusion := "公共人力资源服务机构应免费为退役军人提供职业介绍、创业指导等服务。"
     scopeNote := "按所核服务分别判断，不限于列举项目。" },
    [.placement]⟩

@[legal_model] def placementMapping : LegalModel.EnumerationMapping placementClause :=
  placementClause.mapSingleExplicit
    "公共人力资源服务机构应当免费为退役军人提供职业介绍、创业指导等服务" [.placement]

@[norm_projection] def placementProjection :
    LegalModel.EnumerationProjection placementClause :=
  placementMapping.statement .duty "公共人力资源服务机构"
    (decode := placementMapping.decodeExact
      "免费为退役军人提供职业介绍、创业指导等服务"
      "公共人力资源服务机构应当免费为退役军人提供职业介绍、创业指导等服务")
    (wrongActors := ["仅属经营性人力资源服务机构"])

@[legal_model] def discountClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 41) "2"
       "国家鼓励经营性人力资源服务机构和社会组织为退役军人就业创业提供免费或者优惠服务。"
     methods := [.literal]
     conclusion := "国家鼓励经营性人力资源服务机构和社会组织为退役军人就业创业提供免费或优惠服务。"
     scopeNote := "鼓励和强制免费有别。" },
    [.discount]⟩

@[legal_model] def discountMapping : LegalModel.EnumerationMapping discountClause :=
  discountClause.mapSingleExplicit
    "国家鼓励经营性人力资源服务机构和社会组织为退役军人就业创业提供免费或者优惠服务" [.discount]

@[norm_projection] def discountProjection :
    LegalModel.EnumerationProjection discountClause :=
  discountMapping.statement .purpose "国家"
    (decode := discountMapping.decodeExact
      "鼓励经营性人力资源服务机构和社会组织为退役军人就业创业提供免费或者优惠服务"
      "国家鼓励经营性人力资源服务机构和社会组织为退役军人就业创业提供免费或者优惠服务")
    (wrongActors := ["单个退役军人"])

@[legal_model] def insuranceClause : LegalModel (List EmploymentMeasure) :=
  ⟨{ source := .inEdition ⟨"cn_06_026", "2020-11-11"⟩ (ArticleId.ordinary 41) "3"
       "退役军人未能及时就业的，在人力资源和社会保障部门办理求职登记后，可以按照规定享受失业保险待遇。"
     methods := [.literal]
     conclusion := "未能及时就业的退役军人在规定部门办理求职登记后，可按规定享受失业保险待遇。"
     scopeNote := "核实登记先后及其他适用条件，不直接判断领取金额。" },
    [.insurance]⟩

@[legal_model] def insuranceMapping : LegalModel.EnumerationMapping insuranceClause :=
  insuranceClause.mapSingleExplicit
    "退役军人未能及时就业的，在人力资源和社会保障部门办理求职登记后，可以按照规定享受失业保险待遇" [.insurance]

@[norm_projection] def insuranceProjection :
    LegalModel.EnumerationProjection insuranceClause :=
  insuranceMapping.statement .right "退役军人"
    (decode := insuranceMapping.decodeExact
      "可以按照规定享受失业保险待遇"
      "退役军人未能及时就业的，在人力资源和社会保障部门办理求职登记后，可以按照规定享受失业保险待遇")
    (prerequisites := ["未能及时就业", "在人力资源和社会保障部门办理求职登记"])
    (wrongActors := ["未退役的现役军人"])

example :
    [policyClause.expected, guidanceClause.expected, coordinationClause.expected,
     priorityClause.expected, placementClause.expected, discountClause.expected,
     insuranceClause.expected].flatten =
     [.policy, .guidance, .coordination, .priority, .placement,
     .discount, .insurance] := rfl
/-! ## 第38条 就业创业扶持的政策组合 -/

@[legal_model] structure PolicyFacts where
  targetsVeterans : FactStatus
  governmentPromotion : FactStatus
  marketGuidance : FactStatus
  socialSupport : FactStatus
  encouragement : FactStatus
  assistance : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def policyMix : LegalModel (PolicyFacts → FactStatus) :=
  ⟨{ source := policyClause.reading.source
     methods := [.literal]
     conclusion := "所核国家政策组合具备本条列明的方式和支持内容。"
     scopeNote := "就整体组合核查，不要求每个项目单独具备全部手段，不产生确定数额的请求权。"
     externalFacts := ["是否针对退役军人就业创业，是否结合政府推动、市场引导、社会支持。",
       "是否既有鼓励也有扶持。"] },
    fun p => (p.targetsVeterans.and (p.governmentPromotion.and (p.marketGuidance.and p.socialSupport))).and
      (p.encouragement.and p.assistance)⟩

theorem policy_mix_iff (p : PolicyFacts) :
    policyMix.expected p = .established ↔
      (p.targetsVeterans = .established ∧ p.governmentPromotion = .established ∧
        p.marketGuidance = .established ∧ p.socialSupport = .established) ∧
      (p.encouragement = .established ∧ p.assistance = .established) := by
  simp only [policyMix, FactStatus.and_eq_established_iff]

theorem policy_mix_excluded (p : PolicyFacts) :
    policyMix.expected p = .negated ↔
      (p.targetsVeterans = .negated ∨ p.governmentPromotion = .negated ∨
        p.marketGuidance = .negated ∨ p.socialSupport = .negated) ∨
      (p.encouragement = .negated ∨ p.assistance = .negated) := by
  simp only [policyMix, FactStatus.and_eq_negated_iff]

/-! ## 第39条 政府指导服务与主管部门协作 -/

@[legal_model] def governmentGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := guidanceClause.reading.source
     methods := [.literal]
     conclusion := "该级人民政府在加强退役军人就业创业指导或者服务方面存在缺口。"
     scopeNote := "各级均适用，指导与服务均针对退役军人就业创业。"
     externalFacts := ["是否人民政府，是否加强了所涉指导、服务工作。"] },
    fun government guidance services => government.and (guidance.and services).not⟩

theorem government_gap_iff (g i s : FactStatus) :
    governmentGap.expected g i s = .established ↔
      g = .established ∧ (i = .negated ∨ s = .negated) := by
  simp only [governmentGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem government_gap_excluded (g i s : FactStatus) :
    governmentGap.expected g i s = .negated ↔
      g = .negated ∨ (i = .established ∧ s = .established) := by
  simp only [governmentGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure DepartmentWork where
  localVeteransDepartment : FactStatus
  countyOrAbove : FactStatus
  outreach : FactStatus
  organizing : FactStatus
  coordination : FactStatus
  withDepartments : FactStatus
  specialFair : FactStatus
  otherForm : FactStatus
  recommendations : FactStatus
  careerGuidance : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def departmentGap : LegalModel (DepartmentWork → FactStatus) :=
  ⟨{ source := coordinationClause.reading.source
     methods := [.literal]
     conclusion := "地方退役军人工作主管部门在本款明列的就业创业工作中存在缺口。"
     scopeNote := "县级包括本级。专场招聘会与其他适当形式可以替代。只核明列事项，不考察最终录用。"
     externalFacts := ["是否地方人民政府退役军人工作主管部门，所属政府是否县级以上。",
       "是否就退役军人就业创业加强宣传、组织、协调，是否会同有关部门。",
       "是否采取退役军人专场招聘会或其他适当形式，是否开展就业推荐、职业指导以帮助就业。"] },
    fun d => (d.localVeteransDepartment.and d.countyOrAbove).and
      (((d.outreach.and d.organizing).and d.coordination).and
        ((d.withDepartments.and (d.specialFair.or d.otherForm)).and
          (d.recommendations.and d.careerGuidance))).not⟩

theorem department_gap_iff (d : DepartmentWork) :
    departmentGap.expected d = .established ↔
      (d.localVeteransDepartment = .established ∧ d.countyOrAbove = .established) ∧
      (((d.outreach = .negated ∨ d.organizing = .negated) ∨ d.coordination = .negated) ∨
       ((d.withDepartments = .negated ∨ (d.specialFair = .negated ∧ d.otherForm = .negated)) ∨
        (d.recommendations = .negated ∨ d.careerGuidance = .negated))) := by
  simp only [departmentGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem department_gap_excluded (d : DepartmentWork) :
    departmentGap.expected d = .negated ↔
      (d.localVeteransDepartment = .negated ∨ d.countyOrAbove = .negated) ∨
      (((d.outreach = .established ∧ d.organizing = .established) ∧
        d.coordination = .established) ∧
       ((d.withDepartments = .established ∧ (d.specialFair = .established ∨
         d.otherForm = .established)) ∧
        (d.recommendations = .established ∧ d.careerGuidance = .established))) := by
  simp only [departmentGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem other_form_without_fair :
    let d : DepartmentWork :=
      ⟨.established, .established, .established, .established, .established, .established,
       .negated, .established, .established, .established⟩
    departmentGap.expected d = .negated ∧
    departmentGap.expected { d with otherForm := .undetermined } = .undetermined ∧
    departmentGap.expected { d with otherForm := .negated } = .established ∧
    departmentGap.expected { d with withDepartments := .negated } = .established ∧
    departmentGap.expected { d with careerGuidance := .negated } = .established := by decide

theorem levels_not_interchangeable :
    let d : DepartmentWork :=
      ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
       .negated, .negated⟩
    governmentGap.expected .established .established .negated = .established ∧
    departmentGap.expected d = .negated ∧
    departmentGap.expected { d with countyOrAbove := .established } = .established := by decide

/-! ## 第40条 评定路径与优先享受条件 -/

@[legal_model] structure PriorityFacts where
  disabledVeteran : FactStatus
  wartimeCause : FactStatus
  dutyCause : FactStatus
  illnessCause : FactStatus
  ratedInService : FactStatus
  laterSupplement : FactStatus
  laterReassessment : FactStatus
  workAbility : FactStatus
  employmentIntent : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def policyPriority : LegalModel (PriorityFacts → FactStatus) :=
  ⟨{ source := priorityClause.reading.source
     methods := [.literal]
     conclusion := "残疾退役军人具备本条优先享受国家规定的残疾人就业优惠政策的条件。"
     scopeNote := "服现役期间评定和退役后依法补评、重新评定列举受益群体，不要求同一人经历全部路径。"
     externalFacts := ["是否残疾退役军人，服现役期间是否因战、因公或因病致残并被评定残疾等级。",
       "退役后是否已依法补评或重新评定残疾等级。评定是否合法有效依适用规定核实。",
       "是否有劳动能力，是否有就业意愿。"] },
    fun x => (x.disabledVeteran.and
      ((((x.wartimeCause.or x.dutyCause).or x.illnessCause).and x.ratedInService).or
        (x.laterSupplement.or x.laterReassessment))).and
      (x.workAbility.and x.employmentIntent)⟩

theorem policy_priority_iff (x : PriorityFacts) :
    policyPriority.expected x = .established ↔
      (x.disabledVeteran = .established ∧
       ((((x.wartimeCause = .established ∨ x.dutyCause = .established) ∨
         x.illnessCause = .established) ∧ x.ratedInService = .established) ∨
        (x.laterSupplement = .established ∨ x.laterReassessment = .established))) ∧
      (x.workAbility = .established ∧ x.employmentIntent = .established) := by
  simp only [policyPriority, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem policy_priority_excluded (x : PriorityFacts) :
    policyPriority.expected x = .negated ↔
      (x.disabledVeteran = .negated ∨
       ((((x.wartimeCause = .negated ∧ x.dutyCause = .negated) ∧
         x.illnessCause = .negated) ∨ x.ratedInService = .negated) ∧
        (x.laterSupplement = .negated ∧ x.laterReassessment = .negated))) ∨
      (x.workAbility = .negated ∨ x.employmentIntent = .negated) := by
  simp only [policyPriority, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem supplemental_rating_still_needs_intent :
    let x : PriorityFacts :=
      ⟨.established, .negated, .established, .negated, .negated,
       .established, .negated, .established, .established⟩
    policyPriority.expected x = .established ∧
    policyPriority.expected { x with laterSupplement := .undetermined } = .undetermined ∧
    policyPriority.expected { x with employmentIntent := .negated } = .negated ∧
    policyPriority.expected { x with workAbility := .undetermined } = .undetermined := by decide

/-! ## 第41条 公共服务、社会鼓励与失业保险 -/

@[legal_model] def freeServiceGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := placementClause.reading.source
     methods := [.literal]
     conclusion := "公共人力资源服务机构未向退役军人免费提供本款范围内的所核服务。"
     scopeNote := "逐项核实职业介绍、创业指导等应提供的服务。优惠收费不等于免费。"
     externalFacts := ["是否公共人力资源服务机构，受服务者是否退役军人，所核项目是否属于应提供的服务。",
       "是否已经提供该服务，是否免费。"] },
    fun publicProvider veteran covered provided free =>
      (publicProvider.and (veteran.and covered)).and (provided.and free).not⟩

theorem free_gap_iff (p v c s f : FactStatus) :
    freeServiceGap.expected p v c s f = .established ↔
      (p = .established ∧ v = .established ∧ c = .established) ∧
        (s = .negated ∨ f = .negated) := by
  simp only [freeServiceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem free_gap_excluded (p v c s f : FactStatus) :
    freeServiceGap.expected p v c s f = .negated ↔
      (p = .negated ∨ v = .negated ∨ c = .negated) ∨
        (s = .established ∧ f = .established) := by
  simp only [freeServiceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def encouragedOffer :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := discountClause.reading.source
     methods := [.literal]
     conclusion := "所核服务属于国家鼓励提供的免费或优惠服务。"
     scopeNote := "仅核鼓励范围，不推导当然收费许可或普遍免费义务。"
     externalFacts := ["提供者是否经营性人力资源服务机构、社会组织，是否为退役军人就业创业提供服务。",
       "服务是否免费或给予优惠。"] },
    fun commercial social forVeterans free reduced =>
      (commercial.or social).and (forVeterans.and (free.or reduced))⟩

theorem encouraged_offer_iff (c s v f r : FactStatus) :
    encouragedOffer.expected c s v f r = .established ↔
      (c = .established ∨ s = .established) ∧
        (v = .established ∧ (f = .established ∨ r = .established)) := by
  simp only [encouragedOffer, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem encouraged_offer_excluded (c s v f r : FactStatus) :
    encouragedOffer.expected c s v f r = .negated ↔
      (c = .negated ∧ s = .negated) ∨ (v = .negated ∨ (f = .negated ∧ r = .negated)) := by
  simp only [encouragedOffer, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem discount_is_not_free :
    freeServiceGap.expected .established .established .established .established .negated =
      .established ∧
    encouragedOffer.expected .established .negated .established .negated .established =
      .established ∧
    encouragedOffer.expected .negated .established .established .negated .established =
      .established ∧
    freeServiceGap.expected .established .established .established .established .undetermined =
      .undetermined := by decide

@[legal_model] def insuranceRoute :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := insuranceClause.reading.source
     methods := [.literal]
     conclusion := "符合本款规定的退役军人失业保险待遇路径。"
     scopeNote := "只核本款。求职登记须先行完成，不能仅凭登记推定获付。具体标准及其他路径另查。"
     externalFacts := ["是否退役军人，是否未能及时就业，是否已在人力资源和社会保障部门办理求职登记。",
       "安置方式、参保缴费等按具体适用规定核实后，是否满足其余待遇条件。"] },
    fun veteran notTimely registered otherRequirements =>
      (veteran.and notTimely).and (registered.and otherRequirements)⟩

theorem insurance_route_iff (v u r e : FactStatus) :
    insuranceRoute.expected v u r e = .established ↔
      (v = .established ∧ u = .established) ∧ (r = .established ∧ e = .established) := by
  simp only [insuranceRoute, FactStatus.and_eq_established_iff]

theorem insurance_route_excluded (v u r e : FactStatus) :
    insuranceRoute.expected v u r e = .negated ↔
      (v = .negated ∨ u = .negated) ∨ (r = .negated ∨ e = .negated) := by
  simp only [insuranceRoute, FactStatus.and_eq_negated_iff]

theorem registration_alone_insufficient :
    insuranceRoute.expected .established .established .established .undetermined =
      .undetermined ∧
    insuranceRoute.expected .established .established .established .negated = .negated ∧
    insuranceRoute.expected .established .established .negated .established = .negated ∧
    insuranceRoute.expected .established .established .established .established =
      .established := by decide

theorem employment_measure_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_026", "2020-11-11", ArticleId.ordinary n, p⟩
    [policyClause.reading, guidanceClause.reading, coordinationClause.reading, priorityClause.reading,
     placementClause.reading, discountClause.reading, insuranceClause.reading].map
      (·.source.provision) =
      [ref 38 "1", ref 39 "1", ref 39 "2", ref 40 "1", ref 41 "1", ref 41 "2", ref 41 "3"] := rfl

end CnLaw.Semantics.Social.VeteransProtection.EmploymentSupport
