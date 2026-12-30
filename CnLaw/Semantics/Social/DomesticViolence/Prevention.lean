import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 家庭暴力预防中的组织、协助与个别职责
《中华人民共和国反家庭暴力法》第8至12条，2015-12-27 通过，2016-03-01 施行。2026-12-30 核对。
https://www.pwccw.gd.gov.cn/gjzc/content/post_15416.html
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=91377

每次针对同一主体和同一在查事项。缺口成立只指本条所查工作有缺失，否定还可能表示不在此项范围。
事实认定、受害人意愿与隐私保护、特殊保护和其他处置或报案义务另核，不能用本专题替代。
-/

namespace CnLaw.Semantics.Social.DomesticViolence.Prevention
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive PreventionRule where
  | organize
  | assist
  | support
  | mediate
  | respond
  | care
  | refrain
  deriving Repr, DecidableEq

@[legal_model] def organizeClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 8) "1"
       "乡镇人民政府、街道办事处应当组织开展家庭暴力预防工作，居民委员会、村民委员会、社会工作服务机构应当予以配合协助。"
     methods := [.literal]
     conclusion := "乡镇人民政府、街道办事处应组织开展预防工作。"
     scopeNote := "核对负责组织者的工作，不以协助者到场推定组织职责已经履行。" },
    [.organize]⟩

@[legal_model] def organizeMapping : LegalModel.EnumerationMapping organizeClause :=
  organizeClause.mapSingleExplicit
    "乡镇人民政府、街道办事处应当组织开展家庭暴力预防工作，居民委员会、村民委员会、社会工作服务机构应当予以配合协助" [.organize]

@[norm_projection] def organizeProjection :
    LegalModel.EnumerationProjection organizeClause :=
  organizeMapping.statement .duty "乡镇人民政府、街道办事处"
    (decode := organizeMapping.decodeExact
      "组织开展家庭暴力预防工作"
      "乡镇人民政府、街道办事处应当组织开展家庭暴力预防工作，居民委员会、村民委员会、社会工作服务机构应当予以配合协助")
    (wrongActors := ["居民委员会"])

@[legal_model] def assistClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 8) "1"
       "居民委员会、村民委员会、社会工作服务机构应当予以配合协助。"
     methods := [.literal]
     conclusion := "列举的三类主体应配合协助基层预防工作。"
     scopeNote := "针对所核预防工作逐一核对协助者，不能要求其替代组织者。" },
    [.assist]⟩

@[legal_model] def assistMapping : LegalModel.EnumerationMapping assistClause :=
  assistClause.mapSingleExplicit
    "居民委员会、村民委员会、社会工作服务机构应当予以配合协助" [.assist]

@[norm_projection] def assistProjection :
    LegalModel.EnumerationProjection assistClause :=
  assistMapping.statement .duty "居民委员会、村民委员会、社会工作服务机构"
    (decode := assistMapping.decodeExact
      "予以配合协助"
      "居民委员会、村民委员会、社会工作服务机构应当予以配合协助")
    (wrongActors := ["街道办事处"])

@[legal_model] def supportClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 9) "1"
       "各级人民政府应当支持社会工作服务机构等社会组织开展心理健康咨询、家庭关系指导、家庭暴力预防知识教育等服务。"
     methods := [.literal]
     conclusion := "各级人民政府应支持社会组织开展预防服务。"
     scopeNote := "对象和服务均有举例，分别保留其他符合条件的情形。" },
    [.support]⟩

@[legal_model] def supportMapping : LegalModel.EnumerationMapping supportClause :=
  supportClause.mapSingleExplicit
    "各级人民政府应当支持社会工作服务机构等社会组织开展心理健康咨询、家庭关系指导、家庭暴力预防知识教育等服务" [.support]

@[norm_projection] def supportProjection :
    LegalModel.EnumerationProjection supportClause :=
  supportMapping.statement .duty "各级人民政府"
    (decode := supportMapping.decodeExact
      "支持社会工作服务机构等社会组织开展心理健康咨询、家庭关系指导、家庭暴力预防知识教育等服务"
      "各级人民政府应当支持社会工作服务机构等社会组织开展心理健康咨询、家庭关系指导、家庭暴力预防知识教育等服务")
    (wrongActors := ["一般用人单位"])

@[legal_model] def mediateClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 10) "1"
       "人民调解组织应当依法调解家庭纠纷，预防和减少家庭暴力的发生。"
     methods := [.literal]
     conclusion := "人民调解组织依法调解家庭纠纷，以预防和减少家庭暴力。"
     scopeNote := "限可依法调解的家庭纠纷，不要求达成协议或保证今后没有暴力。" },
    [.mediate]⟩

@[legal_model] def mediateMapping : LegalModel.EnumerationMapping mediateClause :=
  mediateClause.mapSingleExplicit
    "人民调解组织应当依法调解家庭纠纷，预防和减少家庭暴力的发生" [.mediate]

@[norm_projection] def mediateProjection :
    LegalModel.EnumerationProjection mediateClause :=
  mediateMapping.statement .duty "人民调解组织"
    (decode := mediateMapping.decodeExact
      "依法调解家庭纠纷，预防和减少家庭暴力的发生"
      "人民调解组织应当依法调解家庭纠纷，预防和减少家庭暴力的发生")
    (wrongActors := ["一般用人单位"])

@[legal_model] def respondClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 11) "1"
       "用人单位发现本单位人员有家庭暴力情况的，应当给予批评教育，并做好家庭矛盾的调解、化解工作。"
     methods := [.literal]
     conclusion := "用人单位发现本单位人员有家庭暴力情况的，应给予批评教育并做好家庭矛盾的调解、化解工作。"
     scopeNote := "各项工作要求另核，不由发现情况认定具体人员为加害人。" },
    [.respond]⟩

@[legal_model] def respondMapping : LegalModel.EnumerationMapping respondClause :=
  respondClause.mapSingleExplicit
    "用人单位发现本单位人员有家庭暴力情况的，应当给予批评教育，并做好家庭矛盾的调解、化解工作" [.respond]

@[norm_projection] def respondProjection :
    LegalModel.EnumerationProjection respondClause :=
  respondMapping.statement .duty "用人单位"
    (decode := respondMapping.decodeExact
      "发现本单位人员有家庭暴力情况的，给予批评教育，并做好家庭矛盾的调解、化解工作"
      "用人单位发现本单位人员有家庭暴力情况的，应当给予批评教育，并做好家庭矛盾的调解、化解工作")
    (prerequisites := ["发现本单位人员有家庭暴力情况"])
    (wrongActors := ["人民调解组织"])

@[legal_model] def careClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 12) "1"
       "未成年人的监护人应当以文明的方式进行家庭教育，依法履行监护和教育职责，不得实施家庭暴力。"
     methods := [.literal]
     conclusion := "监护人应文明开展家庭教育并依法履行监护和教育职责。"
     scopeNote := "只核对未成年人的监护人，积极职责分别取证。" },
    [.care]⟩

@[legal_model] def careMapping : LegalModel.EnumerationMapping careClause :=
  careClause.mapSingleExplicit
    "未成年人的监护人应当以文明的方式进行家庭教育，依法履行监护和教育职责，不得实施家庭暴力" [.care]

@[norm_projection] def careProjection :
    LegalModel.EnumerationProjection careClause :=
  careMapping.statement .duty "未成年人的监护人"
    (decode := careMapping.decodeExact
      "以文明的方式进行家庭教育，依法履行监护和教育职责"
      "未成年人的监护人应当以文明的方式进行家庭教育，依法履行监护和教育职责，不得实施家庭暴力")
    (wrongActors := ["一般用人单位"])

@[legal_model] def refrainClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2015-12-27"⟩ (ArticleId.ordinary 12) "1"
       "不得实施家庭暴力。"
     methods := [.literal]
     conclusion := "未成年人的监护人不得实施家庭暴力。"
     scopeNote := "单独核对实施家庭暴力事实，不由教育方式不当直接推认。" },
    [.refrain]⟩

@[legal_model] def refrainMapping : LegalModel.EnumerationMapping refrainClause :=
  refrainClause.mapSingleExplicit
    "不得实施家庭暴力" [.refrain]

@[norm_projection] def refrainProjection :
    LegalModel.EnumerationProjection refrainClause :=
  refrainMapping.statement .prohibition "未成年人的监护人"
    (decode := refrainMapping.decodeExact
      "不得实施家庭暴力"
      "不得实施家庭暴力")
    (wrongActors := ["一般用人单位"])

example :
    [organizeClause.expected, assistClause.expected, supportClause.expected,
     mediateClause.expected, respondClause.expected, careClause.expected,
     refrainClause.expected].flatten =
     [.organize, .assist, .support, .mediate, .respond,
     .care, .refrain] := rfl

/-! ## 第8条 组织者与协助者分别核对 -/

@[legal_model] def organizingGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := organizeClause.reading.source
     methods := [.literal]
     conclusion := "所核乡镇政府或街道办事处未组织开展家庭暴力预防工作。"
     scopeNote := "在所核辖区和期间内判断，不以一次活动的有无替代整体核查。"
     externalFacts := ["是否乡镇人民政府，是否街道办事处，是否组织开展预防工作。"] },
    fun township street organized => (township.or street).and organized.not⟩

theorem organizing_gap_iff (t s o : FactStatus) :
    organizingGap.expected t s o = .established ↔
      (t = .established ∨ s = .established) ∧ o = .negated := by
  simp only [organizingGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem organizing_gap_excluded (t s o : FactStatus) :
    organizingGap.expected t s o = .negated ↔
      (t = .negated ∧ s = .negated) ∨ o = .established := by
  simp only [organizingGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

@[legal_model] structure Assistance where
  residentsCommittee : FactStatus
  villagersCommittee : FactStatus
  socialWorkProvider : FactStatus
  workToAssist : FactStatus
  assisted : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def assistanceGap : LegalModel (Assistance → FactStatus) :=
  ⟨{ source := assistClause.reading.source
     methods := [.literal]
     conclusion := "所核协助主体未对相关预防工作予以配合协助。"
     scopeNote := "须有本次可核的预防工作，不另设收到正式邀请这一前提。"
     externalFacts := ["是否居委会、村委会或社会工作服务机构。",
       "是否有与该主体相关的预防工作，是否已配合协助。"] },
    fun c => (((c.residentsCommittee.or c.villagersCommittee).or c.socialWorkProvider).and
      c.workToAssist).and c.assisted.not⟩

theorem assistance_gap_iff (c : Assistance) :
    assistanceGap.expected c = .established ↔
      (((c.residentsCommittee = .established ∨ c.villagersCommittee = .established) ∨
        c.socialWorkProvider = .established) ∧ c.workToAssist = .established) ∧
      c.assisted = .negated := by
  simp only [assistanceGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem assistance_gap_excluded (c : Assistance) :
    assistanceGap.expected c = .negated ↔
      (((c.residentsCommittee = .negated ∧ c.villagersCommittee = .negated) ∧
        c.socialWorkProvider = .negated) ∨ c.workToAssist = .negated) ∨
      c.assisted = .established := by
  simp only [assistanceGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem organized_but_assistance_open :
    organizingGap.expected .negated .established .established = .negated ∧
    assistanceGap.expected
      ⟨.negated, .established, .negated, .established, .negated⟩ = .established ∧
    assistanceGap.expected
      ⟨.negated, .established, .negated, .undetermined, .negated⟩ = .undetermined := by decide

theorem local_sources :
    [organizeClause.reading, assistClause.reading].map (·.source.provision) =
      List.replicate 2 ⟨.registered "cn_06_023", "2015-12-27", ArticleId.ordinary 8, "1"⟩ := rfl

/-! ## 第9条 支持的对象和服务均非封闭列举 -/

@[legal_model] structure Service where
  government : FactStatus
  socialWorkProvider : FactStatus
  otherSocialOrganization : FactStatus
  counselling : FactStatus
  familyGuidance : FactStatus
  preventionEducation : FactStatus
  otherQualifyingService : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def supportScope : LegalModel (Service → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "所核政府、开展服务的社会组织及服务事项落入支持职责的范围。"
     scopeNote := "两个其他项都须正面核实。范围成立不产生单个项目的拨款请求权。"
     externalFacts := ["是否人民政府，服务主体是否社会工作服务机构或其他符合条件的社会组织。",
       "所查服务是否心理健康咨询、家庭关系指导、家庭暴力预防知识教育或其他符合本条的服务。"] },
    fun c => (c.government.and (c.socialWorkProvider.or c.otherSocialOrganization)).and
      ((c.counselling.or c.familyGuidance).or (c.preventionEducation.or c.otherQualifyingService))⟩

theorem support_scope_iff (c : Service) :
    supportScope.expected c = .established ↔
      (c.government = .established ∧
        (c.socialWorkProvider = .established ∨ c.otherSocialOrganization = .established)) ∧
      ((c.counselling = .established ∨ c.familyGuidance = .established) ∨
        (c.preventionEducation = .established ∨ c.otherQualifyingService = .established)) := by
  simp only [supportScope, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem support_scope_excluded (c : Service) :
    supportScope.expected c = .negated ↔
      (c.government = .negated ∨
        (c.socialWorkProvider = .negated ∧ c.otherSocialOrganization = .negated)) ∨
      ((c.counselling = .negated ∧ c.familyGuidance = .negated) ∧
        (c.preventionEducation = .negated ∧ c.otherQualifyingService = .negated)) := by
  simp only [supportScope, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem both_lists_remain_open :
    let c : Service :=
      ⟨.established, .negated, .established, .negated, .negated, .negated, .established⟩
    supportScope.expected c = .established ∧
    supportScope.expected { c with otherQualifyingService := .undetermined } = .undetermined ∧
    supportScope.expected { c with otherSocialOrganization := .negated } = .negated := by decide

theorem service_source :
    supportClause.reading.source.provision =
      ⟨.registered "cn_06_023", "2015-12-27", ArticleId.ordinary 9, "1"⟩ := rfl

/-! ## 第10条 依法调解的边界 -/

@[legal_model] structure Mediation where
  peoplesMediationBody : FactStatus
  familyDispute : FactStatus
  expressRefusal : FactStatus
  otherLegalConditions : FactStatus
  mediationWork : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def mediationGap : LegalModel (Mediation → FactStatus) :=
  ⟨{ source := mediateClause.reading.source
     methods := [.literal]
     conclusion := "在可依法开展人民调解的家庭纠纷中，所核调解组织缺少应做的调解工作。"
     scopeNote := "依法的外部认定须考虑自愿、平等。明确拒绝排除本处未调解缺口，不能由没有拒绝推定同意。"
     externalFacts := ["是否人民调解组织，是否家庭纠纷，是否一方已明确拒绝。",
       "是否具备其余法定条件及本次工作依据，是否已依法开展调解工作。"] },
    fun c => ((c.peoplesMediationBody.and c.familyDispute).and
      (c.expressRefusal.not.and c.otherLegalConditions)).and c.mediationWork.not⟩

theorem mediation_gap_iff (c : Mediation) :
    mediationGap.expected c = .established ↔
      ((c.peoplesMediationBody = .established ∧ c.familyDispute = .established) ∧
        (c.expressRefusal = .negated ∧ c.otherLegalConditions = .established)) ∧
      c.mediationWork = .negated := by
  simp only [mediationGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem mediation_gap_excluded (c : Mediation) :
    mediationGap.expected c = .negated ↔
      ((c.peoplesMediationBody = .negated ∨ c.familyDispute = .negated) ∨
        (c.expressRefusal = .established ∨ c.otherLegalConditions = .negated)) ∨
      c.mediationWork = .established := by
  simp only [mediationGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem refusal_and_missing_consent :
    let c : Mediation := ⟨.established, .established, .established, .undetermined, .negated⟩
    mediationGap.expected c = .negated ∧
    mediationGap.expected { c with expressRefusal := .negated } = .undetermined ∧
    mediationGap.expected
      { c with expressRefusal := .negated, otherLegalConditions := .established } =
        .established := by decide

theorem mediation_source :
    mediateClause.reading.source.provision =
      ⟨.registered "cn_06_023", "2015-12-27", ArticleId.ordinary 10, "1"⟩ := rfl

/-! ## 第11条 单位发现与后续工作 -/

@[legal_model] structure Workplace where
  employer : FactStatus
  ownPersonnel : FactStatus
  discoveredViolence : FactStatus
  criticismAndEducation : FactStatus
  mediationEfforts : FactStatus
  resolutionEfforts : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def employerGap : LegalModel (Workplace → FactStatus) :=
  ⟨{ source := respondClause.reading.source
     methods := [.literal]
     conclusion := "用人单位发现本单位人员有家庭暴力情况后，批评教育或调解、化解工作存在缺口。"
     scopeNote := "核查工作内容，允许一次工作同时满足多项。不得推成必须调解成功或必须批评受害人。"
     externalFacts := ["是否用人单位，是否本单位人员，该单位是否发现该人员有家庭暴力情况。",
       "批评教育、家庭矛盾调解和化解工作是否分别做到，含依法处理不宜调解情形的评价。"] },
    fun c => ((c.employer.and c.ownPersonnel).and c.discoveredViolence).and
      (c.criticismAndEducation.and (c.mediationEfforts.and c.resolutionEfforts)).not⟩

theorem employer_gap_iff (c : Workplace) :
    employerGap.expected c = .established ↔
      ((c.employer = .established ∧ c.ownPersonnel = .established) ∧
        c.discoveredViolence = .established) ∧
      (c.criticismAndEducation = .negated ∨
        (c.mediationEfforts = .negated ∨ c.resolutionEfforts = .negated)) := by
  simp only [employerGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem employer_gap_excluded (c : Workplace) :
    employerGap.expected c = .negated ↔
      ((c.employer = .negated ∨ c.ownPersonnel = .negated) ∨
        c.discoveredViolence = .negated) ∨
      (c.criticismAndEducation = .established ∧
        (c.mediationEfforts = .established ∧ c.resolutionEfforts = .established)) := by
  simp only [employerGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem criticism_alone_and_discovery :
    let c : Workplace :=
      ⟨.established, .established, .established, .established, .negated, .undetermined⟩
    employerGap.expected c = .established ∧
    employerGap.expected { c with discoveredViolence := .undetermined } = .undetermined ∧
    employerGap.expected { c with ownPersonnel := .negated } = .negated ∧
    employerGap.expected { c with mediationEfforts := .established } = .undetermined := by decide

theorem employer_source :
    respondClause.reading.source.provision =
      ⟨.registered "cn_06_023", "2015-12-27", ArticleId.ordinary 11, "1"⟩ := rfl

/-! ## 第12条 监护人的积极职责与禁令 -/

@[legal_model] structure Care where
  minor : FactStatus
  guardian : FactStatus
  civilFamilyEducation : FactStatus
  lawfulGuardianship : FactStatus
  lawfulEducation : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def careGap : LegalModel (Care → FactStatus) :=
  ⟨{ source := careClause.reading.source
     methods := [.literal]
     conclusion := "未成年人的监护人在文明开展家庭教育或依法履行监护、教育职责方面存在缺口。"
     scopeNote := "逐项看积极职责，不从这项缺口推定存在家庭暴力。"
     externalFacts := ["是否未成年人，所查对象是否为其监护人。",
       "家庭教育方式是否文明，监护和教育职责是否分别依法履行。"] },
    fun c => (c.minor.and c.guardian).and
      (c.civilFamilyEducation.and (c.lawfulGuardianship.and c.lawfulEducation)).not⟩

theorem care_gap_iff (c : Care) :
    careGap.expected c = .established ↔
      (c.minor = .established ∧ c.guardian = .established) ∧
      (c.civilFamilyEducation = .negated ∨
        (c.lawfulGuardianship = .negated ∨ c.lawfulEducation = .negated)) := by
  simp only [careGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem care_gap_excluded (c : Care) :
    careGap.expected c = .negated ↔
      (c.minor = .negated ∨ c.guardian = .negated) ∨
      (c.civilFamilyEducation = .established ∧
        (c.lawfulGuardianship = .established ∧ c.lawfulEducation = .established)) := by
  simp only [careGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def violatesBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := refrainClause.reading.source
     methods := [.literal]
     conclusion := "未成年人的监护人实施家庭暴力，违反本条禁令。"
     scopeNote := "仅核本条主体与禁令，不排除其他主体另受禁止，不推导具体处罚。"
     externalFacts := ["是否未成年人，该行为人是否其监护人，该行为人实施家庭暴力的事实是否成立。"] },
    fun minor guardian violence => (minor.and guardian).and violence⟩

theorem ban_iff (m g v : FactStatus) :
    violatesBan.expected m g v = .established ↔
      (m = .established ∧ g = .established) ∧ v = .established := by
  simp only [violatesBan, FactStatus.and_eq_established_iff]

theorem ban_excluded (m g v : FactStatus) :
    violatesBan.expected m g v = .negated ↔
      (m = .negated ∨ g = .negated) ∨ v = .negated := by
  simp only [violatesBan, FactStatus.and_eq_negated_iff]

theorem care_does_not_decide_violence :
    let c : Care := ⟨.established, .established, .negated, .established, .undetermined⟩
    careGap.expected c = .established ∧
    violatesBan.expected c.minor c.guardian .undetermined = .undetermined ∧
    violatesBan.expected c.minor c.guardian .negated = .negated ∧
    violatesBan.expected c.minor c.guardian .established = .established := by decide

theorem guardian_sources :
    [careClause.reading, refrainClause.reading].map (·.source.provision) =
      List.replicate 2 ⟨.registered "cn_06_023", "2015-12-27", ArticleId.ordinary 12, "1"⟩ := rfl

end CnLaw.Semantics.Social.DomesticViolence.Prevention
