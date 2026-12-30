import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 科学技术普及法第26、27条 农民科技培训、农业科技服务与城乡科普协助
2024-12-25 修订公布并施行。2026-12-30 核对科技部文本及主席令第四十三号。
https://most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202412/t20241226_192778.html
https://wap.miit.gov.cn/xwfb/szyw/art/2024/art_720e5629484043c3b96ffde00da75ccb.html

按所查期间与主体分别判断。工作方向以具体举措核对，不把一次活动或结果变化直接等同于全部职责履行。
-/

namespace CnLaw.Semantics.Social.SciencePopularization.RuralAndUrbanOutreach
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive OutreachRule where
  | rural
  | services
  | urban
  deriving Repr, DecidableEq

@[legal_model] def ruralClause : LegalModel (List OutreachRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 26) "1"
       "农村基层群众性自治组织协助当地人民政府根据当地经济与社会发展的需要，围绕科学生产、文明健康生活，发挥农村科普组织、农村学校、基层医疗卫生机构等作用，开展科普工作，提升农民科学文化素质。"
     methods := [.literal]
     conclusion := "农村基层群众性自治组织协助当地政府依发展需要围绕科学生产、文明健康生活发挥相关组织机构作用，开展科普以提升农民科学文化素质。"
     scopeNote := "核实协助内容，不要求每次活动动员所有列举单位。" },
    [.rural]⟩

@[legal_model] def ruralMapping : LegalModel.EnumerationMapping ruralClause :=
  ruralClause.mapSingleExplicit
    "农村基层群众性自治组织协助当地人民政府根据当地经济与社会发展的需要，围绕科学生产、文明健康生活，发挥农村科普组织、农村学校、基层医疗卫生机构等作用，开展科普工作，提升农民科学文化素质" [.rural]

@[norm_projection] def ruralProjection :
    LegalModel.EnumerationProjection ruralClause :=
  ruralMapping.statement .duty "农村基层群众性自治组织"
    (decode := ruralMapping.decodeExact
      "协助当地人民政府开展科普工作，提升农民科学文化素质"
      "农村基层群众性自治组织协助当地人民政府根据当地经济与社会发展的需要，围绕科学生产、文明健康生活，发挥农村科普组织、农村学校、基层医疗卫生机构等作用，开展科普工作，提升农民科学文化素质")
    (prerequisites := ["根据当地经济与社会发展的需要", "围绕科学生产、文明健康生活"])
    (wrongActors := ["当地人民政府本身"])

@[legal_model] def servicesClause : LegalModel (List OutreachRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 26) "2"
       "各类农村经济组织、农业科研和技术推广机构、农民教育培训机构、农村专业技术协（学）会以及科技特派员等，应当开展农民科技培训和农业科技服务，结合推广先进适用技术和科技成果转化应用向农民普及科学技术。"
     methods := [.literal]
     conclusion := "各类农村经济组织、相关机构和协会、科技特派员等应开展农民科技培训和农业科技服务，结合技术推广与成果转化应用向农民科普。"
     scopeNote := "主体包含组织和个人，分别核实适用身份与履行。" },
    [.services]⟩

@[legal_model] def servicesMapping : LegalModel.EnumerationMapping servicesClause :=
  servicesClause.mapSingleExplicit
    "各类农村经济组织、农业科研和技术推广机构、农民教育培训机构、农村专业技术协（学）会以及科技特派员等，应当开展农民科技培训和农业科技服务，结合推广先进适用技术和科技成果转化应用向农民普及科学技术" [.services]

@[norm_projection] def servicesProjection :
    LegalModel.EnumerationProjection servicesClause :=
  servicesMapping.statement .duty "各类农村经济组织、农业科研和技术推广机构、农民教育培训机构、农村专业技术协（学）会以及科技特派员等"
    (decode := servicesMapping.decodeExact
      "开展农民科技培训和农业科技服务，结合推广先进适用技术和科技成果转化应用向农民普及科学技术"
      "各类农村经济组织、农业科研和技术推广机构、农民教育培训机构、农村专业技术协（学）会以及科技特派员等，应当开展农民科技培训和农业科技服务，结合推广先进适用技术和科技成果转化应用向农民普及科学技术")
    (wrongActors := ["仅为听课农民的个人"])

@[legal_model] def urbanClause : LegalModel (List OutreachRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 27) "1"
       "城市基层群众性自治组织协助当地人民政府利用当地科技、教育、文化、旅游、医疗卫生等资源，结合居民的生活、学习等需要开展科普活动，完善社区综合服务设施科普功能，提高科普服务质量和水平。"
     methods := [.literal]
     conclusion := "城市基层群众性自治组织协助当地政府利用本地资源并结合居民需要开展科普、完善社区综合服务设施科普功能、提高科普服务质量和水平。"
     scopeNote := "仅援引资源名称不证明已经利用，不从活动数量直接推定服务提升。" },
    [.urban]⟩

@[legal_model] def urbanMapping : LegalModel.EnumerationMapping urbanClause :=
  urbanClause.mapSingleExplicit
    "城市基层群众性自治组织协助当地人民政府利用当地科技、教育、文化、旅游、医疗卫生等资源，结合居民的生活、学习等需要开展科普活动，完善社区综合服务设施科普功能，提高科普服务质量和水平" [.urban]

@[norm_projection] def urbanProjection :
    LegalModel.EnumerationProjection urbanClause :=
  urbanMapping.statement .duty "城市基层群众性自治组织"
    (decode := urbanMapping.decodeExact
      "协助当地人民政府开展科普活动，完善社区综合服务设施科普功能，提高科普服务质量和水平"
      "城市基层群众性自治组织协助当地人民政府利用当地科技、教育、文化、旅游、医疗卫生等资源，结合居民的生活、学习等需要开展科普活动，完善社区综合服务设施科普功能，提高科普服务质量和水平")
    (prerequisites := ["利用当地科技、教育、文化、旅游、医疗卫生等资源", "结合居民的生活、学习等需要"])
    (wrongActors := ["接受服务的居民"])

example :
    [ruralClause.expected, servicesClause.expected, urbanClause.expected].flatten =
     [.rural, .services, .urban] := rfl

/-! ## 第26条第1款 农村基层科普协助 -/

@[legal_model] structure RuralWork where
  assistsLocalGovernment : FactStatus
  localDevelopmentNeeds : FactStatus
  scientificProduction : FactStatus
  healthyCivilizedLiving : FactStatus
  localParticipants : FactStatus
  farmerLiteracyWork : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def ruralGap : LegalModel (FactStatus → RuralWork → FactStatus) :=
  ⟨{ source := ruralClause.reading.source
     methods := [.literal]
     conclusion := "农村基层群众性自治组织协助当地政府的科普工作须结合发展需要，覆盖两类主题、发挥相关力量作用并着眼于农民科学文化素质。"
     scopeNote := "按职责和考察期核实整体工作。不能以一次活动没有覆盖所有主题为由直接断定整项工作缺失。"
     externalFacts := ["是否农村基层群众性自治组织、是否协助当地人民政府、是否结合当地经济与社会发展需要。",
       "是否分别围绕科学生产、文明健康生活，是否发挥农村科普组织、农村学校、基层医疗卫生机构等作用。",
       "是否开展旨在提升农民科学文化素质的科普工作。"] },
    fun rural w => rural.and
      ((w.assistsLocalGovernment.and w.localDevelopmentNeeds).and
        ((w.scientificProduction.and w.healthyCivilizedLiving).and
          (w.localParticipants.and w.farmerLiteracyWork))).not⟩

theorem rural_gap_iff (r : FactStatus) (w : RuralWork) :
    ruralGap.expected r w = .established ↔ r = .established ∧
      ((w.assistsLocalGovernment = .negated ∨ w.localDevelopmentNeeds = .negated) ∨
       (w.scientificProduction = .negated ∨ w.healthyCivilizedLiving = .negated) ∨
       w.localParticipants = .negated ∨ w.farmerLiteracyWork = .negated) := by
  simp only [ruralGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem rural_gap_excluded (r : FactStatus) (w : RuralWork) :
    ruralGap.expected r w = .negated ↔ r = .negated ∨
      ((w.assistsLocalGovernment = .established ∧ w.localDevelopmentNeeds = .established) ∧
       (w.scientificProduction = .established ∧ w.healthyCivilizedLiving = .established) ∧
       w.localParticipants = .established ∧ w.farmerLiteracyWork = .established) := by
  simp only [ruralGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem production_alone :
    let w : RuralWork :=
      ⟨.established, .established, .established, .negated, .established, .established⟩
    ruralGap.expected .established w = .established ∧
    ruralGap.expected .established { w with healthyCivilizedLiving := .undetermined } =
      .undetermined ∧
    ruralGap.expected .negated w = .negated := by decide

/-! ## 第26条第2款 向农民提供培训、服务和科普 -/

@[legal_model] structure Provider where
  ruralEconomicOrganization : FactStatus
  agriculturalResearch : FactStatus
  technologyExtension : FactStatus
  farmerEducation : FactStatus
  ruralTechnicalAssociation : FactStatus
  scienceCommissioner : FactStatus
  otherCovered : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def providerScope : LegalModel (Provider → FactStatus) :=
  ⟨{ source := servicesClause.reading.source
     methods := [.literal]
     conclusion := "各类农村经济组织、农业科研和技术推广机构、农民教育培训机构、农村专业技术协（学）会、科技特派员等分别可为本款主体。"
     scopeNote := "其他主体须有可核实的适用依据，不能因在农村活动便纳入，亦不把列举封闭。"
     externalFacts := ["同一主体是否分别具有各类列明身份，是否有其他依据认定为本款涵盖的主体。"] },
    fun p => ((p.ruralEconomicOrganization.or p.agriculturalResearch).or
      (p.technologyExtension.or p.farmerEducation)).or
      (p.ruralTechnicalAssociation.or (p.scienceCommissioner.or p.otherCovered))⟩

theorem provider_iff (p : Provider) :
    providerScope.expected p = .established ↔
      ((p.ruralEconomicOrganization = .established ∨ p.agriculturalResearch = .established) ∨
       p.technologyExtension = .established ∨ p.farmerEducation = .established) ∨
      p.ruralTechnicalAssociation = .established ∨ p.scienceCommissioner = .established ∨
      p.otherCovered = .established := by
  simp only [providerScope, FactStatus.or_eq_established_iff]

theorem provider_excluded (p : Provider) :
    providerScope.expected p = .negated ↔
      ((p.ruralEconomicOrganization = .negated ∧ p.agriculturalResearch = .negated) ∧
       p.technologyExtension = .negated ∧ p.farmerEducation = .negated) ∧
      p.ruralTechnicalAssociation = .negated ∧ p.scienceCommissioner = .negated ∧
      p.otherCovered = .negated := by
  simp only [providerScope, FactStatus.or_eq_negated_iff]

theorem open_provider_list :
    let p : Provider :=
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .undetermined⟩
    providerScope.expected p = .undetermined ∧
    providerScope.expected { p with otherCovered := .established } = .established ∧
    providerScope.expected { p with otherCovered := .negated } = .negated ∧
    providerScope.expected { p with scienceCommissioner := .established } =
      .established := by decide

@[legal_model] structure FarmerServices where
  farmerTraining : FactStatus
  agriculturalServices : FactStatus
  outreachToFarmers : FactStatus
  applicableTechnologyPromotion : FactStatus
  applicationOfResults : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def serviceGap : LegalModel (Provider → FarmerServices → FactStatus) :=
  ⟨{ source := servicesClause.reading.source
     methods := [.literal]
     conclusion := "适用主体应开展农民科技培训和农业科技服务，并结合推广先进适用技术及科技成果转化应用向农民科普。"
     scopeNote := "判断同一主体在核查期内的工作。不同要求可以在同一活动中落实，兼有多种身份不重复计数。"
     externalFacts := ["所查主体的本款身份事实，是否开展农民科技培训、农业科技服务。",
       "是否向农民普及科学技术，该科普是否分别结合推广先进适用技术、科技成果转化应用。"] },
    fun p s => (providerScope.expected p).and
      ((s.farmerTraining.and s.agriculturalServices).and
        (s.outreachToFarmers.and (s.applicableTechnologyPromotion.and s.applicationOfResults))).not⟩

theorem service_gap_iff (p : Provider) (s : FarmerServices) :
    serviceGap.expected p s = .established ↔ providerScope.expected p = .established ∧
      ((s.farmerTraining = .negated ∨ s.agriculturalServices = .negated) ∨
       s.outreachToFarmers = .negated ∨ s.applicableTechnologyPromotion = .negated ∨
       s.applicationOfResults = .negated) := by
  simp only [serviceGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem service_gap_excluded (p : Provider) (s : FarmerServices) :
    serviceGap.expected p s = .negated ↔ providerScope.expected p = .negated ∨
      ((s.farmerTraining = .established ∧ s.agriculturalServices = .established) ∧
       s.outreachToFarmers = .established ∧ s.applicableTechnologyPromotion = .established ∧
       s.applicationOfResults = .established) := by
  simp only [serviceGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem training_without_service :
    let p : Provider :=
      ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated⟩
    let s : FarmerServices := ⟨.established, .negated, .established, .established, .established⟩
    serviceGap.expected p s = .established ∧
    serviceGap.expected p { s with agriculturalServices := .undetermined } = .undetermined ∧
    serviceGap.expected p { s with agriculturalServices := .established } = .negated ∧
    serviceGap.expected p
      { s with agriculturalServices := .established, applicationOfResults := .negated } =
      .established := by decide

theorem independent_roles :
    ruralGap.expected .established
      ⟨.established, .established, .established, .established, .established, .established⟩ =
      .negated ∧
    serviceGap.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated⟩
      ⟨.negated, .established, .established, .established, .established⟩ = .established :=
  by decide

/-! ## 第27条 城市社区科普协助 -/

@[legal_model] structure UrbanWork where
  assistsLocalGovernment : FactStatus
  usesLocalResources : FactStatus
  meetsResidentNeeds : FactStatus
  outreachActivities : FactStatus
  communityFacilityFunction : FactStatus
  improvingService : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def urbanGap : LegalModel (FactStatus → UrbanWork → FactStatus) :=
  ⟨{ source := urbanClause.reading.source
     methods := [.literal]
     conclusion := "城市基层群众性自治组织协助当地政府利用本地资源，结合居民需要开展活动、完善社区综合服务设施科普功能并提高服务质量和水平。"
     scopeNote := "核实各项协助工作，不以一个社区活动场次直接推定已完善设施或提高服务。"
     externalFacts := ["是否城市基层群众性自治组织，是否协助当地政府，是否利用当地科技、教育、文化、旅游、医疗卫生等资源。",
       "是否结合居民生活、学习等需要，是否开展科普活动、完善社区综合服务设施科普功能并采取提高科普服务质量和水平的措施。"] },
    fun urban w => urban.and
      ((w.assistsLocalGovernment.and w.usesLocalResources).and
        ((w.meetsResidentNeeds.and w.outreachActivities).and
          (w.communityFacilityFunction.and w.improvingService))).not⟩

theorem urban_gap_iff (u : FactStatus) (w : UrbanWork) :
    urbanGap.expected u w = .established ↔ u = .established ∧
      ((w.assistsLocalGovernment = .negated ∨ w.usesLocalResources = .negated) ∨
       (w.meetsResidentNeeds = .negated ∨ w.outreachActivities = .negated) ∨
       w.communityFacilityFunction = .negated ∨ w.improvingService = .negated) := by
  simp only [urbanGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem urban_gap_excluded (u : FactStatus) (w : UrbanWork) :
    urbanGap.expected u w = .negated ↔ u = .negated ∨
      ((w.assistsLocalGovernment = .established ∧ w.usesLocalResources = .established) ∧
       (w.meetsResidentNeeds = .established ∧ w.outreachActivities = .established) ∧
       w.communityFacilityFunction = .established ∧ w.improvingService = .established) := by
  simp only [urbanGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem activity_without_facilities :
    let w : UrbanWork :=
      ⟨.established, .established, .established, .established, .negated, .established⟩
    urbanGap.expected .established w = .established ∧
    urbanGap.expected .established { w with communityFacilityFunction := .undetermined } =
      .undetermined ∧
    urbanGap.expected .established
      { w with communityFacilityFunction := .established, usesLocalResources := .negated } =
      .established ∧
    urbanGap.expected .negated w = .negated := by decide

theorem outreach_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_017", "2024-12-25", ArticleId.ordinary n, p⟩
    [ruralClause.reading, servicesClause.reading, urbanClause.reading].map
      (·.source.provision) = [ref 26 "1", ref 26 "2", ref 27 "1"] := rfl

end CnLaw.Semantics.Social.SciencePopularization.RuralAndUrbanOutreach
