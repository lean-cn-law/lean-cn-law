import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 助产人员履职与产后母婴保健
《中华人民共和国母婴保健法》第21、24条。2017-11-04 第二次修正，修正决定自 2017-11-05 施行。2026-12-31 核对。
https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214523931942/index.shtml
https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm

实施办法第24至28、37条和新生儿疾病筛查管理办法第11条仅用于说明边界。
https://www.jiangyin.gov.cn/doc/2025/06/25/1369741.shtml
https://www.nhc.gov.cn/wjw/c100221/202201/e3425f3067cb4beebd5a4007bb954f94/files/%E6%96%B0%E7%94%9F%E5%84%BF%E7%96%BE%E7%97%85%E7%AD%9B%E6%9F%A5%E7%AE%A1%E7%90%86%E5%8A%9E%E6%B3%95.pdf
具体服务对象、适用项目、专业要求与阶段性进度由外部核实，不判断诊疗过错或赔偿责任。
-/

namespace CnLaw.Semantics.Social.MaternalInfantHealth.DeliveryAndInfantServices
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive CareRule where
  | delivery
  | guidance
  | infancy
  deriving Repr, DecidableEq

@[legal_model] def deliveryClause : LegalModel (List CareRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 21) "1"
       "医师和助产人员应当严格遵守有关操作规程，提高助产技术和服务质量，预防和减少产伤。"
     methods := [.literal]
     conclusion := "医师和助产人员各按职责遵守规程，提高助产技术和服务质量，预防和减少产伤。"
     scopeNote := "核对人员履职，不能仅凭发生或未发生产伤倒推是否遵守操作规程。" },
    [.delivery]⟩

@[legal_model] def deliveryMapping : LegalModel.EnumerationMapping deliveryClause :=
  deliveryClause.mapSingleExplicit
    "医师和助产人员应当严格遵守有关操作规程，提高助产技术和服务质量，预防和减少产伤" [.delivery]

@[norm_projection] def deliveryProjection :
    LegalModel.EnumerationProjection deliveryClause :=
  deliveryMapping.statement .duty "医师和助产人员"
    (decode := deliveryMapping.decodeExact
      "严格遵守有关操作规程，提高助产技术和服务质量，预防和减少产伤"
      "医师和助产人员应当严格遵守有关操作规程，提高助产技术和服务质量，预防和减少产伤")
    (wrongActors := ["未参与助产的探视人员"])

@[legal_model] def guidanceClause : LegalModel (List CareRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 24) "1"
       "医疗保健机构为产妇提供科学育儿、合理营养和母乳喂养的指导。"
     methods := [.literal]
     conclusion := "医疗保健机构向产妇提供科学育儿、合理营养和母乳喂养三方面的指导。"
     scopeNote := "核对向该产妇提供的指导，不以其是否实际母乳喂养为条件。" },
    [.guidance]⟩

@[legal_model] def guidanceMapping : LegalModel.EnumerationMapping guidanceClause :=
  guidanceClause.mapSingleExplicit
    "医疗保健机构为产妇提供科学育儿、合理营养和母乳喂养的指导" [.guidance]

@[norm_projection] def guidanceProjection :
    LegalModel.EnumerationProjection guidanceClause :=
  guidanceMapping.statement .duty "医疗保健机构"
    (decode := guidanceMapping.decodeExact
      "为产妇提供科学育儿、合理营养和母乳喂养的指导"
      "医疗保健机构为产妇提供科学育儿、合理营养和母乳喂养的指导")
    (wrongActors := ["婴儿的监护人"])

@[legal_model] def infancyClause : LegalModel (List CareRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-04"⟩ (ArticleId.ordinary 24) "2"
       "医疗保健机构对婴儿进行体格检查和预防接种，逐步开展新生儿疾病筛查、婴儿多发病和常见病防治等医疗保健服务。"
     methods := [.literal]
     conclusion := "医疗保健机构对婴儿进行体格检查和预防接种，逐步开展新生儿疾病筛查、婴儿多发病和常见病防治等服务。"
     scopeNote := "分开核对具体婴儿的适用项目和机构在所查阶段的工作。具体实施条件另核。" },
    [.infancy]⟩

@[legal_model] def infancyMapping : LegalModel.EnumerationMapping infancyClause :=
  infancyClause.mapSingleExplicit
    "医疗保健机构对婴儿进行体格检查和预防接种，逐步开展新生儿疾病筛查、婴儿多发病和常见病防治等医疗保健服务" [.infancy]

@[norm_projection] def infancyProjection :
    LegalModel.EnumerationProjection infancyClause :=
  infancyMapping.statement .duty "医疗保健机构"
    (decode := infancyMapping.decodeExact
      "对婴儿进行体格检查和预防接种，逐步开展新生儿疾病筛查、婴儿多发病和常见病防治等医疗保健服务"
      "医疗保健机构对婴儿进行体格检查和预防接种，逐步开展新生儿疾病筛查、婴儿多发病和常见病防治等医疗保健服务")
    (wrongActors := ["单纯提供婴儿用品的商户"])

example :
    [deliveryClause.expected, guidanceClause.expected, infancyClause.expected].flatten =
     [.delivery, .guidance, .infancy] := rfl
/-! ## 助产人员的工作与产伤结果 -/

@[legal_model] structure DeliveryWork where
  physician : FactStatus
  midwiferyWorker : FactStatus
  responsibleForDelivery : FactStatus
  compliesWithProcedures : FactStatus
  improvesSkills : FactStatus
  improvesQuality : FactStatus
  preventsInjury : FactStatus
  reducesInjury : FactStatus
  deriving Repr, DecidableEq

/-- 防、减产伤查的是履职措施。技术和服务质量的提高按考察期间核实。 -/
@[legal_model] def deliveryGap : LegalModel (DeliveryWork → FactStatus) :=
  ⟨{ source := deliveryClause.reading.source
     methods := [.literal]
     conclusion := "承担助产工作的医师或助产人员在规程、技术、服务质量或防减产伤措施上有缺口。"
     scopeNote := "按各自分工核实，不要求一个人兼具两种身份。产伤是否发生不能替代履职事实。"
     externalFacts := ["所查人员属于医师或助产人员的事实，是否在其助产职责范围内。",
       "是否严格遵守相关操作规程，是否落实提高助产技术和提高服务质量的要求。",
       "是否落实预防产伤的措施、减少产伤的措施。"] },
    fun w => ((w.physician.or w.midwiferyWorker).and w.responsibleForDelivery).and
      ((w.compliesWithProcedures.and (w.improvesSkills.and w.improvesQuality)).and
        (w.preventsInjury.and w.reducesInjury)).not⟩

theorem delivery_gap_iff (w : DeliveryWork) :
    deliveryGap.expected w = .established ↔
      ((w.physician = .established ∨ w.midwiferyWorker = .established) ∧
        w.responsibleForDelivery = .established) ∧
      ((w.compliesWithProcedures = .negated ∨
        (w.improvesSkills = .negated ∨ w.improvesQuality = .negated)) ∨
        (w.preventsInjury = .negated ∨ w.reducesInjury = .negated)) := by
  simp only [deliveryGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem delivery_gap_excluded (w : DeliveryWork) :
    deliveryGap.expected w = .negated ↔
      ((w.physician = .negated ∧ w.midwiferyWorker = .negated) ∨
        w.responsibleForDelivery = .negated) ∨
      ((w.compliesWithProcedures = .established ∧
        (w.improvesSkills = .established ∧ w.improvesQuality = .established)) ∧
        (w.preventsInjury = .established ∧ w.reducesInjury = .established)) := by
  simp only [deliveryGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem separate_professional_roles :
    let w : DeliveryWork :=
      ⟨.negated, .established, .established, .negated, .established,
        .established, .established, .established⟩
    deliveryGap.expected w = .established ∧
    deliveryGap.expected { w with physician := .established, midwiferyWorker := .negated } =
      .established ∧
    deliveryGap.expected { w with responsibleForDelivery := .negated } = .negated ∧
    deliveryGap.expected { w with compliesWithProcedures := .undetermined } = .undetermined ∧
    deliveryGap.expected { w with compliesWithProcedures := .established } = .negated ∧
    deliveryGap.expected
      { w with compliesWithProcedures := .established, improvesQuality := .negated } =
      .established := by decide

theorem delivery_source :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary 21, p⟩
    deliveryClause.reading.source.provision = ref "1" := rfl

/-! ## 产妇指导与婴儿当期服务 -/

@[legal_model] structure Guidance where
  institution : FactStatus
  postpartumWoman : FactStatus
  childcare : FactStatus
  nutrition : FactStatus
  breastfeeding : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def guidanceGap : LegalModel (Guidance → FactStatus) :=
  ⟨{ source := guidanceClause.reading.source
     methods := [.literal]
     conclusion := "医疗保健机构为产妇提供的指导有缺项。"
     scopeNote := "核对向该产妇提供的内容，家庭如何实际喂养不能作为是否提供指导的依据。"
     externalFacts := ["所查主体为承担服务的医疗保健机构，对象为产妇。",
       "是否分别给予科学育儿、合理营养、母乳喂养指导。"] },
    fun g => (g.institution.and g.postpartumWoman).and
      ((g.childcare.and g.nutrition).and g.breastfeeding).not⟩

theorem guidance_gap_iff (g : Guidance) :
    guidanceGap.expected g = .established ↔
      (g.institution = .established ∧ g.postpartumWoman = .established) ∧
      ((g.childcare = .negated ∨ g.nutrition = .negated) ∨ g.breastfeeding = .negated) := by
  simp only [guidanceGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem guidance_gap_excluded (g : Guidance) :
    guidanceGap.expected g = .negated ↔
      (g.institution = .negated ∨ g.postpartumWoman = .negated) ∨
      ((g.childcare = .established ∧ g.nutrition = .established) ∧
        g.breastfeeding = .established) := by
  simp only [guidanceGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

@[legal_model] structure InfantCare where
  institution : FactStatus
  infant : FactStatus
  examinationDue : FactStatus
  examined : FactStatus
  immunizationDue : FactStatus
  immunized : FactStatus
  deriving Repr, DecidableEq

/-- 两类项目分开核定当期适用性，包括机构分工和依法应遵守的条件。 -/
@[legal_model] def infantGap : LegalModel (InfantCare → FactStatus) :=
  ⟨{ source := infancyClause.reading.source
     methods := [.literal]
     conclusion := "医疗保健机构对所查婴儿当期应进行的体格检查或预防接种有缺项。"
     scopeNote := "检查和接种不必同时到期。按规定的程序、项目及具体适用条件外核，不判断监护人的责任。"
     externalFacts := ["医疗保健机构身份与婴儿身份。",
       "本期应由该机构对该婴儿实施的体格检查是否已到期，是否按要求实施。",
       "本期应由该机构对该婴儿进行的预防接种是否已到期，是否按要求实施。"] },
    fun c => (c.institution.and c.infant).and
      ((c.examinationDue.and c.examined.not).or (c.immunizationDue.and c.immunized.not))⟩

theorem infant_gap_iff (c : InfantCare) :
    infantGap.expected c = .established ↔
      (c.institution = .established ∧ c.infant = .established) ∧
      ((c.examinationDue = .established ∧ c.examined = .negated) ∨
        (c.immunizationDue = .established ∧ c.immunized = .negated)) := by
  simp only [infantGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem infant_gap_excluded (c : InfantCare) :
    infantGap.expected c = .negated ↔
      (c.institution = .negated ∨ c.infant = .negated) ∨
      ((c.examinationDue = .negated ∨ c.examined = .established) ∧
        (c.immunizationDue = .negated ∨ c.immunized = .established)) := by
  simp only [infantGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem vaccination_not_due (c : InfantCare) (h : c.immunizationDue = .negated)
    (value : FactStatus) :
    infantGap.expected { c with immunized := value } = infantGap.expected c := by
  cases c with
  | mk a b d e f g =>
    change f = .negated at h
    subst f
    rfl

/-! ## 逐步开展的机构服务 -/

@[legal_model] structure ServiceStage where
  institution : FactStatus
  screeningRequired : FactStatus
  screeningProgress : FactStatus
  frequentRequired : FactStatus
  frequentProgress : FactStatus
  commonRequired : FactStatus
  commonProgress : FactStatus
  otherRequired : FactStatus
  otherProgress : FactStatus
  deriving Repr, DecidableEq

/-- 对照所查期间的适用要求核实进度。适用性不得由机构自行选择。 -/
@[legal_model] def progressGap : LegalModel (ServiceStage → FactStatus) :=
  ⟨{ source := infancyClause.reading.source
     methods := [.literal]
     conclusion := "医疗保健机构对本阶段应逐步开展的婴儿保健服务有未达到要求的项目。"
     scopeNote := "对象是机构服务工作。个别新生儿未受筛查不能单独说明机构未开展筛查。实施办法的具体要求另核。"
     externalFacts := ["医疗保健机构身份，依适用规范和职责核定的阶段性要求及落实情况。",
       "分别查新生儿疾病筛查、婴儿多发病防治、常见病防治和其他涵盖项目。本期是否有相应要求，进度是否符合要求。"] },
    fun p => p.institution.and
      (((p.screeningRequired.and p.screeningProgress.not).or
        (p.frequentRequired.and p.frequentProgress.not)).or
        ((p.commonRequired.and p.commonProgress.not).or
          (p.otherRequired.and p.otherProgress.not)))⟩

theorem progress_gap_iff (p : ServiceStage) :
    progressGap.expected p = .established ↔
      p.institution = .established ∧
      (((p.screeningRequired = .established ∧ p.screeningProgress = .negated) ∨
        (p.frequentRequired = .established ∧ p.frequentProgress = .negated)) ∨
       ((p.commonRequired = .established ∧ p.commonProgress = .negated) ∨
        (p.otherRequired = .established ∧ p.otherProgress = .negated))) := by
  simp only [progressGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem progress_gap_excluded (p : ServiceStage) :
    progressGap.expected p = .negated ↔
      p.institution = .negated ∨
      (((p.screeningRequired = .negated ∨ p.screeningProgress = .established) ∧
        (p.frequentRequired = .negated ∨ p.frequentProgress = .established)) ∧
       ((p.commonRequired = .negated ∨ p.commonProgress = .established) ∧
        (p.otherRequired = .negated ∨ p.otherProgress = .established))) := by
  simp only [progressGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem care_and_guidance_diverge :
    let g : Guidance := ⟨.established, .established, .established, .negated, .established⟩
    let c : InfantCare :=
      ⟨.established, .established, .established, .established, .negated, .undetermined⟩
    guidanceGap.expected g = .established ∧ infantGap.expected c = .negated ∧
    guidanceGap.expected { g with nutrition := .established } = .negated ∧
    infantGap.expected { c with examined := .negated } = .established ∧
    infantGap.expected { c with immunizationDue := .established } = .undetermined ∧
    infantGap.expected { c with immunizationDue := .established, immunized := .negated } =
      .established := by decide

theorem infant_and_program_diverge :
    let c : InfantCare :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    let p : ServiceStage :=
      ⟨.established, .established, .negated, .established, .established,
        .established, .established, .negated, .negated⟩
    infantGap.expected c = .negated ∧ progressGap.expected p = .established ∧
    progressGap.expected { p with screeningProgress := .undetermined } = .undetermined ∧
    progressGap.expected { p with screeningProgress := .established } = .negated ∧
    progressGap.expected
      { p with screeningProgress := .established, otherRequired := .established } =
      .established := by decide

theorem service_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_011", "2017-11-04", ArticleId.ordinary 24, p⟩
    [guidanceClause.reading, infancyClause.reading].map (·.source.provision) =
      [ref "1", ref "2"] := rfl

end CnLaw.Semantics.Social.MaternalInfantHealth.DeliveryAndInfantServices
