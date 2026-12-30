import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 公共图书馆法第34至36条 少儿服务、无障碍服务、文献咨询与阅读推广
2018-10-26 修正并施行。2026-12-30 对照文化和旅游部法律文本及修改决定第十四项。
https://zwgk.mct.gov.cn/zfxxgkml/zcfg/fl/202012/t20201204_905426.html
https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html

分别判断公共图书馆属性、政府设立事实与地区条件。义务缺口只限所查事项，不推导行政责任。
-/

namespace CnLaw.Semantics.Administrative.PublicLibrary.ReadingAndTargetedServices
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive ServiceRule where
  | children
  | separate
  | access
  | consult
  | promotion
  deriving Repr, DecidableEq

@[legal_model] def childrenClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_067", "2018-10-26"⟩ (ArticleId.ordinary 34) "1"
       "政府设立的公共图书馆应当设置少年儿童阅览区域，根据少年儿童的特点配备相应的专业人员，开展面向少年儿童的阅读指导和社会教育活动，并为学校开展有关课外活动提供支持。"
     methods := [.literal]
     conclusion := "政府设立的公共图书馆须设少儿阅览区域、依少儿特点配专业人员、开展阅读指导和社会教育并支持学校有关课外活动。"
     scopeNote := "逐馆核对，不以地区另设少儿馆替代。" },
    [.children]⟩

@[legal_model] def childrenMapping : LegalModel.EnumerationMapping childrenClause :=
  childrenClause.mapSingleExplicit
    "政府设立的公共图书馆应当设置少年儿童阅览区域，根据少年儿童的特点配备相应的专业人员，开展面向少年儿童的阅读指导和社会教育活动，并为学校开展有关课外活动提供支持" [.children]

@[norm_projection] def childrenProjection :
    LegalModel.EnumerationProjection childrenClause :=
  childrenMapping.statement .duty "政府设立的公共图书馆"
    (decode := childrenMapping.decodeExact
      "设置少年儿童阅览区域，根据少年儿童的特点配备相应的专业人员，开展面向少年儿童的阅读指导和社会教育活动，并为学校开展有关课外活动提供支持"
      "政府设立的公共图书馆应当设置少年儿童阅览区域，根据少年儿童的特点配备相应的专业人员，开展面向少年儿童的阅读指导和社会教育活动，并为学校开展有关课外活动提供支持")
    (wrongActors := ["学校"])

@[legal_model] def separateClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_067", "2018-10-26"⟩ (ArticleId.ordinary 34) "1"
       "有条件的地区可以单独设立少年儿童图书馆。"
     methods := [.literal]
     conclusion := "有条件的地区可以单独设立少年儿童图书馆。"
     scopeNote := "不从可以设立推出必须设立。" },
    [.separate]⟩

@[legal_model] def separateMapping : LegalModel.EnumerationMapping separateClause :=
  separateClause.mapSingleExplicit
    "有条件的地区可以单独设立少年儿童图书馆" [.separate]

@[norm_projection] def separateProjection :
    LegalModel.EnumerationProjection separateClause :=
  separateMapping.statement .permission "有条件的地区"
    (decode := separateMapping.decodeExact
      "单独设立少年儿童图书馆"
      "有条件的地区可以单独设立少年儿童图书馆")
    (prerequisites := ["有条件的地区"])
    (wrongActors := ["个人读者"])

@[legal_model] def accessClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_067", "2018-10-26"⟩ (ArticleId.ordinary 34) "2"
       "政府设立的公共图书馆应当考虑老年人、残疾人等群体的特点，积极创造条件，提供适合其需要的文献信息、无障碍设施设备和服务等。"
     methods := [.literal]
     conclusion := "政府设立的公共图书馆要考虑有关群体特点并积极创造条件，提供适合需要的文献信息、无障碍设施设备和服务等。"
     scopeNote := "核实老年人、残疾人等相关群体的需求，不以普遍开放替代。" },
    [.access]⟩

@[legal_model] def accessMapping : LegalModel.EnumerationMapping accessClause :=
  accessClause.mapSingleExplicit
    "政府设立的公共图书馆应当考虑老年人、残疾人等群体的特点，积极创造条件，提供适合其需要的文献信息、无障碍设施设备和服务等" [.access]

@[norm_projection] def accessProjection :
    LegalModel.EnumerationProjection accessClause :=
  accessMapping.statement .duty "政府设立的公共图书馆"
    (decode := accessMapping.decodeExact
      "考虑老年人、残疾人等群体的特点，积极创造条件，提供适合其需要的文献信息、无障碍设施设备和服务等"
      "政府设立的公共图书馆应当考虑老年人、残疾人等群体的特点，积极创造条件，提供适合其需要的文献信息、无障碍设施设备和服务等")
    (wrongActors := ["到馆读者"])

@[legal_model] def consultClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_067", "2018-10-26"⟩ (ArticleId.ordinary 35) "1"
       "政府设立的公共图书馆应当根据自身条件，为国家机关制定法律、法规、政策和开展有关问题研究，提供文献信息和相关咨询服务。"
     methods := [.literal]
     conclusion := "政府设立的公共图书馆根据自身条件向开展规定工作的国家机关提供文献信息与相关咨询服务。"
     scopeNote := "按本馆实际条件判断两类服务，不另外设置一律免责的条件。" },
    [.consult]⟩

@[legal_model] def consultMapping : LegalModel.EnumerationMapping consultClause :=
  consultClause.mapSingleExplicit
    "政府设立的公共图书馆应当根据自身条件，为国家机关制定法律、法规、政策和开展有关问题研究，提供文献信息和相关咨询服务" [.consult]

@[norm_projection] def consultProjection :
    LegalModel.EnumerationProjection consultClause :=
  consultMapping.statement .duty "政府设立的公共图书馆"
    (decode := consultMapping.decodeExact
      "为国家机关制定法律、法规、政策和开展有关问题研究，提供文献信息和相关咨询服务"
      "政府设立的公共图书馆应当根据自身条件，为国家机关制定法律、法规、政策和开展有关问题研究，提供文献信息和相关咨询服务")
    (prerequisites := ["根据自身条件"])
    (wrongActors := ["书店"])

@[legal_model] def promotionClause : LegalModel (List ServiceRule) :=
  ⟨{ source := .inEdition ⟨"cn_04_067", "2018-10-26"⟩ (ArticleId.ordinary 36) "1"
       "公共图书馆应当通过开展阅读指导、读书交流、演讲诵读、图书互换共享等活动，推广全民阅读。"
     methods := [.literal]
     conclusion := "公共图书馆须通过开展阅读指导等活动推广全民阅读。"
     scopeNote := "列举的活动形式开放，仍须核实其推广全民阅读的实际用途。" },
    [.promotion]⟩

@[legal_model] def promotionMapping : LegalModel.EnumerationMapping promotionClause :=
  promotionClause.mapSingleExplicit
    "公共图书馆应当通过开展阅读指导、读书交流、演讲诵读、图书互换共享等活动，推广全民阅读" [.promotion]

@[norm_projection] def promotionProjection :
    LegalModel.EnumerationProjection promotionClause :=
  promotionMapping.statement .duty "公共图书馆"
    (decode := promotionMapping.decodeExact
      "通过开展阅读指导、读书交流、演讲诵读、图书互换共享等活动，推广全民阅读"
      "公共图书馆应当通过开展阅读指导、读书交流、演讲诵读、图书互换共享等活动，推广全民阅读")
    (wrongActors := ["学校教师"])

example :
    [childrenClause.expected, separateClause.expected, accessClause.expected,
     consultClause.expected, promotionClause.expected].flatten =
     [.children, .separate, .access, .consult, .promotion] := rfl

/-! ## 第34条 馆内义务和地区设馆许可 -/

@[legal_model] structure Library where
  publicLibrary : FactStatus
  governmentFounded : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure ChildrenServices where
  readingArea : FactStatus
  appropriateStaff : FactStatus
  readingGuidance : FactStatus
  socialEducation : FactStatus
  schoolSupport : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def childrenGap : LegalModel (Library → ChildrenServices → FactStatus) :=
  ⟨{ source := childrenClause.reading.source
     methods := [.literal]
     conclusion := "政府设立的公共图书馆在少儿阅览区域、相应专业人员、阅读指导、社会教育和学校课外活动支持中缺一项即有缺口。"
     scopeNote := "核实同一馆在所查期间的服务。另馆提供服务不能直接填补本馆缺项。"
     externalFacts := ["是否公共图书馆、是否由政府设立，是否设置少年儿童阅览区域并按其特点配备相应专业人员。",
       "是否开展面向少年儿童的阅读指导、社会教育活动，是否为学校开展有关课外活动提供支持。"] },
    fun l c => (l.publicLibrary.and l.governmentFounded).and
      ((c.readingArea.and c.appropriateStaff).and
        (c.readingGuidance.and (c.socialEducation.and c.schoolSupport))).not⟩

theorem children_gap_iff (l : Library) (c : ChildrenServices) :
    childrenGap.expected l c = .established ↔
      (l.publicLibrary = .established ∧ l.governmentFounded = .established) ∧
      ((c.readingArea = .negated ∨ c.appropriateStaff = .negated) ∨
       c.readingGuidance = .negated ∨ c.socialEducation = .negated ∨
       c.schoolSupport = .negated) := by
  simp only [childrenGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem children_gap_excluded (l : Library) (c : ChildrenServices) :
    childrenGap.expected l c = .negated ↔
      (l.publicLibrary = .negated ∨ l.governmentFounded = .negated) ∨
      ((c.readingArea = .established ∧ c.appropriateStaff = .established) ∧
       c.readingGuidance = .established ∧ c.socialEducation = .established ∧
       c.schoolSupport = .established) := by
  simp only [childrenGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def separatePermission : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := separateClause.reading.source
     methods := [.literal]
     conclusion := "地区具备条件时，可依本款单独设立少年儿童图书馆。"
     scopeNote := "判断本句许可范围，不以是否实际设立作前提，也不据此判断其他依据。"
     externalFacts := ["所查主体是否为地区，是否具备单独设立少年儿童图书馆的条件。"] },
    fun region conditions => region.and conditions⟩

theorem separate_permission_iff (r c : FactStatus) :
    (separatePermission.expected r c = .established ↔
      r = .established ∧ c = .established) ∧
    (separatePermission.expected r c = .negated ↔ r = .negated ∨ c = .negated) := by
  simp only [separatePermission, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

theorem no_substitution (conditions : FactStatus) :
    separatePermission.expected .established conditions = conditions ∧
    childrenGap.expected ⟨.established, .established⟩
      ⟨.negated, .established, .established, .established, .established⟩ = .established := by
  cases conditions <;> decide

theorem school_support_matters :
    let l : Library := ⟨.established, .established⟩
    let c : ChildrenServices :=
      ⟨.established, .established, .established, .established, .negated⟩
    childrenGap.expected l c = .established ∧
    childrenGap.expected l { c with schoolSupport := .undetermined } = .undetermined ∧
    childrenGap.expected l { c with schoolSupport := .established } = .negated := by decide

@[legal_model] structure Adaptation where
  characteristicsConsidered : FactStatus
  conditionsCreatedActively : FactStatus
  suitableResources : FactStatus
  accessibleFacilities : FactStatus
  suitableServices : FactStatus
  otherApplicableNeeds : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def accessGap : LegalModel (Library → Adaptation → FactStatus) :=
  ⟨{ source := accessClause.reading.source
     methods := [.literal]
     conclusion := "政府设立的公共图书馆应考虑相关群体特点、积极创造条件并提供适合需要的各项资源、设施设备和服务等。"
     scopeNote := "按老年人、残疾人等群体分别判断。积极创造条件核实实际举措，不要求预先具备全部条件。"
     externalFacts := ["公共图书馆及政府设立事实，所查群体的特点是否纳入考虑，是否积极创造条件。",
       "文献信息、无障碍设施设备、服务是否分别适合其需要，其他适用要求是否满足（查无其他要求时该项满足）。"] },
    fun l a => (l.publicLibrary.and l.governmentFounded).and
      ((a.characteristicsConsidered.and a.conditionsCreatedActively).and
        ((a.suitableResources.and a.accessibleFacilities).and
          (a.suitableServices.and a.otherApplicableNeeds))).not⟩

theorem access_gap_iff (l : Library) (a : Adaptation) :
    accessGap.expected l a = .established ↔
      (l.publicLibrary = .established ∧ l.governmentFounded = .established) ∧
      ((a.characteristicsConsidered = .negated ∨ a.conditionsCreatedActively = .negated) ∨
       (a.suitableResources = .negated ∨ a.accessibleFacilities = .negated) ∨
       a.suitableServices = .negated ∨ a.otherApplicableNeeds = .negated) := by
  simp only [accessGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem access_gap_excluded (l : Library) (a : Adaptation) :
    accessGap.expected l a = .negated ↔
      (l.publicLibrary = .negated ∨ l.governmentFounded = .negated) ∨
      ((a.characteristicsConsidered = .established ∧ a.conditionsCreatedActively = .established) ∧
       (a.suitableResources = .established ∧ a.accessibleFacilities = .established) ∧
       a.suitableServices = .established ∧ a.otherApplicableNeeds = .established) := by
  simp only [accessGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem facilities_alone :
    let a : Adaptation :=
      ⟨.established, .established, .established, .established, .negated, .established⟩
    accessGap.expected ⟨.established, .established⟩ a = .established ∧
    accessGap.expected ⟨.established, .undetermined⟩ a = .undetermined ∧
    accessGap.expected ⟨.established, .established⟩
      { a with suitableServices := .undetermined } = .undetermined := by decide

/-! ## 第35条 国家机关的制定与研究工作 -/

@[legal_model] structure StateWork where
  stateOrgan : FactStatus
  drafting : FactStatus
  relatedStudy : FactStatus
  materialsWithinCapacity : FactStatus
  adviceWithinCapacity : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def consultationGap : LegalModel (Library → StateWork → FactStatus) :=
  ⟨{ source := consultClause.reading.source
     methods := [.literal]
     conclusion := "国家机关制定法律、法规、政策或开展有关问题研究时，政府设立的公共图书馆应根据自身条件兼顾文献信息与相关咨询服务。"
     scopeNote := "逐项工作核实，不要求制定与研究同时发生。按本馆自身条件评估分别应提供的内容，能力或履行不明可待核。"
     externalFacts := ["公共图书馆及政府设立事实，服务对象是否为国家机关，工作是否涉及制定法律、法规、政策或者有关问题研究。",
       "结合本馆自身条件，文献信息、相关咨询服务是否各已提供至应有范围。"] },
    fun l w => ((l.publicLibrary.and l.governmentFounded).and
      (w.stateOrgan.and (w.drafting.or w.relatedStudy))).and
      (w.materialsWithinCapacity.and w.adviceWithinCapacity).not⟩

theorem consultation_gap_iff (l : Library) (w : StateWork) :
    consultationGap.expected l w = .established ↔
      ((l.publicLibrary = .established ∧ l.governmentFounded = .established) ∧
       w.stateOrgan = .established ∧ (w.drafting = .established ∨ w.relatedStudy = .established)) ∧
      (w.materialsWithinCapacity = .negated ∨ w.adviceWithinCapacity = .negated) := by
  simp only [consultationGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem consultation_gap_excluded (l : Library) (w : StateWork) :
    consultationGap.expected l w = .negated ↔
      ((l.publicLibrary = .negated ∨ l.governmentFounded = .negated) ∨
       w.stateOrgan = .negated ∨ (w.drafting = .negated ∧ w.relatedStudy = .negated)) ∨
      (w.materialsWithinCapacity = .established ∧ w.adviceWithinCapacity = .established) := by
  simp only [consultationGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem study_without_drafting :
    let l : Library := ⟨.established, .established⟩
    let w : StateWork := ⟨.established, .negated, .established, .established, .negated⟩
    consultationGap.expected l w = .established ∧
    consultationGap.expected l { w with adviceWithinCapacity := .undetermined } = .undetermined ∧
    consultationGap.expected l { w with stateOrgan := .negated } = .negated := by decide

/-! ## 第36条 全民阅读推广 -/

@[legal_model] structure Activities where
  readingGuidance : FactStatus
  bookDiscussion : FactStatus
  speakingOrRecitation : FactStatus
  exchangeOrSharing : FactStatus
  otherActivity : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def promotionGap : LegalModel (Library → Activities → FactStatus) :=
  ⟨{ source := promotionClause.reading.source
     methods := [.literal]
     conclusion := "公共图书馆须实际开展推广全民阅读的活动，形式不限于列明的各项。"
     scopeNote := "仅判断是否完全欠缺此类活动。各项须确为推广全民阅读而开展，不评价次数、规模或整体质量。"
     externalFacts := ["是否公共图书馆，所查期间是否有为推广全民阅读而开展的阅读指导、读书交流、演讲诵读、图书互换共享活动。",
       "是否有其他具备同一推广功能的活动。未查明其他活动不能按确无处理。"] },
    fun l p => l.publicLibrary.and
      ((p.readingGuidance.or p.bookDiscussion).or
        (p.speakingOrRecitation.or (p.exchangeOrSharing.or p.otherActivity))).not⟩

theorem promotion_gap_iff (l : Library) (p : Activities) :
    promotionGap.expected l p = .established ↔ l.publicLibrary = .established ∧
      ((p.readingGuidance = .negated ∧ p.bookDiscussion = .negated) ∧
       p.speakingOrRecitation = .negated ∧ p.exchangeOrSharing = .negated ∧
       p.otherActivity = .negated) := by
  simp only [promotionGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem promotion_gap_excluded (l : Library) (p : Activities) :
    promotionGap.expected l p = .negated ↔ l.publicLibrary = .negated ∨
      ((p.readingGuidance = .established ∨ p.bookDiscussion = .established) ∨
       p.speakingOrRecitation = .established ∨ p.exchangeOrSharing = .established ∨
       p.otherActivity = .established) := by
  simp only [promotionGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem promotion_independent_of_founder (l : Library) (g : FactStatus) (p : Activities) :
    promotionGap.expected { l with governmentFounded := g } p = promotionGap.expected l p := rfl

theorem open_activity_list :
    let l : Library := ⟨.established, .negated⟩
    let p : Activities := ⟨.negated, .negated, .negated, .negated, .negated⟩
    promotionGap.expected l p = .established ∧
    promotionGap.expected l { p with otherActivity := .established } = .negated ∧
    promotionGap.expected l { p with otherActivity := .undetermined } = .undetermined ∧
    promotionGap.expected l { p with bookDiscussion := .established } = .negated := by decide

theorem library_service_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_067", "2018-10-26", ArticleId.ordinary n, p⟩
    [childrenClause.reading, separateClause.reading, accessClause.reading,
     consultClause.reading, promotionClause.reading].map (·.source.provision) =
      [ref 34 "1", ref 34 "1", ref 34 "2", ref 35 "1", ref 36 "1"] := rfl

end CnLaw.Semantics.Administrative.PublicLibrary.ReadingAndTargetedServices
