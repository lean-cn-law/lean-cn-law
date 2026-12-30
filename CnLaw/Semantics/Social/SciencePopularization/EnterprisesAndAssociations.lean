import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 企业与专业社会团体的科普责任
《中华人民共和国科学技术普及法》第23、24条。2024-12-25 修订、公布并施行，2026-12-31 复核。
https://most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202412/t20241226_192778.html
https://wap.miit.gov.cn/xwfb/szyw/art/2024/art_720e5629484043c3b96ffde00da75ccb.html

按同一主体和期间检查工作。对科技企业的具体义务、面向企业的鼓励与设立许可分别判断。
本专题不排除第7、19条的一般科普责任，也不判断第28条的场馆运营职责。
-/

namespace CnLaw.Semantics.Social.SciencePopularization.EnterprisesAndAssociations
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive OutreachProvision where
  | technology
  | resource
  | venue
  | association
  deriving Repr, DecidableEq

@[legal_model] def technologyClause : LegalModel (List OutreachProvision) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 23) "1"
       "科技企业应当把科普作为履行社会责任的重要内容，结合科技创新和职工技能培训面向公众开展科普活动。"
     methods := [.literal]
     conclusion := "科技企业须把科普作为履行社会责任的重要内容，结合科技创新和职工技能培训面向公众开展科普。"
     scopeNote := "按所查期间整体核对两方面结合情况，不要求每一场活动同时包含培训。" },
    [.technology]⟩

@[legal_model] def technologyMapping : LegalModel.EnumerationMapping technologyClause :=
  technologyClause.mapSingleExplicit
    "科技企业应当把科普作为履行社会责任的重要内容，结合科技创新和职工技能培训面向公众开展科普活动" [.technology]

@[norm_projection] def technologyProjection :
    LegalModel.EnumerationProjection technologyClause :=
  technologyMapping.statement .duty "科技企业"
    (decode := technologyMapping.decodeExact
      "把科普作为履行社会责任的重要内容，结合科技创新和职工技能培训面向公众开展科普活动"
      "科技企业应当把科普作为履行社会责任的重要内容，结合科技创新和职工技能培训面向公众开展科普活动")
    (wrongActors := ["职工个人"])

@[legal_model] def resourceClause : LegalModel (List OutreachProvision) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 23) "2"
       "鼓励企业将自身科技资源转化为科普资源，向公众开放实验室、生产线等科研、生产设施"
     methods := [.literal]
     conclusion := "鼓励企业转化自有科技资源、向公众开放科研和生产设施。"
     scopeNote := "逐项判断鼓励方向，不因未采取某一种方式就认定科技企业未履行科普义务。" },
    [.resource]⟩

@[legal_model] def resourceMapping : LegalModel.EnumerationMapping resourceClause :=
  resourceClause.mapSingleExplicit
    "鼓励企业将自身科技资源转化为科普资源，向公众开放实验室、生产线等科研、生产设施" [.resource]

@[norm_projection] def resourceProjection :
    LegalModel.EnumerationProjection resourceClause :=
  resourceMapping.statement .purpose "国家"
    (decode := resourceMapping.decodeExact
      "鼓励企业将自身科技资源转化为科普资源，向公众开放实验室、生产线等科研、生产设施"
      "鼓励企业将自身科技资源转化为科普资源，向公众开放实验室、生产线等科研、生产设施")
    (wrongActors := ["专业社会团体"])

@[legal_model] def venueClause : LegalModel (List OutreachProvision) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 23) "2"
       "有条件的可以设立向公众开放的科普场馆和设施。"
     methods := [.literal]
     conclusion := "有条件的企业可以设立面向公众开放的科普场馆和设施。"
     scopeNote := "只核本款许可范围，具体建设及开放条件另查，不推导必须设立。" },
    [.venue]⟩

@[legal_model] def venueMapping : LegalModel.EnumerationMapping venueClause :=
  venueClause.mapSingleExplicit
    "有条件的可以设立向公众开放的科普场馆和设施" [.venue]

@[norm_projection] def venueProjection :
    LegalModel.EnumerationProjection venueClause :=
  venueMapping.statement .permission "企业"
    (decode := venueMapping.decodeExact
      "设立向公众开放的科普场馆和设施"
      "有条件的可以设立向公众开放的科普场馆和设施")
    (prerequisites := ["有条件的"])
    (wrongActors := ["科技行政部门"])

@[legal_model] def associationClause : LegalModel (List OutreachProvision) :=
  ⟨{ source := .inEdition ⟨"cn_06_017", "2024-12-25"⟩ (ArticleId.ordinary 24) "1"
       "自然科学和社会科学类社会团体等应当组织开展专业领域科普活动，促进科学技术的普及推广。"
     methods := [.literal]
     conclusion := "自然科学和社会科学类社会团体等应当组织开展专业领域科普活动，促进科学技术的普及推广。"
     scopeNote := "列举之外是否属于等的范围须另核。核对活动方向，不以推广结果作为履职门槛。" },
    [.association]⟩

@[legal_model] def associationMapping : LegalModel.EnumerationMapping associationClause :=
  associationClause.mapSingleExplicit
    "自然科学和社会科学类社会团体等应当组织开展专业领域科普活动，促进科学技术的普及推广" [.association]

@[norm_projection] def associationProjection :
    LegalModel.EnumerationProjection associationClause :=
  associationMapping.statement .duty "自然科学和社会科学类社会团体等"
    (decode := associationMapping.decodeExact
      "组织开展专业领域科普活动，促进科学技术的普及推广"
      "自然科学和社会科学类社会团体等应当组织开展专业领域科普活动，促进科学技术的普及推广")
    (wrongActors := ["企业主管部门"])

example :
    [technologyClause.expected, resourceClause.expected, venueClause.expected,
     associationClause.expected].flatten =
     [.technology, .resource, .venue, .association] := rfl
/-! ## 科技企业的两项检查与企业可以选择的做法 -/

@[legal_model] structure Firm where
  enterprise : FactStatus
  technologyBased : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Program where
  importantResponsibility : FactStatus
  runsOutreach : FactStatus
  publicAudience : FactStatus
  linksInnovation : FactStatus
  linksStaffTraining : FactStatus
  deriving Repr, DecidableEq

/-- 第一问是科普在企业履行社会责任中的位置，备案或宣传材料的有无本身不决定结论。 -/
@[legal_model] def priorityGap : LegalModel (Firm → Program → FactStatus) :=
  ⟨{ source := technologyClause.reading.source
     methods := [.literal]
     conclusion := "科技企业未将科普作为履行社会责任的重要内容。"
     scopeNote := "只判断科普在履责中的位置，不以是否设有专门科普场馆反推。"
     externalFacts := ["是否为企业、是否具有科技企业所需属性，所查期间科普是否为履责的重要内容。"] },
    fun f p => (f.enterprise.and f.technologyBased).and p.importantResponsibility.not⟩

theorem priority_gap_iff (f : Firm) (p : Program) :
    priorityGap.expected f p = .established ↔
      (f.enterprise = .established ∧ f.technologyBased = .established) ∧
        p.importantResponsibility = .negated := by
  simp only [priorityGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem priority_gap_excluded (f : Firm) (p : Program) :
    priorityGap.expected f p = .negated ↔
      (f.enterprise = .negated ∨ f.technologyBased = .negated) ∨
        p.importantResponsibility = .established := by
  simp only [priorityGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 第二问是同一期间的科普工作。培训中的技术内容可用于对外科普，受训职工并不因此代表公众。 -/
@[legal_model] def activityGap : LegalModel (Firm → Program → FactStatus) :=
  ⟨{ source := technologyClause.reading.source
     methods := [.literal]
     conclusion := "科技企业的科普活动在实际开展、面向公众或结合创新和培训方面有缺口。"
     scopeNote := "结合情况按所查期间整体认定。孤立一场活动缺少培训环节不足以认定整个期间缺项。"
     externalFacts := ["企业身份与科技属性，所查期间是否开展科普、是否面向公众。",
       "科普工作是否结合科技创新、是否结合职工技能培训。"] },
    fun f p => (f.enterprise.and f.technologyBased).and
      ((p.runsOutreach.and p.publicAudience).and (p.linksInnovation.and p.linksStaffTraining)).not⟩

theorem activity_gap_iff (f : Firm) (p : Program) :
    activityGap.expected f p = .established ↔
      (f.enterprise = .established ∧ f.technologyBased = .established) ∧
      ((p.runsOutreach = .negated ∨ p.publicAudience = .negated) ∨
        (p.linksInnovation = .negated ∨ p.linksStaffTraining = .negated)) := by
  simp only [activityGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem activity_gap_excluded (f : Firm) (p : Program) :
    activityGap.expected f p = .negated ↔
      (f.enterprise = .negated ∨ f.technologyBased = .negated) ∨
      ((p.runsOutreach = .established ∧ p.publicAudience = .established) ∧
        (p.linksInnovation = .established ∧ p.linksStaffTraining = .established)) := by
  simp only [activityGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem internal_training :
    let f : Firm := ⟨.established, .established⟩
    let p : Program := ⟨.established, .established, .negated, .established, .established⟩
    priorityGap.expected f p = .negated ∧
    activityGap.expected f p = .established ∧
    activityGap.expected f { p with publicAudience := .undetermined } = .undetermined ∧
    activityGap.expected f { p with publicAudience := .established } = .negated ∧
    priorityGap.expected f { p with importantResponsibility := .negated } = .established := by
  decide

/-- 两项受鼓励的做法分别核对，转化本身不以开放生产线为条件。 -/
@[legal_model] def resourceConversion :
    LegalModel (Firm → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := resourceClause.reading.source
     methods := [.literal]
     conclusion := "企业把自身科技资源转化为科普资源，符合本款鼓励的转化方向。"
     scopeNote := "判断一种做法是否符合鼓励方向。只使用外来资源不能证明转化了自身资源。"
     externalFacts := ["企业身份，作为转化对象的是否为自身科技资源，是否转化为科普资源。"] },
    fun f own converted => f.enterprise.and (own.and converted)⟩

theorem conversion_iff (f : Firm) (a c : FactStatus) :
    resourceConversion.expected f a c = .established ↔
      f.enterprise = .established ∧ (a = .established ∧ c = .established) := by
  simp only [resourceConversion, FactStatus.and_eq_established_iff]

theorem conversion_excluded (f : Firm) (a c : FactStatus) :
    resourceConversion.expected f a c = .negated ↔
      f.enterprise = .negated ∨ (a = .negated ∨ c = .negated) := by
  simp only [resourceConversion, FactStatus.and_eq_negated_iff]

@[legal_model] structure Facility where
  research : FactStatus
  production : FactStatus
  openToPublic : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def facilityAccess : LegalModel (Firm → Facility → FactStatus) :=
  ⟨{ source := resourceClause.reading.source
     methods := [.literal]
     conclusion := "企业向公众开放科研或生产设施，符合本款鼓励的开放方向。"
     scopeNote := "实验室、生产线只是例子。以同一处设施为单位，不要求把两类设施同时开放。"
     externalFacts := ["企业身份，设施是否从事科研、是否用于生产，该企业是否将该设施向公众开放。"] },
    fun f a => f.enterprise.and ((a.research.or a.production).and a.openToPublic)⟩

theorem access_iff (f : Firm) (a : Facility) :
    facilityAccess.expected f a = .established ↔
      f.enterprise = .established ∧
        ((a.research = .established ∨ a.production = .established) ∧
          a.openToPublic = .established) := by
  simp only [facilityAccess, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem access_excluded (f : Firm) (a : Facility) :
    facilityAccess.expected f a = .negated ↔
      f.enterprise = .negated ∨
        ((a.research = .negated ∧ a.production = .negated) ∨
          a.openToPublic = .negated) := by
  simp only [facilityAccess, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] structure Proposal where
  conditionsMet : FactStatus
  establishOutreachSite : FactStatus
  publicAccessPlanned : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def withinPermission : LegalModel (Firm → Proposal → FactStatus) :=
  ⟨{ source := venueClause.reading.source
     methods := [.literal]
     conclusion := "有条件的企业拟设立向公众开放的科普场馆或设施，方案落入本款许可范围。"
     scopeNote := "只查所提方案。不能由符合条件推出应当设立，也不代替建设、开放所需的其他手续。"
     externalFacts := ["企业身份、是否具备相应条件、是否拟设科普场馆或设施、该场所是否拟向公众开放。"] },
    fun f x => (f.enterprise.and x.conditionsMet).and
      (x.establishOutreachSite.and x.publicAccessPlanned)⟩

theorem permission_iff (f : Firm) (x : Proposal) :
    withinPermission.expected f x = .established ↔
      (f.enterprise = .established ∧ x.conditionsMet = .established) ∧
      (x.establishOutreachSite = .established ∧ x.publicAccessPlanned = .established) := by
  simp only [withinPermission, FactStatus.and_eq_established_iff]

theorem permission_excluded (f : Firm) (x : Proposal) :
    withinPermission.expected f x = .negated ↔
      (f.enterprise = .negated ∨ x.conditionsMet = .negated) ∨
      (x.establishOutreachSite = .negated ∨ x.publicAccessPlanned = .negated) := by
  simp only [withinPermission, FactStatus.and_eq_negated_iff]

theorem second_paragraph_scope (f : Firm) (t a c : FactStatus) (s : Facility) (x : Proposal) :
    let g := { f with technologyBased := t }
    resourceConversion.expected g a c = resourceConversion.expected f a c ∧
    facilityAccess.expected g s = facilityAccess.expected f s ∧
    withinPermission.expected g x = withinPermission.expected f x := by
  exact ⟨rfl, rfl, rfl⟩

theorem access_without_permission_finding :
    let f : Firm := ⟨.established, .negated⟩
    let a : Facility := ⟨.negated, .established, .established⟩
    let x : Proposal := ⟨.undetermined, .established, .established⟩
    resourceConversion.expected f .negated .established = .negated ∧
    facilityAccess.expected f a = .established ∧
    facilityAccess.expected f { a with openToPublic := .negated } = .negated ∧
    withinPermission.expected f x = .undetermined ∧
    withinPermission.expected f { x with conditionsMet := .established } = .established ∧
    withinPermission.expected f { x with publicAccessPlanned := .negated } = .negated := by decide

theorem enterprise_sources :
    let ref (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_017", "2024-12-25", ArticleId.ordinary 23, p⟩
    [technologyClause.reading, resourceClause.reading, venueClause.reading].map
      (·.source.provision) = [ref "1", ref "2", ref "2"] := rfl

/-! ## 专业社会团体的科普工作 -/

@[legal_model] structure Group where
  naturalScienceSociety : FactStatus
  socialScienceSociety : FactStatus
  otherCovered : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure ProfessionalWork where
  organizesOutreach : FactStatus
  inField : FactStatus
  promotesDissemination : FactStatus
  deriving Repr, DecidableEq

/-- “等”的适用范围不明时保留未定。活动是否促进普及推广按内容与方向核实。 -/
@[legal_model] def professionalGap : LegalModel (Group → ProfessionalWork → FactStatus) :=
  ⟨{ source := associationClause.reading.source
     methods := [.literal]
     conclusion := "适用本条的主体在组织开展专业领域科普、促进科学技术普及推广方面存在缺项。"
     scopeNote := "在同一主体的所查期间判断。单纯出席与组织开展有别，不推定必须达到特定传播量。"
     externalFacts := ["是否为自然科学类或社会科学类社会团体，是否另经确认属于等所指范围。",
       "是否组织开展科普活动、是否在专业领域内、工作是否以促进科学技术普及推广为方向。"] },
    fun g w => ((g.naturalScienceSociety.or g.socialScienceSociety).or g.otherCovered).and
      ((w.organizesOutreach.and w.inField).and w.promotesDissemination).not⟩

theorem professional_gap_iff (g : Group) (w : ProfessionalWork) :
    professionalGap.expected g w = .established ↔
      ((g.naturalScienceSociety = .established ∨ g.socialScienceSociety = .established) ∨
        g.otherCovered = .established) ∧
      ((w.organizesOutreach = .negated ∨ w.inField = .negated) ∨
        w.promotesDissemination = .negated) := by
  simp only [professionalGap, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem professional_gap_excluded (g : Group) (w : ProfessionalWork) :
    professionalGap.expected g w = .negated ↔
      ((g.naturalScienceSociety = .negated ∧ g.socialScienceSociety = .negated) ∧
        g.otherCovered = .negated) ∨
      ((w.organizesOutreach = .established ∧ w.inField = .established) ∧
        w.promotesDissemination = .established) := by
  simp only [professionalGap, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem attendance_and_scope :
    let g : Group := ⟨.negated, .established, .negated⟩
    let w : ProfessionalWork := ⟨.negated, .established, .established⟩
    professionalGap.expected g w = .established ∧
    professionalGap.expected g { w with organizesOutreach := .established } = .negated ∧
    professionalGap.expected g ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    professionalGap.expected ⟨.negated, .negated, .undetermined⟩ w = .undetermined ∧
    professionalGap.expected ⟨.negated, .negated, .established⟩ w = .established := by decide

theorem association_source :
    associationClause.reading.source.provision =
      ⟨.registered "cn_06_017", "2024-12-25", ArticleId.ordinary 24, "1"⟩ := rfl

end CnLaw.Semantics.Social.SciencePopularization.EnterprisesAndAssociations
