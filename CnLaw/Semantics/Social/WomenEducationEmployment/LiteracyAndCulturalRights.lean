import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 妇女权益保障法第35、38、40条 文化教育平等、扫盲工作和文化参与
2022-10-30 修订，2023-01-01 施行。2026-12-30 核对第35、37至40、86条及主席令第一二二号。
https://gzca.miit.gov.cn/zwgk/zcwj/zcfg/art/2022/art_47b4c78a8f52484587e1b198c52fa909.html
https://www.12371.cn/2022/10/30/ARTI1667123252677297.shtml

将妇女享有的权利、政府的规划实施工作与各单位的文化活动保障分别判断。
-/

namespace CnLaw.Semantics.Social.WomenEducationEmployment.LiteracyAndCulturalRights
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive EducationRule where
  | equality
  | literacy
  | participation
  deriving Repr, DecidableEq

@[legal_model] def equalityClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 35) "1"
       "国家保障妇女享有与男子平等的文化教育权利。"
     methods := [.literal]
     conclusion := "国家保障妇女享有与男子平等的文化教育权利。"
     scopeNote := "核实权利主体及与男子平等的保障，不从既有待遇倒推有无权利。" },
    [.equality]⟩

@[legal_model] def equalityMapping : LegalModel.EnumerationMapping equalityClause :=
  equalityClause.mapSingleExplicit
    "国家保障妇女享有与男子平等的文化教育权利" [.equality]

@[norm_projection] def equalityProjection :
    LegalModel.EnumerationProjection equalityClause :=
  equalityMapping.statement .right "妇女"
    (decode := equalityMapping.decodeExact
      "享有与男子平等的文化教育权利"
      "国家保障妇女享有与男子平等的文化教育权利")
    (wrongActors := ["举办单位"])

@[legal_model] def literacyClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 38) "1"
       "各级人民政府应当依照规定把扫除妇女中的文盲、半文盲工作，纳入扫盲和扫盲后继续教育规划，采取符合妇女特点的组织形式和工作方法，组织、监督有关部门具体实施。"
     methods := [.literal]
     conclusion := "各级人民政府应当依照规定将妇女扫盲工作纳入规划，采用符合妇女特点的形式和方法并组织、监督有关部门具体实施。"
     scopeNote := "核对扫盲与扫盲后继续教育两方面是否覆盖文盲、半文盲工作，允许同一规划合并安排。" },
    [.literacy]⟩

@[legal_model] def literacyMapping : LegalModel.EnumerationMapping literacyClause :=
  literacyClause.mapSingleExplicit
    "各级人民政府应当依照规定把扫除妇女中的文盲、半文盲工作，纳入扫盲和扫盲后继续教育规划，采取符合妇女特点的组织形式和工作方法，组织、监督有关部门具体实施" [.literacy]

@[norm_projection] def literacyProjection :
    LegalModel.EnumerationProjection literacyClause :=
  literacyMapping.statement .duty "各级人民政府"
    (decode := literacyMapping.decodeExact
      "依照规定把扫除妇女中的文盲、半文盲工作，纳入扫盲和扫盲后继续教育规划，采取符合妇女特点的组织形式和工作方法，组织、监督有关部门具体实施"
      "各级人民政府应当依照规定把扫除妇女中的文盲、半文盲工作，纳入扫盲和扫盲后继续教育规划，采取符合妇女特点的组织形式和工作方法，组织、监督有关部门具体实施")
    (wrongActors := ["参加学习的个人"])

@[legal_model] def participationClause : LegalModel (List EducationRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_007", "2022-10-30"⟩ (ArticleId.ordinary 40) "1"
       "国家机关、社会团体和企业事业单位应当执行国家有关规定，保障妇女从事科学、技术、文学、艺术和其他文化活动，享有与男子平等的权利。"
     methods := [.literal]
     conclusion := "国家机关、社会团体和企业事业单位应当执行国家有关规定，保障妇女从事科学、技术、文学、艺术和其他文化活动的平等权利。"
     scopeNote := "按具体主体和活动识别，不把其他文化活动排除在外。" },
    [.participation]⟩

@[legal_model] def participationMapping : LegalModel.EnumerationMapping participationClause :=
  participationClause.mapSingleExplicit
    "国家机关、社会团体和企业事业单位应当执行国家有关规定，保障妇女从事科学、技术、文学、艺术和其他文化活动，享有与男子平等的权利" [.participation]

@[norm_projection] def participationProjection :
    LegalModel.EnumerationProjection participationClause :=
  participationMapping.statement .duty "国家机关、社会团体和企业事业单位"
    (decode := participationMapping.decodeExact
      "执行国家有关规定，保障妇女从事科学、技术、文学、艺术和其他文化活动，享有与男子平等的权利"
      "国家机关、社会团体和企业事业单位应当执行国家有关规定，保障妇女从事科学、技术、文学、艺术和其他文化活动，享有与男子平等的权利")
    (wrongActors := ["无关个人"])

example :
    [equalityClause.expected, literacyClause.expected, participationClause.expected].flatten =
     [.equality, .literacy, .participation] := rfl

/-! ## 第35条 权利主体和权利实现 -/

@[legal_model] def equalityRight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := equalityClause.reading.source
     methods := [.literal]
     conclusion := "妇女就文化或教育事项享有与男子平等的权利。"
     scopeNote := "核查所问事项是否落入本条，权利不取决于是否已经获得平等待遇。"
     externalFacts := ["所涉主体是否妇女，事项是否属于文化权利、教育权利。"] },
    fun woman culture education => woman.and (culture.or education)⟩

theorem equality_right_iff (w c e : FactStatus) :
    equalityRight.expected w c e = .established ↔
      w = .established ∧ (c = .established ∨ e = .established) := by
  simp only [equalityRight, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem equality_right_excluded (w c e : FactStatus) :
    equalityRight.expected w c e = .negated ↔
      w = .negated ∨ (c = .negated ∧ e = .negated) := by
  simp only [equalityRight, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def guaranteeGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := equalityClause.reading.source
     methods := [.literal]
     conclusion := "国家在保障妇女与男子平等的文化权利或教育权利上有欠缺。"
     scopeNote := "按同一核查范围分别比较两方面的保障，不由一次活动推定整体情况。"
     externalFacts := ["是否国家层面，文化、教育两方面是否分别保障妇女与男子享有平等权利。"] },
    fun state cultureParity educationParity => state.and (cultureParity.and educationParity).not⟩

theorem guarantee_gap_iff (s c e : FactStatus) :
    guaranteeGap.expected s c e = .established ↔
      s = .established ∧ (c = .negated ∨ e = .negated) := by
  simp only [guaranteeGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem guarantee_gap_excluded (s c e : FactStatus) :
    guaranteeGap.expected s c e = .negated ↔
      s = .negated ∨ (c = .established ∧ e = .established) := by
  simp only [guaranteeGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem entitlement_despite_gap :
    equalityRight.expected .established .negated .established = .established ∧
    guaranteeGap.expected .established .established .negated = .established ∧
    equalityRight.expected .established .established .negated = .established ∧
    guaranteeGap.expected .established .undetermined .established = .undetermined := by decide

/-! ## 第38条 规划内容与实施 -/

/-- 各字段表示依照规定纳入相应规划的工作内容，允许两方面写在同一份文件中。 -/
@[legal_model] structure Planning where
  literacyForIlliterate : FactStatus
  literacyForSemiliterate : FactStatus
  followUpForIlliterate : FactStatus
  followUpForSemiliterate : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def planGap : LegalModel (FactStatus → Planning → FactStatus) :=
  ⟨{ source := literacyClause.reading.source
     methods := [.literal]
     conclusion := "所核人民政府未依照规定把扫除妇女中文盲、半文盲的工作完整纳入扫盲和扫盲后继续教育规划。"
     scopeNote := "继续教育按扫盲后衔接安排查验，不能要求同一人在同一时点处于两个阶段。"
     externalFacts := ["是否各级人民政府之一，两类对象的扫盲及其扫盲后继续教育安排是否分别依规纳入规划。"] },
    fun government p => government.and
      ((p.literacyForIlliterate.and p.literacyForSemiliterate).and
       (p.followUpForIlliterate.and p.followUpForSemiliterate)).not⟩

theorem plan_gap_iff (g : FactStatus) (p : Planning) :
    planGap.expected g p = .established ↔
      g = .established ∧
      ((p.literacyForIlliterate = .negated ∨ p.literacyForSemiliterate = .negated) ∨
       (p.followUpForIlliterate = .negated ∨ p.followUpForSemiliterate = .negated)) := by
  simp only [planGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem plan_gap_excluded (g : FactStatus) (p : Planning) :
    planGap.expected g p = .negated ↔
      g = .negated ∨
      ((p.literacyForIlliterate = .established ∧ p.literacyForSemiliterate = .established) ∧
       (p.followUpForIlliterate = .established ∧ p.followUpForSemiliterate = .established)) := by
  simp only [planGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure Implementation where
  suitableOrganization : FactStatus
  suitableMethods : FactStatus
  organizedDepartments : FactStatus
  supervisedDepartments : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def implementationGap : LegalModel (FactStatus → Implementation → FactStatus) :=
  ⟨{ source := literacyClause.reading.source
     methods := [.literal]
     conclusion := "政府未采取符合妇女特点的组织形式或工作方法，或组织、监督有关部门具体实施有欠缺。"
     scopeNote := "组织形式是否适宜和是否组织有关部门具体实施是两个问题。"
     externalFacts := ["是否各级人民政府之一，所用组织形式和工作方法是否分别符合妇女特点。",
       "是否组织有关部门具体实施，是否监督有关部门具体实施。"] },
    fun government w => government.and
      ((w.suitableOrganization.and w.suitableMethods).and
       (w.organizedDepartments.and w.supervisedDepartments)).not⟩

theorem implementation_gap_iff (g : FactStatus) (w : Implementation) :
    implementationGap.expected g w = .established ↔
      g = .established ∧
      ((w.suitableOrganization = .negated ∨ w.suitableMethods = .negated) ∨
       (w.organizedDepartments = .negated ∨ w.supervisedDepartments = .negated)) := by
  simp only [implementationGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem implementation_gap_excluded (g : FactStatus) (w : Implementation) :
    implementationGap.expected g w = .negated ↔
      g = .negated ∨
      ((w.suitableOrganization = .established ∧ w.suitableMethods = .established) ∧
       (w.organizedDepartments = .established ∧ w.supervisedDepartments = .established)) := by
  simp only [implementationGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem literacy_plan_and_action_can_diverge :
    planGap.expected .established ⟨.established, .established, .established, .negated⟩ =
      .established ∧
    implementationGap.expected .established ⟨.established, .established, .established, .established⟩ =
      .negated ∧
    planGap.expected .established ⟨.established, .established, .established, .established⟩ =
      .negated ∧
    implementationGap.expected .established ⟨.established, .established, .established, .negated⟩ =
      .established ∧
    implementationGap.expected .established ⟨.established, .undetermined, .established, .established⟩ =
      .undetermined := by decide

/-! ## 第40条 特定单位就妇女参加具体活动的保障 -/

@[legal_model] structure UnitKind where
  stateOrgan : FactStatus
  socialGroup : FactStatus
  enterprise : FactStatus
  publicInstitution : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Field where
  science : FactStatus
  technology : FactStatus
  literature : FactStatus
  art : FactStatus
  otherCultural : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def participationGap :
    LegalModel (UnitKind → Field → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := participationClause.reading.source
     methods := [.literal]
     conclusion := "就妇女参与本条活动，所涉单位执行国家有关规定或保障妇女与男子平等权利有欠缺。"
     scopeNote := "按一项涉及妇女参与的活动核查。活动可兼具多种性质，不从男女实际参加人数差异推定权利不平等。"
     externalFacts := ["是否国家机关、社会团体、企业、事业单位，事项是否属于科学、技术、文学、艺术或其他文化活动。",
       "单位是否执行国家有关规定，是否保障妇女在该项活动中享有与男子平等的权利。"] },
    fun u f rules equality =>
      (((u.stateOrgan.or u.socialGroup).or (u.enterprise.or u.publicInstitution)).and
        ((f.science.or f.technology).or (f.literature.or (f.art.or f.otherCultural)))).and
          (rules.and equality).not⟩

theorem participation_gap_iff (u : UnitKind) (f : Field) (r e : FactStatus) :
    participationGap.expected u f r e = .established ↔
      (((u.stateOrgan = .established ∨ u.socialGroup = .established) ∨
        (u.enterprise = .established ∨ u.publicInstitution = .established)) ∧
       ((f.science = .established ∨ f.technology = .established) ∨
        (f.literature = .established ∨ f.art = .established ∨ f.otherCultural = .established))) ∧
      (r = .negated ∨ e = .negated) := by
  simp only [participationGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem participation_gap_excluded (u : UnitKind) (f : Field) (r e : FactStatus) :
    participationGap.expected u f r e = .negated ↔
      (((u.stateOrgan = .negated ∧ u.socialGroup = .negated) ∧
        (u.enterprise = .negated ∧ u.publicInstitution = .negated)) ∨
       ((f.science = .negated ∧ f.technology = .negated) ∧
        (f.literature = .negated ∧ f.art = .negated ∧ f.otherCultural = .negated))) ∨
      (r = .established ∧ e = .established) := by
  simp only [participationGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem other_cultural_activity_matters :
    let u : UnitKind := ⟨.negated, .negated, .established, .negated⟩
    let f : Field := ⟨.negated, .negated, .negated, .negated, .established⟩
    participationGap.expected u f .established .negated = .established ∧
    participationGap.expected u f .negated .established = .established ∧
    participationGap.expected u { f with otherCultural := .undetermined } .established .negated =
      .undetermined ∧
    participationGap.expected u { f with otherCultural := .negated } .negated .negated =
      .negated ∧
    participationGap.expected { u with enterprise := .negated } f .negated .negated =
      .negated := by decide

theorem literacy_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_007", "2022-10-30", ArticleId.ordinary n, p⟩
    [equalityClause.reading, literacyClause.reading, participationClause.reading].map
      (·.source.provision) = [ref 35 "1", ref 38 "1", ref 40 "1"] := rfl

end CnLaw.Semantics.Social.WomenEducationEmployment.LiteracyAndCulturalRights
