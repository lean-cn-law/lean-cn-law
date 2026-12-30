import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 预防未成年人犯罪法第17、22条 学校预防犯罪教育和家校配合
2020-12-26 修订，2021-06-01 施行。2026-12-30 核对法律全文与主席令第六十四号。
https://www.hncourt.gov.cn/public/detail.php?id=183544
https://www.12371.cn/2020/12/27/ARTI1609033751952263.shtml

计划和工作指导按同一主体及期间核对，告知和配合按同一学校、同一学生和相应计划分别检验。
-/

namespace CnLaw.Semantics.Social.JuvenileEducation.SchoolFamilyPrevention
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive PreventionRule where
  | planning
  | methods
  | notice
  | cooperation
  deriving Repr, DecidableEq

@[legal_model] def planningClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 17) "1"
       "教育行政部门、学校应当将预防犯罪教育纳入学校教学计划，指导教职员工结合未成年人的特点，采取多种方式对未成年学生进行有针对性的预防犯罪教育。"
     methods := [.literal]
     conclusion := "教育行政部门和学校须将预防犯罪教育纳入学校教学计划，并指导教职员工实施针对性教育。"
     scopeNote := "按各主体承担的工作核查，不用入校讲座代替教学安排。" },
    [.planning]⟩

@[legal_model] def planningMapping : LegalModel.EnumerationMapping planningClause :=
  planningClause.mapSingleExplicit
    "教育行政部门、学校应当将预防犯罪教育纳入学校教学计划，指导教职员工结合未成年人的特点，采取多种方式对未成年学生进行有针对性的预防犯罪教育" [.planning]

@[norm_projection] def planningProjection :
    LegalModel.EnumerationProjection planningClause :=
  planningMapping.statement .duty "教育行政部门、学校"
    (decode := planningMapping.decodeExact
      "将预防犯罪教育纳入学校教学计划，指导教职员工结合未成年人的特点，采取多种方式对未成年学生进行有针对性的预防犯罪教育"
      "教育行政部门、学校应当将预防犯罪教育纳入学校教学计划，指导教职员工结合未成年人的特点，采取多种方式对未成年学生进行有针对性的预防犯罪教育")
    (wrongActors := ["学生家长"])

@[legal_model] def methodsClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 22) "1"
       "教育行政部门、学校应当通过举办讲座、座谈、培训等活动，介绍科学合理的教育方法，指导教职员工、未成年学生的父母或者其他监护人有效预防未成年人犯罪。"
     methods := [.literal]
     conclusion := "教育行政部门和学校须借助适格活动介绍科学合理的方法，并指导教职员工及家庭预防未成年人犯罪。"
     scopeNote := "活动方式开放，不把宣传次数或人员签到本身作为充分条件。" },
    [.methods]⟩

@[legal_model] def methodsMapping : LegalModel.EnumerationMapping methodsClause :=
  methodsClause.mapSingleExplicit
    "教育行政部门、学校应当通过举办讲座、座谈、培训等活动，介绍科学合理的教育方法，指导教职员工、未成年学生的父母或者其他监护人有效预防未成年人犯罪" [.methods]

@[norm_projection] def methodsProjection :
    LegalModel.EnumerationProjection methodsClause :=
  methodsMapping.statement .duty "教育行政部门、学校"
    (decode := methodsMapping.decodeExact
      "通过举办讲座、座谈、培训等活动，介绍科学合理的教育方法，指导教职员工、未成年学生的父母或者其他监护人有效预防未成年人犯罪"
      "教育行政部门、学校应当通过举办讲座、座谈、培训等活动，介绍科学合理的教育方法，指导教职员工、未成年学生的父母或者其他监护人有效预防未成年人犯罪")
    (wrongActors := ["未成年学生本人"])

@[legal_model] def noticeClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 22) "2"
       "学校应当将预防犯罪教育计划告知未成年学生的父母或者其他监护人。"
     methods := [.literal]
     conclusion := "学校应向未成年学生的父母或者其他监护人告知预防犯罪教育计划。"
     scopeNote := "不自行指定通知方式，不以纳入教学计划推定已向家庭告知。" },
    [.notice]⟩

@[legal_model] def noticeMapping : LegalModel.EnumerationMapping noticeClause :=
  noticeClause.mapSingleExplicit
    "学校应当将预防犯罪教育计划告知未成年学生的父母或者其他监护人" [.notice]

@[norm_projection] def noticeProjection :
    LegalModel.EnumerationProjection noticeClause :=
  noticeMapping.statement .duty "学校"
    (decode := noticeMapping.decodeExact
      "将预防犯罪教育计划告知未成年学生的父母或者其他监护人"
      "学校应当将预防犯罪教育计划告知未成年学生的父母或者其他监护人")
    (wrongActors := ["教育行政部门"])

@[legal_model] def cooperationClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 22) "2"
       "未成年学生的父母或者其他监护人应当配合学校对未成年学生进行有针对性的预防犯罪教育。"
     methods := [.literal]
     conclusion := "未成年学生的父母或者其他监护人应配合学校开展针对性预防犯罪教育。"
     scopeNote := "不从未查到学校告知记录推定家庭拒绝配合。" },
    [.cooperation]⟩

@[legal_model] def cooperationMapping : LegalModel.EnumerationMapping cooperationClause :=
  cooperationClause.mapSingleExplicit
    "未成年学生的父母或者其他监护人应当配合学校对未成年学生进行有针对性的预防犯罪教育" [.cooperation]

@[norm_projection] def cooperationProjection :
    LegalModel.EnumerationProjection cooperationClause :=
  cooperationMapping.statement .duty "未成年学生的父母或者其他监护人"
    (decode := cooperationMapping.decodeExact
      "配合学校对未成年学生进行有针对性的预防犯罪教育"
      "未成年学生的父母或者其他监护人应当配合学校对未成年学生进行有针对性的预防犯罪教育")
    (wrongActors := ["学校"])

example :
    [planningClause.expected, methodsClause.expected, noticeClause.expected,
     cooperationClause.expected].flatten =
     [.planning, .methods, .notice, .cooperation] := rfl

/-! ## 第17条 教学计划与对教职员工的指导 -/

@[legal_model] structure Organizer where
  educationAuthority : FactStatus
  school : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def organizerScope : LegalModel (Organizer → FactStatus) :=
  ⟨{ source := planningClause.reading.source
     methods := [.literal]
     conclusion := "教育行政部门、学校均是本条的义务主体。"
     scopeNote := "逐一判断所查主体，不以一方履行代替另一方。"
     externalFacts := ["同一主体的教育行政部门身份与学校身份。"] },
    fun a => a.educationAuthority.or a.school⟩

theorem organizer_scope_iff (a : Organizer) :
    (organizerScope.expected a = .established ↔
      a.educationAuthority = .established ∨ a.school = .established) ∧
    (organizerScope.expected a = .negated ↔
      a.educationAuthority = .negated ∧ a.school = .negated) := by
  simp only [organizerScope, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def curriculumGap : LegalModel (Organizer → FactStatus → FactStatus) :=
  ⟨{ source := planningClause.reading.source
     methods := [.literal]
     conclusion := "义务主体未将预防犯罪教育纳入学校教学计划，有该项缺口。"
     scopeNote := "只查教学计划纳入情况。计划另行告知家庭的记录不能替代该项事实。"
     externalFacts := ["主体身份、该主体职责范围内是否已将此项教育纳入学校教学计划。"] },
    fun a included => (organizerScope.expected a).and included.not⟩

theorem curriculum_gap_iff (a : Organizer) (p : FactStatus) :
    (curriculumGap.expected a p = .established ↔
      organizerScope.expected a = .established ∧ p = .negated) ∧
    (curriculumGap.expected a p = .negated ↔
      organizerScope.expected a = .negated ∨ p = .established) := by
  simp only [curriculumGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure TeachingAdvice where
  advisedStaff : FactStatus
  considersMinors : FactStatus
  variedApproaches : FactStatus
  targetedPrevention : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def adviceGap : LegalModel (Organizer → TeachingAdvice → FactStatus) :=
  ⟨{ source := planningClause.reading.source
     methods := [.literal]
     conclusion := "对教职员工的指导须涵盖未成年人特点、多种方式和针对未成年学生的预防犯罪教育。"
     scopeNote := "核查指导内容，不以学生事后表现倒推指导是否合格。"
     externalFacts := ["主体身份、是否指导教职员工、指导是否涵盖未成年人特点、多种方式及针对性预防犯罪教育。"] },
    fun a t => (organizerScope.expected a).and
      (t.advisedStaff.and (t.considersMinors.and
        (t.variedApproaches.and t.targetedPrevention))).not⟩

theorem advice_gap_iff (a : Organizer) (t : TeachingAdvice) :
    (adviceGap.expected a t = .established ↔ organizerScope.expected a = .established ∧
      (t.advisedStaff = .negated ∨ t.considersMinors = .negated ∨
       t.variedApproaches = .negated ∨ t.targetedPrevention = .negated)) ∧
    (adviceGap.expected a t = .negated ↔ organizerScope.expected a = .negated ∨
      (t.advisedStaff = .established ∧ t.considersMinors = .established ∧
       t.variedApproaches = .established ∧ t.targetedPrevention = .established)) := by
  simp only [adviceGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem plan_without_advice :
    let a : Organizer := ⟨.established, .negated⟩
    curriculumGap.expected a .established = .negated ∧
    adviceGap.expected a ⟨.established, .established, .negated, .established⟩ = .established ∧
    adviceGap.expected a ⟨.established, .established, .undetermined, .established⟩ =
      .undetermined := by decide

/-! ## 第22条第1款 活动形式、教育方法、指导对象 -/

@[legal_model] structure Activities where
  lecture : FactStatus
  discussion : FactStatus
  training : FactStatus
  otherForm : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def activityForm : LegalModel (Activities → FactStatus) :=
  ⟨{ source := methodsClause.reading.source
     methods := [.literal]
     conclusion := "讲座、座谈、培训或其他适格活动均可计入活动形式。"
     scopeNote := "列举开放。活动形式合格不保证教育方法或指导内容合格。"
     externalFacts := ["所查期间内举办讲座、座谈、培训和其他适格活动的情况。"] },
    fun f => f.lecture.or (f.discussion.or (f.training.or f.otherForm))⟩

theorem forms_iff (f : Activities) :
    (activityForm.expected f = .established ↔ f.lecture = .established ∨
      f.discussion = .established ∨ f.training = .established ∨ f.otherForm = .established) ∧
    (activityForm.expected f = .negated ↔ f.lecture = .negated ∧
      f.discussion = .negated ∧ f.training = .negated ∧ f.otherForm = .negated) := by
  simp only [activityForm, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] structure MethodGuidance where
  soundMethods : FactStatus
  staffGuided : FactStatus
  familiesGuided : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def methodsGap :
    LegalModel (Organizer → Activities → MethodGuidance → FactStatus) :=
  ⟨{ source := methodsClause.reading.source
     supporting := [⟨planningClause.reading.source, .relatedProvision, "两条均列教育行政部门、学校。"⟩]
     methods := [.literal]
     conclusion := "须通过适格活动介绍科学合理的教育方法，并指导教职员工和未成年学生的父母或其他监护人有效预防未成年人犯罪。"
     scopeNote := "按同一主体的活动整体核实，不强求同场到齐，不将犯罪预防效果本身作为保证结果。"
     externalFacts := ["主体和活动方式、通过这些活动介绍的方法是否科学合理、是否分别对教职员工和家庭作了所指指导。"] },
    fun a f m => (organizerScope.expected a).and
      ((activityForm.expected f).and (m.soundMethods.and
        (m.staffGuided.and m.familiesGuided))).not⟩

theorem methods_gap_iff (a : Organizer) (f : Activities) (m : MethodGuidance) :
    methodsGap.expected a f m = .established ↔ organizerScope.expected a = .established ∧
      (activityForm.expected f = .negated ∨ m.soundMethods = .negated ∨
       m.staffGuided = .negated ∨ m.familiesGuided = .negated) := by
  simp only [methodsGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem methods_gap_excluded (a : Organizer) (f : Activities) (m : MethodGuidance) :
    methodsGap.expected a f m = .negated ↔ organizerScope.expected a = .negated ∨
      (activityForm.expected f = .established ∧ m.soundMethods = .established ∧
       m.staffGuided = .established ∧ m.familiesGuided = .established) := by
  simp only [methodsGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem family_session_alone :
    let a : Organizer := ⟨.negated, .established⟩
    methodsGap.expected a ⟨.established, .negated, .negated, .negated⟩
      ⟨.established, .negated, .established⟩ = .established ∧
    methodsGap.expected a ⟨.negated, .negated, .negated, .established⟩
      ⟨.established, .established, .established⟩ = .negated := by decide

/-! ## 第22条第2款 学校告知与家庭配合的方向不同 -/

@[legal_model] structure Household where
  minorStudent : FactStatus
  parent : FactStatus
  otherGuardian : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def familyScope : LegalModel (Household → FactStatus) :=
  ⟨{ source := cooperationClause.reading.source
     methods := [.literal]
     conclusion := "配合主体为同一未成年学生的父母或者其他监护人。"
     scopeNote := "不得从与学生存在亲属关系直接推定法定监护身份。"
     externalFacts := ["学生是否为该校未成年学生、所查人员与其是否有父母或其他监护人关系。"] },
    fun h => h.minorStudent.and (h.parent.or h.otherGuardian)⟩

theorem family_scope_iff (h : Household) :
    (familyScope.expected h = .established ↔ h.minorStudent = .established ∧
      (h.parent = .established ∨ h.otherGuardian = .established)) ∧
    (familyScope.expected h = .negated ↔ h.minorStudent = .negated ∨
      (h.parent = .negated ∧ h.otherGuardian = .negated)) := by
  simp only [familyScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def noticeGap :
    LegalModel (Organizer → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := noticeClause.reading.source
     methods := [.literal]
     conclusion := "学校未向未成年学生的父母或其他监护人告知预防犯罪教育计划，存在该项缺口。"
     scopeNote := "分别核查向父母和其他监护人告知该计划的事实。不限定媒介或另定期限。"
     externalFacts := ["学校身份、本校未成年学生身份、向其父母告知该计划、向其其他监护人告知该计划。"] },
    fun a minorStudent toParents toOtherGuardians =>
      a.school.and (minorStudent.and (toParents.or toOtherGuardians).not)⟩

theorem notice_gap_iff (a : Organizer) (s p g : FactStatus) :
    (noticeGap.expected a s p g = .established ↔ a.school = .established ∧
      s = .established ∧ (p = .negated ∧ g = .negated)) ∧
    (noticeGap.expected a s p g = .negated ↔ a.school = .negated ∨
      s = .negated ∨ (p = .established ∨ g = .established)) := by
  simp only [noticeGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def cooperationGap : LegalModel (Household → FactStatus → FactStatus) :=
  ⟨{ source := cooperationClause.reading.source
     methods := [.literal]
     conclusion := "未成年学生的父母或其他监护人未配合学校实施针对性预防犯罪教育，有相应缺口。"
     scopeNote := "配合情况单独核实，学校告知事实不自动决定家庭是否配合。"
     externalFacts := ["学生与所查人员身份，是否实际配合学校对该学生开展有针对性的预防犯罪教育。"] },
    fun h cooperated => (familyScope.expected h).and cooperated.not⟩

theorem cooperation_gap_iff (h : Household) (p : FactStatus) :
    (cooperationGap.expected h p = .established ↔
      familyScope.expected h = .established ∧ p = .negated) ∧
    (cooperationGap.expected h p = .negated ↔
      familyScope.expected h = .negated ∨ p = .established) := by
  simp only [cooperationGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem lecture_not_notice :
    let a : Organizer := ⟨.negated, .established⟩
    curriculumGap.expected a .established = .negated ∧
    methodsGap.expected a ⟨.established, .negated, .negated, .negated⟩
      ⟨.established, .established, .established⟩ = .negated ∧
    noticeGap.expected a .established .negated .negated = .established ∧
    noticeGap.expected a .established .undetermined .negated = .undetermined := by decide

theorem separate_directions :
    let s : Organizer := ⟨.negated, .established⟩
    let h : Household := ⟨.established, .negated, .established⟩
    noticeGap.expected s .established .negated .established = .negated ∧
    cooperationGap.expected h .negated = .established ∧
    noticeGap.expected s .established .negated .negated = .established ∧
    cooperationGap.expected h .undetermined = .undetermined ∧
    cooperationGap.expected h .established = .negated := by decide

theorem school_specific :
    let a : Organizer := ⟨.established, .negated⟩
    curriculumGap.expected a .negated = .established ∧
    noticeGap.expected a .established .negated .negated = .negated ∧
    cooperationGap.expected ⟨.established, .negated, .undetermined⟩ .negated = .undetermined ∧
    cooperationGap.expected ⟨.negated, .established, .negated⟩ .negated = .negated := by decide

theorem prevention_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_013", "2020-12-26", ArticleId.ordinary n, p⟩
    [planningClause.reading, methodsClause.reading, noticeClause.reading,
      cooperationClause.reading].map (·.source.provision) =
      [ref 17 "1", ref 22 "1", ref 22 "2", ref 22 "2"] ∧
    methodsGap.reading.supporting.map (·.source.provision) = [ref 17 "1"] := And.intro rfl rfl

end CnLaw.Semantics.Social.JuvenileEducation.SchoolFamilyPrevention
