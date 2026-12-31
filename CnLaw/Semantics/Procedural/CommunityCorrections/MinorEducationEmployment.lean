import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十五条：未成年对象的义务教育与年满十六周岁对象的就业帮扶

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十五条：

对未完成义务教育的未成年社区矫正对象，社区矫正机构应当通知并配合教育部门为其完成义务教育提供条件。未成年社区矫正对象的监护人应当依法保证其按时入学接受并完成义务教育。

年满十六周岁的社区矫正对象有就业意愿的，社区矫正机构可以协调有关部门和单位为其提供职业技能培训，给予就业指导和帮助。

本模块核验第55条的三组要件：
机构义务教育配合：未完成义务教育的未成年社区矫正对象 ∧ 通知并配合教育部门 ∧ 为其完成义务教育提供条件 → 第55条第一款第一句要求成立；
监护人保证入学：未成年社区矫正对象的监护人 ∧ 依法保证其按时入学接受并完成义务教育 → 第55条第一款第二句要求成立；
年满十六周岁就业帮扶：年满十六周岁的社区矫正对象 ∧ 有就业意愿 ∧ 协调有关部门和单位提供职业技能培训、给予就业指导和帮助 → 第55条第二款要求成立。
“未完成义务教育”“教育部门”“依法保证”“按时入学”“年满十六周岁”“就业意愿”“有关部门和单位”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.MinorEducationEmployment

open CnLaw CnLaw.Organization

/-! ## 一、第55条第一款第一句：通知并配合教育部门提供条件 -/

@[legal_model] structure CompulsoryEducationInstitutionFacts where
  /-- 未完成义务教育的未成年社区矫正对象。 -/
  minorHasNotCompletedCompulsoryEducation : FactStatus
  /-- 通知并配合教育部门。 -/
  notifiesAndCooperatesWithEducationDepartment : FactStatus
  /-- 为其完成义务教育提供条件。 -/
  providesConditionsForCompletion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55CompulsoryEducationInstitution :
    LegalModel (CompulsoryEducationInstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 55 "1"
       "对未完成义务教育的未成年社区矫正对象，社区矫正机构应当通知并配合教育部门为其完成义务教育提供条件。"
     methods := [.literal]
     conclusion := "未完成义务教育的未成年社区矫正对象 ∧ 通知并配合教育部门 ∧ 为其完成义务教育提供条件的，第55条第一款第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第55条第一款第一句的三要件：“未完成义务教育”“教育部门”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未完成义务教育的未成年社区矫正对象，是否通知并配合教育部门，是否为其完成义务教育提供条件。"] },
   fun f =>
     (f.minorHasNotCompletedCompulsoryEducation.and
        f.notifiesAndCooperatesWithEducationDepartment).and
       f.providesConditionsForCompletion⟩

theorem art55_compulsory_education_institution_iff (f : CompulsoryEducationInstitutionFacts) :
    art55CompulsoryEducationInstitution.expected f = .established ↔
      (f.minorHasNotCompletedCompulsoryEducation = .established ∧
        f.notifiesAndCooperatesWithEducationDepartment = .established ∧
        f.providesConditionsForCompletion = .established) := by
  unfold art55CompulsoryEducationInstitution
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art55_compulsory_education_institution_negated_iff
    (f : CompulsoryEducationInstitutionFacts) :
    art55CompulsoryEducationInstitution.expected f = .negated ↔
      (f.minorHasNotCompletedCompulsoryEducation = .negated ∨
        f.notifiesAndCooperatesWithEducationDepartment = .negated ∨
        f.providesConditionsForCompletion = .negated) := by
  unfold art55CompulsoryEducationInstitution
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art55_compulsory_education_institution_edges :
    art55CompulsoryEducationInstitution.expected ⟨.established, .established, .established⟩ = .established ∧
    art55CompulsoryEducationInstitution.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art55CompulsoryEducationInstitution.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art55CompulsoryEducationInstitution.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art55CompulsoryEducationInstitution.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第55条第一款第二句：监护人保证按时入学并完成义务教育 -/

@[legal_model] structure GuardianCompulsoryEducationFacts where
  /-- 未成年社区矫正对象的监护人。 -/
  isGuardianOfMinor : FactStatus
  /-- 依法保证其按时入学接受并完成义务教育。 -/
  ensuresTimelyEnrollmentAndCompletion : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55GuardianCompulsoryEducation :
    LegalModel (GuardianCompulsoryEducationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 55 "1"
       "未成年社区矫正对象的监护人应当依法保证其按时入学接受并完成义务教育。"
     methods := [.literal]
     conclusion := "未成年社区矫正对象的监护人 ∧ 依法保证其按时入学接受并完成义务教育的，第55条第一款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第55条第一款第二句监护人义务的二要件：“依法保证”“按时入学”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未成年社区矫正对象的监护人，是否依法保证其按时入学接受并完成义务教育。"] },
   fun f => f.isGuardianOfMinor.and f.ensuresTimelyEnrollmentAndCompletion⟩

theorem art55_guardian_compulsory_education_iff (f : GuardianCompulsoryEducationFacts) :
    art55GuardianCompulsoryEducation.expected f = .established ↔
      (f.isGuardianOfMinor = .established ∧
        f.ensuresTimelyEnrollmentAndCompletion = .established) := by
  unfold art55GuardianCompulsoryEducation
  simp only [FactStatus.and_eq_established_iff]

theorem art55_guardian_compulsory_education_negated_iff (f : GuardianCompulsoryEducationFacts) :
    art55GuardianCompulsoryEducation.expected f = .negated ↔
      (f.isGuardianOfMinor = .negated ∨
        f.ensuresTimelyEnrollmentAndCompletion = .negated) := by
  unfold art55GuardianCompulsoryEducation
  simp only [FactStatus.and_eq_negated_iff]

theorem art55_guardian_compulsory_education_edges :
    art55GuardianCompulsoryEducation.expected ⟨.established, .established⟩ = .established ∧
    art55GuardianCompulsoryEducation.expected ⟨.negated, .established⟩ = .negated ∧
    art55GuardianCompulsoryEducation.expected ⟨.established, .negated⟩ = .negated ∧
    art55GuardianCompulsoryEducation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第55条第二款：年满十六周岁对象的就业帮扶 -/

@[legal_model] structure SixteenPlusEmploymentFacts where
  /-- 年满十六周岁的社区矫正对象。 -/
  subjectHasReachedSixteen : FactStatus
  /-- 有就业意愿。 -/
  hasEmploymentWillingness : FactStatus
  /-- 协调有关部门和单位提供职业技能培训，给予就业指导和帮助。 -/
  coordinatesTrainingAndGuidance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art55EmploymentSupportSixteenPlus :
    LegalModel (SixteenPlusEmploymentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 55 "2"
       "年满十六周岁的社区矫正对象有就业意愿的，社区矫正机构可以协调有关部门和单位为其提供职业技能培训，给予就业指导和帮助。"
     methods := [.literal]
     conclusion := "年满十六周岁的社区矫正对象 ∧ 有就业意愿 ∧ 协调有关部门和单位提供职业技能培训、给予就业指导和帮助的，第55条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第55条第二款就业帮扶的三要件：“年满十六周岁”“就业意愿”“有关部门和单位”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否年满十六周岁的社区矫正对象，是否有就业意愿，是否协调有关部门和单位提供职业技能培训、给予就业指导和帮助。"] },
   fun f =>
     (f.subjectHasReachedSixteen.and f.hasEmploymentWillingness).and
       f.coordinatesTrainingAndGuidance⟩

theorem art55_employment_support_sixteen_plus_iff (f : SixteenPlusEmploymentFacts) :
    art55EmploymentSupportSixteenPlus.expected f = .established ↔
      (f.subjectHasReachedSixteen = .established ∧
        f.hasEmploymentWillingness = .established ∧
        f.coordinatesTrainingAndGuidance = .established) := by
  unfold art55EmploymentSupportSixteenPlus
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art55_employment_support_sixteen_plus_negated_iff (f : SixteenPlusEmploymentFacts) :
    art55EmploymentSupportSixteenPlus.expected f = .negated ↔
      (f.subjectHasReachedSixteen = .negated ∨
        f.hasEmploymentWillingness = .negated ∨
        f.coordinatesTrainingAndGuidance = .negated) := by
  unfold art55EmploymentSupportSixteenPlus
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art55_employment_support_sixteen_plus_edges :
    art55EmploymentSupportSixteenPlus.expected ⟨.established, .established, .established⟩ = .established ∧
    art55EmploymentSupportSixteenPlus.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art55EmploymentSupportSixteenPlus.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art55EmploymentSupportSixteenPlus.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art55EmploymentSupportSixteenPlus.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第55条第二款：年满十六周岁的年龄阈值（Nat 模型） -/

@[legal_model] structure SixteenAgeFacts where
  /-- 年龄（周岁）。 -/
  ageInFullYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art55SixteenAgeThreshold :
    LegalModel (SixteenAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 55 "2"
       "年满十六周岁的社区矫正对象有就业意愿的"
     methods := [.literal]
     conclusion := "年龄满 16 周岁的，属于第55条第二款“年满十六周岁的社区矫正对象”；不满 16 周岁的不属于。"
     scopeNote := "只核第55条第二款“年满十六周岁”的年龄阈值：周岁计算与出生日期的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象的周岁年龄。"] },
   fun f => FactStatus.ofBool (decide (16 ≤ f.ageInFullYears))⟩

theorem art55_sixteen_age_threshold_iff (f : SixteenAgeFacts) :
    art55SixteenAgeThreshold.expected f = .established ↔
      16 ≤ f.ageInFullYears := by
  unfold art55SixteenAgeThreshold
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art55_sixteen_age_threshold_negated_iff (f : SixteenAgeFacts) :
    art55SixteenAgeThreshold.expected f = .negated ↔
      f.ageInFullYears < 16 := by
  unfold art55SixteenAgeThreshold
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art55_sixteen_age_threshold_edges :
    art55SixteenAgeThreshold.expected ⟨15⟩ = .negated ∧
    art55SixteenAgeThreshold.expected ⟨16⟩ = .established := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art55CompulsoryEducationInstitution.reading.source.provision.article.base,
        art55CompulsoryEducationInstitution.reading.source.provision.paragraph),
      (art55GuardianCompulsoryEducation.reading.source.provision.article.base,
        art55GuardianCompulsoryEducation.reading.source.provision.paragraph),
      (art55EmploymentSupportSixteenPlus.reading.source.provision.article.base,
        art55EmploymentSupportSixteenPlus.reading.source.provision.paragraph),
      (art55SixteenAgeThreshold.reading.source.provision.article.base,
        art55SixteenAgeThreshold.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(55, "1"), (55, "1"), (55, "2"), (55, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.MinorEducationEmployment
