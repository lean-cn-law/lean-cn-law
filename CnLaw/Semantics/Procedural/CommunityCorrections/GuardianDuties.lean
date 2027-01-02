import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十三条：未成年社区矫正对象监护人的监护责任

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十三条：

未成年社区矫正对象的监护人应当履行监护责任，承担抚养、管教等义务。

监护人怠于履行监护职责的，社区矫正机构应当督促、教育其履行监护责任。监护人拒不履行监护职责的，通知有关部门依法作出处理。

本模块核验第53条的三组要件：
监护责任：未成年社区矫正对象的监护人 ∧ 履行监护责任 ∧ 承担抚养、管教等义务 → 第53条第一款要求成立；
怠于履行：监护人怠于履行监护职责 ∧ 社区矫正机构督促、教育其履行监护责任 → 第53条第二款第一句要求成立；
拒不履行：监护人拒不履行监护职责 ∧ 通知有关部门依法作出处理 → 第53条第二款第二句要求成立。
“监护责任”“抚养、管教等义务”“怠于履行”“督促、教育”“拒不履行”“有关部门依法作出处理”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.GuardianDuties

open CnLaw CnLaw.Organization

/-! ## 一、第53条第一款：监护人履行监护责任 -/

@[legal_model] structure GuardianDutiesFacts where
  /-- 未成年社区矫正对象的监护人。 -/
  isGuardianOfMinorSubject : FactStatus
  /-- 履行监护责任。 -/
  fulfillsGuardianshipResponsibility : FactStatus
  /-- 承担抚养、管教等义务。 -/
  undertakesSupportAndDisciplineObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53GuardianDuties :
    LegalModel (GuardianDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 53 "1"
       "未成年社区矫正对象的监护人应当履行监护责任，承担抚养、管教等义务。"
     methods := [.literal]
     conclusion := "未成年社区矫正对象的监护人 ∧ 履行监护责任 ∧ 承担抚养、管教等义务的，第53条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第53条第一款监护责任的三要件：“监护责任”“抚养、管教等义务”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未成年社区矫正对象的监护人，是否履行监护责任，是否承担抚养、管教等义务。"] },
   fun f =>
     (f.isGuardianOfMinorSubject.and f.fulfillsGuardianshipResponsibility).and
       f.undertakesSupportAndDisciplineObligations⟩

theorem art53_guardian_duties_iff (f : GuardianDutiesFacts) :
    art53GuardianDuties.expected f = .established ↔
      (f.isGuardianOfMinorSubject = .established ∧
        f.fulfillsGuardianshipResponsibility = .established ∧
        f.undertakesSupportAndDisciplineObligations = .established) := by
  unfold art53GuardianDuties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art53_guardian_duties_negated_iff (f : GuardianDutiesFacts) :
    art53GuardianDuties.expected f = .negated ↔
      (f.isGuardianOfMinorSubject = .negated ∨
        f.fulfillsGuardianshipResponsibility = .negated ∨
        f.undertakesSupportAndDisciplineObligations = .negated) := by
  unfold art53GuardianDuties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art53_guardian_duties_edges :
    art53GuardianDuties.expected ⟨.established, .established, .established⟩ = .established ∧
    art53GuardianDuties.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art53GuardianDuties.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art53GuardianDuties.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art53GuardianDuties.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第53条第二款第一句：怠于履行时督促、教育 -/

@[legal_model] structure GuardianNeglectFacts where
  /-- 监护人怠于履行监护职责。 -/
  guardianNeglectsGuardianshipDuties : FactStatus
  /-- 社区矫正机构督促、教育其履行监护责任。 -/
  institutionUrgesAndEducates : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53GuardianNeglectRemedy :
    LegalModel (GuardianNeglectFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 53 "2"
       "监护人怠于履行监护职责的，社区矫正机构应当督促、教育其履行监护责任。"
     methods := [.literal]
     conclusion := "监护人怠于履行监护职责 ∧ 社区矫正机构督促、教育其履行监护责任的，第53条第二款第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第53条第二款第一句的两要件：“怠于履行监护职责”“督促、教育”的认定由外部事实或有权解释核定。"
     externalFacts := ["监护人是否怠于履行监护职责，社区矫正机构是否督促、教育其履行监护责任。"] },
   fun f => f.guardianNeglectsGuardianshipDuties.and f.institutionUrgesAndEducates⟩

theorem art53_guardian_neglect_remedy_iff (f : GuardianNeglectFacts) :
    art53GuardianNeglectRemedy.expected f = .established ↔
      (f.guardianNeglectsGuardianshipDuties = .established ∧
        f.institutionUrgesAndEducates = .established) := by
  unfold art53GuardianNeglectRemedy
  simp only [FactStatus.and_eq_established_iff]

theorem art53_guardian_neglect_remedy_negated_iff (f : GuardianNeglectFacts) :
    art53GuardianNeglectRemedy.expected f = .negated ↔
      (f.guardianNeglectsGuardianshipDuties = .negated ∨
        f.institutionUrgesAndEducates = .negated) := by
  unfold art53GuardianNeglectRemedy
  simp only [FactStatus.and_eq_negated_iff]

theorem art53_guardian_neglect_remedy_edges :
    art53GuardianNeglectRemedy.expected ⟨.established, .established⟩ = .established ∧
    art53GuardianNeglectRemedy.expected ⟨.negated, .established⟩ = .negated ∧
    art53GuardianNeglectRemedy.expected ⟨.established, .negated⟩ = .negated ∧
    art53GuardianNeglectRemedy.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第53条第二款第二句：拒不履行时通知有关部门处理 -/

@[legal_model] structure GuardianRefusalFacts where
  /-- 监护人拒不履行监护职责。 -/
  guardianRefusesGuardianshipDuties : FactStatus
  /-- 通知有关部门依法作出处理。 -/
  notifiesDepartmentsForHandling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art53GuardianRefusalHandling :
    LegalModel (GuardianRefusalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 53 "2"
       "监护人拒不履行监护职责的，通知有关部门依法作出处理。"
     methods := [.literal]
     conclusion := "监护人拒不履行监护职责 ∧ 通知有关部门依法作出处理的，第53条第二款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第53条第二款第二句的两要件：“拒不履行监护职责”“有关部门依法作出处理”的认定由外部事实或有权解释核定。"
     externalFacts := ["监护人是否拒不履行监护职责，是否通知有关部门依法作出处理。"] },
   fun f =>
     f.guardianRefusesGuardianshipDuties.and f.notifiesDepartmentsForHandling⟩

theorem art53_guardian_refusal_handling_iff (f : GuardianRefusalFacts) :
    art53GuardianRefusalHandling.expected f = .established ↔
      (f.guardianRefusesGuardianshipDuties = .established ∧
        f.notifiesDepartmentsForHandling = .established) := by
  unfold art53GuardianRefusalHandling
  simp only [FactStatus.and_eq_established_iff]

theorem art53_guardian_refusal_handling_negated_iff (f : GuardianRefusalFacts) :
    art53GuardianRefusalHandling.expected f = .negated ↔
      (f.guardianRefusesGuardianshipDuties = .negated ∨
        f.notifiesDepartmentsForHandling = .negated) := by
  unfold art53GuardianRefusalHandling
  simp only [FactStatus.and_eq_negated_iff]

theorem art53_guardian_refusal_handling_edges :
    art53GuardianRefusalHandling.expected ⟨.established, .established⟩ = .established ∧
    art53GuardianRefusalHandling.expected ⟨.negated, .established⟩ = .negated ∧
    art53GuardianRefusalHandling.expected ⟨.established, .negated⟩ = .negated ∧
    art53GuardianRefusalHandling.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art53GuardianDuties.reading.source.provision.article.base,
        art53GuardianDuties.reading.source.provision.paragraph),
      (art53GuardianNeglectRemedy.reading.source.provision.article.base,
        art53GuardianNeglectRemedy.reading.source.provision.paragraph),
      (art53GuardianRefusalHandling.reading.source.provision.article.base,
        art53GuardianRefusalHandling.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(53, "1"), (53, "2"), (53, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.GuardianDuties
