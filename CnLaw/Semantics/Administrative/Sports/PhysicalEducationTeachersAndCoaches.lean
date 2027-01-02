import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第三十一条：体育教师与体育教练员

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第三十一条：

学校应当按照国家有关规定，配足合格的体育教师，保障体育教师享受与其他学科教师同等待遇。

学校可以设立体育教练员岗位。

学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动。

本模块核验第31条：学校按照国家有关规定配足合格体育教师 ∧ 保障体育教师享受与其他学科教师同等待遇 ∧ 学校可以设立体育教练员岗位 ∧ 学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动 → 第31条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 31, "1"⟩
  quotation := "学校应当按照国家有关规定，配足合格的体育教师，保障体育教师享受与其他学科教师同等待遇。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 31, "2"⟩
  quotation := "学校可以设立体育教练员岗位。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 31, "3"⟩
  quotation := "学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动。"

@[legal_model] structure PhysicalEducationTeachersAndCoachesFacts where
  /-- 学校按照国家有关规定配足合格的体育教师。 -/
  schoolsAllocateEnoughQualifiedPeTeachers : FactStatus
  /-- 保障体育教师享受与其他学科教师同等待遇。 -/
  guaranteesEqualTreatmentWithOtherTeachers : FactStatus
  /-- 学校可以设立体育教练员岗位。 -/
  schoolsMayEstablishSportsCoachPositions : FactStatus
  /-- 学校优先聘用符合相关条件的优秀退役运动员从事学校体育教学、训练活动。 -/
  schoolsGivePriorityToQualifiedRetiredAthletes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art31PhysicalEducationTeachersAndCoaches :
    LegalModel (PhysicalEducationTeachersAndCoachesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定学校可以设立体育教练员岗位。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定学校优先聘用符合条件的优秀退役运动员。"⟩]
     conclusion := "学校配足合格体育教师 ∧ 保障同等待遇 ∧ 学校可以设立体育教练员岗位 ∧ 优先聘用符合条件的优秀退役运动员的，第31条要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第31条四要件：合格体育教师、同等待遇、教练员岗位与退役运动员聘用的认定由外部事实或有权解释核定；第二款为授权性规范。"
     externalFacts := ["是否学校配足合格的体育教师，是否保障体育教师同等待遇，是否设立体育教练员岗位，是否优先聘用符合条件的优秀退役运动员。"] },
   fun f =>
     ((f.schoolsAllocateEnoughQualifiedPeTeachers.and
        f.guaranteesEqualTreatmentWithOtherTeachers).and
        f.schoolsMayEstablishSportsCoachPositions).and
        f.schoolsGivePriorityToQualifiedRetiredAthletes⟩

theorem art31_pe_teachers_coaches_iff (f : PhysicalEducationTeachersAndCoachesFacts) :
    art31PhysicalEducationTeachersAndCoaches.expected f = .established ↔
      (f.schoolsAllocateEnoughQualifiedPeTeachers = .established ∧
        f.guaranteesEqualTreatmentWithOtherTeachers = .established ∧
        f.schoolsMayEstablishSportsCoachPositions = .established ∧
        f.schoolsGivePriorityToQualifiedRetiredAthletes = .established) := by
  unfold art31PhysicalEducationTeachersAndCoaches
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art31_pe_teachers_coaches_negated_iff (f : PhysicalEducationTeachersAndCoachesFacts) :
    art31PhysicalEducationTeachersAndCoaches.expected f = .negated ↔
      (f.schoolsAllocateEnoughQualifiedPeTeachers = .negated ∨
        f.guaranteesEqualTreatmentWithOtherTeachers = .negated ∨
        f.schoolsMayEstablishSportsCoachPositions = .negated ∨
        f.schoolsGivePriorityToQualifiedRetiredAthletes = .negated) := by
  unfold art31PhysicalEducationTeachersAndCoaches
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art31_pe_teachers_coaches_edges :
    art31PhysicalEducationTeachersAndCoaches.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art31PhysicalEducationTeachersAndCoaches.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art31PhysicalEducationTeachersAndCoaches.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art31PhysicalEducationTeachersAndCoaches.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art31PhysicalEducationTeachersAndCoaches.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art31PhysicalEducationTeachersAndCoaches.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art31_supporting_provisions :
    (paragraph2Text.provision.article.base = 31 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 31 ∧ paragraph3Text.provision.paragraph = "3") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art31PhysicalEducationTeachersAndCoaches.reading.source.provision.article.base,
        art31PhysicalEducationTeachersAndCoaches.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(31, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.PhysicalEducationTeachersAndCoaches
