import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十条：社区矫正机构工作人员的配备与职责

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十条：

社区矫正机构应当配备具有法律等专业知识的专门国家工作人员（以下称社区矫正机构工作人员），履行监督管理、教育帮扶等执法职责。

本模块核验第10条的两组要件：
配备要求：配备专门国家工作人员 ∧ 具有法律等专业知识 → 第10条配备要求成立；
职责要求：履行监督管理职责 ∧ 履行教育帮扶职责 ∧ 履行执法职责 → 第10条职责要求成立。
“专门国家工作人员”“法律等专业知识”“监督管理、教育帮扶等执法职责”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.StaffEquipping

open CnLaw CnLaw.Organization

/-! ## 一、第10条：专门国家工作人员配备 -/

@[legal_model] structure StaffEquippingFacts where
  /-- 配备专门国家工作人员。 -/
  equipsDedicatedStateStaff : FactStatus
  /-- 具有法律等专业知识。 -/
  hasProfessionalKnowledgeSuchAsLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10StaffEquipping :
    LegalModel (StaffEquippingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 10 "1"
       "社区矫正机构应当配备具有法律等专业知识的专门国家工作人员（以下称社区矫正机构工作人员）"
     methods := [.literal]
     conclusion := "配备专门国家工作人员 ∧ 具有法律等专业知识的，第10条配备要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第10条“配备具有法律等专业知识的专门国家工作人员”的二要件：“专门国家工作人员”“法律等专业知识”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否配备专门国家工作人员，是否具有法律等专业知识。"] },
   fun f =>
     f.equipsDedicatedStateStaff.and f.hasProfessionalKnowledgeSuchAsLaw⟩

theorem art10_staff_equipping_iff (f : StaffEquippingFacts) :
    art10StaffEquipping.expected f = .established ↔
      (f.equipsDedicatedStateStaff = .established ∧
        f.hasProfessionalKnowledgeSuchAsLaw = .established) := by
  unfold art10StaffEquipping
  simp only [FactStatus.and_eq_established_iff]

theorem art10_staff_equipping_negated_iff (f : StaffEquippingFacts) :
    art10StaffEquipping.expected f = .negated ↔
      (f.equipsDedicatedStateStaff = .negated ∨
        f.hasProfessionalKnowledgeSuchAsLaw = .negated) := by
  unfold art10StaffEquipping
  simp only [FactStatus.and_eq_negated_iff]

theorem art10_staff_equipping_edges :
    art10StaffEquipping.expected ⟨.established, .established⟩ = .established ∧
    art10StaffEquipping.expected ⟨.negated, .established⟩ = .negated ∧
    art10StaffEquipping.expected ⟨.established, .negated⟩ = .negated ∧
    art10StaffEquipping.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第10条：监督管理、教育帮扶等执法职责 -/

@[legal_model] structure StaffDutiesFacts where
  /-- 履行监督管理职责。 -/
  performsSupervisionManagement : FactStatus
  /-- 履行教育帮扶职责。 -/
  performsEducationAndAssistance : FactStatus
  /-- 履行执法职责。 -/
  performsLawEnforcementDuties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10StaffDuties :
    LegalModel (StaffDutiesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 10 "1"
       "履行监督管理、教育帮扶等执法职责。"
     methods := [.literal]
     conclusion := "履行监督管理职责 ∧ 履行教育帮扶职责 ∧ 履行执法职责的，第10条职责要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第10条“履行监督管理、教育帮扶等执法职责”的三要件：“监督管理、教育帮扶等执法职责”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否履行监督管理职责，是否履行教育帮扶职责，是否履行执法职责。"] },
   fun f =>
     (f.performsSupervisionManagement.and f.performsEducationAndAssistance).and
       f.performsLawEnforcementDuties⟩

theorem art10_staff_duties_iff (f : StaffDutiesFacts) :
    art10StaffDuties.expected f = .established ↔
      (f.performsSupervisionManagement = .established ∧
        f.performsEducationAndAssistance = .established ∧
        f.performsLawEnforcementDuties = .established) := by
  unfold art10StaffDuties
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art10_staff_duties_negated_iff (f : StaffDutiesFacts) :
    art10StaffDuties.expected f = .negated ↔
      (f.performsSupervisionManagement = .negated ∨
        f.performsEducationAndAssistance = .negated ∨
        f.performsLawEnforcementDuties = .negated) := by
  unfold art10StaffDuties
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art10_staff_duties_edges :
    art10StaffDuties.expected ⟨.established, .established, .established⟩ = .established ∧
    art10StaffDuties.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art10StaffDuties.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art10StaffDuties.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art10StaffDuties.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art10StaffEquipping.reading.source.provision.article.base,
        art10StaffEquipping.reading.source.provision.paragraph),
      (art10StaffDuties.reading.source.provision.article.base,
        art10StaffDuties.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(10, "1"), (10, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.StaffEquipping
