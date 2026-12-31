import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第五十七条：未成年对象复学、升学、就业平等权与反歧视

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第五十七条：

未成年社区矫正对象在复学、升学、就业等方面依法享有与其他未成年人同等的权利，任何单位和个人不得歧视。有歧视行为的，应当由教育、人力资源和社会保障等部门依法作出处理。

本模块核验第57条的两组要件：
平等权与禁止歧视：在复学、升学、就业等方面 ∧ 依法享有与其他未成年人同等的权利 ∧ 任何单位和个人不得歧视 → 第57条第一句要求成立；
歧视行为处理：有歧视行为 ∧ 由教育、人力资源和社会保障等部门依法作出处理 → 第57条第二句要求成立。
“复学、升学、就业等方面”“同等的权利”“歧视行为”“教育、人力资源和社会保障等部门”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.MinorEqualRights

open CnLaw CnLaw.Organization

/-! ## 一、第57条第一句：复学、升学、就业平等权与不得歧视 -/

@[legal_model] structure EqualRightsFacts where
  /-- 在复学、升学、就业等方面。 -/
  inReturningToSchoolAdvancingOrEmployment : FactStatus
  /-- 依法享有与其他未成年人同等的权利。 -/
  enjoysEqualRightsAsOtherMinors : FactStatus
  /-- 任何单位和个人不得歧视。 -/
  noDiscriminationByAnyUnitOrIndividual : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57EqualRights :
    LegalModel (EqualRightsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 57 "1"
       "未成年社区矫正对象在复学、升学、就业等方面依法享有与其他未成年人同等的权利，任何单位和个人不得歧视。"
     methods := [.literal]
     conclusion := "在复学、升学、就业等方面 ∧ 依法享有与其他未成年人同等的权利 ∧ 任何单位和个人不得歧视的，第57条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第57条第一句平等权与禁止歧视的三要件：“复学、升学、就业等方面”“同等的权利”“歧视”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在复学、升学、就业等方面，是否依法享有与其他未成年人同等的权利，是否存在歧视。"] },
   fun f =>
     (f.inReturningToSchoolAdvancingOrEmployment.and
        f.enjoysEqualRightsAsOtherMinors).and
       f.noDiscriminationByAnyUnitOrIndividual⟩

theorem art57_equal_rights_iff (f : EqualRightsFacts) :
    art57EqualRights.expected f = .established ↔
      (f.inReturningToSchoolAdvancingOrEmployment = .established ∧
        f.enjoysEqualRightsAsOtherMinors = .established ∧
        f.noDiscriminationByAnyUnitOrIndividual = .established) := by
  unfold art57EqualRights
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art57_equal_rights_negated_iff (f : EqualRightsFacts) :
    art57EqualRights.expected f = .negated ↔
      (f.inReturningToSchoolAdvancingOrEmployment = .negated ∨
        f.enjoysEqualRightsAsOtherMinors = .negated ∨
        f.noDiscriminationByAnyUnitOrIndividual = .negated) := by
  unfold art57EqualRights
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art57_equal_rights_edges :
    art57EqualRights.expected ⟨.established, .established, .established⟩ = .established ∧
    art57EqualRights.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art57EqualRights.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art57EqualRights.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art57EqualRights.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第57条第二句：歧视行为的处理 -/

@[legal_model] structure DiscriminationHandlingFacts where
  /-- 有歧视行为。 -/
  hasDiscriminatoryAct : FactStatus
  /-- 由教育、人力资源和社会保障等部门依法作出处理。 -/
  departmentsHandleAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art57DiscriminationHandling :
    LegalModel (DiscriminationHandlingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 57 "1"
       "有歧视行为的，应当由教育、人力资源和社会保障等部门依法作出处理。"
     methods := [.literal]
     conclusion := "有歧视行为 ∧ 由教育、人力资源和社会保障等部门依法作出处理的，第57条第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第57条第二句歧视行为处理的二要件：“教育、人力资源和社会保障等部门依法作出处理”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有歧视行为，是否由教育、人力资源和社会保障等部门依法作出处理。"] },
   fun f => f.hasDiscriminatoryAct.and f.departmentsHandleAccordingToLaw⟩

theorem art57_discrimination_handling_iff (f : DiscriminationHandlingFacts) :
    art57DiscriminationHandling.expected f = .established ↔
      (f.hasDiscriminatoryAct = .established ∧
        f.departmentsHandleAccordingToLaw = .established) := by
  unfold art57DiscriminationHandling
  simp only [FactStatus.and_eq_established_iff]

theorem art57_discrimination_handling_negated_iff (f : DiscriminationHandlingFacts) :
    art57DiscriminationHandling.expected f = .negated ↔
      (f.hasDiscriminatoryAct = .negated ∨
        f.departmentsHandleAccordingToLaw = .negated) := by
  unfold art57DiscriminationHandling
  simp only [FactStatus.and_eq_negated_iff]

theorem art57_discrimination_handling_edges :
    art57DiscriminationHandling.expected ⟨.established, .established⟩ = .established ∧
    art57DiscriminationHandling.expected ⟨.negated, .established⟩ = .negated ∧
    art57DiscriminationHandling.expected ⟨.established, .negated⟩ = .negated ∧
    art57DiscriminationHandling.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art57EqualRights.reading.source.provision.article.base,
        art57EqualRights.reading.source.provision.paragraph),
      (art57DiscriminationHandling.reading.source.provision.article.base,
        art57DiscriminationHandling.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(57, "1"), (57, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.MinorEqualRights
