import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第一条：立法目的

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第一条：

为了完善人民调解制度，规范人民调解活动，及时解决民间纠纷，维护社会和谐稳定，根据宪法，制定本法。

本模块核验第1条四项目的：完善人民调解制度 ∧ 规范人民调解活动 ∧ 及时解决民间纠纷 ∧ 维护社会和谐稳定 → 第1条目的要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 完善人民调解制度。 -/
  improvePeopleMediationSystem : FactStatus
  /-- 规范人民调解活动。 -/
  standardizePeopleMediationActivities : FactStatus
  /-- 及时解决民间纠纷。 -/
  timelyResolveCivilDisputes : FactStatus
  /-- 维护社会和谐稳定。 -/
  maintainSocialHarmonyAndStability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 1 "1"
       "为了完善人民调解制度，规范人民调解活动，及时解决民间纠纷，维护社会和谐稳定，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "完善人民调解制度 ∧ 规范人民调解活动 ∧ 及时解决民间纠纷 ∧ 维护社会和谐稳定四项均成立时，第1条目的要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条四项目的：完善制度、规范活动、解决纠纷、维护稳定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否完善人民调解制度，是否规范人民调解活动，是否及时解决民间纠纷，是否维护社会和谐稳定。"] },
   fun f =>
     ((f.improvePeopleMediationSystem.and
        f.standardizePeopleMediationActivities).and
        f.timelyResolveCivilDisputes).and
        f.maintainSocialHarmonyAndStability⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.improvePeopleMediationSystem = .established ∧
        f.standardizePeopleMediationActivities = .established ∧
        f.timelyResolveCivilDisputes = .established ∧
        f.maintainSocialHarmonyAndStability = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.improvePeopleMediationSystem = .negated ∨
        f.standardizePeopleMediationActivities = .negated ∨
        f.timelyResolveCivilDisputes = .negated ∨
        f.maintainSocialHarmonyAndStability = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.Purpose
