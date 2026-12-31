import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一条：立法目的

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一条：

为了促进体育事业，弘扬中华体育精神，培育中华体育文化，发展体育运动，增强人民体质，根据宪法，制定本法。

本模块核验第1条：促进体育事业 ∧ 弘扬中华体育精神 ∧ 培育中华体育文化 ∧ 发展体育运动 ∧ 增强人民体质 ∧ 根据宪法 → 第1条要求成立。
各项立法目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 促进体育事业。 -/
  promotesSportsCause : FactStatus
  /-- 弘扬中华体育精神。 -/
  carriesForwardChineseSportsSpirit : FactStatus
  /-- 培育中华体育文化。 -/
  cultivatesChineseSportsCulture : FactStatus
  /-- 发展体育运动。 -/
  developsSportsMovement : FactStatus
  /-- 增强人民体质。 -/
  enhancesPeoplePhysique : FactStatus
  /-- 根据宪法。 -/
  accordanceWithConstitution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 1 "1"
       "为了促进体育事业，弘扬中华体育精神，培育中华体育文化，发展体育运动，增强人民体质，根据宪法，制定本法。"
     methods := [.literal]
     conclusion := "促进体育事业 ∧ 弘扬中华体育精神 ∧ 培育中华体育文化 ∧ 发展体育运动 ∧ 增强人民体质 ∧ 根据宪法的，第1条要求成立；六要件之一不成立的不成立。"
     scopeNote := "只核第1条六项立法目的与依据：“促进体育事业”“弘扬中华体育精神”“培育中华体育文化”“发展体育运动”“增强人民体质”“根据宪法”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否促进体育事业，是否弘扬中华体育精神，是否培育中华体育文化，是否发展体育运动，是否增强人民体质，是否根据宪法。"] },
   fun f =>
     ((((f.promotesSportsCause.and f.carriesForwardChineseSportsSpirit).and
        f.cultivatesChineseSportsCulture).and f.developsSportsMovement).and
        f.enhancesPeoplePhysique).and f.accordanceWithConstitution⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.promotesSportsCause = .established ∧
        f.carriesForwardChineseSportsSpirit = .established ∧
        f.cultivatesChineseSportsCulture = .established ∧
        f.developsSportsMovement = .established ∧
        f.enhancesPeoplePhysique = .established ∧
        f.accordanceWithConstitution = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.promotesSportsCause = .negated ∨
        f.carriesForwardChineseSportsSpirit = .negated ∨
        f.cultivatesChineseSportsCulture = .negated ∨
        f.developsSportsMovement = .negated ∨
        f.enhancesPeoplePhysique = .negated ∨
        f.accordanceWithConstitution = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.Purpose
