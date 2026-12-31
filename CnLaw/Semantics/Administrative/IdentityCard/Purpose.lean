import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国居民身份证法》第一条：立法目的

现行《中华人民共和国居民身份证法》（`cn_04_042`，2011-10-29 修正，2012-01-01 施行）第一条：

为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。

本模块核验第1条：证明居住在中华人民共和国境内的公民身份 ∧ 保障公民合法权益 ∧ 便利公民进行社会活动 ∧ 维护社会秩序 → 第1条目的成立。
各项目的的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IdentityCard.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 证明居住在中华人民共和国境内的公民的身份。 -/
  provesIdentityOfCitizensResidingInPRC : FactStatus
  /-- 保障公民的合法权益。 -/
  protectsCitizensLawfulRightsAndInterests : FactStatus
  /-- 便利公民进行社会活动。 -/
  facilitatesCitizensSocialActivities : FactStatus
  /-- 维护社会秩序。 -/
  maintainsSocialOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 1) "1"
       "为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。"
     methods := [.literal]
     conclusion := "证明居住在中华人民共和国境内的公民身份 ∧ 保障公民合法权益 ∧ 便利公民进行社会活动 ∧ 维护社会秩序的，第1条立法目的成立；四项目的之一不成立的不成立。"
     scopeNote := "只核第1条四项目的；身份证明、权益保障、社会活动便利与社会秩序的认定由外部事实或有权解释核定。"
     externalFacts := ["是否证明居住在中华人民共和国境内的公民身份，是否保障公民合法权益，是否便利公民进行社会活动，是否维护社会秩序。"] },
   fun f =>
     ((f.provesIdentityOfCitizensResidingInPRC.and
        f.protectsCitizensLawfulRightsAndInterests).and
        f.facilitatesCitizensSocialActivities).and
        f.maintainsSocialOrder⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.provesIdentityOfCitizensResidingInPRC = .established ∧
        f.protectsCitizensLawfulRightsAndInterests = .established ∧
        f.facilitatesCitizensSocialActivities = .established ∧
        f.maintainsSocialOrder = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.provesIdentityOfCitizensResidingInPRC = .negated ∨
        f.protectsCitizensLawfulRightsAndInterests = .negated ∨
        f.facilitatesCitizensSocialActivities = .negated ∨
        f.maintainsSocialOrder = .negated) := by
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

end CnLaw.Semantics.Administrative.IdentityCard.Purpose
