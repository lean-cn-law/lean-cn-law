import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第一条：立法目的

现行《中华人民共和国电子签名法》（`cn_03_019`，2004-08-28 通过，2019-04-23 修正，原施行日期见第三十六条）第一条：

为了规范电子签名行为，确立电子签名的法律效力，维护有关各方的合法权益，制定本法。

本模块核验第1条三项目的：规范电子签名行为 ∧ 确立电子签名的法律效力 ∧ 维护有关各方的合法权益 → 第1条目的要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose

open CnLaw CnLaw.Organization

@[legal_model] structure PurposeFacts where
  /-- 规范电子签名行为。 -/
  standardizeElectronicSignatureConduct : FactStatus
  /-- 确立电子签名的法律效力。 -/
  establishLegalEffectOfElectronicSignature : FactStatus
  /-- 维护有关各方的合法权益。 -/
  safeguardLawfulRightsOfInterestedParties : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1Purpose :
    LegalModel (PurposeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_019", "2019-04-23"⟩ 1 "1"
       "为了规范电子签名行为，确立电子签名的法律效力，维护有关各方的合法权益，制定本法。"
     methods := [.literal]
     conclusion := "规范电子签名行为 ∧ 确立电子签名法律效力 ∧ 维护有关各方合法权益的，第1条目的要求成立；三项之一不成立的不成立。"
     scopeNote := "只核第1条三项目的：规范行为、确立效力及维护权益的认定由外部事实或有权解释核定。"
     externalFacts := ["是否规范电子签名行为", "是否确立电子签名的法律效力", "是否维护有关各方的合法权益"] },
   fun f =>
     (f.standardizeElectronicSignatureConduct.and
        f.establishLegalEffectOfElectronicSignature).and
        f.safeguardLawfulRightsOfInterestedParties⟩

theorem art1_purpose_iff (f : PurposeFacts) :
    art1Purpose.expected f = .established ↔
      (f.standardizeElectronicSignatureConduct = .established ∧
        f.establishLegalEffectOfElectronicSignature = .established ∧
        f.safeguardLawfulRightsOfInterestedParties = .established) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_purpose_negated_iff (f : PurposeFacts) :
    art1Purpose.expected f = .negated ↔
      (f.standardizeElectronicSignatureConduct = .negated ∨
        f.establishLegalEffectOfElectronicSignature = .negated ∨
        f.safeguardLawfulRightsOfInterestedParties = .negated) := by
  unfold art1Purpose
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_purpose_edges :
    art1Purpose.expected ⟨.established, .established, .established⟩ = .established ∧
    art1Purpose.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art1Purpose.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art1Purpose.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1Purpose.reading.source.provision.article.base,
        art1Purpose.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(1, "1")] := rfl

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.Purpose
