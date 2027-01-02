import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反电信网络诈骗法》第五条：依法进行与保密义务

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第五条：

反电信网络诈骗工作应当依法进行，维护公民和组织的合法权益。

有关部门和单位、个人应当对在反电信网络诈骗工作过程中知悉的国家秘密、商业秘密和个人隐私、个人信息予以保密。

本模块核验第5条的两组要件：
依法进行：反电信网络诈骗工作依法进行 ∧ 维护公民和组织的合法权益 → 第5条第一款要求成立；
保密义务：有关部门和单位、个人 ∧ 在反电信网络诈骗工作过程中知悉国家秘密、商业秘密和个人隐私、个人信息 ∧ 予以保密 → 第5条第二款要求成立。
“依法进行”“合法权益”“国家秘密、商业秘密和个人隐私、个人信息”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.LawfulConfidentiality

open CnLaw CnLaw.Organization

/-! ## 一、第5条第一款：依法进行并维护合法权益 -/

@[legal_model] structure LawfulConductFacts where
  /-- 反电信网络诈骗工作依法进行。 -/
  conductedAccordingToLaw : FactStatus
  /-- 维护公民和组织的合法权益。 -/
  safeguardsLawfulRights : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5LawfulConduct :
    LegalModel (LawfulConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 5 "1"
       "反电信网络诈骗工作应当依法进行，维护公民和组织的合法权益。"
     methods := [.literal]
     conclusion := "反电信网络诈骗工作依法进行 ∧ 维护公民和组织的合法权益的，第5条第一款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第5条第一款依法进行的二要件：“依法进行”“合法权益”的认定由外部事实或有权解释核定。"
     externalFacts := ["反电信网络诈骗工作是否依法进行，是否维护公民和组织的合法权益。"] },
   fun f => f.conductedAccordingToLaw.and f.safeguardsLawfulRights⟩

theorem art5_lawful_conduct_iff (f : LawfulConductFacts) :
    art5LawfulConduct.expected f = .established ↔
      (f.conductedAccordingToLaw = .established ∧
        f.safeguardsLawfulRights = .established) := by
  unfold art5LawfulConduct
  simp only [FactStatus.and_eq_established_iff]

theorem art5_lawful_conduct_negated_iff (f : LawfulConductFacts) :
    art5LawfulConduct.expected f = .negated ↔
      (f.conductedAccordingToLaw = .negated ∨
        f.safeguardsLawfulRights = .negated) := by
  unfold art5LawfulConduct
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_lawful_conduct_edges :
    art5LawfulConduct.expected ⟨.established, .established⟩ = .established ∧
    art5LawfulConduct.expected ⟨.negated, .established⟩ = .negated ∧
    art5LawfulConduct.expected ⟨.established, .negated⟩ = .negated ∧
    art5LawfulConduct.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第5条第二款：国家秘密、商业秘密和个人隐私、个人信息保密 -/

@[legal_model] structure ConfidentialityFacts where
  /-- 有关部门和单位、个人。 -/
  isRelevantDepartmentUnitOrIndividual : FactStatus
  /-- 在反电信网络诈骗工作过程中知悉国家秘密、商业秘密和个人隐私、个人信息。 -/
  knowsSecretsOrPersonalInfo : FactStatus
  /-- 予以保密。 -/
  keepsConfidential : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Confidentiality :
    LegalModel (ConfidentialityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 5 "2"
       "有关部门和单位、个人应当对在反电信网络诈骗工作过程中知悉的国家秘密、商业秘密和个人隐私、个人信息予以保密。"
     methods := [.literal]
     conclusion := "有关部门和单位、个人 ∧ 在反电信网络诈骗工作过程中知悉国家秘密、商业秘密和个人隐私、个人信息 ∧ 予以保密的，第5条第二款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第5条第二款保密义务的三要件：“国家秘密、商业秘密和个人隐私、个人信息”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有关部门和单位、个人，是否在反电信网络诈骗工作过程中知悉国家秘密、商业秘密和个人隐私、个人信息，是否予以保密。"] },
   fun f =>
     (f.isRelevantDepartmentUnitOrIndividual.and f.knowsSecretsOrPersonalInfo).and
       f.keepsConfidential⟩

theorem art5_confidentiality_iff (f : ConfidentialityFacts) :
    art5Confidentiality.expected f = .established ↔
      (f.isRelevantDepartmentUnitOrIndividual = .established ∧
        f.knowsSecretsOrPersonalInfo = .established ∧
        f.keepsConfidential = .established) := by
  unfold art5Confidentiality
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_confidentiality_negated_iff (f : ConfidentialityFacts) :
    art5Confidentiality.expected f = .negated ↔
      (f.isRelevantDepartmentUnitOrIndividual = .negated ∨
        f.knowsSecretsOrPersonalInfo = .negated ∨
        f.keepsConfidential = .negated) := by
  unfold art5Confidentiality
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_confidentiality_edges :
    art5Confidentiality.expected ⟨.established, .established, .established⟩ = .established ∧
    art5Confidentiality.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5Confidentiality.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5Confidentiality.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5Confidentiality.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5LawfulConduct.reading.source.provision.article.base,
        art5LawfulConduct.reading.source.provision.paragraph),
      (art5Confidentiality.reading.source.provision.article.base,
        art5Confidentiality.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1"), (5, "2")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.LawfulConfidentiality
