import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第二十六条：了解掌握情况、核实方式、配合义务与隐私保护

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第二十六条：

社区矫正机构应当了解掌握社区矫正对象的活动情况和行为表现。社区矫正机构可以通过通信联络、信息化核查、实地查访等方式核实有关情况，有关单位和个人应当予以配合。

社区矫正机构开展实地查访等工作时，应当保护社区矫正对象的身份信息和个人隐私。

本模块核验第26条的三组要件：
了解掌握：了解社区矫正对象的活动情况 ∧ 掌握行为表现 → 第26条第一款第一句要求成立；
核实与配合：通过通信联络、信息化核查、实地查访等方式核实有关情况 ∧ 有关单位和个人予以配合 → 第26条第一款第二句要求成立；
隐私保护：开展实地查访等工作 ∧ 保护社区矫正对象的身份信息和个人隐私 → 第26条第二款要求成立。
“活动情况和行为表现”“通信联络、信息化核查、实地查访等方式”“有关情况”“有关单位和个人”“身份信息和个人隐私”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.InformationAndPrivacy

open CnLaw CnLaw.Organization

/-! ## 一、第26条第一款第一句：了解掌握活动情况和行为表现 -/

@[legal_model] structure UnderstandingFacts where
  /-- 了解社区矫正对象的活动情况。 -/
  understandsActivities : FactStatus
  /-- 掌握社区矫正对象的行为表现。 -/
  mastersBehavior : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26Understanding :
    LegalModel (UnderstandingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 26 "1"
       "社区矫正机构应当了解掌握社区矫正对象的活动情况和行为表现。"
     methods := [.literal]
     conclusion := "了解活动情况 ∧ 掌握行为表现的，第26条第一款第一句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第26条第一款第一句“了解掌握社区矫正对象的活动情况和行为表现”的二要件：“活动情况”“行为表现”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否了解社区矫正对象的活动情况，是否掌握其行为表现。"] },
   fun f => f.understandsActivities.and f.mastersBehavior⟩

theorem art26_understanding_iff (f : UnderstandingFacts) :
    art26Understanding.expected f = .established ↔
      (f.understandsActivities = .established ∧ f.mastersBehavior = .established) := by
  unfold art26Understanding
  simp only [FactStatus.and_eq_established_iff]

theorem art26_understanding_negated_iff (f : UnderstandingFacts) :
    art26Understanding.expected f = .negated ↔
      (f.understandsActivities = .negated ∨ f.mastersBehavior = .negated) := by
  unfold art26Understanding
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_understanding_edges :
    art26Understanding.expected ⟨.established, .established⟩ = .established ∧
    art26Understanding.expected ⟨.negated, .established⟩ = .negated ∧
    art26Understanding.expected ⟨.established, .negated⟩ = .negated ∧
    art26Understanding.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第26条第一款第二句：核实方式与有关单位和个人配合 -/

@[legal_model] structure VerificationFacts where
  /-- 通过通信联络、信息化核查、实地查访等方式核实有关情况。 -/
  verifiesBySpecifiedMeans : FactStatus
  /-- 有关单位和个人予以配合。 -/
  relevantUnitsAndIndividualsCooperate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26VerificationAndCooperation :
    LegalModel (VerificationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 26 "1"
       "社区矫正机构可以通过通信联络、信息化核查、实地查访等方式核实有关情况，有关单位和个人应当予以配合。"
     methods := [.literal]
     conclusion := "通过通信联络、信息化核查、实地查访等方式核实有关情况 ∧ 有关单位和个人予以配合的，第26条第一款第二句要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第26条第一款第二句核实方式与配合义务的二要件：“通信联络、信息化核查、实地查访等方式”“有关单位和个人”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否通过通信联络、信息化核查、实地查访等方式核实有关情况，有关单位和个人是否予以配合。"] },
   fun f => f.verifiesBySpecifiedMeans.and f.relevantUnitsAndIndividualsCooperate⟩

theorem art26_verification_iff (f : VerificationFacts) :
    art26VerificationAndCooperation.expected f = .established ↔
      (f.verifiesBySpecifiedMeans = .established ∧
        f.relevantUnitsAndIndividualsCooperate = .established) := by
  unfold art26VerificationAndCooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art26_verification_negated_iff (f : VerificationFacts) :
    art26VerificationAndCooperation.expected f = .negated ↔
      (f.verifiesBySpecifiedMeans = .negated ∨
        f.relevantUnitsAndIndividualsCooperate = .negated) := by
  unfold art26VerificationAndCooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_verification_edges :
    art26VerificationAndCooperation.expected ⟨.established, .established⟩ = .established ∧
    art26VerificationAndCooperation.expected ⟨.negated, .established⟩ = .negated ∧
    art26VerificationAndCooperation.expected ⟨.established, .negated⟩ = .negated ∧
    art26VerificationAndCooperation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第26条第二款：实地查访等工作的隐私保护 -/

@[legal_model] structure PrivacyProtectionFacts where
  /-- 开展实地查访等工作。 -/
  conductsFieldVisitEtc : FactStatus
  /-- 保护社区矫正对象的身份信息和个人隐私。 -/
  protectsIdentityInfoAndPrivacy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art26PrivacyProtection :
    LegalModel (PrivacyProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 26 "2"
       "社区矫正机构开展实地查访等工作时，应当保护社区矫正对象的身份信息和个人隐私。"
     methods := [.literal]
     conclusion := "开展实地查访等工作 ∧ 保护社区矫正对象的身份信息和个人隐私的，第26条第二款要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第26条第二款隐私保护的二要件：“实地查访等工作”“身份信息和个人隐私”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否开展实地查访等工作，是否保护社区矫正对象的身份信息和个人隐私。"] },
   fun f => f.conductsFieldVisitEtc.and f.protectsIdentityInfoAndPrivacy⟩

theorem art26_privacy_protection_iff (f : PrivacyProtectionFacts) :
    art26PrivacyProtection.expected f = .established ↔
      (f.conductsFieldVisitEtc = .established ∧
        f.protectsIdentityInfoAndPrivacy = .established) := by
  unfold art26PrivacyProtection
  simp only [FactStatus.and_eq_established_iff]

theorem art26_privacy_protection_negated_iff (f : PrivacyProtectionFacts) :
    art26PrivacyProtection.expected f = .negated ↔
      (f.conductsFieldVisitEtc = .negated ∨
        f.protectsIdentityInfoAndPrivacy = .negated) := by
  unfold art26PrivacyProtection
  simp only [FactStatus.and_eq_negated_iff]

theorem art26_privacy_protection_edges :
    art26PrivacyProtection.expected ⟨.established, .established⟩ = .established ∧
    art26PrivacyProtection.expected ⟨.negated, .established⟩ = .negated ∧
    art26PrivacyProtection.expected ⟨.established, .negated⟩ = .negated ∧
    art26PrivacyProtection.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art26Understanding.reading.source.provision.article.base,
        art26Understanding.reading.source.provision.paragraph),
      (art26VerificationAndCooperation.reading.source.provision.article.base,
        art26VerificationAndCooperation.reading.source.provision.paragraph),
      (art26PrivacyProtection.reading.source.provision.article.base,
        art26PrivacyProtection.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(26, "1"), (26, "1"), (26, "2")] := rfl

end CnLaw.Semantics.CommunityCorrections.InformationAndPrivacy
