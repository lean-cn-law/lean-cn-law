import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第六十四条：债权人会议决议通过、撤销请求与约束力

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第六十四条：

债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且其所代表的债权额占无财产担保债权总额的二分之一以上。但是，本法另有规定的除外。

债权人认为债权人会议的决议违反法律规定，损害其利益的，可以自债权人会议作出决议之日起十五日内，请求人民法院裁定撤销该决议，责令债权人会议依法重新作出决议。

债权人会议的决议，对于全体债权人均有约束力。

本模块分三款核验第64条：
- 第1款：出席有表决权债权人过半数通过 ∧ 所代表债权额占无财产担保债权总额二分之一以上。
- 第2款：债权人认为决议违法损害利益 ∧ 十五日内请求法院裁定撤销 ∧ 法院责令重新作出决议。
- 第3款：债权人会议决议对全体债权人均有约束力。
-/

namespace CnLaw.Semantics.Bankruptcy.CreditorsMeetingResolutionEffects

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 64, "1"⟩
  quotation := "债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且其所代表的债权额占无财产担保债权总额的二分之一以上。但是，本法另有规定的除外。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 64, "2"⟩
  quotation := "债权人认为债权人会议的决议违反法律规定，损害其利益的，可以自债权人会议作出决议之日起十五日内，请求人民法院裁定撤销该决议，责令债权人会议依法重新作出决议。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 64, "3"⟩
  quotation := "债权人会议的决议，对于全体债权人均有约束力。"

@[legal_model] structure ResolutionAdoptionFacts where
  /-- 出席会议的有表决权的债权人过半数通过。 -/
  passedByMajorityOfVotingCreditorsPresent : FactStatus
  /-- 所代表债权额占无财产担保债权总额二分之一以上。 -/
  claimsRepresentedAtLeastHalfOfUnsecuredTotal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64ResolutionAdoption :
    LegalModel (ResolutionAdoptionFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "出席有表决权债权人过半数通过 ∧ 所代表债权额占无财产担保债权总额二分之一以上的，第64条第1款要求成立；两要件之一不成立的不成立。本法另有规定的除外由外部事实或有权解释核定。"
     scopeNote := "只核第64条第1款两要件：过半数与债权额比例的认定由外部事实或有权解释核定；“本法另有规定的除外”例外不在本模型。"
     externalFacts := ["是否出席会议的有表决权债权人过半数通过，是否所代表债权额占无财产担保债权总额二分之一以上，是否有本法另有规定的除外情形。"] },
   fun f =>
     f.passedByMajorityOfVotingCreditorsPresent.and
       f.claimsRepresentedAtLeastHalfOfUnsecuredTotal⟩

theorem art64_resolution_adoption_iff (f : ResolutionAdoptionFacts) :
    art64ResolutionAdoption.expected f = .established ↔
      (f.passedByMajorityOfVotingCreditorsPresent = .established ∧
        f.claimsRepresentedAtLeastHalfOfUnsecuredTotal = .established) := by
  unfold art64ResolutionAdoption
  simp only [FactStatus.and_eq_established_iff]

theorem art64_resolution_adoption_negated_iff (f : ResolutionAdoptionFacts) :
    art64ResolutionAdoption.expected f = .negated ↔
      (f.passedByMajorityOfVotingCreditorsPresent = .negated ∨
        f.claimsRepresentedAtLeastHalfOfUnsecuredTotal = .negated) := by
  unfold art64ResolutionAdoption
  simp only [FactStatus.and_eq_negated_iff]

theorem art64_resolution_adoption_edges :
    art64ResolutionAdoption.expected ⟨.established, .established⟩ = .established ∧
    art64ResolutionAdoption.expected ⟨.negated, .established⟩ = .negated ∧
    art64ResolutionAdoption.expected ⟨.established, .negated⟩ = .negated ∧
    art64ResolutionAdoption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ResolutionRevocationFacts where
  /-- 债权人认为债权人会议决议违反法律规定，损害其利益。 -/
  creditorClaimsResolutionViolatesLawAndHarmsInterests : FactStatus
  /-- 自债权人会议作出决议之日起十五日内请求人民法院裁定撤销。 -/
  requestsRevocationWithinFifteenDays : FactStatus
  /-- 人民法院裁定撤销并责令依法重新作出决议。 -/
  courtRevokesAndOrdersRedecision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64ResolutionRevocation :
    LegalModel (ResolutionRevocationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "债权人认为决议违法损害利益 ∧ 十五日内请求法院裁定撤销 ∧ 法院裁定撤销并责令重新作出决议的，第64条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第64条第2款三要件：违法损害主张、十五日期限与撤销重新决议的认定由外部事实或有权解释核定。"
     externalFacts := ["是否债权人认为决议违反法律规定损害其利益，是否自决议之日起十五日内请求法院裁定撤销，是否法院裁定撤销并责令重新作出决议。"] },
   fun f =>
     (f.creditorClaimsResolutionViolatesLawAndHarmsInterests.and
        f.requestsRevocationWithinFifteenDays).and
        f.courtRevokesAndOrdersRedecision⟩

theorem art64_resolution_revocation_iff (f : ResolutionRevocationFacts) :
    art64ResolutionRevocation.expected f = .established ↔
      (f.creditorClaimsResolutionViolatesLawAndHarmsInterests = .established ∧
        f.requestsRevocationWithinFifteenDays = .established ∧
        f.courtRevokesAndOrdersRedecision = .established) := by
  unfold art64ResolutionRevocation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art64_resolution_revocation_negated_iff (f : ResolutionRevocationFacts) :
    art64ResolutionRevocation.expected f = .negated ↔
      (f.creditorClaimsResolutionViolatesLawAndHarmsInterests = .negated ∨
        f.requestsRevocationWithinFifteenDays = .negated ∨
        f.courtRevokesAndOrdersRedecision = .negated) := by
  unfold art64ResolutionRevocation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art64_resolution_revocation_edges :
    art64ResolutionRevocation.expected ⟨.established, .established, .established⟩ = .established ∧
    art64ResolutionRevocation.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art64ResolutionRevocation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art64ResolutionRevocation.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art64ResolutionRevocation.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ResolutionBindingFacts where
  /-- 债权人会议作出决议且该决议对全体债权人均有约束力。 -/
  resolutionBindingOnAllCreditors : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art64BindingEffect :
    LegalModel (ResolutionBindingFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "债权人会议决议对全体债权人均有约束力的，第64条第3款要求成立；否则不成立。"
     scopeNote := "只核第64条第3款约束力要件；决议有效性与约束范围由外部事实或有权解释核定。"
     externalFacts := ["是否债权人会议决议对全体债权人均有约束力。"] },
   fun f => f.resolutionBindingOnAllCreditors⟩

theorem art64_binding_effect_iff (f : ResolutionBindingFacts) :
    art64BindingEffect.expected f = .established ↔
      f.resolutionBindingOnAllCreditors = .established := by
  unfold art64BindingEffect
  rfl

theorem art64_binding_effect_negated_iff (f : ResolutionBindingFacts) :
    art64BindingEffect.expected f = .negated ↔
      f.resolutionBindingOnAllCreditors = .negated := by
  unfold art64BindingEffect
  rfl

theorem art64_binding_effect_edges :
    art64BindingEffect.expected ⟨.established⟩ = .established ∧
    art64BindingEffect.expected ⟨.negated⟩ = .negated ∧
    art64BindingEffect.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art64ResolutionAdoption.reading.source.provision.article.base,
        art64ResolutionAdoption.reading.source.provision.paragraph),
     (art64ResolutionRevocation.reading.source.provision.article.base,
        art64ResolutionRevocation.reading.source.provision.paragraph),
     (art64BindingEffect.reading.source.provision.article.base,
        art64BindingEffect.reading.source.provision.paragraph)] =
      [(64, "1"), (64, "2"), (64, "3")] := rfl

end CnLaw.Semantics.Bankruptcy.CreditorsMeetingResolutionEffects
