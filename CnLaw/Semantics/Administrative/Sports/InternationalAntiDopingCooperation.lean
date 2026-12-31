import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十条：反兴奋剂国际合作

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十条：

国家根据缔结或者参加的有关国际条约，开展反兴奋剂国际合作，履行反兴奋剂国际义务。

本模块核验第60条：国家根据缔结或者参加的有关国际条约开展反兴奋剂国际合作 ∧ 履行反兴奋剂国际义务 → 第60条要求成立。
条约义务与国际合作的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation

open CnLaw CnLaw.Organization

@[legal_model] structure InternationalAntiDopingCooperationFacts where
  /-- 国家根据缔结或者参加的有关国际条约开展反兴奋剂国际合作。 -/
  conductsInternationalAntiDopingCooperationPerTreaties : FactStatus
  /-- 履行反兴奋剂国际义务。 -/
  fulfillsInternationalAntiDopingObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art60InternationalAntiDopingCooperation :
    LegalModel (InternationalAntiDopingCooperationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 60 "1"
       "国家根据缔结或者参加的有关国际条约，开展反兴奋剂国际合作，履行反兴奋剂国际义务。"
     methods := [.literal]
     conclusion := "国家根据缔结或者参加的有关国际条约开展反兴奋剂国际合作 ∧ 履行反兴奋剂国际义务的，第60条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第60条两要件：有关国际条约、国际合作与国际义务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家根据缔结或者参加的有关国际条约开展反兴奋剂国际合作，是否履行反兴奋剂国际义务。"] },
   fun f =>
     f.conductsInternationalAntiDopingCooperationPerTreaties.and
       f.fulfillsInternationalAntiDopingObligations⟩

theorem art60_international_anti_doping_cooperation_iff (f : InternationalAntiDopingCooperationFacts) :
    art60InternationalAntiDopingCooperation.expected f = .established ↔
      (f.conductsInternationalAntiDopingCooperationPerTreaties = .established ∧
        f.fulfillsInternationalAntiDopingObligations = .established) := by
  unfold art60InternationalAntiDopingCooperation
  simp only [FactStatus.and_eq_established_iff]

theorem art60_international_anti_doping_cooperation_negated_iff (f : InternationalAntiDopingCooperationFacts) :
    art60InternationalAntiDopingCooperation.expected f = .negated ↔
      (f.conductsInternationalAntiDopingCooperationPerTreaties = .negated ∨
        f.fulfillsInternationalAntiDopingObligations = .negated) := by
  unfold art60InternationalAntiDopingCooperation
  simp only [FactStatus.and_eq_negated_iff]

theorem art60_international_anti_doping_cooperation_edges :
    art60InternationalAntiDopingCooperation.expected ⟨.established, .established⟩ = .established ∧
    art60InternationalAntiDopingCooperation.expected ⟨.negated, .established⟩ = .negated ∧
    art60InternationalAntiDopingCooperation.expected ⟨.established, .negated⟩ = .negated ∧
    art60InternationalAntiDopingCooperation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art60InternationalAntiDopingCooperation.reading.source.provision.article.base,
        art60InternationalAntiDopingCooperation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(60, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.InternationalAntiDopingCooperation
