import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第九十九条：体育仲裁裁决的履行与申请执行

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第九十九条：

当事人应当履行体育仲裁裁决。一方当事人不履行的，另一方当事人可以依照《中华人民共和国民事诉讼法》的有关规定向人民法院申请执行。

本模块核验第99条：当事人应当履行体育仲裁裁决 ∧ 一方不履行时另一方可以依照民事诉讼法规定向人民法院申请执行 → 第99条要求成立。
履行与执行申请的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement

open CnLaw CnLaw.Organization

@[legal_model] structure ArbitralAwardEnforcementFacts where
  /-- 当事人应当履行体育仲裁裁决。 -/
  partiesShallPerformSportsArbitrationAwards : FactStatus
  /-- 一方不履行时，另一方可以依照民事诉讼法有关规定向人民法院申请执行。 -/
  otherPartyMayApplyToCourtForEnforcementPerCivilProcedureLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99ArbitralAwardEnforcement :
    LegalModel (ArbitralAwardEnforcementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 99 "1"
       "当事人应当履行体育仲裁裁决。一方当事人不履行的，另一方当事人可以依照《中华人民共和国民事诉讼法》的有关规定向人民法院申请执行。"
     methods := [.literal]
     conclusion := "当事人应当履行体育仲裁裁决 ∧ 一方不履行时另一方可以依照民事诉讼法规定向人民法院申请执行的，第99条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第99条两要件：仲裁裁决履行义务与申请执行权的认定由外部事实或有权解释核定。"
     externalFacts := ["是否当事人应当履行体育仲裁裁决，是否一方不履行时另一方可以依照民事诉讼法有关规定向人民法院申请执行。"] },
   fun f =>
     f.partiesShallPerformSportsArbitrationAwards.and
       f.otherPartyMayApplyToCourtForEnforcementPerCivilProcedureLaw⟩

theorem art99_arbitral_award_enforcement_iff (f : ArbitralAwardEnforcementFacts) :
    art99ArbitralAwardEnforcement.expected f = .established ↔
      (f.partiesShallPerformSportsArbitrationAwards = .established ∧
        f.otherPartyMayApplyToCourtForEnforcementPerCivilProcedureLaw = .established) := by
  unfold art99ArbitralAwardEnforcement
  simp only [FactStatus.and_eq_established_iff]

theorem art99_arbitral_award_enforcement_negated_iff (f : ArbitralAwardEnforcementFacts) :
    art99ArbitralAwardEnforcement.expected f = .negated ↔
      (f.partiesShallPerformSportsArbitrationAwards = .negated ∨
        f.otherPartyMayApplyToCourtForEnforcementPerCivilProcedureLaw = .negated) := by
  unfold art99ArbitralAwardEnforcement
  simp only [FactStatus.and_eq_negated_iff]

theorem art99_arbitral_award_enforcement_edges :
    art99ArbitralAwardEnforcement.expected ⟨.established, .established⟩ = .established ∧
    art99ArbitralAwardEnforcement.expected ⟨.negated, .established⟩ = .negated ∧
    art99ArbitralAwardEnforcement.expected ⟨.established, .negated⟩ = .negated ∧
    art99ArbitralAwardEnforcement.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art99ArbitralAwardEnforcement.reading.source.provision.article.base,
        art99ArbitralAwardEnforcement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(99, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ArbitralAwardEnforcement
