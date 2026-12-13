import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers

/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionSemantics

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution

private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : Provision := ⟨"cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

private def constitutionPower := itemPower 67 (StandingCommitteeFunction.interpretConstitution.item - 1)
private def statutePower := itemPower 67 (StandingCommitteeFunction.interpretStatute.item - 1)
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

example : holdsArt67Function npcscOrgId .interpretStatute ∧
    ¬ holdsArt67Function stateCouncilOrgId .interpretStatute := by
  simp only [holdsArt67Function_iff]
  decide

private def caseResult (inZone : FactStatus) : CaseApplicability :=
  evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, "bookkeeping_agency_approval", inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501

example : art89OtherPower (some (art89AdjustmentEvidence (caseResult .established))) = .established := by
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl

example : art89OtherPower (some (art89AdjustmentEvidence (caseResult .undetermined))) = .undetermined := by
  unfold caseResult
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.2.2.1]
  rfl

example : art89OtherPower none = .undetermined := rfl

end NormSemanticsPilot.ConstitutionSemantics
