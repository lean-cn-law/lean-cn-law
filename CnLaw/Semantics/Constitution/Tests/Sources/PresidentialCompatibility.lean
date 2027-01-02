-- @audit-tag presidential-compatibility
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency

namespace CnLaw.Semantics.Constitution.Presidency
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

private def expected : StableDataSource.Output := {
  headOfState := StableData.headOfState
  congress := StableData.congress
  committee := StableData.committee
  elector := StableData.elector
  appointments := StableData.appointments
  electionOffices := StableData.electionOffices
  eligibleOffices := StableData.eligibleOffices
  termOffices := StableData.termOffices
  termReference := StableData.termReference
  minimumAge := StableData.minimumAge
  ageComparison := StableData.ageComparison
  termCeiling := StableData.termCeiling
  electionOrigin := StableData.electionOrigin
  eligibilityOrigin := StableData.eligibilityOrigin
  termOrigin := StableData.termOrigin
  domesticOrigin := StableData.domesticOrigin }

private theorem domestic_selected :
    StableDataSource.domesticAt? .amended2018 = some
      { headOfState := StableData.headOfState, congress := StableData.congress,
        committee := StableData.committee, appointments := StableData.appointments,
        origin := StableData.domesticOrigin } := by decide +kernel

private theorem election_selected :
    StableDataSource.electionAt? .amended2018 = some
      { elector := StableData.elector, offices := StableData.electionOffices,
        origin := StableData.electionOrigin } := by decide +kernel

private theorem eligibility_selected :
    StableDataSource.eligibilityAt? .amended2018 = some
      { offices := StableData.eligibleOffices, minimumAge := StableData.minimumAge,
        ageComparison := StableData.ageComparison, origin := StableData.eligibilityOrigin } := by decide +kernel

private theorem tenure_selected :
    StableDataSource.termAt? .amended2018 = some
      { origin := StableData.termOrigin, ceiling := StableData.termCeiling,
        offices := StableData.termOffices, reference := StableData.termReference } := by decide +kernel

/-- The full generated record is exactly the composition of the four
kernel-checked selected source projections; no native evaluation, weaker
proposition or extra reduction budget is used. -/
theorem stableData_agrees_with_selected :
    StableDataSource.selected? = some expected := by
  unfold StableDataSource.selected?
  exact StableDataSource.atEdition?_eq_of_parts domestic_selected election_selected
    eligibility_selected tenure_selected

-- Current legacy surfaces remain tied to their exact selected sources,
-- while historical ceilings use the selected version independently.
#guard expected.appointments ==
  [.premier,.vicePremier,.stateCouncillor,.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral]
#guard expected.electionOffices == [.president,.vicePresident]
#guard expected.eligibleOffices == [.president,.vicePresident]
#guard expected.termOffices == [.president,.vicePresident]
#guard expected.headOfState == .president && expected.congress == npcOrgId && expected.committee == npcscOrgId && expected.elector == npcOrgId
#guard expected.minimumAge == 45 && expected.ageComparison == .ge
#guard CnLaw.Generated.Corpus.Constitution.archive.editions.all fun e =>
  (StableDataSource.atEdition? e).any fun actual =>
    actual.appointments == expected.appointments &&
    actual.electionOffices == expected.electionOffices &&
    actual.eligibleOffices == expected.eligibleOffices &&
    actual.termOffices == expected.termOffices &&
    actual.headOfState == expected.headOfState &&
    actual.congress == expected.congress && actual.committee == expected.committee && actual.elector == expected.elector &&
    actual.minimumAge == expected.minimumAge && actual.ageComparison == expected.ageComparison &&
    actual.termCeiling == (if e == .amended2018 then none else some 2)
#guard (StableDataSource.termAt? .amended1993).map (·.ceiling) == some (some 2)
#guard (StableDataSource.termAt? .amended2018).map (·.ceiling) == some none
#guard (StableDataSource.termAt? .enacted1975).isNone
#guard (StableDataSource.termAt? .amended2004).map (·.ceiling) == some (some 2)
#guard consecutiveCeiling .amended2018 == none
#guard candidate .established .established .established (some 45) == .established
#guard candidate .established .negated .established (some 45) == .negated
#guard candidate .established .established .established none == .undetermined
#guard exercise .president (.appointOrRemove .premier) npcOrgId (fun _ _ => .established) == .established
#guard exercise .president (.appointOrRemove .courtPresident) npcOrgId (fun _ _ => .established) == .negated
#guard exercise .vicePresident .promulgate npcOrgId (fun _ _ => .established) == .negated
#guard exercise .president .promulgate npcOrgId (fun _ _ => .undetermined) == .undetermined
end CnLaw.Semantics.Constitution.Presidency

#print axioms CnLaw.Semantics.Constitution.Presidency.stableData_agrees_with_selected
