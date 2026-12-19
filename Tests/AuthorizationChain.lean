import CnLaw.Kernel.Organization.ArchiveAt
import CnLaw.Semantics.Constitutional.Legislation.Promulgation

/-! Synthetic exercises of the sourced model; not evidence of actual holding or decisions. -/
namespace CnLaw.AuthorizationChecks

open CnLaw CnLaw.Authorization CnLaw.Organization CnLaw.LawSource
open CnLaw.Semantics.Constitutional.Legislation.Promulgation CnLaw.Semantics.OrganizationAuthority

private def person : CnLaw.OfficeHolding.PersonId := ⟨"fixture-holder"⟩

private def pass : OrgId → Bool → Nat → FactStatus :=
  fun _ instant document =>
    if document != 7 then .negated else if instant then .established else .undetermined

private def applicable (_ : SourceText) (_ : Bool) : FactStatus := .established
private def credential (_ : Bool) (_ : CnLaw.OfficeHolding.PersonId)
    (_ : CnLaw.OfficeHolding.OfficeId) : FactStatus := .established

example : signAuthorizedAt applicable pass credential person npcOrgId true 7 = .established := rfl
example : signAuthorizedAt applicable pass credential person npcscOrgId true 7 = .established := rfl
example : signAuthorizedAt applicable pass credential person npcOrgId true 9 = .negated := rfl
example : signAuthorizedAt applicable pass credential person npcOrgId false 7 = .undetermined := rfl
example : signAuthorizedAt applicable pass (fun _ _ _ => .undetermined) person npcOrgId true 7 =
    .undetermined := rfl
example : signAuthorizedAt applicable pass credential person ⟨"non-competent-fixture"⟩ true 7 =
    .negated := rfl

-- Two instants in one caller-defined legal day. No statute is being deemed
-- effective merely because the presidential order would be authorized.
private def office := CnLaw.Semantics.Constitution.Presidency.presidentOffice.expected

private def postHandoff : CnLaw.OfficeHolding.Temporal.Holding Nat :=
  ⟨person, office, 3, none, plenaryStages.reading.source, .established⟩

private def prior : CnLaw.OfficeHolding.Temporal.Holding Nat :=
  ⟨⟨"fixture-prior"⟩, office, 1, some 3, plenaryStages.reading.source, .established⟩

private def decisionAtIndex (_ : OrgId) (_ : Nat) (instrument : Nat) : FactStatus :=
  FactStatus.ofBool (instrument == 7)

example : signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 2 7 = .negated := rfl
example : signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 3 7 = .established := rfl

private def genericChain (origin : String) : Chain Bool String String Nat Nat :=
  { origin := ⟨"order", origin, plenaryStages.reading.source⟩
    first := 0
    startingSource := plenaryStages.reading.source
    starts := fun _ _ => .established
    steps := [
      ⟨0, 1, plenaryStages.reading.source, fun _ n => FactStatus.ofBool (n < 5)⟩,
      ⟨1, 2, committeeStages.reading.source, fun instant _ =>
        if instant then .established else .undetermined⟩] }

example : (genericChain "population").assess "order" applicable true 2 3 .established =
    .established := rfl
example : (genericChain "different-root").assess "order" applicable true 2 6 .established =
    .negated := rfl
example : (genericChain "population").assess "other-order" applicable true 2 3 .established =
    .negated := rfl
example : (genericChain "population").assess "order" applicable false 2 3 .established =
    .undetermined := rfl

-- Across the same civil day, the archive identity is the same; case facts
-- retain their own instant and can give different authorization outcomes.
private def archiveClock : CnLaw.TemporalValidity.EditionClock (Nat × Nat) := ⟨Prod.fst⟩

example : ArchiveAt.organization archiveClock (10, 6) [] npcOrgId =
    ArchiveAt.organization archiveClock (10, 19) [] npcOrgId := rfl

private def grant : AuthorityGrant :=
  { grantId := "fixture", source := .statutorySubstantive, grantor := none, grantee := npcOrgId,
    allowedGranteeTypes := [], matters := ["fixture"], territory := .dynamicDivision ⟨"fixture"⟩,
    begins := 10, ending := none, basis := ⟨"fixture", "fixture", none, "fixture"⟩ }

private def exactFacts (instant : Nat × Nat) : AuthorityRequest :=
  ⟨npcOrgId, "fixture", 0, .established, FactStatus.ofBool (5 < instant.2), .negated, false⟩

example : ArchiveAt.authority archiveClock (10, 4) [] grant exactFacts =
    evaluateAuthority [] grant { exactFacts (10, 4) with day := 10 } := rfl

end CnLaw.AuthorizationChecks
