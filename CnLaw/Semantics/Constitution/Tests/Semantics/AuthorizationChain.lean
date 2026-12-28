-- @audit-tag authorization
import CnLaw.Kernel.Normative.Authorization
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency.DecisionQueries
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitutional.Legislation.Promulgation

/-! Synthetic exercises of the sourced model; not evidence of actual holding or decisions. -/
namespace CnLaw.AuthorizationChecks

open CnLaw CnLaw.Authorization CnLaw.Organization CnLaw.Objects CnLaw.LawSource
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw.Semantics.Constitutional.Legislation.Promulgation CnLaw.Semantics.OrganizationAuthority

private def person : ObjectId := ⟨"fixture-holder"⟩

private def pass : ObjectId → Bool → Nat → FactStatus :=
  fun _ instant document =>
    if document != 7 then .negated else if instant then .established else .undetermined

private def applicable (_ : SourceText) (_ : Bool) : FactStatus := .established
private def credential (_ : Bool) (_ : ObjectId)
    (_ : ObjectId) : FactStatus := .established

/-- The order-specific power origin is kept apart from the office's competence.
The two legislature routes are conditions of the national signing rule, not
transfers of legislative power from NPC or NPCSC to the President. -/
private def promulgationAuthorityChain {Instant Instrument : Type}
    (sourceInForce : SourceText → Instant → FactStatus)
    (issuer : ObjectId)
    (decisionFor : ObjectId → Instant → Instrument → FactStatus) :
    CnLaw.Authorization.Chain Instant String String ObjectId Instrument :=
  let law := domestic.modelInEdition ⟨.amended2018, by decide⟩
  let holder := domestic.headOfState
  let prepared := prepareDomesticDecision? .amended2018 (some domestic.promulgation)
  let procedure := if issuer == npcOrgId then plenaryStages else committeeStages
  { origin := ⟨"CN", "人民",
        (GeneralPrinciple.popularSovereignty.modelAtKnown .amended2018).reading.source⟩
    power := ⟨law.reading, holder, fun instant instrument =>
      let listed := procedure.expected.contains (.pass, issuer) &&
        procedure.expected.contains (.sign, presidencyOrgId)
      FactStatus.all [sourceInForce procedure.reading.source instant, .ofBool listed,
        (prepared.map (fun reading =>
          reading.assess holder domestic.promulgation none domestic.legalDocument
            (⟨"fixture.document"⟩ : ObjectId) (⟨"fixture.decision"⟩ : ObjectId)
            (⟨"fixture.event"⟩ : ObjectId) (.object issuer)
            (fun route body _ _ _ _ _ _ _ =>
              (sourceInForce route.source instant).and
                (if body == .unidentified then .undetermined
                  else FactStatus.ofBool (LegislativePower.legislation.actors.contains body)))
            (fun body _ _ _ _ _ _ _ => match body with
              | .object actor => decisionFor actor instant instrument
              | _ => .undetermined))).getD .undetermined]⟩
    steps := [] }

/-- Check authorization for the presidential order concerning the same
instrument used by the passage/decision evidence. Office evidence is a
separate relation at the supplied instant. This does not say that an
order was signed or that the law has been published. -/
private def signAuthorizedAt {Instant Instrument : Type}
    (sourceInForce : CnLaw.LawSource.SourceText → Instant → FactStatus)
    (decisionFor : ObjectId → Instant → Instrument → FactStatus)
    (holdingAt : Instant → ObjectId → ObjectId → FactStatus)
    (person : ObjectId) (issuer : ObjectId) (instant : Instant) (instrument : Instrument) :
    FactStatus :=
  (promulgationAuthorityChain sourceInForce issuer decisionFor).assess "CN" sourceInForce instant
    PresidentialElection.election.electPresident.id instrument (holdingAt instant person PresidentialElection.election.electPresident.id)

-- A unique holder for the office in this jurisdiction at the exact instant.
private abbrev Tenure := TemporalObjectRelation Nat ObjectId (Option ObjectId)
  ObjectId ObjectId ObjectId SourceText

private def signAuthorizedForHoldingAt {Instrument : Type}
    (rows : List Tenure)
    (sourceInForce : SourceText → Nat → FactStatus)
    (decisionFor : ObjectId → Nat → Instrument → FactStatus)
    (person issuer : ObjectId) (instant : Nat) (instrument : Instrument) : FactStatus :=
  signAuthorizedAt sourceInForce decisionFor
    (fun time actor office =>
      let holder := TemporalObjectRelation.uniqueAttributeAtFor rows
        [(⟨"role.country"⟩, PresidentialElection.election.electCountry), (⟨"role.office"⟩, office)]
        (fun reading atTime => sourceInForce reading.source atTime == .established)
        ⟨"relation.incumbent"⟩ time
      ((holder.map (fun who => FactStatus.ofBool (who == actor))).getD .undetermined))
    person issuer instant instrument

example : signAuthorizedAt applicable pass credential person npcOrgId true 7 = .established := by decide +kernel
example : signAuthorizedAt applicable pass credential person npcscOrgId true 7 = .established := by decide +kernel
example : signAuthorizedAt applicable pass credential person npcOrgId true 9 = .negated := by decide +kernel
example : signAuthorizedAt applicable pass credential person npcOrgId false 7 = .undetermined := by decide +kernel
example : signAuthorizedAt applicable pass (fun _ _ _ => .undetermined) person npcOrgId true 7 =
    .undetermined := by decide +kernel
example : signAuthorizedAt applicable pass credential person ⟨"non-competent-fixture"⟩ true 7 =
    .negated := by decide +kernel

#guard
  let power := (domestic.modelInEdition ⟨.amended2018, by decide⟩).reading.source
  let legislature := (LegislativePower.legislation.modelAtKnown .amended2018).reading.source
  let query := fun excluded status issuer =>
    signAuthorizedAt (fun src _ => if src == excluded then status else .established)
      pass credential person issuer true 7
  query power .negated npcOrgId == .negated &&
    query power .undetermined npcOrgId == .undetermined &&
    query legislature .negated npcOrgId == .negated &&
    query plenaryStages.reading.source .negated npcOrgId == .negated &&
    query plenaryStages.reading.source .negated npcscOrgId == .established &&
    query committeeStages.reading.source .negated npcscOrgId == .negated

-- Two instants in one caller-defined legal day. No statute is being deemed
-- effective merely because the presidential order would be authorized.
private def tenure (holder : ObjectId) (active : Nat → Bool)
    (office : ObjectId := ⟨"cn.office.president"⟩) : Tenure :=
  let roles : List (ObjectId × ObjectId) := [(⟨"role.country"⟩, ⟨"cn-prc"⟩), (⟨"role.office"⟩, office)]
  ⟨fun role => roles.lookup role,
   ⟨holder, [], [⟨holder, ⟨"relation.incumbent"⟩, holder, ⟨active⟩,
      .interpreted PresidentialElection.election.model.reading⟩]⟩⟩

private def postHandoff := tenure person (fun time => 3 ≤ time)
private def prior := tenure ⟨"fixture-prior"⟩ (fun time => 1 ≤ time && time < 3)

private def decisionAtIndex (_ : ObjectId) (_ : Nat) (instrument : Nat) : FactStatus :=
  FactStatus.ofBool (instrument == 7)

example : signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 2 7 = .negated := by decide +kernel
example : signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 3 7 = .established := by decide +kernel

#guard
  let check := fun facts => signAuthorizedForHoldingAt facts (fun _ _ => .established)
    decisionAtIndex person npcOrgId 3 7
  check [] == .undetermined && check [prior] == .undetermined &&
    check [tenure person (fun time => 3 ≤ time && time < 3)] == .undetermined &&
    signAuthorizedForHoldingAt [postHandoff] (fun _ _ => .undetermined)
      decisionAtIndex person npcOrgId 3 7 == .undetermined &&
    check [postHandoff, tenure ⟨"another"⟩ (fun _ => true)] == .undetermined &&
    check [tenure person (fun _ => true) ⟨"cn.office.vicePresident"⟩] == .undetermined

private def genericChain (origin : String) : Chain Bool String String Nat Nat :=
  { origin := ⟨"order", origin, (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source⟩
    power := ⟨plenaryStages.reading, 0, fun _ _ => .established⟩
    steps := [
      ⟨0, 1, (show CnLaw.LegalModel (List (_ × ObjectId)) from plenaryStages).reading.source, fun _ n => FactStatus.ofBool (n < 5)⟩,
      ⟨1, 2, (show CnLaw.LegalModel (List (_ × ObjectId)) from committeeStages).reading.source, fun instant _ =>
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
private def archiveClock : CnLaw.TemporalValidity.EditionClock (Nat × Nat) := { legalDay := Prod.fst }

example : resolveOrgAt [] npcOrgId (archiveClock.legalDay (10, 6)) =
    resolveOrgAt [] npcOrgId (archiveClock.legalDay (10, 19)) := rfl

private def grant : AuthorityGrant :=
  { grantId := "fixture", source := .statutorySubstantive, grantor := none, grantee := npcOrgId,
    allowedGranteeTypes := [], matters := ["fixture"], territory := .dynamicDivision ⟨"fixture"⟩,
    begins := 10, ending := none, basis := ⟨"fixture", "fixture", none, "fixture"⟩ }

private def exactFacts (instant : Nat × Nat) : AuthorityRequest :=
  ⟨npcOrgId, "fixture", 0, .established, FactStatus.ofBool (5 < instant.2), .negated, false⟩

example : evaluateAuthority [] grant { exactFacts (10, 4) with day := archiveClock.legalDay (10, 4) } =
    evaluateAuthority [] grant { exactFacts (10, 4) with day := 10 } := rfl

end CnLaw.AuthorizationChecks
