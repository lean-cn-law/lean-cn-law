-- @audit-tag authorization
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Kernel.Normative.Authorization
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency.DecisionQueries
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitutional.Legislation.Promulgation
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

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

open CnLaw.Syntax.Static GeneralPrinciple RuleOfLaw CongressStatus LegislativePower PresidentialElection

private def signingSources := HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article2,article5,article57,article58,article79,article80]

private def signingAuthority {Instant Instrument : Type}
    (sourceInForce : SourceText → Instant → FactStatus)
    (issuer : ObjectId)
    (decisionFor : ObjectId → Instant → Instrument → FactStatus) :
    Option (CnLaw.Authorization.Chain Instant String String ObjectId Instrument) := do
  let db ← signingSources.toOption
  let r ← (domesticDecision db .amended2018 `domestic.promulgation).toOption
  let [branch] := r.branches | none
  let b := branch.governing
  let election ← (db.atEdition (PresidentialElection.article79.key `election) .amended2018).toOption
  let president ← (query election `election.electPresident).toOption
  guard ((← president.cursor.objectId.toOption) == b.holder)
  let country ← (query election `election.electCountry).toOption
  guard ((← country.cursor.objectId.toOption) == ⟨"cn-prc"⟩ &&
    election.record.site.source == Presidency.presidentialElection.reading.source)
  let people ← (db.atEdition (GeneralPrinciple.article2.key `popularSovereignty) .amended2018).toOption
  let document ← (← branch.member.nominalHead.toOption).objectId.toOption
  let procedure := if issuer == npcOrgId then plenaryStages else committeeStages
  let reading : CnLaw.Interpretation.Reading SourceText := {
    source := r.source.record.site.source, methods := [.literal]
    conclusion := "国家主席根据有权机关的决定公布法律。"
    scopeNote := "仅判断特定文书的公布权限，不预断已签署、已公布或已生效。" }
  return {
    origin := ⟨"CN","人民",people.record.site.source⟩
    power := ⟨reading,b.holder,fun instant instrument =>
      let listed := procedure.expected.contains (.pass,issuer) &&
        procedure.expected.contains (.sign,presidencyOrgId)
      FactStatus.all [sourceInForce procedure.reading.source instant, .ofBool listed,
        branch.assess b.holder issuer b.action document none instrument instrument instant
          (fun c => sourceInForce c.authority.source.record.site.source c.occasion)
          (fun c => decisionFor c.authority.issuer c.occasion c.record)]⟩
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
  match signingAuthority sourceInForce issuer decisionFor with
  | none => .undetermined
  | some chain =>
    let office := chain.power.expected.1
    chain.assess "CN" sourceInForce instant office instrument (holdingAt instant person office)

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
        [(⟨"role.country"⟩, ⟨"cn-prc"⟩), (⟨"role.office"⟩, office)]
        (fun reading atTime => sourceInForce reading.source atTime == .established)
        ⟨"relation.incumbent"⟩ time
      ((holder.map (fun who => FactStatus.ofBool (who == actor))).getD .undetermined))
    person issuer instant instrument


#guard
  (show Option Bool from do
    let db ← signingSources.toOption
    let power := (← (db.atEdition (article80.key `domestic) .amended2018).toOption).record.site.source
    let legislature := (← (db.atEdition (LegislativePower.article58.key `legislation) .amended2018).toOption).record.site.source
    let query := fun excluded status issuer =>
      signAuthorizedAt (fun src _ => if src == excluded then status else .established)
        pass credential person issuer true 7
    return query power .negated npcOrgId == .negated &&
      query power .undetermined npcOrgId == .undetermined &&
      query legislature .negated npcOrgId == .negated &&
      query plenaryStages.reading.source .negated npcOrgId == .negated &&
      query plenaryStages.reading.source .negated npcscOrgId == .established &&
      query committeeStages.reading.source .negated npcscOrgId == .negated) == some true

-- Two instants in one caller-defined legal day. No statute is being deemed
-- effective merely because the presidential order would be authorized.
private def tenure (holder : ObjectId) (active : Nat → Bool)
    (office : ObjectId := ⟨"cn.office.president"⟩) : Tenure :=
  let roles : List (ObjectId × ObjectId) := [(⟨"role.country"⟩, ⟨"cn-prc"⟩), (⟨"role.office"⟩, office)]
  ⟨fun role => roles.lookup role,
   ⟨holder, [], [⟨holder, ⟨"relation.incumbent"⟩, holder, ⟨active⟩,
      .interpreted Presidency.presidentialElection.reading⟩]⟩⟩

private def postHandoff := tenure person (fun time => 3 ≤ time)
private def prior := tenure ⟨"fixture-prior"⟩ (fun time => 1 ≤ time && time < 3)

private def decisionAtIndex (_ : ObjectId) (_ : Nat) (instrument : Nat) : FactStatus :=
  FactStatus.ofBool (instrument == 7)


private theorem signingChecks :
    signAuthorizedAt applicable pass credential person npcOrgId true 7 = .established ∧
    signAuthorizedAt applicable pass credential person npcscOrgId true 7 = .established ∧
    signAuthorizedAt applicable pass credential person npcOrgId true 9 = .negated ∧
    signAuthorizedAt applicable pass credential person npcOrgId false 7 = .undetermined ∧
    signAuthorizedAt applicable pass (fun _ _ _ => .undetermined) person npcOrgId true 7 =
    .undetermined ∧
    signAuthorizedAt applicable pass credential person ⟨"non-competent-fixture"⟩ true 7 =
    .negated ∧
    signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
    decisionAtIndex person npcOrgId 2 7 = .negated ∧
    signAuthorizedForHoldingAt [prior, postHandoff] (fun _ _ => .established)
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
