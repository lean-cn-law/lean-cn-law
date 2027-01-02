-- @audit-tag interpretation-evidence
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Kernel.Interpretation.ParentTransport
import CnLaw.Kernel.Entity.ActorIdentityEvidence
import CnLaw.Kernel.Syntax.Reference.Selected
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

open CnLaw.Semantics.Constitution.Tests.Sources

/-! AI: Source-node discovery and occurrence-bound interpretation models. -/
namespace CnLaw.TerminologyCatalogueChecks
open CnLaw.Syntax
open CnLaw.LegalModel

private def source : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "review", .ordinary 1, "1"⟩, "甲"⟩
    methods := [.literal], conclusion := "解释", scopeNote := "测试适用地" }

private def shared : Terminology.TermId := ⟨`fixtureTerm⟩
private def other : Terminology.TermId := ⟨`otherTerm⟩

private def accepted : Terminology.Candidate Nat := ⟨shared, `accepted, fun _ => 1⟩
private def omitted : Terminology.Candidate Nat := ⟨shared, `omitted, fun _ => 2⟩
private def localModel : Terminology.Candidate Nat := ⟨shared, `localModel, fun _ => 3⟩
private def otherModel : Terminology.Candidate Nat := ⟨other, `otherModel, fun _ => 4⟩

example : (Terminology.select shared source [accepted, localModel]).map (·.map (·.1)) =
    some [`accepted, `localModel] := by decide

example : (Terminology.select shared source [accepted, accepted]).isNone = true := by decide
example : (Terminology.select shared source [accepted, otherModel]).isNone = true := by decide

example : Terminology.querySelectedAt shared source [accepted, localModel]
    (fun _ (_ : Nat) => true) (fun _ _ _ => true) (fun n _ => if n == 1 then some true else none) 0 =
    some [(`accepted, some true), (`localModel, none)] := by decide

example : Terminology.querySelectedAt shared source [omitted]
    (fun _ (_ : Nat) => false) (fun _ _ _ => true) (fun n _ => some n) 0 = none := by decide

-- AI: Discover two distinct answers at the same facts and instant, without a separate model.
private def fixtureQuery : Terminology.QueryContext Nat Nat Nat Bool :=
  ⟨source, (fun _ _ facts => facts > 0), (fun candidate _ atTime _ => candidate.key != `localModel || atTime >= 20180311), fun threshold _ facts => some (decide (threshold ≤ facts))⟩

example : fixtureQuery.candidateApplies localModel source 20040314 2 = false := by decide

private def differingCase := fixtureQuery.distinguish accepted localModel 20180311 2 (by
  refine ⟨rfl, by decide, rfl, ?_⟩
  change true ≠ false
  decide)

private def differingFromOmitted := fixtureQuery.distinguish omitted localModel 20180311 2 (by
  refine ⟨rfl, by decide, rfl, ?_⟩
  change true ≠ false
  decide)

example : (Terminology.Offer.withDifferences "新模型" "门槛从一或二变为三"
    differingCase [differingFromOmitted]).comparedWith = [`accepted, `omitted] := rfl

private def phenomenon : Terminology.Entry :=
  { term := shared, spelling := source.source.quotation, source := source.source
    firstToken := 0, tokenCount := 1, declaresTerm := true
    models := [Terminology.Offer.withDifferences "新模型" "门槛从一或二变为三"
      differingCase [differingFromOmitted]] }

#guard (Terminology.candidates [phenomenon] shared).flatMap
  (fun (offer,_) => offer.evidence.map (·.baseline)) == [`accepted, `omitted]

end CnLaw.TerminologyCatalogueChecks

namespace CnLaw.TerminologyCatalogueChecks.ParentProof
open CnLaw.Organization CnLaw.Objects
open CnLaw.Interpretation.NodeObservation
open CnLaw.Semantics.Constitution GeneralPrinciple CnLaw.Syntax.Static

open CnLaw.Semantics.Shared.LegalIdentityRelations

-- 合成回归数据，不断言任何现实身份或国籍。
example :
    let identityHistoryFixture : IdentityHistory CnLaw.TemporalValidity.Day Nat :=
      let older := CnLaw.LegalModel.PropertyPeriod.ofDays 20000101 (some 20010101)
      let newer := CnLaw.LegalModel.PropertyPeriod.ofDays 20010101 (some 20020101)
      { nationality := [
          ⟨⟨"person"⟩, (), ⟨"country"⟩, older, .recorded 1, true⟩,
          ⟨⟨"person"⟩, (), ⟨"country"⟩, newer, .recorded 2, false⟩]
        registration := [
          ⟨⟨"org"⟩, (), ⟨"country"⟩, older, .recorded 3, false⟩,
          ⟨⟨"org"⟩, (), ⟨"country"⟩, newer, .recorded 4, true⟩] }
    let nationalityAt := identityHistoryFixture.nationalityAt (fun _ _ => false) ⟨"person"⟩ ⟨"country"⟩
    let registrationAt := identityHistoryFixture.registrationAt (fun _ _ => false) ⟨"org"⟩
    let conflict := { identityHistoryFixture with nationality :=
      ⟨⟨"person"⟩, (), ⟨"country"⟩, CnLaw.LegalModel.PropertyPeriod.ofDays 20000101 none, .recorded 5, false⟩ ::
        identityHistoryFixture.nationality }
    nationalityAt 20000101 = .established ∧
    nationalityAt 20010101 = .negated ∧
    nationalityAt 20020101 = .undetermined ∧
    registrationAt ⟨"country"⟩ 20000101 = .negated ∧
    registrationAt ⟨"country"⟩ 20010101 = .established ∧
    registrationAt ⟨"country"⟩ 19991231 = .undetermined ∧
    registrationAt ⟨"other-jurisdiction"⟩ 20010101 = .undetermined ∧
    conflict.nationalityAt (fun _ _ => false) ⟨"person"⟩ ⟨"country"⟩ 20000101 = .undetermined :=
  by decide

private abbrev ActorCase :=
  ObjectId × IdentityHistory Bool CnLaw.LawSource.SourceText

private def organization : ObjectId := ⟨"synthetic-unregistered-organization"⟩

-- Both readings use the same actor, dated classification and registration facts.
private def country : ObjectId := ⟨"cn-prc"⟩

private def organizationHistory (registered : Bool) : IdentityHistory Bool CnLaw.LawSource.SourceText :=
  let basis := CnLaw.LegalModel.PropertyBasis.recorded source.source
  let record := CnLaw.Objects.RelationClaims.classificationRecord
    (system := CnLaw.Objects.RelationClaims.identitySystem)
  ⟨[], [⟨organization, (), country, ⟨id⟩, basis, registered⟩],
    [CnLaw.Objects.RelationClaims.existenceRecord
       ⟨"fixture.catalogue.actor-life"⟩ organization ⟨id⟩ basis true,
     record ⟨"fixture.catalogue.organization-classification"⟩ organization
        CnLaw.Objects.RelationClaims.Category.organization ⟨id⟩ basis true,
     record ⟨"fixture.catalogue.person-classification"⟩ organization
        CnLaw.Objects.RelationClaims.Category.person ⟨id⟩ basis false]⟩

private def witness : ActorCase := ⟨organization, organizationHistory false⟩

private def observe (category : ObjectId) (scope : ActorIdentityScope)
    (facts : ActorCase) (instant : Bool) : Option Bool :=
  match scope.conditionAtInstant facts.2 (fun _ _ => false) instant facts.1 category with
  | .established => some true
  | .excluded => some false
  | .requires _ => none

private def window :=
  articlePreparedWindows.retainedWindow (articlePreparedWindows.recordedFrom .enacted1982)

private def inScope (_ : ActorCase) (instant : Bool) : Prop :=
  window.inForceAt { legalDay := fun _ => 20180312 } instant

-- These two counterfactual scopes are test input supplied by a caller.
-- They are not interpretations published by Article 1.
private def categoryOnly : ActorIdentityScope := {}
private def registered : ActorIdentityScope := { registrationIn := some country }

private def candidate (key : Lean.Name) (scope : ActorIdentityScope) :
    CnLaw.Syntax.NodeCompetition.Candidate ActorCase Bool Bool :=
  ⟨key, inScope, fun facts instant answer =>
    observe CnLaw.Objects.RelationClaims.Category.organization scope facts instant = some answer,
    fun _ _ _ _ left right => Option.some.inj (left.symm.trans right)⟩

-- Affirmative registration cannot witness an opposite answer.
private def registeredWitness : ActorCase := ⟨organization, organizationHistory true⟩

private def observed :=
  #[candidate `categoryOnly categoryOnly, candidate `registered registered]
#guard observed.map (·.key) == #[`categoryOnly, `registered]

example : observed[0].known registeredWitness true true := by rfl
example : observed[1].known registeredWitness true true := by rfl
example : ¬ observed[1].known registeredWitness true false := by
  intro denied
  have accepted : observed[1].known registeredWitness true true := by rfl
  exact Bool.noConfusion (observed[1].knownUnique _ _ _ _ accepted denied)

private def child : ApplicableDifferenceAt inScope
    (observe CnLaw.Objects.RelationClaims.Category.organization categoryOnly)
    (observe CnLaw.Objects.RelationClaims.Category.organization registered) witness true :=
  ⟨rfl, ⟨true, false, rfl, rfl, by decide⟩⟩

private def parent (facts : ActorCase) (instant answer : Bool) : Option Bool :=
  CnLaw.Interpretation.NodeObservation.orKnown (some answer)
    (observe CnLaw.Objects.RelationClaims.Category.person {} facts instant)

-- The other branch has explicit negative classification evidence.
example : (child.compareThrough (parentScope := inScope) parent child.applicable).evidence.kind =
    .distinguished := rfl

end CnLaw.TerminologyCatalogueChecks.ParentProof

namespace CnLaw.TerminologyCatalogueChecks.ExplicitExternalReading
open CnLaw.Syntax CnLaw.LegalModel
open CnLaw.Semantics.Constitution GeneralPrinciple CnLaw.Syntax.Static

private def term := declarationId (article1.key `stateNature) `stateNature.workerPeasantAllianceTerm

-- Synthetic, expressly non-authoritative commentary from a different source.
private def commentary : CnLaw.LawSource.SourceText :=
  ⟨⟨.pending "fixture-commentary" "Research note fixture", "v1", .ordinary 1, "1"⟩, "工农联盟"⟩

private def reading : Terminology.Candidate Bool :=
  ⟨term, `fixtureCommentaryReading, fun _ => true⟩

private def external : Terminology.Entry :=
  { term, source := commentary, spelling := commentary.quotation
    firstToken := 0, tokenCount := 1, declaresTerm := false
    models := [Terminology.Offer.simple reading.key "假设读法，不是有权解释"] }

private def checkSource (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1]).toOption
  let first ← (db.atEdition (article1.key `stateNature) e).toOption
  let owner ← (first.term `stateNature.prcTerm).toOption
  guard (owner.origin.identity == some ParentProof.country)
  let index ← first.declarations.toOption
  let [(entry,[])] := Terminology.lookup index commentary.quotation | none
  let [(offer,origin)] := Terminology.candidates (external :: index) term | none
  guard (entry.term == term && offer.declaration == reading.key &&
    origin.source == commentary && !origin.declaresTerm && origin.officialInterpretation.isNone)
  let context : ConceptReading :=
    { source := first.record.site.source, methods := [.literal]
      conclusion := "术语查找", scopeNote := "仅作测试" }
  let evaluate := fun (selected : List (Terminology.Candidate Bool)) (instant : Nat) =>
    Terminology.querySelectedAt term context selected (fun _ _ => true)
      (fun _ _ t => decide (42 ≤ t)) (fun answer _ => some answer) instant
  return evaluate [] 42 == some [] &&
    evaluate [reading] 41 == some [(`fixtureCommentaryReading, none)] &&
    evaluate [reading] 42 == some [(`fixtureCommentaryReading, some true)]

-- The index doesn't choose this interpretation, and selection doesn't waive applicability.
#guard HistoricalCorpus.supportedEditions.all fun e => checkSource e == some true

end CnLaw.TerminologyCatalogueChecks.ExplicitExternalReading
