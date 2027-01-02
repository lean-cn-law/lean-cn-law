import CnLaw.Semantics.Constitution.Compatibility.StableDataRender
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«034-ElectoralRights»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«080-PresidentialDomesticPowers»
import CnLaw.Kernel.Syntax.Tree.NominalEligibility
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution

/-! Source-selected compatibility payload for the old API only. The appointed
offices are read from Article80, never substituted with Article86's independent
composition. Historical ceilings are queried at one edition, not materialized. -/
namespace CnLaw.Semantics.Constitution.Presidency.StableDataSource
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple CongressStatus LegislativePower PresidentialElection PresidentialDomesticPowers
open CnLaw.Semantics.Constitution.Compatibility.StableDataRender
open CnLaw.Semantics.Constitution.Personnel

private def registry := (CnLaw.Syntax.Static.Corpus.registryFor
  CnLaw.Generated.Corpus.Constitution.archive articlePreparedWindows.referenceFor?
  [Preamble.Paragraph05.preamble,article1,article2,PrivateProperty.article13,
   ElectoralRights.article34,RuleOfLaw.article5,article57,article58,CongressTerm.article60,
   StateInstitution.article62,StandingCommitteePowers.article67,article79,article80]).toOption

private def person : ObjectId := ⟨"legacy.eligibility.subject"⟩
private def occasion : ObjectId := ⟨"legacy.eligibility.case"⟩

private structure CheckedEligibility {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) where
  permission : QualifiedPermission s ObjectId
  vote : FactKey ObjectId
  stand : FactKey ObjectId
  age : QualifiedQuantityDemand ObjectId

private def checkedEligibility {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Option (CheckedEligibility s) := do
  let verb := (← (query s `eligibility.electionAct).toOption).cursor
  let q ← (verb.qualifiedPermission occasion person).toOption
  let [.predicates .all [right1,right2],.quantity age] := q.subjects.premises | none
  let possess := (← (query s `eligibility.possess).toOption).cursor
  let voter := (← (query s `eligibility.voter).toOption).cursor
  let candidacy := (← (query s `eligibility.candidate).toOption).cursor
  let citizen := (← (query s `eligibility.citizen).toOption).cursor
  let country := (← (query s `eligibility.citizenCountry).toOption).cursor
  guard (q.subjects.head.id == citizen.id &&
    q.subjects.membership.role == .membership person (← country.objectId.toOption)
      (← citizen.objectId.toOption) &&
    right1.role == .qualifiedCondition person ⟨possess.id,some (← possess.objectId.toOption)⟩
    ⟨voter.id,← voter.objectId.toOption⟩ [] &&
    right2.role == .qualifiedCondition person ⟨possess.id,some (← possess.objectId.toOption)⟩
    ⟨candidacy.id,← candidacy.objectId.toOption⟩ [] && age.unit == .completedYear)
  return ⟨q,right1,right2,age⟩

structure TermSelection where
  origin : LawSource.SourceText
  ceiling : Option Nat
  offices : List Office
  reference : OrgId
  deriving DecidableEq

/-- Distinguish a genuine selected source with no express ceiling from a
missing/invalid source. A name omission cannot make a restrictive clause
disappear: the actual conjunct structure is checked first. -/
private def termIn? (db : Registry Edition) (e : Edition) : Option TermSelection := do
  let s ← (db.atEdition (article79.key `term) e).toOption
  let equal ← (query s `term.equality).toOption
  let comparisonFrame ← equal.cursor.parent?
  let comparisons ← comparisonFrame.measureComparisons.toOption
  let offices ← comparisons.mapM fun c => Office.ofObjectId c.owner
  guard (!offices.isEmpty && decide offices.Nodup && comparisons.all (·.operation == .eq))
  let first ← comparisons.head?
  guard (comparisons.all fun c => c.referenceOwner == first.referenceOwner)
  let frames := (← (query s `term.termFrames).toOption).cursor
  let clauses := (← frames.children).filter fun c => c.node.row.grammar.category == .S
  let ceiling ← match clauses with
    | [only] => do
      guard (only.node.start ≤ equal.id && equal.id < only.id)
      match query s `term.exceed with
      | .error .missingField => some none
      | _ => none
    | [prior,limitClause] => do
      guard (prior.node.start ≤ equal.id && equal.id < prior.id &&
        limitClause.node.row.grammar.dependency == some .conj)
      let exceed ← (query s `term.exceed).toOption
      guard (limitClause.node.start ≤ exceed.id && exceed.id < limitClause.id)
      let b ← (← exceed.cursor.parent?).memberBound.toOption
      guard (b.kind == .prohibition && b.limit.scale == .count &&
        b.participants == comparisons.map (·.owner))
      if b.op == .gt then some (some b.limit.amount)
      else if b.op == .ge && b.limit.amount > 0 then some (some (b.limit.amount-1))
      else none
    | _ => none
  return ⟨s.record.site.source,ceiling,offices,⟨first.referenceOwner.key⟩⟩

def termAt? (e : Edition) : Option TermSelection := registry.bind (fun db => termIn? db e)

structure Output where
  headOfState : Office
  congress : OrgId
  committee : OrgId
  elector : OrgId
  appointments : List Office
  electionOffices : List Office
  eligibleOffices : List Office
  termOffices : List Office
  termReference : OrgId
  minimumAge : Nat
  ageComparison : CnLaw.Semantics.ComparisonConditions.Comparison
  termCeiling : Option Nat
  electionOrigin : LawSource.SourceText
  eligibilityOrigin : LawSource.SourceText
  termOrigin : LawSource.SourceText
  domesticOrigin : LawSource.SourceText
  deriving DecidableEq

/-- A complete selected domestic authority description; its originating
source is independent of the election, eligibility and tenure sources. -/
structure DomesticSelection where
  headOfState : Office
  congress : OrgId
  committee : OrgId
  appointments : List Office
  origin : LawSource.SourceText
  deriving DecidableEq

private def domesticIn? (db : Registry Edition) (e : Edition) : Option DomesticSelection := do
  let s ← (db.atEdition (article80.key `domestic) e).toOption
  let role ← (← (query s `domestic.headOfState).toOption).cursor.objectId.toOption
  let congress ← (← (query s `domestic.congressDecisionBody).toOption).cursor.objectId.toOption
  let committee ← (← (query s `domestic.committeeDecisionBody).toOption).cursor.objectId.toOption
  let legislation ← (db.atEdition (article58.key `legislation) e).toOption
  let actors ← (← (query legislation `legislation.actors).toOption).cursor.coordination
  guard ((← actors.members.mapM fun c => c.objectId.toOption) == [congress,committee])
  let appointment ← (← (query s `domestic.appointment).toOption).cursor.predication.toOption
  let appointments ← (← appointment.targets.toOption).mapM fun t => do
    Office.ofObjectId (← (← t.member.nominalHead.toOption).objectId.toOption)
  guard (!appointments.isEmpty && decide appointments.Nodup)
  return ⟨← Office.ofObjectId role,⟨congress.key⟩,⟨committee.key⟩,appointments,s.record.site.source⟩

structure ElectionSelection where
  elector : OrgId
  offices : List Office
  origin : LawSource.SourceText
  deriving DecidableEq

private def electionIn? (db : Registry Edition) (e : Edition) : Option ElectionSelection := do
  let election ← (db.atEdition (article79.key `election) e).toOption
  let plan ← (← (query election `election.electAction).toOption).cursor.agentivePassive.toOption
  let elector ← plan.actor.objectId.toOption
  let electionOffices ← plan.targets.mapM fun c => do Office.ofObjectId (← c.objectId.toOption)
  return ⟨⟨elector.key⟩,electionOffices,election.record.site.source⟩

structure EligibilitySelection where
  offices : List Office
  minimumAge : Nat
  ageComparison : CnLaw.Semantics.ComparisonConditions.Comparison
  origin : LawSource.SourceText
  deriving DecidableEq

private def eligibilityIn? (db : Registry Edition) (e : Edition) : Option EligibilitySelection := do
  let eligibility ← (db.atEdition (article79.key `eligibility) e).toOption
  let checked ← checkedEligibility eligibility
  let q := checked.permission
  let age := checked.age
  let comparison : CnLaw.Semantics.ComparisonConditions.Comparison ← if age.operation == .ge then some .ge
    else if age.operation == .gt then some .gt else if age.operation == .le then some .le
    else if age.operation == .lt then some .lt else none
  let eligibleOffices ← q.targets.mapM fun t => Office.ofObjectId t.target.identity
  return ⟨eligibleOffices,age.limit,comparison,eligibility.record.site.source⟩

def domesticAt? (e : Edition) : Option DomesticSelection := registry.bind (fun db => domesticIn? db e)
def electionAt? (e : Edition) : Option ElectionSelection := registry.bind (fun db => electionIn? db e)
def eligibilityAt? (e : Edition) : Option EligibilitySelection := registry.bind (fun db => eligibilityIn? db e)

/-- The constructor contains no second legal model. Each field is already an
authenticated result from the corresponding source. -/
def combine (domestic : DomesticSelection) (election : ElectionSelection)
    (eligibility : EligibilitySelection) (tenure : TermSelection) : Output :=
  {
    headOfState := domestic.headOfState
    congress := domestic.congress
    committee := domestic.committee
    elector := election.elector
    appointments := domestic.appointments
    electionOffices := election.offices
    eligibleOffices := eligibility.offices
    termOffices := tenure.offices
    termReference := tenure.reference
    minimumAge := eligibility.minimumAge
    ageComparison := eligibility.ageComparison
    termCeiling := tenure.ceiling
    electionOrigin := election.origin
    eligibilityOrigin := eligibility.origin
    termOrigin := tenure.origin
    domesticOrigin := domestic.origin }

/-- Reuse the same registry in all four source selections. The certificate
below composes independently checked projections under this single
registry; production does not rebuild the registry four times. -/
def atEdition? (e : Edition) : Option Output := do
  let db ← registry
  let domestic ← domesticIn? db e
  let election ← electionIn? db e
  let eligibility ← eligibilityIn? db e
  let tenure ← termIn? db e
  return combine domestic election eligibility tenure

theorem atEdition?_eq_of_parts {e : Edition} {d : DomesticSelection} {n : ElectionSelection}
    {q : EligibilitySelection} {t : TermSelection}
    (hd : domesticAt? e = some d) (hn : electionAt? e = some n)
    (hq : eligibilityAt? e = some q) (ht : termAt? e = some t) :
    atEdition? e = some (combine d n q t) := by
  cases h : registry with
  | none => simp [domesticAt?, h] at hd
  | some db =>
    simp [domesticAt?, electionAt?, eligibilityAt?, termAt?, h] at hd hn hq ht
    simp [atEdition?, h, hd, hn, hq, ht]

def selected? := atEdition? .amended2018

/-- The retired scalar eligibility callback is only a projection of the
canonical qualified nominal evidence evaluator. Its arguments are supplied
facts; no real-world identity, eligibility, or age is invented. -/
def assessEligibility (citizen vote stand : FactStatus) (years : Option Nat) : FactStatus := Id.run do
  let result : Option FactStatus := do
    let db ← registry
    let s ← (db.atEdition (article79.key `eligibility) .amended2018).toOption
    let checked ← checkedEligibility s
    let q := checked.permission
    let age := checked.age
    let basis : CnLaw.Quantitative.Basis := ⟨person.key,"completed-anniversaries"⟩
    let facts := [(q.subjects.membership,citizen),(checked.vote,vote),(checked.stand,stand)]
    let samples : List (FactKey ObjectId × CnLaw.Quantitative.QuantitySample) :=
      years.map (fun n => [(age.key,⟨n,.completedYear,basis,occasion.key⟩)]) |>.getD []
    return q.subjects.assess occasion.key basis facts samples
  return result.getD .undetermined

def render (value : Output) : String :=
  let line := fun name type content => "abbrev " ++ name ++ " : " ++ type ++ " := " ++ content ++ "\n"
  let officeList := fun xs => "[" ++ String.intercalate ", " (xs.map reprStr) ++ "]"
  let org := fun (id : OrgId) => "⟨" ++ reprStr id.key ++ "⟩"
  let op := match value.ageComparison with
    | .ge => ".ge" | .gt => ".gt" | .le => ".le" | .lt => ".lt"
  "import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary\nimport CnLaw.Kernel.Source.LawSource\nimport CnLaw.Kernel.Entity.OrganizationIdentity\nimport CnLaw.Semantics.Shared.NumericBounds\n\n/-! GENERATED: Presidency.StableDataSource; do not edit. -/\nnamespace CnLaw.Semantics.Constitution.Presidency.StableData\nopen CnLaw.Semantics.Constitution.Personnel CnLaw.Organization\nopen CnLaw.Semantics.ComparisonConditions\n\n" ++
  line "headOfState" "Office" (reprStr value.headOfState) ++
  line "congress" "OrgId" (org value.congress) ++
  line "committee" "OrgId" (org value.committee) ++
  line "elector" "OrgId" (org value.elector) ++
  line "appointments" "List Office" (officeList value.appointments) ++
  line "electionOffices" "List Office" (officeList value.electionOffices) ++
  line "eligibleOffices" "List Office" (officeList value.eligibleOffices) ++
  line "termOffices" "List Office" (officeList value.termOffices) ++
  line "termReference" "OrgId" (org value.termReference) ++
  line "minimumAge" "Nat" (toString value.minimumAge) ++
  line "ageComparison" "Comparison" (op) ++
  line "termCeiling" "Option Nat" (match value.termCeiling with | none => "none" | some n => "some " ++ toString n) ++
  line "electionOrigin" "CnLaw.LawSource.SourceText" (renderSource value.electionOrigin) ++
  line "eligibilityOrigin" "CnLaw.LawSource.SourceText" (renderSource value.eligibilityOrigin) ++
  line "termOrigin" "CnLaw.LawSource.SourceText" (renderSource value.termOrigin) ++
  line "domesticOrigin" "CnLaw.LawSource.SourceText" (renderSource value.domesticOrigin) ++
  "\nend CnLaw.Semantics.Constitution.Presidency.StableData\n"

end CnLaw.Semantics.Constitution.Presidency.StableDataSource
