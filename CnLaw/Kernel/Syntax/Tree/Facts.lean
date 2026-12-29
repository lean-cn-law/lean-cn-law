import CnLaw.Kernel.Syntax.Tree.Static

/-! Evidence is external to the statute. A key names an actual source
occurrence and the event or instant at which the observation was made. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization

/-- Missing or competing observations never certify a value. -/
def observed {K α : Type} [DecidableEq K] (rows : List (K × α)) (wanted : K) :
    Option α := do
  let [(_,value)] := rows.filter (fun row => decide (row.1 = wanted)) | none
  return value

/-- A predicate can be a real source occurrence without introducing a
global legal object identity. The selected source site is on FactKey. -/
structure SourcePredicateOccurrence where
  occurrence : Nat
  identity : Option ObjectId
  deriving DecidableEq

/-- A named object and its actual source occurrence are both necessary. -/
structure SourceObjectOccurrence where
  occurrence : Nat
  identity : ObjectId
  deriving DecidableEq

/-- Syntactic subject attachment does not imply thematic agency. -/
inductive ParticipationRole where
  | grammaticalSubject
  | thematic (role : ArgumentStructure.ThetaRole)
  deriving DecidableEq

/-- The source clause's own predicate/arguments, not the host's arguments.
A relative clause can lack an expressed object or subject. -/
structure SourceClauseOccurrence where
  clause : Nat
  predicate : SourcePredicateOccurrence
  subject : Option SourceObjectOccurrence
  object : Option SourceObjectOccurrence
  deriving DecidableEq

/-- A qualified host object has its own embedded source predicate. The
purpose's source clause is separate from the relative clause. -/
structure SourceRelativeQualification where
  actual : SourceClauseOccurrence
  clausalModifiers : List SourceClauseOccurrence
  deriving DecidableEq

/-- A source-bound observation. The source subject can be a legal class;
a concrete case beneficiary does not change the source subject's identity. -/
structure ParticipationEvidence where
  predicate : SourcePredicateOccurrence
  subject : SourceObjectOccurrence
  role : ParticipationRole
  participant : SourceObjectOccurrence
  target : SourceObjectOccurrence
  qualifiers : List SourceObjectOccurrence
  beneficiary : Option ObjectId
  relative : List SourceRelativeQualification := []
  manner : List SourceObjectOccurrence := []
  deriving DecidableEq

inductive FactRole where
  | relation (subject predicate target : ObjectId)
  | applicability (law : ObjectId) (provision : Option ObjectId) (operation holder item : ObjectId)
  | qualifiedRelation (subject predicate qualifier target : ObjectId)
  | withinScope (scope action member : ObjectId)
  | action (actor verb person target owner : ObjectId)
  | incident (event person : ObjectId) (place : Option ObjectId) (action : ObjectId) (qualification : Option ObjectId)
  | membership (person body role : ObjectId)
  | association (person category item : ObjectId)
  | interference (event person category : ObjectId) (particular : Option ObjectId)
  | performance (person verb : ObjectId) (actor : Objects.ObjectRef)
  | holding (person verb : ObjectId) (category : Option Objects.ObjectRef)
  | assessment (body group standard : ObjectId)
  | statutoryBasis (law provision item : ObjectId)
  | state (person condition : ObjectId)
  | participation (evidence : ParticipationEvidence)
  deriving DecidableEq

structure FactKey (T : Type) where
  site : Site
  occurrence : Nat
  instanceId : T
  role : FactRole
  deriving DecidableEq

abbrev Observations (T : Type) := List (FactKey T × FactStatus)

def FactKey.read [DecidableEq T] (key : FactKey T) (facts : Observations T) : FactStatus :=
  (observed facts key).getD .undetermined

/-- Applicability belongs to the case scope, not a participation
observation. Even a negated scope does not erase independently observed
conduct. -/
structure ParticipationReport where
  applicability : FactStatus
  observed : FactStatus
  deriving DecidableEq

def FactKey.participationReport [DecidableEq T] (key : FactKey T)
    (scope : FactStatus) (facts : Observations T) : Option ParticipationReport :=
  match key.role with
  | .participation _ => some ⟨scope,key.read facts⟩
  | _ => none

/-- One facet of the actual selected subject, predicate and target. Repeated
semantic identities retain distinct source occurrences. -/
def FactKey.participationQualificationDemands (key : FactKey T) : Option (List (FactKey T)) := do
  let .participation p := key.role | none
  let qualifications := p.qualifiers ++ p.manner
  if qualifications.isEmpty then return []
  let verb ← p.predicate.identity
  return qualifications.map fun q =>
    ⟨key.site,q.occurrence,key.instanceId,.qualifiedRelation p.subject.identity verb q.identity p.target.identity⟩

/-- Qualification affects the reported performance, not the antecedent
scope. A wrong subject cannot acquire applicability through observations. -/
def FactKey.qualifiedParticipationReport [DecidableEq T] (key : FactKey T)
    (scope : FactStatus) (actor : ObjectId) (facts : Observations T) : Option ParticipationReport := do
  let .participation p := key.role | none
  let qualifiers ← key.participationQualificationDemands
  let report ← key.participationReport (scope.and (.ofBool (actor == p.subject.identity))) facts
  return {report with observed := report.observed.and (FactStatus.all (qualifiers.map (·.read facts)))}

/-- A single observation can only answer the same keyed question. -/
theorem FactKey.read_single [DecidableEq T] (wanted given : FactKey T) (value : FactStatus) :
    wanted.read [(given,value)] = if given = wanted then value else .undetermined := by
  by_cases same : given = wanted <;> simp [FactKey.read, observed, same]

/-- Bind a verified source condition to its actual observation keys. The
same three-valued interpreter handles all callers, including absent evidence. -/
def bindConditionObservations {Result : Type} [DecidableEq T] (plan : CompiledCondition Facts Result)
    (keys : List (Lean.Name × FactKey T)) : CompiledCondition (Observations T) Result :=
  plan.contramap fun facts field => ((keys.lookup field).map (·.read facts)).getD .undetermined
end CnLaw.Syntax.Static
