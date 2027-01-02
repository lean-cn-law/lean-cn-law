import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Reference.Competition.Selected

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
structure SourceObjectOccurrence (Identity : Type := ObjectId) where
  occurrence : Nat
  identity : Identity
  deriving DecidableEq

def SourceObjectOccurrence.asReference (p : SourceObjectOccurrence) : SourceObjectOccurrence ObjectRef :=
  ⟨p.occurrence,.object p.identity⟩

def SourceObjectOccurrence.objectOnly (p : SourceObjectOccurrence ObjectRef) : Option SourceObjectOccurrence := do
  let .object id := p.identity | none
  return ⟨p.occurrence,id⟩

/-- One selected temporal premise and the actual member whose occurrence
supplies its case observation. The lexical predicate can repeat in a second
premise without identifying the same event. -/
structure TemporalContextOccurrence where
  period : Nat
  predicate : SourcePredicateOccurrence
  member : SourceObjectOccurrence
  deriving DecidableEq

/-- Syntactic subject attachment does not imply thematic agency. -/
inductive ParticipationRole where
  | grammaticalSubject
  | thematic (role : ArgumentStructure.ThetaRole)
  deriving DecidableEq

/-- A selected oblique retains its attachment and optional overt adposition;
its nominal members remain distinct occurrences. -/
structure SourceObliqueOccurrence where
  occurrence : Nat
  adposition : Option Nat
  members : List (SourceObjectOccurrence ObjectRef)
  referring : List (Nat × ReferentConstraint) := []
  deriving DecidableEq

/-- The source clause's own predicate/arguments, not the host's arguments.
A relative clause can lack an expressed object or subject. -/
structure SourceClauseOccurrence where
  clause : Nat
  predicate : SourcePredicateOccurrence
  subject : Option SourceObjectOccurrence
  object : Option SourceObjectOccurrence
  obliques : List SourceObliqueOccurrence := []
  /-- The actual local negation marker, not evidence that a fact is false. -/
  negation : Option Nat := none
  deriving DecidableEq

/-- A qualified host object has its own embedded source predicate. The
purpose's source clause is separate from the relative clause. -/
structure SourceRelativeQualification where
  actual : SourceClauseOccurrence
  clausalModifiers : List SourceClauseOccurrence
  deriving DecidableEq

/-- One exact grammatical qualification edge. A shared modifier has its
own source attachment and a distinct governor for each distributed reading.
Nested qualifiers refer to their actual local governor, not the outer noun. -/
structure SourceQualificationOccurrence (Identity : Type := ObjectId) where
  governor : Nat
  attachment : Nat
  relation : UD.DepRel
  member : SourceObjectOccurrence Identity
  referring : Option (Nat × ReferentConstraint) := none
  deriving DecidableEq

/-- Reuse a concrete qualification in the reference-aware evidence path
without changing its actual source geometry. -/
def SourceQualificationOccurrence.asReference (q : SourceQualificationOccurrence) :
    SourceQualificationOccurrence ObjectRef :=
  ⟨q.governor,q.attachment,q.relation,q.member.asReference,q.referring⟩

/-- A concrete-only consumer must establish the actual object rather than
using the identity of a classification as an object. -/
def SourceQualificationOccurrence.objectOnly (q : SourceQualificationOccurrence ObjectRef) :
    Option SourceQualificationOccurrence := do
  return ⟨q.governor,q.attachment,q.relation,← q.member.objectOnly,q.referring⟩

/-- An actual governing predicate and its observed clausal argument.
The overt thematic participant is not a manufactured grammatical subject.
Case parties are distinct from source actor identities or categories. -/
structure SourceClausalGovernance where
  governor : SourcePredicateOccurrence
  role : UD.DepRel
  participantRole : ParticipationRole
  participant : SourceObjectOccurrence ObjectRef
  participantQualifications : List SourceQualificationOccurrence
  concreteParticipant : ObjectId
  concreteRecipient : ObjectId
  deriving DecidableEq

/-- A source-bound observation. The source subject can be a legal class;
a concrete case beneficiary does not change the source subject's identity. -/
structure ParticipationEvidence where
  predicate : SourcePredicateOccurrence
  subject : SourceObjectOccurrence ObjectRef
  role : ParticipationRole
  participant : SourceObjectOccurrence ObjectRef
  target : SourceObjectOccurrence ObjectRef
  nominalQualifications : List (SourceQualificationOccurrence ObjectRef)
  beneficiary : Option ObjectId
  relative : List SourceRelativeQualification := []
  manner : List SourceObjectOccurrence := []
  /-- The actual action noun of an explicitly marked nominal-agent reading. -/
  nominalAction : Option SourceObjectOccurrence := none
  /-- The actual embedded action of a separately observed matrix event. -/
  clausalContent : Option SourceClauseOccurrence := none
  /-- A whole-clause target has an explicit argument role. Its own
  occurrence is the target; its lexical content is a separate source view. -/
  clausalRole : Option UD.DepRel := none
  deriving DecidableEq

/-- A projection for inspecting members; the evidence stores only the
actual edges, not a second independently modifiable list. -/
def ParticipationEvidence.qualifiers (p : ParticipationEvidence) : List (SourceObjectOccurrence ObjectRef) :=
  p.nominalQualifications.map (·.member)

def ParticipationEvidence.targetObject (p : ParticipationEvidence) : Option SourceObjectOccurrence :=
  p.target.objectOnly

def ParticipationEvidence.objectQualifications (p : ParticipationEvidence) :
    Option (List SourceQualificationOccurrence) :=
  p.nominalQualifications.mapM SourceQualificationOccurrence.objectOnly

/-- A participation qualification names actual occurrences of the overall
predicate, subject, participant and target, as well as the exact qualifier
edge. Other uses of qualifiedRelation are not participation observations. -/
structure ParticipationQualification where
  predicate : SourcePredicateOccurrence
  subject : SourceObjectOccurrence ObjectRef
  participant : SourceObjectOccurrence ObjectRef
  role : ParticipationRole
  target : SourceObjectOccurrence ObjectRef
  beneficiary : Option ObjectId
  edge : SourceQualificationOccurrence ObjectRef
  deriving DecidableEq

/-- The subject may be unexpressed. No concrete actor is inferred from
another conjunct. The actual lexical predicate, target and exact
qualification geometry remain part of the observation. -/
structure SourceThematicTargetOccurrence where
  attachment : Nat
  marker : Nat
  role : ArgumentStructure.ThetaRole
  deriving DecidableEq

/-- An actor/member observation retains the source's thematic role
marker and its actual member separately from the predicate's object. -/
structure SourceAscribedParticipant where
  marker : SourceThematicTargetOccurrence
  member : SourceObjectOccurrence
  deriving DecidableEq

structure SourcePredicationEvidence where
  subject : Option SourceObjectOccurrence
  predicate : SourcePredicateOccurrence
  target : SourceObjectOccurrence
  qualifications : List SourceQualificationOccurrence
  thematic : Option SourceThematicTargetOccurrence := none
  deriving DecidableEq

/-- Either an actual typed lexical meaning or an explicitly named participant
role at the same source marker. No role is inferred from its spelling. -/
inductive SourceAdjunctMeaning where
  | atomic (meaning : SourceAtomicMeaning)
  | namedRole (role : ObjectId)
  deriving DecidableEq

structure SourceAdjunctEvidence where
  attachment : Nat
  marker : Nat
  meaning : SourceAdjunctMeaning
  nominal : SourceObjectOccurrence
  qualifications : List SourceQualificationOccurrence
  quantifiers : List (Nat × CnLaw.LegalModel.ScopeQuantifier)
  caseActor : Option ObjectId := none
  deriving DecidableEq

/-- A means and the intended result are separate observed questions.
The actual instrument is not the patient of the governing verb. -/
structure PurposeInstrumentEvidence where
  issuer : SourceObjectOccurrence
  issuerQualifications : List SourceQualificationOccurrence := []
  governors : List SourcePredicateOccurrence
  scope : Nat
  marker : Nat
  instrument : SourceObjectOccurrence
  qualifications : List SourceQualificationOccurrence
  deriving DecidableEq

structure PurposeGoalEvidence where
  issuer : SourceObjectOccurrence
  issuerQualifications : List SourceQualificationOccurrence := []
  governors : List SourcePredicateOccurrence
  goal : SourceClauseOccurrence
  subjectQualifications : List SourceQualificationOccurrence := []
  objectQualifications : List SourceQualificationOccurrence := []
  modifiers : List SourceQualificationOccurrence
  deriving DecidableEq

/-- A local oblique context in the controlled complement, with its actual
attachment, marker, object and own nominal qualifiers. No concrete location
is inferred from an adposition. -/
structure InstrumentalContextEvidence where
  attachment : Nat
  marker : Nat
  nominal : SourceObjectOccurrence
  qualifications : List SourceQualificationOccurrence
  deriving DecidableEq

/-- Control of an actual instrumental complement, not an observation that
the complement occurred or that the host target was achieved. -/
structure InstrumentalControlEvidence where
  governor : SourcePredicateOccurrence
  method : SourcePredicateOccurrence
  subject : SourceObjectOccurrence
  attachment : Nat
  marker : Nat
  contexts : List InstrumentalContextEvidence := []
  deriving DecidableEq

/-- Each concrete comparator is bound to its own actual source category.
The same legal-category identity does not identify a concrete participant. -/
structure ComparisonParticipant where
  source : SourceObjectOccurrence
  person : ObjectId
  deriving DecidableEq

structure ComparisonObservation where
  participants : List ComparisonParticipant
  predicate : SourcePredicateOccurrence
  object : SourceObjectOccurrence
  deriving DecidableEq

/-- A provision named as a lexical legal object is not an exact external
edition citation. Do not silently convert one into the other. -/
inductive StatutoryReference where
  | named (id : ObjectId)
  | pinned (source : LawSource.Provision)
  deriving DecidableEq

/-- A legal source prescribes a procedure, and this actual governing
operation must follow it. The prescribed procedure is not a made-up
statutory provision or the occurrence of any other activity. -/
structure SourceProcedureCompliance where
  basis : Nat
  marker : Nat
  prescription : SourceClauseOccurrence
  authorityQualifications : List SourceQualificationOccurrence
  procedure : SourceObjectOccurrence
  operation : SourcePredicateOccurrence
  subject : Option SourceObjectOccurrence
  subjectQualifications : List SourceQualificationOccurrence
  target : Option SourceObjectOccurrence
  targetQualifications : List SourceQualificationOccurrence
  deriving DecidableEq

/-- An actual controlled action and its governing source share their
explicit subject, while a performance observation remains independent
of the governing legal force. -/
structure DirectControlPerformance where
  governor : SourcePredicateOccurrence
  action : SourcePredicateOccurrence
  subject : SourceObjectOccurrence
  qualifications : List SourceQualificationOccurrence
  modality : Option Nat
  deriving DecidableEq

/-- The actual supporting causal event and the actual resulting loss are
separate source predications. Concrete case parties and event identities
belong to FactKey's typed instance, not to these statutory classes. -/
structure SourceCausalLink where
  marker : Nat
  supporting : SourcePredicateOccurrence
  supportingSubjects : List (SourceObjectOccurrence × List SourceQualificationOccurrence)
  supportingObject : SourceObjectOccurrence
  supportingQualifications : List SourceQualificationOccurrence
  focal : SourcePredicateOccurrence
  focalHolder : SourceObjectOccurrence
  focalObject : SourceObjectOccurrence
  focalQualifications : List SourceQualificationOccurrence
  deriving DecidableEq

/-- An observed ratio belongs to the selected action, argument and
actual population. No target is invented for an intransitive predicate.
A separate denominator rule is identified by its real source marker. -/
structure SourceRatioObservation where
  predicate : SourcePredicateOccurrence
  argument : Nat
  argumentRole : UD.DepRel
  population : Nat
  populationRole : UD.DepRel
  domain : SourceObjectOccurrence ObjectRef
  actor : Option (SourceObjectOccurrence ObjectRef)
  baseMarker : Option (Nat × SourceAtomicMeaning)
  deriving DecidableEq

/-- An explicit source-bound restriction can have no declared scope
identity. Preserve the actual predicate, subject, attachment and domain
occurrences in the same within-scope observation. The external candidate
identity remains a case key, not a fabricated source declaration. -/
structure ScopeOccurrence where
  predicate : Nat
  subject : Nat
  attachment : Nat
  domain : Nat
  deriving DecidableEq

/-- Separate factual time slots in a deadline interpretation. These do not
assert a source event or date merely because an interpretation names it. -/
inductive DeadlineKnowledgeRole where
  | opening | openingNotice | eventKnowledge | priorKnowledge | holderEligibility
  deriving DecidableEq

inductive FactRole where
  | deadlineKnowledge (governor : SourcePredicateOccurrence) (holder : SourceObjectOccurrence ObjectRef)
      (slot : DeadlineKnowledgeRole)
  | ratioObservation (evidence : SourceRatioObservation)
  | instrumentalControl (evidence : InstrumentalControlEvidence)
  | comparisonObservation (evidence : ComparisonObservation)
  | purposeInstrument (evidence : PurposeInstrumentEvidence)
  | purposeGoal (evidence : PurposeGoalEvidence)
  | procedureCompliance (evidence : SourceProcedureCompliance)
  | relation (subject predicate target : ObjectId)
  | applicability (law : ObjectId) (provision : Option StatutoryReference) (operation holder item : ObjectId)
  | qualifiedRelation (subject predicate qualifier target : ObjectId)
  | withinScope (scope action member : ObjectId)
      (source : Option ScopeOccurrence := none)
  | action (actor verb person target owner : ObjectId)
  | contextualAction (actor verb : ObjectId) (contexts : List TemporalContextOccurrence)
      (target owner : ObjectId)
  | incident (event person : ObjectId) (place : Option ObjectId) (action : ObjectId) (qualification : Option ObjectId)
  | membership (person body role : ObjectId)
  | association (person category item : ObjectId)
  | interference (event person category : ObjectId) (particular : Option ObjectId)
  | performance (person verb : ObjectId) (actor : Objects.ObjectRef)
  | holding (person verb : ObjectId) (category : Option Objects.ObjectRef)
  | assessment (body group standard : ObjectId)
  | statutoryBasis (law : ObjectId) (provision : LawSource.Provision) (item : ObjectId)
  | statutoryPerformance (law : ObjectId) (provision : LawSource.Provision) (holder operation item : ObjectId)
  | state (person condition : ObjectId)
  | quantityObservation (person : ObjectId) (operator measure : Nat)
  | quantityRangeObservation (person : ObjectId) (target : SourceObjectOccurrence)
      (lowerOperator upperOperator : Nat)
  | qualifiedMembership (person : ObjectId) (category : SourceObjectOccurrence)
      (qualifications : List (SourceQualificationOccurrence ObjectRef))
  | qualifiedCondition (person : ObjectId) (predicate : SourcePredicateOccurrence)
      (target : SourceObjectOccurrence) (qualifications : List SourceQualificationOccurrence)
  /-- A nominal qualifier's own predicate is not the matrix actor or
  a nominal identity. Preserve the actual governor, attachment and roles,
  including an adjective's oblique rather than fabricating an object. -/
  | nominalPredicateCondition (person : ObjectId) (governor : SourceObjectOccurrence ObjectRef)
      (relation : UD.DepRel) (clause : SourceClauseOccurrence)
      (qualifications : List SourceQualificationOccurrence)
  | normativeBasis (authority basis : SourceObjectOccurrence) (operator : SourcePredicateOccurrence)
  /-- Access and performance of distinct actual normative positions are
  distinct observations, even when their lexical content is shared. -/
  | ascribedConduct (nominal : Nat) (kind : NKind) (person : ObjectId)
      (predicate : SourcePredicateOccurrence) (target : Option SourceObjectOccurrence)
      (qualifications : List SourceQualificationOccurrence) (participant : Option SourceAscribedParticipant)
  | predicateObservation (evidence : SourcePredicationEvidence)
  | clauseObservation (evidence : SourceClauseOccurrence)
      (subjectQualifications objectQualifications : List SourceQualificationOccurrence)
      (governance : Option SourceClausalGovernance := none)
  | adjunctObservation (predicate : SourcePredicationEvidence) (adjunct : SourceAdjunctEvidence)
  | participation (evidence : ParticipationEvidence)
  /-- The concrete case actor is not the grammatical source category or beneficiary. -/
  | actorParticipation (person : ObjectId) (evidence : ParticipationEvidence)
  | participationQualification (evidence : ParticipationQualification)
  /-- A due-date value is independent of any reported completion status. -/
  | specifiedDeadlineDate (governor : SourcePredicateOccurrence) (commandedContent : Nat)
  | controlledPerformance (evidence : DirectControlPerformance)
  | causalLink (evidence : SourceCausalLink)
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

/-- A direct complete observation and its source-bound refinement answer
one legal premise. Absent or undetermined refinements are not a contrary
fact. Duplicates of a requested key fail closed; two resolved inconsistent
answers remain undetermined. Unrelated observations do not affect either. -/
def refineObservation [DecidableEq T] (direct : FactKey T) (parts : List (FactKey T))
    (evaluate : Observations T → FactStatus) (facts : Observations T) : FactStatus :=
  if (direct :: parts).any (fun key => (facts.filter (fun row => row.1 == key)).length > 1) then
    .undetermined
  else
    let coarse := direct.read facts
    let detail := if parts.any (fun key => facts.any (fun row => row.1 == key)) then evaluate facts else .undetermined
    match coarse, detail with
    | .undetermined, d => d
    | c, .undetermined => c
    | c, d => if c == d then c else .undetermined

/-- The qualified membership premise may be answered directly, or by an
actual base class observation and each source-bound qualification. No
independent qualification is silently established by another. -/
def FactKey.qualifiedMembershipComponents (key : FactKey T) : Option (List (FactKey T)) := do
  let .qualifiedMembership person category qualifications := key.role | none
  guard (!qualifications.isEmpty)
  let base : FactKey T := ⟨key.site,category.occurrence,key.instanceId,.qualifiedMembership person category []⟩
  return base :: qualifications.map (fun edge =>
    ⟨key.site,edge.attachment,key.instanceId,.qualifiedMembership person category [edge]⟩)

def FactKey.readCondition [DecidableEq T] (key : FactKey T) (facts : Observations T) : FactStatus :=
  match key.qualifiedMembershipComponents with
  | none => key.read facts
  | some parts => refineObservation key parts
      (fun observations => FactStatus.all (parts.map (·.read observations))) facts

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
  let qualifications := p.nominalQualifications ++ p.manner.map (fun member =>
    { governor := p.predicate.occurrence, attachment := member.occurrence,
      relation := .advmod, member := member.asReference })
  return qualifications.map fun edge =>
    ⟨key.site,edge.member.occurrence,key.instanceId,.participationQualification {
      predicate := p.predicate, subject := p.subject, participant := p.participant,
      role := p.role, target := p.target, beneficiary := p.beneficiary, edge }⟩

/-- Qualification affects the reported performance, not the antecedent
scope. A wrong subject cannot acquire applicability through observations. -/
def FactKey.qualifiedParticipationReport [DecidableEq T] (key : FactKey T)
    (scope : FactStatus) (actor : ObjectId) (facts : Observations T) : Option ParticipationReport := do
  let .participation p := key.role | none
  let qualifiers ← key.participationQualificationDemands
  let applicability := match p.subject.identity with
    | .object expected => FactStatus.ofBool (actor == expected)
    | _ => .undetermined
  let report ← key.participationReport (scope.and applicability) facts
  return {report with observed := report.observed.and (FactStatus.all (qualifiers.map (·.read facts)))}

/-- A single observation can only answer the same keyed question. -/
theorem FactKey.read_single [DecidableEq T] (wanted given : FactKey T) (value : FactStatus) :
    wanted.read [(given,value)] = if given = wanted then value else .undetermined := by
  by_cases same : given = wanted <;> simp [FactKey.read, observed, same]

/-- The marked input owner and the named binding endpoint are different
source positions. A phrase input can own an actual lexical predicate or
nominal modifier; neither can borrow a neighboring clause's binding. -/
structure ConditionInput {E : Type} {db : Registry E} {key : ProvisionId} (s : Selected db key) where
  private mk ::
  name : Lean.Name
  owner : Cursor s
  binding : Cursor s

/-- A checked operand coordinate in the actual source index. This is
the structural evidence used to hydrate a selected ConditionInput, not
an alternative condition model or an observation of a fact. -/
structure ConditionInputPoint (index : Index Label Bindings) where
  private mk ::
  name : Lean.Name
  ownerId : Nat
  ownerNode : Occurrence Label Bindings
  ownerLocated : index.nodes[ownerId]? = some ownerNode
  bindingId : Nat
  bindingNode : Occurrence Label Bindings
  bindingNamed : index.named[name]? = some bindingId
  bindingLocated : index.nodes[bindingId]? = some bindingNode

private def Index.conditionInputPoint (index : Index Label Bindings)
    (rootId : Nat) (rootNode : Occurrence Label Bindings)
    (coordinate : Lean.Name × Nat) : Except ConditionError (ConditionInputPoint index) :=
  let (name,location) := coordinate
  match ownerFound : index.nodes[location]? with
  | none => .error .invalidScope
  | some owner =>
    match named : index.named[name]? with
    | none => .error (.unresolvedInput name)
    | some binding =>
      match bindingFound : index.nodes[binding]? with
      | none => .error (.unresolvedInput name)
      | some node => do
        unless owner.row.input == some name && owner.start ≤ binding && binding ≤ location &&
            rootNode.start ≤ owner.start && location ≤ rootId do throw .invalidScope
        return ⟨name,location,owner,ownerFound,binding,node,named,bindingFound⟩

/-- The original exact condition-location checks, on the one source
index. The governing node is read from its actual position, not supplied
by a caller. The checked owner and named binding are retained together;
no name, owner, or coordinate can be borrowed from another occurrence. -/
def Index.conditionInputPoints (index : Index Label Bindings)
    (rootId : Nat) (names : List Lean.Name) (locations : List (Lean.Name × Nat)) :
    Except ConditionError (List (ConditionInputPoint index)) := do
  unless names == locations.map Prod.fst && names.Nodup &&
      (locations.map Prod.snd).Nodup do throw .invalidScope
  let some rootNode := index.nodes[rootId]? | throw .invalidScope
  locations.mapM (index.conditionInputPoint rootId rootNode)

private theorem Index.conditionInputPoint_coordinates (index : Index Label Bindings)
    (rootId : Nat) (rootNode : Occurrence Label Bindings) (coordinate : Lean.Name × Nat)
    (point : ConditionInputPoint index)
    (checked : index.conditionInputPoint rootId rootNode coordinate = .ok point) :
    (point.name,point.ownerId) = coordinate := by
  obtain ⟨name,location⟩ := coordinate
  simp only [Index.conditionInputPoint] at checked
  split at checked
  · cases checked
  · split at checked
    · cases checked
    · split at checked
      · cases checked
      · simp only [bind,Except.bind] at checked
        split at checked
        · change Except.ok _ = Except.ok point at checked
          injection checked with equal
          subst point
          rfl
        · cases checked

theorem checkedMapM_mapped {A B C F : Type} (rows : List A)
    (read : A → Except F B) (project : B → C) (sourceProject : A → C)
    (point : ∀ row result, read row = .ok result → project result = sourceProject row)
    (results : List B) (checked : rows.mapM read = .ok results) :
    results.map project = rows.map sourceProject := by
  induction rows generalizing results with
  | nil =>
    change Except.ok [] = Except.ok results at checked
    cases checked
    rfl
  | cons head tail ih =>
    cases first : read head with
    | error issue => simp [List.mapM_cons,first,bind,Except.bind] at checked
    | ok value =>
      cases rest : tail.mapM read with
      | error issue => simp [List.mapM_cons,first,rest,bind,Except.bind] at checked
      | ok values =>
        simp only [List.mapM_cons,first,rest,bind,Except.bind] at checked
        change Except.ok (value :: values) = Except.ok results at checked
        cases checked
        simp only [List.map_cons,point head value first,ih values rest]

private theorem checkedMapM_projection {A B F : Type} (rows : List A)
    (read : A → Except F B) (project : B → A)
    (point : ∀ row result, read row = .ok result → project result = row)
    (results : List B) (checked : rows.mapM read = .ok results) : results.map project = rows := by
  simpa using checkedMapM_mapped rows read project id point results checked

/-- On success the original checked index walk retains each exact ordered
owner coordinate; the original distinct-owner requirement also holds. -/
theorem Index.conditionInputPoints_coordinates (index : Index Label Bindings)
    (rootId : Nat) (names : List Lean.Name) (locations : List (Lean.Name × Nat))
    (points : List (ConditionInputPoint index))
    (checked : index.conditionInputPoints rootId names locations = .ok points) :
    points.map (fun point => (point.name,point.ownerId)) = locations ∧
      (locations.map Prod.snd).Nodup := by
  unfold Index.conditionInputPoints at checked
  by_cases valid : (names == locations.map Prod.fst && names.Nodup &&
      (locations.map Prod.snd).Nodup) = true
  · simp only [valid,ite_true,bind,Except.bind] at checked
    cases located : index.nodes[rootId]? with
    | none => simp [located] at checked
    | some rootNode =>
      have mapped : locations.mapM (index.conditionInputPoint rootId rootNode) =
          .ok points := by
        simpa only [located] using checked
      refine ⟨checkedMapM_projection locations _ _
        (index.conditionInputPoint_coordinates rootId rootNode) points mapped,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
      exact valid.2
  · simp [valid,bind,Except.bind] at checked

-- Hydration only attaches these already checked coordinates to the exact
-- selected source. The edition/site and all later evidence checks belong
-- to the Selected value, not to a raw index proof.
private def ConditionInputPoint.hydrate {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (point : ConditionInputPoint s.record.tree.index) : ConditionInput s :=
  ⟨point.name,⟨point.ownerId,point.ownerNode,point.ownerLocated⟩,
    ⟨point.bindingId,point.bindingNode,point.bindingLocated⟩⟩

private def Cursor.readConditionLocations {E Result : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (h : Cursor s)
    (plan : CompiledCondition Facts Result) (locations : List (Lean.Name × Nat)) :
    Except ConditionError (List (ConditionInput s)) :=
  (s.record.tree.index.conditionInputPoints h.id plan.inputs locations).map
    (List.map (ConditionInputPoint.hydrate (s := s)))

-- Operand binding depends only on the ordered names and exact owner
-- locations, never on the hypothetical evaluation supplied by a reading.
private theorem Cursor.readConditionLocations_reuse {E A B : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (root : Cursor s)
    (base : CompiledCondition Facts A) (alternative : CompiledCondition Facts B)
    (locations : List (Lean.Name × Nat)) (inputs : List (ConditionInput s))
    (same : alternative.inputs = base.inputs)
    (checked : root.readConditionLocations base locations = .ok inputs) :
    root.readConditionLocations alternative locations = .ok inputs := by
  unfold Cursor.readConditionLocations at checked ⊢
  rw [same]
  exact checked

private def Cursor.locatedConditionInputs {E Result : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (h : Cursor s)
    (located : Except ConditionError (CompiledCondition Facts Result × List (Lean.Name × Nat))) :
    Except ConditionError (CompiledCondition Facts Result × List (ConditionInput s)) := do
  let (plan,locations) ← located
  let inputs ← h.readConditionLocations plan locations
  return (plan,inputs)

/-- Expose the already-compiled operands to existing typed observation
readers. The ordinary condition compiler remains the only evaluator. -/
def Hit.conditionInputs {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name) :
    Except ConditionError (CompiledCondition Facts × List (ConditionInput s)) :=
  h.cursor.locatedConditionInputs (interpretLocated h)

/-- A successful structural compiler result and successful exact index
points hydrate the original selected operand reader. The result keeps
the very same source-dependent owner/binding coordinates. A raw point
does not authenticate any observation or legal interpretation. -/
theorem Hit.conditionInputs_fromIndex {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name)
    (plan : CompiledCondition Facts) (locations : List (Lean.Name × Nat))
    (points : List (ConditionInputPoint s.record.tree.index))
    (compiled : interpretLocated h = .ok (plan,locations))
    (checked : s.record.tree.index.conditionInputPoints h.id
      plan.inputs locations = .ok points) :
    ∃ inputs, h.conditionInputs = .ok (plan,inputs) ∧
      inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) =
        points.map (fun point => (point.name,point.ownerId,point.bindingId)) := by
  refine ⟨points.map (ConditionInputPoint.hydrate (s := s)), ?_, ?_⟩
  · simp [Hit.conditionInputs,Cursor.locatedConditionInputs,Cursor.readConditionLocations,
      compiled,bind,Except.bind,Hit.cursor,checked] <;> rfl
  · simp [ConditionInputPoint.hydrate,List.map_map,Function.comp_def]

/-- Same source fold and owner resolver; expose the already prepared
premise and exception without a second source preparation. -/
def Hit.conditionScopeInputs {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name) :
    Except ConditionError (ConditionScope FactStatus × List (ConditionInput s)) := do
  let scope ← interpretScopeLocated h
  let (_,inputs) ← h.cursor.locatedConditionInputs (.ok (scope.activeStatusPlan,scope.inputLocations))
  return (scope,inputs)

def Hit.branchConditionInputs {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name branchName : Lean.Name} (root : Hit s name) (branch : Hit s branchName) :
    Except ConditionError (CompiledCondition Facts × List (ConditionInput s)) :=
  root.cursor.locatedConditionInputs (interpretBranchLocated root branch)

structure LocatedConditionPlan {E : Type} {db : Registry E} {key : ProvisionId}
    (s : Selected db key) (Result : Type := FactStatus) where
  private mk ::
  plan : CompiledCondition Facts Result
  inputs : List (ConditionInput s)

def Hit.conditionPlan {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name) :
    Except ConditionError (LocatedConditionPlan s) := do
  let (plan,inputs) ← h.conditionInputs
  return ⟨plan,inputs⟩

/-- The original selected condition input reader supplies this exact
located plan. Keep its private constructor and both projections checked. -/
theorem Hit.conditionPlan_fromInputs {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name)
    (plan : CompiledCondition Facts) (inputs : List (ConditionInput s))
    (built : h.conditionInputs = .ok (plan,inputs)) :
    ∃ located : LocatedConditionPlan s,
      h.conditionPlan = .ok located ∧ located.plan = plan ∧ located.inputs = inputs := by
  refine ⟨⟨plan,inputs⟩,?_,rfl,rfl⟩
  simp [Hit.conditionPlan,built,bind,Except.bind] <;> rfl

/-- One derived formula and its actual ordered source operands. -/
structure PreparedGroupingAlternative where
  private mk ::
  key : Lean.Name
  formula : ConditionFormula

def PreparedGroupingAlternative.located {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (a : PreparedGroupingAlternative)
    (inputs : List (ConditionInput s)) : LocatedConditionPlan s :=
  ⟨⟨fun facts => a.formula.evaluate facts,inputs.map (·.name)⟩,inputs⟩

/-- A hypothetical grouping roster prepared from one actual selected source.
Only the actual author declaration can produce this data. It certifies
source/operand identity, not adoption of a reading or a case fact. -/
structure PreparedGroupingReadings {E : Type} {db : Registry E} {key : ProvisionId}
    (s : Selected db key) where
  private mk ::
  roster : GroupingReadings
  anchor : Nat
  governingScope : Nat
  inputs : List (ConditionInput s)
  alternatives : List PreparedGroupingAlternative

def PreparedGroupingReadings.plans {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (group : PreparedGroupingReadings s) :
    List (Lean.Name × LocatedConditionPlan s) :=
  group.alternatives.map fun a => (a.key,a.located group.inputs)

/-- Every hypothetical formula has the same ordered source operands.
Their actual index coordinates and located owner nodes suffice to
establish the original containment check once for the shared roster. -/
theorem PreparedGroupingReadings.plans_withinPoints {E : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (group : PreparedGroupingReadings s)
    (lower upper : Nat) (points : List (ConditionInputPoint s.record.tree.index))
    (coordinates : group.inputs.map (fun input => (input.name,input.owner.id,input.binding.id)) =
      points.map (fun point => (point.name,point.ownerId,point.bindingId)))
    (within : points.all (fun point => lower ≤ point.ownerNode.start && point.ownerId ≤ upper) = true) :
    group.plans.all (fun (_,plan) => plan.inputs.all (fun operand =>
      lower ≤ operand.owner.node.start && operand.owner.id ≤ upper)) = true := by
  have shared : group.inputs.all (fun input =>
      lower ≤ input.owner.node.start && input.owner.id ≤ upper) = true := by
    apply List.all_eq_true.mpr
    intro input member
    have found : (input.name,input.owner.id,input.binding.id) ∈
        points.map (fun point => (point.name,point.ownerId,point.bindingId)) := by
      rw [← coordinates]
      exact List.mem_map.mpr ⟨input,member,rfl⟩
    obtain ⟨point,located,exactCoordinates⟩ := List.mem_map.mp found
    have exactOwner : input.owner.id = point.ownerId :=
      (congrArg (fun row : Lean.Name × Nat × Nat => row.2.1) exactCoordinates).symm
    have ownerFound := input.owner.located
    rw [exactOwner,point.ownerLocated] at ownerFound
    have exactNode : input.owner.node = point.ownerNode :=
      (Option.some.inj ownerFound).symm
    rw [exactOwner,exactNode]
    exact List.all_eq_true.mp within point located
  apply List.all_eq_true.mpr
  intro row member
  obtain ⟨alternative,_,rfl⟩ := List.mem_map.mp member
  exact shared

-- The same selected target, source fold and ordered input coordinates
-- prepare each alternative. Keep this check shared by the actual reader
-- and its proof from independently established source components.
private def Hit.prepareGroupingAlternative {E : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} {name : Lean.Name}
    (root : Hit s name) (anchorId : Nat) (names : List Lean.Name)
    (positions : List (Lean.Name × Nat))
    (alternative : ReadingAlternative (SupportedReadingProgram GroupingReadingSpec)) :
    Except Failure PreparedGroupingAlternative := do
  let spec := alternative.program.program
  let target ← query s spec.target
  unless target.id == anchorId do throw .wrongSource
  let .ok (formula,locations) := interpretGroupReadingFormulaLocated root target spec.operation |
    throw .invalidTree
  unless locations == positions && locations.map Prod.fst == names do throw .wrongSource
  return ⟨alternative.key,formula⟩

/-- The declared grouping is on the actual source node. A governing source
scope can include additional common premises but cannot replace the group
by an identically named or unrelated source occurrence. All alternatives
must retain the exact ordered input positions of the unaltered source. -/
def Hit.declaredGroupingPlans {E : Type} [DecidableEq E] {db : Registry E}
    {key : ProvisionId} {s : Selected db key} {name anchorName : Lean.Name}
    (root : Hit s name) (anchor : Hit s anchorName) :
    Except Failure (PreparedGroupingReadings s) := do
  let (actual,declaration) ← anchor.cursor.selectedReadingDeclaration
  unless actual.id == anchor.id && root.node.start ≤ anchor.node.start &&
      anchor.id ≤ root.id do throw .wrongSource
  let .conditionGrouping roster := declaration | throw .wrongSource
  anchor.cursor.authenticateReadingDeclaration declaration
  let .ok (baseline,positions) := interpretLocated root | throw .invalidTree
  let .ok inputs := root.cursor.readConditionLocations baseline positions | throw .invalidTree
  -- Exact ordered coordinates determine the same checked binding
  -- endpoints (readConditionLocations_reuse), independent of evaluation.
  let plans ← roster.alternatives.mapM
    (root.prepareGroupingAlternative anchor.id baseline.inputs positions)
  return ⟨roster,anchor.id,root.id,inputs,plans⟩

private theorem groupingMapM_exact {A B F : Type} (rows : List A)
    (read : A → Except F B) (project : A → B)
    (checked : ∀ row ∈ rows, read row = .ok (project row)) :
    rows.mapM read = .ok (rows.map project) := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    have first := checked head (by simp)
    have rest := ih (fun row member => checked row (List.mem_cons_of_mem _ member))
    simp [List.mapM_cons,first,rest,bind,Except.bind] <;> rfl

/-- Assemble the original selected grouping preparation from separately
proved *actual* declaration, source authentication, base input reader
and each actual alternative's selected target and formula. The theorem
does not create an independent grouping interpretation and its premises
cannot be replaced by same-name declarations or hypothetical evidence. -/
theorem Hit.declaredGroupingPlans_fromComponents {E : Type} [DecidableEq E]
    {db : Registry E} {key : ProvisionId} {s : Selected db key}
    {name anchorName : Lean.Name} (root : Hit s name) (anchor : Hit s anchorName)
    (roster : GroupingReadings)
    (declared : anchor.cursor.selectedReadingDeclaration =
      .ok (anchor.cursor,.conditionGrouping roster))
    (authenticated : anchor.cursor.authenticateReadingDeclaration (.conditionGrouping roster) = .ok ())
    (within : root.node.start ≤ anchor.node.start ∧ anchor.id ≤ root.id)
    (plan : CompiledCondition Facts) (positions : List (Lean.Name × Nat))
    (inputs : List (ConditionInput s))
    (compiled : interpretLocated root = .ok (plan,positions))
    (bound : root.conditionInputs = .ok (plan,inputs))
    (names : positions.map Prod.fst = plan.inputs)
    (formula : ReadingAlternative (SupportedReadingProgram GroupingReadingSpec) → ConditionFormula)
    (alternatives : ∀ alternative ∈ roster.alternatives,
      ∃ target : Hit s alternative.program.program.target,
        query s alternative.program.program.target = .ok target ∧
        target.id = anchor.id ∧
        interpretGroupReadingFormulaLocated root target alternative.program.program.operation =
          .ok (formula alternative,positions)) :
    ∃ group, root.declaredGroupingPlans anchor = .ok group ∧
      group.roster = roster ∧ group.anchor = anchor.id ∧ group.governingScope = root.id ∧
      group.inputs = inputs ∧ group.alternatives.map (fun a => (a.key,a.formula)) =
        roster.alternatives.map (fun a => (a.key,formula a)) := by
  have checked : root.cursor.readConditionLocations plan positions = .ok inputs := by
    have actual := bound
    unfold Hit.conditionInputs Cursor.locatedConditionInputs at actual
    rw [compiled] at actual
    cases result : root.cursor.readConditionLocations plan positions with
    | error issue => simp [result,bind,Except.bind] at actual
    | ok values =>
      have same : values = inputs := by
        simp only [result,bind,Except.bind] at actual
        change Except.ok (plan,values) = Except.ok (plan,inputs) at actual
        have pair : (plan,values) = (plan,inputs) := Except.ok.inj actual
        exact (Prod.mk.inj pair).2
      rw [same]
  let project := fun alternative : ReadingAlternative (SupportedReadingProgram GroupingReadingSpec) =>
    (⟨alternative.key,formula alternative⟩ : PreparedGroupingAlternative)
  have all : roster.alternatives.mapM
      (root.prepareGroupingAlternative anchor.id plan.inputs positions) =
      .ok (roster.alternatives.map project) := by
    apply groupingMapM_exact
    intro alternative member
    obtain ⟨target,found,identity,fold⟩ := alternatives alternative member
    simp [Hit.prepareGroupingAlternative,found,identity,fold,names,project,bind,Except.bind] <;> rfl
  refine ⟨⟨roster,anchor.id,root.id,inputs,roster.alternatives.map project⟩,
    ?_,rfl,rfl,rfl,rfl,?_⟩
  · simp only [Hit.cursor] at declared authenticated checked
    simp [Hit.declaredGroupingPlans,declared,authenticated,within.1,within.2,
      compiled,checked,all,Hit.cursor,bind,Except.bind] <;> rfl
  · simp [project,List.map_map,Function.comp_def]

/-- Reading the actual operand locations checks their identities and geometry,
but does not change the compiled condition produced by the existing source fold. -/
theorem Hit.conditionPlan_projection {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name)
    (output : LocatedConditionPlan s) (checked : h.conditionPlan = .ok output) :
    (interpretLocated h).map Prod.fst = .ok output.plan := by
  unfold Hit.conditionPlan Hit.conditionInputs Cursor.locatedConditionInputs at checked
  cases found : interpretLocated h with
  | error issue => simp [found, bind, Except.bind] at checked
  | ok pair =>
    rcases pair with ⟨plan,locations⟩
    cases placed : h.cursor.readConditionLocations plan locations with
    | error issue => simp [found, placed, bind, Except.bind] at checked
    | ok inputs =>
      simp [found, placed, bind, Except.bind] at checked
      change Except.ok (⟨plan, inputs⟩ : LocatedConditionPlan s) = .ok output at checked
      have same := Except.ok.inj checked
      subst output
      rfl

def Hit.conditionScopePlans {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name) :
    Except ConditionError (LocatedConditionPlan s × Option (LocatedConditionPlan s)) := do
  let (scope,inputs) ← h.conditionScopeInputs
  let premise : LocatedConditionPlan s := ⟨scope.premise,inputs.filter (fun input => scope.premise.inputs.contains input.name)⟩
  let exception := scope.exceptionPlan.map fun plan =>
    (⟨plan,inputs.filter (fun input => plan.inputs.contains input.name)⟩ : LocatedConditionPlan s)
  return (premise,exception)

def Cursor.assessmentConditionPlan {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (c : Cursor s) :
    Except ConditionError (Option (LocatedConditionPlan s ConditionAssessment)) := do
  let some located ← interpretAssessmentLocatedAt c.id c.node c.located | return none
  let (plan,inputs) ← c.locatedConditionInputs (.ok located)
  return some ⟨plan,inputs⟩

def Hit.assessmentConditionPlan {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} {name : Lean.Name} (h : Hit s name) :
    Except ConditionError (LocatedConditionPlan s ConditionAssessment) := do
  let some plan ← h.cursor.assessmentConditionPlan | throw .missingRoot
  return plan

/-- A source certificate contains the actual compiled plan, not a caller's
same-name substitute, and the exact selected site plus observation anchors. -/
structure SourceConditionPlan (Result : Type := FactStatus) where
  private mk ::
  plan : CompiledCondition Facts Result
  site : Site
  anchors : List (Lean.Name × Nat)

private def ConditionInput.anchorMatches {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (input : ConditionInput s) (anchor : Cursor s) : Bool :=
  anchor.id == input.owner.id || anchor.id == input.binding.id ||
      (anchor.node.children.isEmpty && input.binding.node.children.contains anchor.id &&
        [PhraseStructure.Cat.lex .ADJ,.lex .VERB].contains anchor.node.row.grammar.category) ||
      (anchor.node.row.grammar.category == .lex .NOUN &&
        anchor.node.start ≤ input.owner.node.start && input.owner.id ≤ anchor.id)

private def LocatedConditionPlan.checkAnchors {E Result : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (located : LocatedConditionPlan s Result)
    (anchors : List (Cursor s)) : Except Failure Unit := do
  unless located.plan.inputs == located.inputs.map (·.name) &&
      located.inputs.length == anchors.length && (anchors.map (·.id)).Nodup do throw .conflict
  for (input,anchor) in located.inputs.zip anchors do
    unless input.anchorMatches anchor do throw .wrongSource
  return ()

private theorem inputAnchorLoop {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (inputs : List (ConditionInput s)) (anchor : ConditionInput s → Cursor s)
    (matched : ∀ input ∈ inputs, input.anchorMatches (anchor input) = true) :
    (forIn (inputs.zip (inputs.map anchor)) PUnit.unit fun (input,point) _ => do
      unless input.anchorMatches point do throw Failure.wrongSource
      return ForInStep.yield PUnit.unit) = (Except.ok PUnit.unit : Except Failure PUnit) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    have own := matched input (by simp)
    have tail := ih (fun child member => matched child (by simp [member]))
    have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
    simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,own,ite_true,
      pureOk,bind,Except.bind]
    exact tail

private theorem inputAnchorCoordinates {E : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (inputs : List (ConditionInput s)) (anchor : ConditionInput s → Cursor s) :
    (inputs.map (·.name)).zip ((inputs.map anchor).map (·.id)) =
      inputs.map (fun input => (input.name,(anchor input).id)) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simp only [List.map_cons,List.zip_cons_cons,ih]

/-- Freeze the exact anchors of a source reader. A reader selects its owner,
binding or actual enclosing nominal holder using its existing geometry.
The certificate does not confer a role or any factual observation. -/
def LocatedConditionPlan.certify {E Result : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (located : LocatedConditionPlan s Result)
    (anchors : List (Cursor s)) : Except Failure (SourceConditionPlan Result) := do
  located.checkAnchors anchors
  return ⟨located.plan,s.record.site,(located.inputs.map (·.name)).zip (anchors.map (·.id))⟩

private theorem LocatedConditionPlan.certify_sourceInputs {E Result : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (located : LocatedConditionPlan s Result)
    (anchor : ConditionInput s → Cursor s)
    (names : located.plan.inputs = located.inputs.map (·.name))
    (distinct : (located.inputs.map fun input => (anchor input).id).Nodup)
    (matched : ∀ input ∈ located.inputs, input.anchorMatches (anchor input) = true) :
    ∃ certificate, located.certify (located.inputs.map anchor) = .ok certificate ∧
      certificate.site = s.record.site ∧
      certificate.anchors = located.inputs.map (fun input => (input.name,(anchor input).id)) := by
  have checked : located.checkAnchors (located.inputs.map anchor) = .ok () := by
    unfold LocatedConditionPlan.checkAnchors
    simp [names,List.map_map,Function.comp_def,distinct,bind,Except.bind]
    have loop := inputAnchorLoop located.inputs anchor matched
    simp only [bind,Except.bind] at loop
    rw [loop]
    rfl
  refine ⟨⟨located.plan,s.record.site,located.inputs.map
    (fun input => (input.name,(anchor input).id))⟩,?_,rfl,rfl⟩
  simp only [LocatedConditionPlan.certify,checked,bind,Except.bind]
  rw [inputAnchorCoordinates]
  rfl

/-- The actual location certificate succeeds on its own exact distinct
owners. This checks no observation and supplies no additional legal meaning. -/
theorem LocatedConditionPlan.certify_owners {E Result : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (located : LocatedConditionPlan s Result)
    (names : located.plan.inputs = located.inputs.map (·.name))
    (distinct : (located.inputs.map fun input => input.owner.id).Nodup) :
    ∃ certificate, located.certify (located.inputs.map (·.owner)) = .ok certificate ∧
      certificate.site = s.record.site ∧
      certificate.anchors = located.inputs.map (fun input => (input.name,input.owner.id)) :=
  located.certify_sourceInputs (·.owner) names distinct
    (by intro input _; simp [ConditionInput.anchorMatches])

/-- The same existing location certificate on actual distinct named
bindings. A procedure uses those exact predicate occurrences as anchors;
no proof of roles or case observations follows from this certificate. -/
theorem LocatedConditionPlan.certify_bindings {E Result : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (located : LocatedConditionPlan s Result)
    (names : located.plan.inputs = located.inputs.map (·.name))
    (distinct : (located.inputs.map fun input => input.binding.id).Nodup) :
    ∃ certificate, located.certify (located.inputs.map (·.binding)) = .ok certificate ∧
      certificate.site = s.record.site ∧
      certificate.anchors = located.inputs.map (fun input => (input.name,input.binding.id)) :=
  located.certify_sourceInputs (·.binding) names distinct
    (by intro input _; simp [ConditionInput.anchorMatches])

/-- Replacing only the formula of an already checked operand roster
preserves the exact source and anchor authentication. This is an equality
of the existing reader results, including its failures; it is not
a second certificate or a claim of a corresponding case observation. -/
theorem LocatedConditionPlan.certifyCoordinates_sameInputs {E A B : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key}
    (left : LocatedConditionPlan s A) (right : LocatedConditionPlan s B)
    (anchors : List (Cursor s)) (names : left.plan.inputs = right.plan.inputs)
    (inputs : left.inputs = right.inputs) :
    (left.certify anchors).map (fun c => (c.site,c.anchors)) =
      (right.certify anchors).map (fun c => (c.site,c.anchors)) := by
  have checked : left.checkAnchors anchors = right.checkAnchors anchors := by
    unfold LocatedConditionPlan.checkAnchors
    rw [names,inputs]
  unfold LocatedConditionPlan.certify
  rw [checked,inputs]
  cases right.checkAnchors anchors <;> rfl

/-- The existing anchor certificate preserves the located compiler output. -/
theorem LocatedConditionPlan.certify_plan {E Result : Type} {db : Registry E} {key : ProvisionId}
    {s : Selected db key} (located : LocatedConditionPlan s Result) (anchors : List (Cursor s))
    (certificate : SourceConditionPlan Result) (checked : located.certify anchors = .ok certificate) :
    certificate.plan = located.plan := by
  unfold LocatedConditionPlan.certify at checked
  cases found : located.checkAnchors anchors with
  | error issue => simp [found, bind, Except.bind] at checked
  | ok _ =>
    simp [found, bind, Except.bind] at checked
    change Except.ok (⟨located.plan, s.record.site,
      (located.inputs.map (·.name)).zip (anchors.map (·.id))⟩ : SourceConditionPlan Result) =
      .ok certificate at checked
    have same := Except.ok.inj checked
    subst certificate
    rfl

/-- A complete binding has exactly the ordered names of the compiled source
and independent actual observation occurrences. This checks the structure,
not whether any of those facts has been observed. -/
def conditionBindingShape {Result T : Type} (plan : CompiledCondition Facts Result)
    (keys : List (Lean.Name × FactKey T)) : Bool :=
  plan.inputs == keys.map Prod.fst && plan.inputs.Nodup &&
    (keys.map (·.2.occurrence)).Nodup

/-- A source producer supplies the actual typed anchor for each operand.
Some readers need the condition owner and others the named lexical binding;
a reader whose observation refers to a separately verified holder may use
that actual holder. The generic check never infers a role from a numeric
offset or from a field name. No source site may be substituted. -/
def checkLocatedConditionBindings {E T Result : Type} {db : Registry E}
    {key : ProvisionId} {s : Selected db key} (plan : CompiledCondition Facts Result)
    (inputs : List (ConditionInput s)) (anchors : List (Cursor s))
    (keys : List (Lean.Name × FactKey T)) : Except Failure Unit := do
  unless conditionBindingShape plan keys &&
      plan.inputs == inputs.map (·.name) && inputs.length == anchors.length do throw .conflict
  for ((input,anchor),(_,fact)) in (inputs.zip anchors).zip keys do
    -- The specific reader has already checked its actual governing geometry;
    -- only an occurrence containing the binding or its exact source owner may
    -- carry that observation. Unrelated siblings are never accepted.
    unless (anchor.id == input.owner.id || anchor.id == input.binding.id ||
        (anchor.node.start ≤ input.owner.node.start && input.owner.id ≤ anchor.id)) &&
        fact.occurrence == anchor.id && fact.site == s.record.site do throw .wrongSource

/-- The checked interpreter refuses malformed binding maps before running
the condition algebra. Missing or competing factual observations still
read as undetermined in the ordinary evaluator. A bare plan/map alone
does not certify provenance; authoritative producers use SourceConditionPlan.bind. -/
def conditionBindingContext [DecidableEq T] (keys : List (Lean.Name × FactKey T)) : Bool :=
  match keys with
  | [] => true
  | (_,first) :: _ => keys.all (fun (_,key) => key.site == first.site && key.instanceId == first.instanceId)

def bindConditionObservations {Result : Type} [DecidableEq T]
    (plan : CompiledCondition Facts Result) (keys : List (Lean.Name × FactKey T)) :
    Except Failure (CompiledCondition (Observations T) Result) := do
  unless conditionBindingShape plan keys do throw .conflict
  unless conditionBindingContext keys do throw .wrongSource
  return plan.contramap fun facts field => ((keys.lookup field).map (·.readCondition facts)).getD .undetermined

/-- Source-authoritative binding: exact actual site and anchor roster must
match this certificate. An internally consistent wrong edition is rejected. -/
def SourceConditionPlan.bind {T Result : Type} [DecidableEq T]
    (source : SourceConditionPlan Result) (keys : List (Lean.Name × FactKey T)) :
    Except Failure (CompiledCondition (Observations T) Result) := do
  unless source.anchors == keys.map (fun (name,key) => (name,key.occurrence)) &&
      keys.all (fun (_,key) => key.site == source.site) do throw .wrongSource
  bindConditionObservations source.plan keys

theorem SourceConditionPlan.bind_exact {T Result : Type} [DecidableEq T]
    (source : SourceConditionPlan Result) (keys : List (Lean.Name × FactKey T))
    (bound : CompiledCondition (Observations T) Result)
    (ok : source.bind keys = .ok bound) :
    bindConditionObservations source.plan keys = .ok bound := by
  by_cases actual : (source.anchors == keys.map (fun (name,key) => (name,key.occurrence)) &&
      keys.all (fun (_,key) => key.site == source.site)) = true
  · simpa [SourceConditionPlan.bind,actual] using ok
  · simp [SourceConditionPlan.bind,actual] at ok
    change Except.error Failure.wrongSource = Except.ok bound at ok
    cases ok

/-- Successful checked binding uses the unchanged ordinary algebra. -/
theorem bindConditionObservations_exact {Result : Type} [DecidableEq T]
    (plan : CompiledCondition Facts Result) (keys : List (Lean.Name × FactKey T))
    (bound : CompiledCondition (Observations T) Result)
    (ok : bindConditionObservations plan keys = .ok bound) :
    bound = plan.contramap (fun facts field => ((keys.lookup field).map (·.readCondition facts)).getD .undetermined) := by
  by_cases shape : conditionBindingShape plan keys = true
  · by_cases context : conditionBindingContext keys = true
    · simp [bindConditionObservations,shape,context] at ok
      change Except.ok (plan.contramap (fun facts field =>
        ((keys.lookup field).map (·.readCondition facts)).getD .undetermined)) = Except.ok bound at ok
      exact Except.ok.inj ok.symm
    · simp [bindConditionObservations,shape,context] at ok
      change Except.error Failure.wrongSource = Except.ok bound at ok
      cases ok
  · simp [bindConditionObservations,shape] at ok
    change Except.error Failure.conflict = Except.ok bound at ok
    cases ok

end CnLaw.Syntax.Static
