import CnLaw.Kernel.Syntax.Tree.Enumeration

/-! A conditional comparison has actual subject occurrences, an observed
comparison premise, and a separately observed result. Both comparisons
can be queried with one typed case identity without treating them as the
same observation. -/
namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E T : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure ComparisonFrame (s : Selected db key) where
  private mk ::
  issuer : Cursor s
  governor : Cursor s
  comparators : List (Cursor s)
  requirement : EmbeddedPredication s
  result : EmbeddedPredication s
  premise : LocatedConditionPlan s ConditionAssessment
  input : Lean.Name

/-- Only a local ccomp and its actual conditional adverbial own these
comparisons. An adjacent duty cannot supply a comparator or premise. -/
def Cursor.comparisonFrame (governor : Cursor s) : Except Failure (ComparisonFrame s) := do
  let outer ← governor.predicateContentFor none
  let some issuer := outer.subject | throw .missingField
  unless outer.modal.bind Cursor.modality == some .duty && outer.object.isNone &&
      outer.distributed.isEmpty && outer.obliques.isEmpty do throw .wrongSource
  let [result] ← governor.clausalComplement | throw .conflict
  let some subject := result.subject | throw .missingField
  let some _ := result.object | throw .missingField
  let some group := subject.projectedGroup | throw .missingField
  unless group.members.length == 2 && group.modifiers.isEmpty do throw .wrongSource
  let [condition] := result.modifiers | throw .missingField
  let [requirement] ← condition.conditionalPredications | throw .conflict
  unless requirement.subject.isNone && requirement.object.isSome &&
      requirement.modifiers.isEmpty && requirement.obliques.isEmpty && result.obliques.isEmpty do
    throw .wrongSource
  let some root := governor.parent? | throw .wrongSource
  let .ok compiled := root.assessmentConditionPlan | throw .wrongSource
  let some premise := compiled | throw .missingEvidence
  let [input] := premise.inputs | throw .conflict
  unless condition.node.start ≤ input.owner.node.start && input.owner.id ≤ condition.id &&
      input.binding.node.start ≤ requirement.predicate.id && requirement.predicate.id ≤ input.binding.id do throw .wrongSource
  return ⟨issuer,governor,group.members,requirement,result,premise,input.name⟩

structure ComparisonDemand (T : Type) where
  private mk ::
  issuer : ObjectId
  categories : List (FactKey T)
  requirement : FactKey T
  result : FactKey T
  sourcePlan : SourceConditionPlan ConditionAssessment
  input : Lean.Name

/-- A caller identifies a concrete comparison participant by its actual
category occurrence. A missing category binding is not a guessed party. -/
def ComparisonFrame.demands [DecidableEq E] (frame : ComparisonFrame s) (event : T)
    (identify : SourceObjectOccurrence → Option ObjectId) : Except Failure (ComparisonDemand T) := do
  let participants ← frame.comparators.mapM fun c => do
    let (head,attachments) ← c.nominalStructure
    unless attachments.isEmpty do throw .missingEvidence
    let source ← head.objectOccurrence
    let some person := identify source | throw .missingEvidence
    return (⟨source,person⟩ : ComparisonParticipant)
  unless (participants.map (·.source.occurrence)).Nodup &&
      (participants.map (·.person)).Nodup do throw .conflict
  let categories := participants.map fun member =>
    (⟨s.record.site,member.source.occurrence,event,.qualifiedMembership member.person member.source []⟩ : FactKey T)
  let compare ← [frame.requirement,frame.result].mapM fun p => do
    let some object := p.object | throw .missingField
    let (head,attachments) ← object.nominalStructure
    unless attachments.isEmpty do throw .missingEvidence
    return (⟨s.record.site,p.predicate.id,event,.comparisonObservation
      ⟨participants,← p.predicate.predicateOccurrence,← head.objectOccurrence⟩⟩ : FactKey T)
  let [requirement,result] := compare | throw .invalidTree
  let (issuer,attachments) ← frame.issuer.nominalStructure
  unless attachments.isEmpty do throw .missingEvidence
  let source ← frame.premise.certify [frame.requirement.predicate]
  return ⟨← issuer.objectId,categories,requirement,result,source,frame.input⟩

structure ComparisonReport where
  applicability : FactStatus
  observation : FactStatus
  breach : FactStatus
  deriving BEq

def ComparisonDemand.assess [DecidableEq T] (d : ComparisonDemand T) (authority : ObjectId)
    (scope : FactStatus) (facts : Observations T) : Except Failure ComparisonReport := do
  let eligible := FactStatus.all (d.categories.map (·.read facts))
  let bound ← d.sourcePlan.bind [(d.input,d.requirement)]
  let condition := (bound.evaluate facts).status
  let applies := scope.and ((FactStatus.ofBool (authority == d.issuer)).and (eligible.and condition))
  let observed := d.result.read facts
  return ⟨applies,observed,applies.and observed.not⟩

/-- A named nominal comparison applies to the actual open enumeration
in its clause. The comparable reference is neither the holder nor the
listed field of life, and an unlisted field needs independent evidence. -/
structure ScopedNominalComparison (s : Selected db key) where
  private mk ::
  frame : Predication s
  holder : SourceObjectOccurrence
  holderQualifications : List SourceQualificationOccurrence
  head : SourceObjectOccurrence
  relation : SourceObjectOccurrence
  reference : SourceObjectOccurrence
  range : SourceObjectOccurrence
  fields : List SourceObjectOccurrence
  extent : CnLaw.Interpretation.EnumerationExtent

def Predication.scopedNominalComparison [DecidableEq E] (frame : Predication s) :
    Except Failure (ScopedNominalComparison s) := do
  unless frame.modality == some .right do throw .wrongSource
  let (holder,holderQualifications) ← frame.subject.qualifiedConditionObject
  let head ← (← frame.object.nominalHead).objectOccurrence
  let some adjective ← frame.object.nominalModifier .amod | throw .missingField
  unless adjective.node.row.grammar.adjunction && adjective.node.row.grammar.category == .lex .ADJ do
    throw .wrongSource
  let relation ← (← adjective.nominalHead).objectOccurrence
  let some comparison := adjective.role .obl | throw .missingField
  let some (_,reference) := comparison.adposition .obl | throw .wrongSource
  let reference ← (← reference.nominalHead).objectOccurrence
  let some host := frame.subject.parent? | throw .wrongSource
  let some scope := host.role .advmod | throw .missingField
  let some (_,range) := scope.adposition .obl | throw .wrongSource
  let listed ← range.enumeration
  let determinations ← range.nominalDependents (· == .det)
  let [quantifier] := determinations.filterMap (fun c => c.binding.bind (·.meaning) |>.bind fun v => match v with
    | .quantifier k => some k | _ => none) | throw .missingField
  unless quantifier == .universal do throw .wrongSource
  return ⟨frame,holder,holderQualifications,head,relation,reference,listed.scope,listed.members,listed.extent⟩

structure ScopedComparisonDemand (T : Type) where
  private mk ::
  membership : FactKey T
  inclusion : Option (FactKey T)
  excluded : Bool
  observation : FactKey T

def ScopedNominalComparison.demands (c : ScopedNominalComparison s) (event : T)
    (person domain : ObjectId) : ScopedComparisonDemand T :=
  let disposition := enumerationDisposition c.extent c.fields domain
  let inclusion := if disposition == .observe then
    some (⟨s.record.site,c.range.occurrence,event,.association person c.range.identity domain⟩ : FactKey T)
    else none
  ⟨⟨s.record.site,c.holder.occurrence,event,.qualifiedMembership person c.holder c.holderQualifications⟩,
    inclusion,disposition == .excluded,
    ⟨s.record.site,c.relation.occurrence,event,.qualifiedRelation person c.relation.identity c.reference.identity domain⟩⟩

def ScopedComparisonDemand.assess [DecidableEq T] (c : ScopedComparisonDemand T)
    (force : FactStatus) (facts : Observations T) : FactStatus × FactStatus :=
  let included := if c.excluded then FactStatus.negated else (c.inclusion.map (·.read facts)).getD .established
  (force.and ((c.membership.read facts).and included),c.observation.read facts)

end CnLaw.Syntax.Static
