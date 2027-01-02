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
  ⟨⟨s.record.site,c.holder.occurrence,event,.qualifiedMembership person c.holder (c.holderQualifications.map SourceQualificationOccurrence.asReference)⟩,
    inclusion,disposition == .excluded,
    ⟨s.record.site,c.relation.occurrence,event,.qualifiedRelation person c.relation.identity c.reference.identity domain⟩⟩

def ScopedComparisonDemand.assess [DecidableEq T] (c : ScopedComparisonDemand T)
    (force : FactStatus) (facts : Observations T) : FactStatus × FactStatus :=
  let included := if c.excluded then FactStatus.negated else (c.inclusion.map (·.read facts)).getD .established
  (force.and ((c.membership.read facts).and included),c.observation.read facts)

/-- One actual partitive marker owns a nominal scope. A contextual
cohort and a portion of a whole are different relations. No fraction,
membership, or exclusion is inferred from the marker. -/
structure PartitiveSource (s : Selected db key) where
  private mk ::
  marker : Cursor s
  scope : Cursor s
  head : Cursor s
  kind : SourceOperation
  whole : Option (Cursor s)

private def sourceOperationIs (value : SourceAtomicMeaning) (op : SourceOperation) : Bool :=
  value == .operation op

private def Cursor.degreeOperation (c : Cursor s) : Except Failure SourceOperation := do
  unless c.node.children.isEmpty && !c.node.row.grammar.adjunction do throw .wrongSource
  let value ← c.operation
  unless value.isDegreeRole do throw .wrongSource
  return value

def Cursor.partitiveSource (marker : Cursor s) : Except Failure (PartitiveSource s) := do
  let kind ← marker.degreeOperation
  let g := marker.node.row.grammar
  let some scope := marker.parent? | throw .wrongSource
  unless [.lex .NOUN,.lex .PROPN,.lex .PRON].contains scope.node.row.grammar.category do throw .wrongSource
  let [member] ← scope.nominalSelections | throw .conflict
  unless !member.collective && member.shared.isEmpty do throw .wrongSource
  let some children := scope.children | throw .invalidTree
  let whole ← match kind with
    | .cohortMember => do
      unless g.category == .lex .PART && g.dependency == some .case do throw .wrongSource
      let [(actual,_)] ← Cursor.roleMeaningsIn children .case (fun m => sourceOperationIs m kind)
        | throw .conflict
      unless actual.id == marker.id do throw .wrongSource
      pure none
    | .partitivePortion => do
      unless g.category == .lex .DET && g.dependency == some .det do throw .wrongSource
      let [(actual,_)] ← Cursor.roleMeaningsIn children .det (fun m => sourceOperationIs m kind)
        | throw .conflict
      unless actual.id == marker.id do throw .wrongSource
      let [owner] := member.dependents | throw .conflict
      unless owner.node.row.grammar.dependency == some .nmod do throw .wrongSource
      let head ← owner.nominalHead
      pure (some head)
    | _ => throw .wrongSource
  return ⟨marker,scope,member.head,kind,whole⟩

/-- An extremal lexical assertion over an actual scale. The comparison
domain may be unexpressed; the source may instead select a contextual
cohort rather than one unique maximal entity. Neither situation supplies
a complete comparison roster or a numerical threshold. -/
structure ExtremalSource (s : Selected db key) where
  private mk ::
  marker : Cursor s
  nominal : Cursor s
  head : Cursor s
  degreePredicate : Cursor s
  scale : Cursor s
  direction : SourceOperation
  comparisonDomain : Option (Cursor s)
  cohort : Option (PartitiveSource s)

private def extremalMeaning : SourceAtomicMeaning → Bool
  | .operation op => op.isExtremum
  | _ => false

/-- Read a fused nominal adjective or an actual adjectival relative.
The latter's explicitly typed scale and domain remain local to the
relative; an unrelated oblique is not the comparison class. The existing
nominal selection and embedded predicate projection are authoritative. -/
def Cursor.extremalSource (marker : Cursor s) : Except Failure (ExtremalSource s) := do
  let direction ← marker.degreeOperation
  unless direction.isExtremum do throw .wrongSource
  let g := marker.node.row.grammar
  let some host := marker.parent? | throw .wrongSource
  let some children := host.children | throw .invalidTree
  let (nominal,predicate,scale,domain) ←
    if g.category == .lex .ADJ && g.dependency == some .amod then do
      let [(actual,_)] ← Cursor.roleMeaningsIn children .amod extremalMeaning | throw .conflict
      unless actual.id == marker.id do throw .wrongSource
      let scale ← host.nominalHead
      pure (host,marker,scale,(none : Option (Cursor s)))
    else do
      unless g.category == .lex .ADV && g.dependency == some .advmod do throw .wrongSource
      let [(actual,_)] ← Cursor.roleMeaningsIn children .advmod extremalMeaning | throw .conflict
      unless actual.id == marker.id do throw .wrongSource
      let [relative] ← host.relativePredications | throw .conflict
      let some scale := relative.subject | throw .missingField
      let [domain] := relative.obliques | throw .missingField
      unless relative.predicate.node.row.grammar.category == .lex .ADJ &&
        relative.object.isNone && (← scale.degreeOperation) == .comparisonScale &&
        (← domain.degreeOperation) == .comparisonDomain do throw .wrongSource
      let quality ← relative.predicate.semanticMeaning (fun meaning =>
        if meaning.isPredicativeDurationQuality then some meaning else none)
      unless quality.isPredicativeDurationQuality do throw .wrongSource
      let some nominal := host.parent? | throw .wrongSource
      pure (nominal,relative.predicate,scale,some domain)
  unless [.lex .NOUN,.lex .PROPN,.lex .PRON].contains nominal.node.row.grammar.category do throw .wrongSource
  let [member] ← nominal.nominalSelections | throw .conflict
  unless !member.collective && member.shared.isEmpty &&
    member.dependents.any (fun attachment => attachment.id == (if domain.isSome then host.id else marker.id)) do
    throw .wrongSource
  let some parts := nominal.children | throw .invalidTree
  let cohortMarkers ← Cursor.roleMeaningsIn parts .case (fun m => sourceOperationIs m .cohortMember)
  let cohort ← match cohortMarkers with
    | [] => pure none
    | [(actual,_)] => some <$> actual.partitiveSource
    | _ => throw .conflict
  return ⟨marker,nominal,member.head,predicate,scale,direction,domain,cohort⟩

/-- Mathematical three-valued observation of a non-strict extreme using
the existing quantifier. The caller supplies membership and the actual
ordered comparison (no strictly better candidate), not a numerical
measure. This is not a certified source judgment or a contextual cohort
selector: the official evidence layer must separately bind a comparison
class, applicable time and all observations to the selected assertion. -/
def observeExtremal {α : Type} (candidateMembership : FactStatus)
    (candidates : List α) (complete : Bool)
    (membership noStrictlyBetter : α → FactStatus) : FactStatus :=
  candidateMembership.and
    (CnLaw.LegalModel.ScopeQuantifier.universal.observe candidates complete membership noStrictlyBetter)

theorem observeExtremal_incomplete {α : Type} (candidateMembership : FactStatus)
    (candidates : List α) (membership noStrictlyBetter : α → FactStatus) :
    observeExtremal candidateMembership candidates false membership noStrictlyBetter ≠ .established := by
  intro h
  change candidateMembership.and
    (CnLaw.LegalModel.ScopeQuantifier.universal.observe candidates false membership noStrictlyBetter) =
    .established at h
  exact CnLaw.LegalModel.ScopeQuantifier.observe_incomplete_universal candidates membership noStrictlyBetter
    ((FactStatus.and_eq_established_iff _ _).mp h).2

end CnLaw.Syntax.Static
