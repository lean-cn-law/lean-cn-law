import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Tree.Qualification

namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.Quantitative
variable {E T : Type} [DecidableEq E] {db : Registry E} {k : ProvisionId} {s : Selected db k}

/-- A quantity condition's actual source operator and measured phrase
remain distinct from its factual sample and independently supplied basis. -/
structure QualifiedQuantityDemand (T : Type) where
  private mk ::
  key : FactKey T
  operation : Comparison
  limit : Nat
  unit : CnLaw.Quantitative.Unit
  person : ObjectId

def QualifiedQuantityDemand.assess [DecidableEq T] (d : QualifiedQuantityDemand T)
    (caseKey : String) (basis : Basis) (samples : List (FactKey T × QuantitySample)) :
    FactStatus := Id.run do
  unless basis.subject == d.person.key do return .undetermined
  let some sample := observed samples d.key | return .undetermined
  return (QuantityCriterion.exact ⟨d.operation,d.limit,d.unit,basis⟩).assessFor caseKey sample none

/-- An explicitly interpreted nominal alternative supplies an inclusive lower
bound, not a numeric value for its indefinite limb. The interpretation must
be authored on the actual alternative group: syntax alone establishes neither
the lower-bound reading nor a counting unit. -/
def PredicateContent.nominalQuantityDemand (p : PredicateContent s) (event : T)
    (person : ObjectId) : Except Failure (QualifiedQuantityDemand T) := do
  let some obj := p.object | throw .missingField
  let (_,quantities) ← obj.nominalWithDependents (· == .nummod) true
  let [group] := quantities | throw .conflict
  unless group.node.row.group == some .any do throw .wrongSource
  let some alternatives := group.coordination | throw .wrongSource
  unless alternatives.modifiers.isEmpty do throw .wrongSource
  let [first,second] := alternatives.members | throw .conflict
  let op ← group.semanticMeaning (fun m => match m with
    | .numericComparison op => some op | _ => none)
  unless op == .ge do throw .wrongSource
  let (exactMeasure,indefinite) ← match first.measure, second.measure with
    | .ok m, .error .missingEvidence => pure (m,← second.indefiniteMeasurePhrase)
    | .error .missingEvidence, .ok m => pure (m,← first.indefiniteMeasurePhrase)
    | _, _ => throw .wrongSource
  unless exactMeasure.scale == indefinite.measure do throw .wrongSource
  return ⟨⟨s.record.site,group.id,event,
      .quantityObservation person group.id obj.id⟩,op,exactMeasure.amount,exactMeasure.scale,person⟩

/-- Membership is observed at the chosen actual nominal member. A designated
open residual member has a separate source determiner; it is neither a
membership inference from a spelling nor a licence to invent a category. -/
structure NominalMemberDemand (T : Type) where
  private mk ::
  membership : FactKey T
  residual : Bool

def PredicateContent.nominalMemberDemand (p : PredicateContent s) (choice : Cursor s)
    (event : T) (person : ObjectId) : Except Failure (NominalMemberDemand T) := do
  let some subject := p.subject | throw .missingField
  let some group := subject.projectedGroup | throw .wrongSource
  unless group.modifiers.isEmpty do throw .wrongSource
  let members ← subject.nominalSelections
  unless !members.isEmpty && members.all (fun m =>
    !m.collective && m.shared.isEmpty && m.dependents.isEmpty) do throw .missingEvidence
  let entries ← members.mapM fun m => do
    let markers ← m.member.nominalDependents (· == .det)
    let residual ← match markers with
      | [] => pure false
      | [marker] => do
        let some (.enumerationExtent .nonExhaustive) := (← marker.bound).meaning | throw .missingEvidence
        pure true
      | _ => throw .conflict
    return (← m.head.objectOccurrence,residual)
  unless (entries.map fun m => m.1.identity).Nodup &&
    (entries.filter Prod.snd).length ≤ 1 do throw .conflict
  let [(member,residual)] := entries.filter (fun m => m.1.occurrence == choice.id) | throw .wrongSource
  return ⟨⟨s.record.site,member.occurrence,event,.qualifiedMembership person member []⟩,residual⟩

inductive NominalPremise (T : Type) where
  | predicates (group : ConditionGrouping) (keys : List (FactKey T))
  | quantity (demand : QualifiedQuantityDemand T)

private def NominalPremise.assess [DecidableEq T] (premise : NominalPremise T)
    (caseKey : String) (basis : Basis) (facts : Observations T)
    (samples : List (FactKey T × QuantitySample)) : FactStatus :=
  match premise with
  | .quantity demand => demand.assess caseKey basis samples
  | .predicates group keys =>
    match keys.map (·.read facts) with
    | [] => .undetermined
    | head :: rest => group.evaluate head rest

/-- The actual eligible nominal, its membership and locally attached
conditions are prepared once. A successful observation of an unrelated
right or an equally named numeric condition is not eligibility. -/
structure NominalEligibility (s : Selected db k) (T : Type) where
  private mk ::
  holder : Cursor s
  head : Cursor s
  membership : FactKey T
  premises : List (NominalPremise T)

private def EmbeddedPredication.eligibilityPremises (p : EmbeddedPredication s)
    (event : T) (person : ObjectId) : Except Failure (NominalPremise T) := do
  unless p.subject.isNone && p.modifiers.isEmpty do throw .wrongSource
  match p.predicate.semanticMeaning (fun meaning => match meaning with
      | .numericComparison op => some op | _ => none) with
  | .ok op =>
    -- A numeric predicate can select its measured complement as an object
    -- or as one actual bare nominal quantitative oblique. Do not fabricate
    -- an object role, interpret an adposition as a unit, or select one of
    -- competing measurements.
    let object ← match p.object,p.obliques with
      | some obj, [] => pure obj
      | none, [obj] => do
        unless obj.node.row.grammar.category == .lex .NOUN && !obj.node.row.grammar.adjunction &&
            obj.node.row.grammar.dependency == some .obl do throw .wrongSource
        pure obj
      | _, _ => throw .wrongSource
    let m ← object.measure
    return .quantity ⟨⟨s.record.site,p.predicate.id,event,.quantityObservation person p.predicate.id object.id⟩,
      op,m.amount,m.scale,person⟩
  | .error .missingField =>
    unless p.obliques.isEmpty do throw .wrongSource
    let some object := p.object | throw .missingField
    let predicate ← p.predicate.predicateOccurrence
    let members ← object.nominalSelections
    unless !members.isEmpty && members.all (!·.collective) do throw .missingEvidence
    let group ← match object.node.row.group, members with
      | none, [_] => pure .all
      | some group, _ => pure group
      | _, _ => throw .missingEvidence
    let keys ← members.mapM fun member => do
      unless member.shared.isEmpty && member.dependents.isEmpty do throw .missingEvidence
      let target ← member.head.objectOccurrence
      return ⟨s.record.site,member.head.id,event,.qualifiedCondition person predicate target []⟩
    return .predicates group keys
  | .error reason => throw reason

/-- Distinct relative clauses attached to the same noun are conjunctive
qualifications of that noun. A disjunctive predicate/target must retain
its actual explicit source group rather than gaining another conjunct. -/
def Cursor.nominalEligibility (holder : Cursor s) (event : T) (person : ObjectId) :
    Except Failure (NominalEligibility s T) := do
  let [member] ← holder.nominalSelections | throw .conflict
  unless !member.collective && member.shared.isEmpty do throw .wrongSource
  let country := member.dependents.filter (fun c => c.node.row.grammar.dependency == some .nmod)
  let [country] := country | throw .missingField
  let clauses := member.dependents.filter (fun c => c.node.row.grammar.dependency == some .acl)
  unless clauses.length + 1 == member.dependents.length && !clauses.isEmpty do throw .wrongSource
  let membership : FactKey T := ⟨s.record.site,holder.id,event,
    .membership person (← (← country.nominalHead).objectId) (← member.head.objectId)⟩
  let premises ← clauses.mapM fun clause => do
    let [predicate] ← clause.relativePredications | throw .conflict
    predicate.eligibilityPremises event person
  return ⟨holder,member.head,membership,premises⟩

def NominalEligibility.assess [DecidableEq T] (p : NominalEligibility s T)
    (caseKey : String) (basis : Basis) (facts : Observations T)
    (samples : List (FactKey T × QuantitySample)) : FactStatus :=
  (p.membership.read facts).and (FactStatus.all (p.premises.map fun premise =>
    premise.assess caseKey basis facts samples))

/-- A permission of a qualified nominal applies only to an actual
target of its local source predicate. It is not observed performance. -/
structure QualifiedPermissionTarget where
  target : SourceObjectOccurrence
  owner : Option SourceObjectOccurrence

structure QualifiedPermission (s : Selected db k) (T : Type) where
  private mk ::
  predicate : Cursor s
  subjects : NominalEligibility s T
  targets : List QualifiedPermissionTarget

def Cursor.qualifiedPermission (verb : Cursor s) (event : T) (person : ObjectId) :
    Except Failure (QualifiedPermission s T) := do
  let content ← verb.predicateContentFor none
  unless content.modal.any (·.modality == some .permission) &&
      content.distributed.isEmpty && content.obliques.isEmpty do throw .wrongSource
  let some subject := content.subject | throw .missingField
  let some object := content.object | throw .missingField
  let holder ← subject.nominalEligibility event person
  let groups ← object.nominalGroupQualifications
  unless !groups.isEmpty do throw .missingEvidence
  let targets ← groups.mapM fun (target,edges) => do
    match edges with
    | [] => return ⟨target,none⟩
    | [owner] =>
      unless owner.relation == .nmod && owner.governor == target.occurrence do throw .wrongSource
      return ⟨target,some owner.member⟩
    | _ => throw .conflict
  unless (targets.map (·.target.identity)).Nodup do throw .conflict
  return ⟨verb,holder,targets⟩

def QualifiedPermission.assess [DecidableEq T] (q : QualifiedPermission s T)
    (target : ObjectId) (owner : Option ObjectId) (caseKey : String) (basis : Basis)
    (facts : Observations T) (samples : List (FactKey T × QuantitySample)) : FactStatus :=
  if q.targets.any (fun t => t.target.identity == target && t.owner.map (·.identity) == owner) then
    q.subjects.assess caseKey basis facts samples
  else .negated

end CnLaw.Syntax.Static
