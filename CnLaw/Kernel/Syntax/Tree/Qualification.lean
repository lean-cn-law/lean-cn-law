import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Predication

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E T : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- Bind the participant in the event to the governing action and the
actual owner of the role. Sharing a patient does not share observations. -/
def Predication.demand (p : Predication s) (event : T) (person : ObjectId) :
    Except Failure (FactKey T) := do
  let some owner ← p.object.nominalOwner | throw .missingEvidence
  let actor ← (← p.subject.nominalHead).objectId
  let target ← (← p.object.nominalHead).objectId
  return ⟨s.record.site,p.predicate.id,event,.action actor (← p.predicate.objectId) person target owner⟩

structure Qualification (s : Selected db key) where
  private mk ::
  action : Predication s
  role : ObjectId
  owner : ObjectId
  verb : ObjectId
  classes : List Objects.ObjectRef

omit [DecidableEq E] in
private def possessive (noun : Cursor s) : Except Failure (Cursor s) := do
  let some parts := noun.children | throw .invalidTree
  let [modifier] := parts.filter (·.node.row.grammar.attachment == .adjunction)
    | throw .missingField
  let some [owner,particle] := modifier.children | throw .wrongSource
  unless particle.node.row.grammar.category == .lex .PART &&
      particle.node.children.isEmpty && particle.node.row.value.isNone do throw .wrongSource
  return owner

/-- Read the category restriction from the patient's possessive modifier.
The subject supplies the membership condition, never the target list. -/
def Predication.qualification (p : Predication s) : Except Failure (Qualification s) := do
  unless p.modality == some .prohibition do throw .wrongSource
  let role ← (← p.subject.nominalHead).objectId
  let owner ← (← possessive p.subject).objectId
  let list ← possessive p.object
  let some group := list.projectedGroup | throw .missingField
  let classes ← group.members.mapM fun m => do
    let some ref := (← (← m.nominalHead).bound).referent | throw .missingEvidence
    let .category .. := ref | throw .wrongSource
    return ref
  unless !classes.isEmpty && classes.Nodup do throw .conflict
  return ⟨p,role,owner,← p.predicate.objectId,classes⟩

omit [DecidableEq E] in
def Qualification.membership (q : Qualification s) (atTime : T) (person : ObjectId) : FactKey T :=
  ⟨s.record.site,q.action.subject.id,atTime,.membership person q.owner q.role⟩

omit [DecidableEq E] in
def Qualification.holding (q : Qualification s) (atTime : T) (person : ObjectId)
    (category : Option Objects.ObjectRef) : FactKey T :=
  ⟨s.record.site,q.action.predicate.id,atTime,.holding person q.verb category⟩

omit [DecidableEq E] in
/-- A category outside the listed scope is excluded. With no identified
category, evidence of holding a post still cannot establish coverage. -/
def Qualification.evaluate [DecidableEq T] (q : Qualification s) (atTime : T)
    (person : ObjectId) (category : Option Objects.ObjectRef) (facts : Observations T) : FactStatus :=
  let scope := match category with
    | none | some .unidentified => FactStatus.undetermined
    | some (.object _) => .undetermined
    | some ref => .ofBool (q.classes.contains ref)
  ((q.membership atTime person).read facts).and
    (((q.holding atTime person category).read facts).and scope)

omit [DecidableEq E] in
private def includes (parent child : Cursor s) : Bool :=
  parent.node.start ≤ child.id && child.id < parent.id

/-- An externally assessed standard is not a measured number. Its body
lies in the clause's introductory adjunct, and the standard and group
must belong to the same complement under the duty. -/
def Cursor.assessment (duty body group standard : Cursor s) (event : T) :
    Except Failure (FactKey T) := do
  unless duty.modality == some .duty && duty.node.row.grammar.category == .lex .AUX do
    throw .wrongSource
  let some predicate := duty.parent? | throw .invalidTree
  let some clause := predicate.parent? | throw .invalidTree
  unless predicate.node.row.grammar.category == .lex .VERB &&
      clause.node.row.grammar.category == .S do throw .wrongSource
  let some parts := clause.children | throw .invalidTree
  let [scope] := parts.filter (·.node.row.grammar.attachment == .adjunction)
    | throw .missingField
  let some arguments := predicate.children | throw .invalidTree
  let [target] := arguments.filter (·.node.row.grammar.category == .lex .NOUN)
    | throw .missingField
  let some modifier := standard.parent? | throw .invalidTree
  unless includes scope body && includes target modifier && includes target group &&
      modifier.node.row.grammar.attachment == .adjunction && !includes modifier group &&
      standard.node.row.grammar.category == .lex .ADJ do throw .wrongSource
  return ⟨s.record.site,duty.id,event,.assessment (← body.objectId)
    (← group.objectId) (← standard.objectId)⟩

omit [DecidableEq E] in
theorem Qualification.excluded [DecidableEq T] (q : Qualification s) (atTime : T)
    (person system category : ObjectId) (facts : Observations T)
    (outside : q.classes.contains (.category system category) = false) :
    q.evaluate atTime person (some (.category system category)) facts = .negated := by
  simp only [Qualification.evaluate, outside, FactStatus.ofBool]
  cases (q.membership atTime person).read facts <;>
    cases (q.holding atTime person (some (.category system category))).read facts <;> rfl

omit [DecidableEq E] in
/-- A classification may be used only for a subject in the same clause.
The caller supplies the actual evidence for the specified features. -/
def Cursor.assessClassification (definition subject category : Cursor s) (scope : List (Cursor s))
    (observe : Cursor s → Cursor s → FactStatus) : Except Failure (FactStatus × Option ObjectId) := do
  unless definition.modality == some .definition do throw .wrongSource
  let some clause := definition.parent? | throw .invalidTree
  let some (first :: _) := clause.children | throw .missingField
  unless clause.node.row.grammar.category == .S && first.id < definition.id &&
      first.node.start ≤ subject.id && subject.id ≤ first.id &&
      definition.node.start ≤ category.id && category.id ≤ definition.id &&
      scope.all (fun q => first.node.start ≤ q.id && q.id ≤ first.id && q.id != subject.id) do
    throw .wrongSource
  if scope.isEmpty then throw .missingEvidence
  unless (scope.map (·.id)).Nodup do throw .conflict
  let some value := category.identity | throw .missingEvidence
  let status := FactStatus.all (scope.map fun feature => observe feature subject)
  return (status, if status == .established then some value else none)

end CnLaw.Syntax.Static
