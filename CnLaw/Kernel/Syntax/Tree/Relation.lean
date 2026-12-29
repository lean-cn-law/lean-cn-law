import CnLaw.Kernel.Entity.MediatedAction
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Entity.RelationEvidence

namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- A relative clause sets a standard for the object of performance.
The obligation to act does not depend on already meeting that standard. -/
structure ObjectStandard (s : Selected db key) where
  private mk ::
  subject : ObjectId
  relation : ObjectId
  reference : ObjectId
  orientation : CnLaw.Syntax.RelationClaims.Orientation
  predicate : Cursor s
  complement : Cursor s

def Cursor.objectStandard [DecidableEq E] (object : Cursor s) : Except Failure (ObjectStandard s) := do
  let some acl ← object.nominalModifier .acl | throw .missingEvidence
  let label := acl.node.row.grammar
  unless label.category == .lex .VERB && label.adjunction do throw .wrongSource
  let some parts := acl.children | throw .invalidTree
  let [verb] := parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
    p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction) | throw .wrongSource
  unless verb.node.children.isEmpty do throw .wrongSource
  let some phrase := acl.role .obl | throw .missingEvidence
  let some (_,other) := phrase.adposition .obl | throw .wrongSource
  let markers := parts.filterMap fun p => do
    let .orientation o ← p.binding.bind (·.meaning) | none
    return (p,o)
  let [(marker,direction)] := markers | throw .missingEvidence
  unless marker.node.row.grammar.category == .lex .ADV &&
      !parts.any (fun c => [some UD.DepRel.obj,some .nsubj,some .ccomp].contains
        c.node.row.grammar.dependency) do throw .wrongSource
  return ⟨← (← object.nominalHead).objectId,← verb.objectId,← (← other.nominalHead).objectId,
    direction,verb,other⟩

/-- Pool both directions *before* checking agreement. An affirmative
reverse observation must not mask conflicting direct observations. -/
def ObjectStandard.assessAt (r : ObjectStandard s)
    (evidence : CnLaw.Syntax.RelationClaims.EvidenceAt T) : FactStatus :=
  let roles := fun (a b : ObjectId) => [((⟨"role.subject"⟩ : ObjectId),a),(⟨"role.reference"⟩,b)]
  let direct := roles r.subject r.reference
  let reverse := roles r.reference r.subject
  let relevant := evidence.records.filter fun row =>
    row.matchesRoles direct || (r.orientation == .symmetric && row.matchesRoles reverse)
  (({evidence with records := relevant}.answer r.relation []).map FactStatus.ofBool).getD .undetermined

/-- The selected qualifier keeps both the condition and the nominal
under which it is observed. A compound and a coordinate pair name
different dependencies, even when they have the same number of leaves. -/
structure ActionRequirement (s : Selected db key) where
  private mk ::
  modifier : Cursor s
  context : ObjectId
  property : ObjectId

private def requirement [DecidableEq E] (modifier : Cursor s) :
    Except Failure (ActionRequirement s) := do
  let some input := modifier.node.row.input | throw .missingEvidence
  let leaf := (← query s input).cursor
  let some (_,noun) := modifier.adposition .obl | throw .wrongSource
  unless modifier.node.row.grammar.dependency == some .obl && leaf.node.children.isEmpty do
    throw .wrongSource
  let context ← match ← noun.nominalModifier .compound with
    | some part => do
      unless (← noun.nominalHead).id == leaf.id do throw .wrongSource
      pure part
    | none => do
      let some coord := leaf.parent? | throw .wrongSource
      let some group := coord.coordination | throw .wrongSource
      let [first,last] := group.members | throw .conflict
      unless noun.node.start ≤ coord.id && coord.id ≤ noun.id && last.id == leaf.id &&
          (← noun.nominalHead).id == first.id do throw .wrongSource
      pure first
  return ⟨modifier,← context.objectId,← leaf.objectId⟩

/-- A concrete request cannot substitute its own participants or delete
an observed modifier. The fields are derived once from one bound target. -/
structure QualifiedAction (s : Selected db key) where
  private mk ::
  target : BoundTarget s
  actor : ObjectId
  action : ObjectId
  matter : ObjectId
  requirements : List (ActionRequirement s)

def BoundTarget.qualifiedAction [DecidableEq E] (t : BoundTarget s) :
    Except Failure (QualifiedAction s) := do
  let actor ← (← t.frame.subject.nominalHead).objectId
  let action ← t.frame.predicate.objectId
  let matter ← (← t.member.nominalHead).objectId
  let terms ← t.modifiers.mapM requirement
  if terms.isEmpty then throw .missingEvidence
  return ⟨t,actor,action,matter,terms⟩

namespace QualifiedAction

def assess (a : QualifiedAction s) (actor action matter : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  guard (actor == a.actor && action == a.action && matter == a.matter)
  return a.target.evaluate .established fun m _ _ =>
    match a.requirements.find? (·.modifier.id == m.id) with
    | some r => observe matter r.context r.property
    | none => .undetermined

theorem outside (a : QualifiedAction s) (actor action matter : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) (h : actor ≠ a.actor) :
    a.assess actor action matter observe = none := by
  simp [assess,h]

theorem localEvidence (a : QualifiedAction s)
    (f g : ObjectId → ObjectId → ObjectId → FactStatus)
    (h : ∀ c k, f a.matter c k = g a.matter c k) :
    a.assess a.actor a.action a.matter f = a.assess a.actor a.action a.matter g := by
  have eq : f a.matter = g a.matter := funext fun c => funext (h c)
  simp only [assess,eq]

/-- The constituent order fixes both contextual keys, independently
of the actual values returned by an observer. -/
theorem pair (a : QualifiedAction s) (l r : ActionRequirement s)
    (hm : a.target.modifiers = [l.modifier,r.modifier])
    (hr : a.requirements = [l,r]) (hne : l.modifier.id ≠ r.modifier.id)
    (f : ObjectId → ObjectId → ObjectId → FactStatus) :
    a.assess a.actor a.action a.matter f =
      some ((f a.matter l.context l.property).and (f a.matter r.context r.property)) := by
  simp [assess, BoundTarget.evaluate, hm, hr, hne, FactStatus.all,
    FactStatus.established_and, FactStatus.and_established]

def assessAt (a : QualifiedAction s) (data : RelationClaims.EvidenceAt T)
    (request : RelationClaims.ActionCase) : Option FactStatus := do
  let roles ← request.roles?
  a.assess request.actor request.action request.matter fun _ _ key =>
    if (data.reading? key).any (·.source == s.record.site.source) then
      ((data.answer key roles).map FactStatus.ofBool).getD .undetermined
    else .undetermined

end QualifiedAction

/-- A relative clause on the defined class identifies an action with
its own subject and object. The classified intermediaries are channels,
not actors of that action, and listing them proves no occurrence. -/
def Cursor.mediatedDefinition [DecidableEq E] (root : Cursor s) :
    Except Failure (LegalModel.MediatedAction ObjectRef) := do
  let some [subject,copula,objects,stop] := root.children | throw .wrongSource
  unless root.node.row.grammar.category == .S && copula.modality == some .definition &&
    subject.node.row.grammar.dependency == some .nsubj &&
    objects.node.row.grammar.dependency == some .obj &&
    stop.node.row.grammar.category == .lex .PUNCT do throw .wrongSource
  let some clause ← subject.nominalModifier .acl | throw .missingField
  let some parts := clause.children | throw .wrongSource
  let [verb] := parts.filter (·.node.row.grammar.category == .lex .VERB) | throw .conflict
  let some actor := clause.role .nsubj | throw .wrongSource
  let some target := clause.role .obj | throw .wrongSource
  unless clause.node.row.grammar.adjunction && clause.node.row.grammar.category == .lex .VERB &&
      verb.node.children.isEmpty && verb.node.row.grammar.dependency.isNone &&
      parts.all (fun c => c.id == verb.id || c.id == actor.id || c.id == target.id ||
        c.node.row.grammar.category == .lex .PART) do throw .wrongSource
  let some group := objects.coordination | throw .missingField
  let channels ← group.members.mapM fun member => do
    let some ref := (← member.bound).referent | throw .missingEvidence
    if ref == .unidentified then throw .missingEvidence
    return ref
  unless channels.eraseDups == channels do throw .conflict
  return ⟨← actor.objectId,← verb.objectId,← (← target.nominalHead).objectId,channels⟩

end CnLaw.Syntax.Static
