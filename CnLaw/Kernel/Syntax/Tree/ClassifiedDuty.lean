import CnLaw.Kernel.Syntax.Tree.Qualification

/-! One applicable subject suffices for a universally distributed duty.
Subjects and their specializations are source occurrences, not mere names. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization
variable {E T : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure SubjectClass (s : Selected db key) where
  private mk ::
  head : Cursor s
  category : ObjectId
  branches : List (Cursor s × ObjectId)

structure ClassifiedDuty (s : Selected db key) where
  private mk ::
  frame : Predication s
  action : ObjectId
  classes : List (SubjectClass s)
  targets : List (BoundTarget s)
  objects : List ObjectId

private def universal [DecidableEq E] (node : Cursor s) : Bool :=
  node.node.row.grammar.category == .lex .DET &&
    (node.binding.bind (·.meaning)) == some (.quantifier .universal)

/-- Descend through coordinated subjects and determiners only. A coordination
inside a nominal modifier specializes that head, never a sibling class. -/
private def subjectClasses [DecidableEq E] (subject : Cursor s) :
    Except Failure (List (SubjectClass s)) := do
  let mut stack := [(subject,false)]
  let mut result := []
  for _ in [:subject.id - subject.node.start + 1] do
    let (node,inherited) :: tail := stack | break
    stack := tail
    let some parts := node.children | throw .invalidTree
    let hasQuantifier := parts.head?.any universal
    if let some group := node.coordination <|> node.universalGroup then
      unless group.modifiers.isEmpty do throw .wrongSource
      stack := group.members.map (·,inherited || hasQuantifier) ++ stack
      continue
    unless hasQuantifier || inherited do throw .missingEvidence
    let member ← if hasQuantifier then do
        let [_,body] := parts | throw .wrongSource
        pure body
      else pure node
    let some children := member.children | throw .invalidTree
    if children.any (·.node.row.grammar.dependency == some .conj) then throw .conflict
    let head ← member.nominalHead
    let category ← head.objectId
    let modifiers := children.filter (·.node.row.grammar.attachment == .adjunction)
    let branches ← match modifiers with
      | [] => pure []
      | [modifier] => do
        let some group := modifier.coordination | throw .missingField
        unless group.modifiers.isEmpty do throw .wrongSource
        group.members.mapM fun m => do
          let h ← m.nominalHead
          return (h, ← h.objectId)
      | _ => throw .conflict
    unless (category :: branches.map Prod.snd).Nodup do throw .conflict
    result := (⟨head,category,branches⟩ : SubjectClass s) :: result
  unless stack.isEmpty && !result.isEmpty && (result.map (·.category)).Nodup do throw .conflict
  return result.reverse

def Predication.classifiedDuty [DecidableEq E] (frame : Predication s) :
    Except Failure (ClassifiedDuty s) := do
  unless frame.modality == some .duty do throw .wrongSource
  let some parent := frame.predicate.parent? | throw .invalidTree
  let some parts := parent.children | throw .invalidTree
  let [_] := parts.filter (fun node => node.node.row.grammar.category == .lex .ADV &&
      (node.binding.bind (·.meaning)) == some (.quantifier .universal)) | throw .missingField
  let classes ← subjectClasses frame.subject
  let targets ← frame.targets
  unless targets.all (·.modifiers.isEmpty) do throw .missingEvidence
  let objects ← targets.mapM fun t => do (← t.member.nominalHead).objectId
  unless !objects.isEmpty && objects.Nodup do throw .conflict
  return ⟨frame,← frame.predicate.objectId,classes,targets,objects⟩

def SubjectClass.demand (c : SubjectClass s) (event : T) (actor : ObjectId) : FactKey T :=
  ⟨s.record.site,c.head.id,event,.membership actor c.category c.category⟩

def SubjectClass.branch? (c : SubjectClass s) (event : T) (actor branch : ObjectId) :
    Option (FactKey T) := do
  let [(node,_)] := c.branches.filter (·.2 == branch) | none
  return ⟨s.record.site,node.id,event,.membership actor c.category branch⟩

/-- Aggregate observations for the same person and event. An explicit
negative for the whole class conflicts with a positive specialization. -/
def SubjectClass.status [DecidableEq T] (c : SubjectClass s) (event : T)
    (actor : ObjectId) (facts : Observations T) : FactStatus := Id.run do
  let key := c.demand event actor
  let branch := FactStatus.any (c.branches.map fun (node,id) =>
    (FactKey.mk s.record.site node.id event (.membership actor c.category id)).read facts)
  if !facts.any (·.1 == key) then
    return if c.branches.isEmpty then .undetermined else branch
  match key.read facts, branch with
  | .negated, .established => return .undetermined
  | direct, _ => return direct

def ClassifiedDuty.status [DecidableEq T] (rule : ClassifiedDuty s) (event : T)
    (actor : ObjectId) (force : FactStatus) (facts : Observations T) : FactStatus :=
  force.and (FactStatus.any (rule.classes.map fun c => c.status event actor facts))

def ClassifiedDuty.report [DecidableEq T] (rule : ClassifiedDuty s) (event : T)
    (actor : ObjectId) (force : FactStatus) (facts : Observations T) : Option (List ObjectId) :=
  match rule.status event actor force facts with
  | .established => some rule.objects
  | .negated => some []
  | .undetermined => none

theorem ClassifiedDuty.established_iff [DecidableEq T] (rule : ClassifiedDuty s) (event : T)
    (actor : ObjectId) (force : FactStatus) (facts : Observations T) :
    rule.status event actor force facts = .established ↔ force = .established ∧
      ∃ c ∈ rule.classes, c.status event actor facts = .established := by
  simp [status, FactStatus.and_eq_established_iff, FactStatus.any_eq_established_iff]

end CnLaw.Syntax.Static
