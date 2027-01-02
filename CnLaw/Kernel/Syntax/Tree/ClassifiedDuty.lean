import CnLaw.Kernel.Entity.Objects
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
  qualifier : Option (Cursor s × ObjectId)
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
private def subjectClassesIn [DecidableEq E] (subject : Cursor s) (quantified : Bool) :
    Except Failure (List (SubjectClass s)) := do
  let mut stack := [(subject,quantified)]
  let mut result := []
  for _ in [:subject.id - subject.node.start + 1] do
    let (node,inherited) :: tail := stack | break
    stack := tail
    let some outer := node.children | throw .invalidTree
    let (qualifier,parts) ← match outer with
      | [prefixNode,body] => do
        if prefixNode.node.row.grammar.category == .lex .PROPN &&
            body.node.row.grammar.category == .lex .NOUN &&
            (body.children.bind List.head?).any universal then
          unless [none,some UD.DepRel.nmod,some .compound].contains prefixNode.node.row.grammar.dependency &&
              body.node.row.grammar.dependency.isNone && prefixNode.node.children.isEmpty do
            throw .wrongSource
          let some inner := body.children | throw .invalidTree
          pure (some (prefixNode,← prefixNode.objectId),inner)
        else pure (none,outer)
      | _ => pure (none,outer)
    let hasQuantifier := parts.head?.any universal
    if let some group := node.coordination <|> node.universalGroup then
      unless qualifier.isNone && group.modifiers.isEmpty do throw .wrongSource
      stack := group.members.map (·,inherited || hasQuantifier) ++ stack
      continue
    unless hasQuantifier || inherited do throw .missingEvidence
    let member ← if hasQuantifier then do
        let [_,body] := parts | throw .wrongSource
        pure body
      else pure node
    -- A declared alternative group whose actual coordination is damaged
    -- is not a single class. Never project its surviving nominal head.
    if member.node.row.group == some .any && member.coordination.isNone then
      throw .wrongSource
    if hasQuantifier then
      if let some group := member.coordination then
        unless qualifier.isNone && group.modifiers.isEmpty && member.node.row.group == some .any do
          throw .wrongSource
        stack := group.members.map (·,true) ++ stack
        continue
    let some children := member.children | throw .invalidTree
    if children.any (·.node.row.grammar.dependency == some .conj) then throw .conflict
    let head ← member.nominalHead
    let citations := head.node.row.grammar.references.filterMap fun link =>
      match link with | .exported name => some name | _ => none
    -- A cited identity is not a locally authored membership specialization.
    -- Only the actual head's explicit local model (including a model alias)
    -- can trigger the specialization branch. A pure named citation follows
    -- the ordinary checked object-reference path.
    let locallyBound := head.node.row.value.isSome || head.node.row.grammar.references.any
      (fun link => match link with | .alias .. => true | _ => false)
    let localIdentity := if locallyBound then head.identity else none
    let category ← match (inherited || hasQuantifier), localIdentity, citations with
      | true, some localClass, [name] => do
        -- A local membership class can specialize a cited general category.
        let ref ← head.resolve name
        let .category .. ← ref.origin.objectReference | throw .wrongSource
        pure localClass
      | _,_,_ => head.objectId
    let modifiers := children.filter (·.node.row.grammar.adjunction)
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
    result := (⟨head,category,qualifier,branches⟩ : SubjectClass s) :: result
  unless stack.isEmpty && !result.isEmpty && (result.map (·.category)).Nodup do throw .conflict
  return result.reverse

def Cursor.subjectClasses [DecidableEq E] (subject : Cursor s) :
    Except Failure (List (SubjectClass s)) := subjectClassesIn subject false

def Predication.classifiedDuty [DecidableEq E] (frame : Predication s) :
    Except Failure (ClassifiedDuty s) := do
  unless frame.modality == some .duty do throw .wrongSource
  let some parent := frame.predicate.parent? | throw .invalidTree
  let some parts := parent.children | throw .invalidTree
  let [_] := parts.filter (fun node => node.node.row.grammar.category == .lex .ADV &&
      (node.binding.bind (·.meaning)) == some (.quantifier .universal)) | throw .missingField
  let classes ← frame.subject.subjectClasses
  let targets ← frame.targets
  unless targets.all (·.modifiers.isEmpty) do throw .missingEvidence
  let objects ← targets.mapM fun t => do (← t.member.nominalHead).objectId
  unless !objects.isEmpty && objects.Nodup do throw .conflict
  return ⟨frame,← frame.predicate.objectId,classes,targets,objects⟩

private def SubjectClass.body (c : SubjectClass s) : ObjectId :=
  (c.qualifier.map Prod.snd).getD c.category

def SubjectClass.demand (c : SubjectClass s) (event : T) (actor : ObjectId) : FactKey T :=
  ⟨s.record.site,c.head.id,event,.membership actor c.body c.category⟩

def SubjectClass.branch? (c : SubjectClass s) (event : T) (actor branch : ObjectId) :
    Option (FactKey T) := do
  let [(node,_)] := c.branches.filter (·.2 == branch) | none
  return ⟨s.record.site,node.id,event,.membership actor c.body branch⟩

/-- Aggregate observations for the same person and event. An explicit
negative for the whole class conflicts with a positive specialization. -/
def SubjectClass.status [DecidableEq T] (c : SubjectClass s) (event : T)
    (actor : ObjectId) (facts : Observations T) : FactStatus := Id.run do
  let key := c.demand event actor
  let branch := FactStatus.any (c.branches.map fun (node,id) =>
    (FactKey.mk s.record.site node.id event (.membership actor c.body id)).read facts)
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

/-- A prohibition may govern different independently listed actions.
The actor classes, issuing authority and each actual target remain separate.
The disjunction must be an explicit legal source operation, not a comma. -/
structure ClassifiedProhibition (s : Selected db key) where
  private mk ::
  operator : Cursor s
  issuer : Option (Cursor s)
  basis : Option (Cursor s)
  classes : List (SubjectClass s)
  targets : List (BoundTarget s)

def Cursor.classifiedProhibition [DecidableEq E] (root : Cursor s) :
    Except Failure (ClassifiedProhibition s) := do
  unless root.node.row.grammar.category == .S do throw .wrongSource
  let some parts := root.children | throw .invalidTree
  let [matrix] := parts.filter (fun c => c.node.row.grammar.category == .lex .VERB &&
      !c.node.row.grammar.adjunction && c.node.row.grammar.dependency.isNone) | throw .missingField
  let some clause := matrix.role .ccomp | throw .missingField
  unless clause.operation.toOption == some .disjunction do throw .wrongSource
  let some children := clause.children | throw .invalidTree
  let [subject] := children.filter (·.node.row.grammar.dependency == some .nsubj) | throw .missingField
  let branches := children.filter (fun c => c.node.row.grammar.category == .lex .VERB &&
      !c.node.row.grammar.adjunction)
  let first :: rest := branches | throw .missingField
  unless first.node.row.grammar.dependency.isNone &&
      rest.all (·.node.row.grammar.dependency == some .conj) &&
      children.all (fun c => c.id == subject.id || branches.any (·.id == c.id)) do throw .wrongSource
  let classes ← subject.subjectClasses
  let frames ← branches.mapM fun branch => do
    let some head := branch.head | throw .missingField
    let p ← head.predication
    unless p.subject.id == subject.id && p.modality == some .prohibition do throw .wrongSource
    return p
  let some frame := frames.head? | throw .missingField
  let some governor := frame.governor | throw .missingEvidence
  unless governor.principal.isSome == governor.basis.isSome && frames.all (fun p =>
      p.governor.any (fun g => g.operator.id == governor.operator.id &&
        g.principal.map (·.id) == governor.principal.map (·.id) &&
        g.basis.map (·.id) == governor.basis.map (·.id))) do throw .wrongSource
  let targets := (← frames.mapM Predication.targets).flatten
  unless targets.all (·.modifiers.isEmpty) do throw .missingEvidence
  return ⟨governor.operator,governor.principal,governor.basis,classes,targets⟩

/-- Each class and listed conduct is independently evidenced for the very
same case actor. An issuer's legal authority is not the actor's permission. -/
def ClassifiedProhibition.basisDemand [DecidableEq E] (p : ClassifiedProhibition s) (event : T) :
    Except Failure (Option (FactKey T)) := do
  match p.issuer,p.basis with
  | none,none => return none
  | some issuer,some law =>
    let authority ← (← issuer.nominalHead).objectOccurrence
    let basis ← law.objectOccurrence
    return some ⟨s.record.site,law.id,event,.normativeBasis authority basis (← p.operator.predicateOccurrence)⟩
  | _,_ => throw .wrongSource

def ClassifiedProhibition.actionDemands [DecidableEq E] (p : ClassifiedProhibition s)
    (event : T) (actor : ObjectId) : Except Failure (List (FactKey T)) :=
  p.targets.mapM fun target => do
    let op ← target.frame.predicate.predicateOccurrence
    let some action := op.identity | throw .missingEvidence
    let (object,edges) ← target.member.qualifiedConditionObject
    unless object.occurrence == target.head.id do throw .wrongSource
    let role := if edges.isEmpty then FactRole.relation actor action object.identity
      else FactRole.qualifiedCondition actor op object edges
    return ⟨s.record.site,target.member.id,event,role⟩

def ClassifiedProhibition.status [DecidableEq E] [DecidableEq T] (p : ClassifiedProhibition s)
    (event : T) (actor : ObjectId) (force : FactStatus) (facts : Observations T) : Except Failure FactStatus := do
  let basis ← p.basisDemand event
  let actions ← p.actionDemands event actor
  let authorized := force.and ((basis.map (·.read facts)).getD .established)
  let applies := FactStatus.any (p.classes.map fun c => c.status event actor facts)
  return authorized.and (applies.and (FactStatus.any (actions.map (·.read facts))))

/-- The restrictive clause binds the same participant and object as the
duty. A manner adjunct describes performance and supplies no premise. -/
structure RelativeDuty (s : Selected db key) where
  private mk ::
  duty : ClassifiedDuty s
  verb : Cursor s
  relation : ObjectId
  manner : List (Cursor s)

def Predication.relativeDuty [DecidableEq E] (frame : Predication s) :
    Except Failure (RelativeDuty s) := do
  unless frame.modality == some .duty do throw .wrongSource
  let some [det,clause,body] := frame.subject.children | throw .missingField
  unless universal det && det.node.row.grammar.dependency == some .det &&
      clause.node.row.grammar.distribution == .distributive &&
      clause.node.row.input.isSome && body.node.row.group == some .any &&
      body.node.row.grammar.dependency.isNone do throw .wrongSource
  let (verb,patient) ← clause.relativeRelation .obj
  let [target] ← frame.targets | throw .conflict
  let category ← patient.objectId
  unless target.modifiers.isEmpty && (← (← target.member.nominalHead).objectId) == category do
    throw .wrongSource
  let classes ← subjectClassesIn body true
  let some parent := frame.predicate.parent? | throw .invalidTree
  let some parts := parent.children | throw .invalidTree
  let manner := parts.filter (·.node.row.grammar.adjunction)
  unless manner.all (fun c => c.node.row.grammar.dependency == some .advmod &&
      c.node.row.input.isNone && c.node.row.group.isNone) do throw .wrongSource
  return ⟨⟨frame,← frame.predicate.objectId,classes,[target],[category]⟩,verb,← verb.objectId,manner⟩

def RelativeDuty.useKey (r : RelativeDuty s) (event : T) (actor item : ObjectId) : FactKey T :=
  ⟨s.record.site,r.verb.id,event,.relation actor r.relation item⟩

def RelativeDuty.status [DecidableEq T] (r : RelativeDuty s) (event : T)
    (actor item : ObjectId) (facts : Observations T) : FactStatus :=
  r.duty.status event actor ((r.useKey event actor item).read facts) facts

theorem RelativeDuty.established_iff [DecidableEq T] (r : RelativeDuty s) (event : T)
    (actor item : ObjectId) (facts : Observations T) :
    r.status event actor item facts = .established ↔
      (r.useKey event actor item).read facts = .established ∧
      ∃ c ∈ r.duty.classes, c.status event actor facts = .established :=
  r.duty.established_iff _ _ _ _

/-- A class-wide adjectival assertion. The applicable domain, relation
and quantification each come from a distinct source occurrence. -/
structure UniversalProperty (s : Selected db key) where
  private mk ::
  subject : SubjectClass s
  property : Cursor s
  relation : ObjectId

def Cursor.universalProperty [DecidableEq E] (root : Cursor s) :
    Option (UniversalProperty s) := do
  let [subject,description,stop] ← root.children | none
  guard (subject.node.row.grammar.category == .lex .NOUN &&
    [none,some UD.DepRel.nsubj].contains subject.node.row.grammar.dependency &&
    description.node.row.grammar.category == .lex .ADJ &&
    description.node.row.grammar.dependency.isNone &&
    stop.node.row.grammar.category == .lex .PUNCT)
  let [subjectClass] ← subject.subjectClasses.toOption | none
  let [each,property] ← description.children | none
  guard (each.node.row.grammar.category == .lex .ADV &&
    (← each.binding).meaning == some (.quantifier .universal) &&
    property.node.row.grammar.category == .lex .ADJ &&
    property.node.row.grammar.dependency.isNone)
  return ⟨subjectClass,property,← property.identity⟩

def UniversalProperty.apply [DecidableEq T] (rule : UniversalProperty s) (event : T)
    (person : ObjectId) (facts : Observations T) : Option (PropertyAttribution ObjectId ObjectId) :=
  if rule.subject.status event person facts == .established then some ⟨person,rule.relation⟩ else none

theorem UniversalProperty.applies_iff [DecidableEq T] (rule : UniversalProperty s) (event : T)
    (person : ObjectId) (facts : Observations T) :
    rule.apply event person facts = some ⟨person,rule.relation⟩ ↔
      rule.subject.status event person facts = .established := by
  simp [UniversalProperty.apply]

end CnLaw.Syntax.Static
