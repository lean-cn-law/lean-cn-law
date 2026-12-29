import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Nominal

/-! Fronted prohibitions can govern an action without naming an agent.
A theme and the possessor of an object are evidence about the patient,
never a substitute for the missing agent. -/
namespace CnLaw.Syntax.Static
open CnLaw.Organization CnLaw.Objects
variable {E T : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure ProhibitedAct (s : Selected db key) where
  private mk ::
  modal : Cursor s
  action : Cursor s
  patient : Cursor s
  object : Option (Cursor s)
  instrument : Option (Cursor s)
  qualifier : Option (Cursor s)

private def verbalMembers (c : Cursor s) : Option (List (Cursor s)) := do
  let children ← c.children
  let layout ← Cursor.directLayout children (·.node.row.grammar.category == .lex .VERB)
  guard layout.shared.isEmpty
  layout.members.mapM (children[·]?)

private def oblique (phrase : Cursor s) : Option (ArgumentStructure.ThetaRole × Cursor s) := do
  let g := phrase.node.row.grammar
  guard (g.category == .lex .ADP && g.adjunction && g.dependency == some .obl)
  let (adp,noun) ← phrase.adposition .obl
  let some (.participantRole role) := (← adp.binding).meaning | none
  return (role,noun)

structure Prohibition (s : Selected db key) where
  private mk ::
  scope : Cursor s
  acts : List (ProhibitedAct s)

/-- Only a declared theme allows the direct nominal complement to
supply action words. Otherwise an ordinary verbal coordination takes
a shared possessive object. Each adverb stays with its own conjunct. -/
def Cursor.prohibition (root : Cursor s) : Except Failure (Prohibition s) := do
  let some [modal,body,stop] := root.children | throw .wrongSource
  unless root.node.row.grammar.category == .S && modal.node.children.isEmpty &&
      modal.node.row.grammar.category == .lex .VERB && modal.modality == some .prohibition &&
      body.node.row.grammar.category == .lex .VERB &&
      [none,some UD.DepRel.xcomp].contains body.node.row.grammar.dependency &&
      stop.node.row.grammar.category == .lex .PUNCT do throw .wrongSource
  let some parts := body.children | throw .invalidTree
  let obj :: predicate :: rest := parts.reverse | throw .missingField
  unless obj.node.row.grammar.dependency == some .obj &&
      obj.node.row.grammar.category == .lex .NOUN &&
      predicate.node.row.grammar.category == .lex .VERB &&
      predicate.node.row.grammar.dependency.isNone do throw .wrongSource
  if !rest.isEmpty then
    unless predicate.node.children.isEmpty && predicate.identity.isNone &&
        predicate.modality.isNone do throw .wrongSource
    let mut theme := none
    let mut instrument := none
    for modifier in rest do
      let some (role,argument) := oblique modifier | throw .wrongSource
      match role with
      | .theme =>
        if theme.isSome then throw .conflict
        theme := some argument
      | .instrument =>
        if instrument.isSome then throw .conflict
        instrument := some argument
      | _ => throw .wrongSource
    let some person := theme | throw .missingField
    let some verbs := verbalMembers obj | throw .missingField
    let acts ← verbs.mapM fun action => do
      unless action.node.children.isEmpty && action.identity.isSome do throw .missingEvidence
      return (⟨modal,action,person,none,instrument,none⟩ : ProhibitedAct s)
    return ⟨obj,acts⟩
  let some possessor := obj.role .nmod | throw .missingField
  let patient ← possessor.nominalHead
  let target ← obj.nominalHead
  let some branches := verbalMembers predicate | throw .missingField
  let acts ← branches.mapM fun branch => do
    let some children := branch.children | throw .invalidTree
    let (qualifier,action) ← match children with
      | [word] => pure (none,word)
      | [adv,word] => do
        unless adv.node.row.grammar.dependency == some .advmod &&
            adv.node.row.grammar.category == .lex .ADV && adv.identity.isSome do throw .wrongSource
        pure (some adv,word)
      | _ => throw .wrongSource
    unless action.node.row.grammar.category == .lex .VERB && action.node.children.isEmpty &&
        action.node.row.grammar.dependency.isNone && action.identity.isSome do throw .wrongSource
    return (⟨modal,action,patient,some target,none,qualifier⟩ : ProhibitedAct s)
  return ⟨predicate,acts⟩

def Cursor.prohibitedActs (root : Cursor s) : Except Failure (List (ProhibitedAct s)) :=
  root.prohibition.map (·.acts)

/-- The demand for the occurrence and the demand for its legal qualifier
are separate observations at the same event. -/
def ProhibitedAct.demands (p : ProhibitedAct s) (time : T) (event person : ObjectId)
    (place : Option ObjectId := none) : Except Failure (List (FactKey T)) := do
  unless place.isSome == p.object.isSome do throw .wrongSource
  let some action := p.action.identity | throw .missingEvidence
  let demand := fun id qualifier =>
    (⟨s.record.site,id,time,.incident event person place action qualifier⟩ : FactKey T)
  let act := demand p.action.id none
  match p.qualifier with
  | none => return [act]
  | some q =>
    let some id := q.identity | throw .missingEvidence
    return [act,demand q.id (some id)]

def ProhibitedAct.evaluate [DecidableEq T] (p : ProhibitedAct s)
    (time : T) (event person : ObjectId) (place : Option ObjectId)
    (eligibility : FactStatus) (facts : Observations T) : Except Failure FactStatus := do
  let keys ← p.demands time event person place
  return eligibility.and (FactStatus.all (keys.map (·.read facts)))

/-- Only the explicit grouping operator at the governing coordination
licenses a single verdict. Unmarked prohibitions remain independent. -/
def Prohibition.evaluate [DecidableEq T] (p : Prohibition s)
    (time : T) (event person : ObjectId) (place : Option ObjectId)
    (eligibility : FactStatus) (facts : Observations T) : Except Failure FactStatus := do
  let some op := p.scope.node.row.group | throw .missingField
  let first :: second :: rest ← p.acts.mapM (·.evaluate time event person place eligibility facts)
    | throw .invalidTree
  return op.evaluate first (second :: rest)

/-- One observed condition and its patient. A concrete person is used when
the action does not have a nominal object. -/
structure IncidentInput (s : Selected db key) where
  private mk ::
  name : Lean.Name
  occurrence : Cursor s
  identity : ObjectId
  target : Option ObjectId
  owner : Option ObjectId
  instrument : Option (Cursor s)

structure IncidentScope (s : Selected db key) where
  private mk ::
  modal : Cursor s
  inputs : List (IncidentInput s)
  plan : CompiledCondition Facts
  narrow : Option (Lean.Name × Lean.Name)

private def encloses (a b : Cursor s) : Bool :=
  a.node.start ≤ b.id && b.id ≤ a.id

private def incidentInput [DecidableEq E] (root : Cursor s) (name : Lean.Name) :
    Except Failure (IncidentInput s) := do
  let word := (← query s name).cursor
  unless encloses root word do throw .wrongSource
  let mut node := word
  let mut patient := none
  for _ in [:root.id - word.id + 1] do
    if let some (.instrument,noun) := oblique node then
      let some qualifier ← noun.nominalModifier .amod | throw .missingEvidence
      let head ← noun.nominalHead
      unless head.id == word.id || node.id == word.id do throw .wrongSource
      return ⟨name,head,← head.objectId,some (← qualifier.objectId),none,some node⟩
    if node.node.row.grammar.category == .lex .VERB then
      let some parts := node.children | throw .invalidTree
      if parts.any (·.node.row.grammar.dependency == some .nsubj) then throw .wrongSource
      match parts.filter (·.node.row.grammar.dependency == some .obj) with
      | [] => pure ()
      | [obj] =>
        if patient.isSome then throw .conflict
        patient := some obj
      | _ => throw .conflict
    if node.id == root.id then break
    let some parent := node.parent? | throw .invalidTree
    node := parent
  let g := word.node.row.grammar
  unless word.node.children.isEmpty &&
    ((g.category == .lex .ADV && g.dependency == some .advmod) ||
      (g.category == .lex .VERB && g.dependency.isNone)) do throw .wrongSource
  let some obj := patient | return ⟨name,word,← word.objectId,none,none,none⟩
  let some owner ← obj.nominalOwner | throw .missingEvidence
  return ⟨name,word,← word.objectId,some (← (← obj.nominalHead).objectId),some owner,none⟩

/-- A declared alternative can move an instrumental modifier from a
coordination onto a single direct member. A missing choice is an error. -/
private def narrowing (root : Cursor s) (inputs : List (IncidentInput s)) (choice : Lean.Name) :
    Except Failure (Lean.Name × Lean.Name) := do
  let some alt := (← s.attachments).find? (·.key == choice) | throw .absent
  let [[modifier]] := alt.groups | throw .conflict
  let [coord] := alt.prior | throw .conflict
  let some members := verbalMembers coord | throw .wrongSource
  unless encloses root alt.host && coord.node.row.group == some .any &&
      alt.host.node.children.contains modifier.id && alt.host.node.children.contains coord.id &&
      members.any (·.id == alt.target.id) do throw .wrongSource
  let [instrument] := inputs.filter (fun i => i.instrument.any (·.id == modifier.id)) | throw .conflict
  let [action] := inputs.filter (fun i => encloses alt.target i.occurrence) | throw .conflict
  unless action.occurrence.node.row.grammar.category == .lex .VERB do throw .wrongSource
  return (instrument.name,action.name)

def Hit.incidentScope [DecidableEq E] {name : Lean.Name} (hit : Hit s name)
    (choice : Option Lean.Name := none) : Except Failure (IncidentScope s) := do
  let root := hit.cursor
  let some parent := root.parent? | throw .wrongSource
  let some [modal,body] := parent.children | throw .wrongSource
  unless body.id == root.id && modal.modality == some .prohibition &&
      [parent,modal,root].all (·.node.row.grammar.category == .lex .VERB) &&
      modal.node.children.isEmpty && modal.node.row.grammar.dependency.isNone &&
      root.node.row.grammar.dependency.isNone do throw .wrongSource
  let .ok plan := interpret hit | throw .invalidTree
  let inputs ← plan.inputs.mapM (incidentInput root)
  unless inputs.any (·.occurrence.node.row.grammar.category == .lex .VERB) do throw .missingEvidence
  let narrow ← choice.mapM (narrowing root inputs)
  return ⟨modal,inputs,plan,narrow⟩

/-- The original condition plan retains its operators. Only the targeted
action inherits the moved premise. Holder membership applies locally. -/
def IncidentScope.evaluate (p : IncidentScope s) (force : FactStatus)
    (eligible : ObjectId → FactStatus) (facts : Facts) : FactStatus :=
  force.and (p.plan.evaluate fun name =>
    let observed : FactStatus := match p.narrow with
      | some (modifier,action) =>
        if name == modifier then .established
        else if name == action then (facts modifier).and (facts name) else facts name
      | none => facts name
    match (p.inputs.find? (·.name == name)).bind (·.owner) with
    | some owner => (eligible owner).and observed
    | none => observed)

def IncidentScope.demands (p : IncidentScope s) (time : T) (event person : ObjectId) :
    List (Lean.Name × FactKey T) :=
  p.inputs.map fun i => (i.name,⟨s.record.site,i.occurrence.id,time,
    .incident event person (some (i.target.getD person)) i.identity none⟩)

def IncidentScope.assess [DecidableEq T] (p : IncidentScope s) (time : T)
    (event person : ObjectId) (force : FactStatus) (eligible : ObjectId → FactStatus)
    (evidence : Observations T) : FactStatus :=
  let demands := p.demands time event person
  p.evaluate force eligible fun name =>
    ((demands.lookup name).map (·.read evidence)).getD .undetermined

/-- A protected nominal is the grammatical subject of a passive position.
Its possessive dependent supplies the holder, never an implicit agent.
A separate input on the nominal requires a particular instance. -/
structure PassivePosition (s : Selected db key) where
  private mk ::
  subject : Cursor s
  holder : Cursor s
  jurisdiction : Cursor s
  interest : Cursor s
  modal : Cursor s
  action : Cursor s
  holderClass : ObjectId
  country : ObjectId
  category : ObjectId
  membership : Lean.Name
  relation : Option Lean.Name
  plan : CompiledCondition Facts

def Hit.passivePosition [DecidableEq E] {owner : Lean.Name}
    (root : Hit s owner) (kind : NKind) : Except Failure (PassivePosition s) := do
  unless kind == .right || kind == .power do throw .wrongSource
  let some [subject,predicate,stop] := root.cursor.children | throw .wrongSource
  unless root.node.row.grammar.category == .S &&
      subject.node.row.grammar.dependency == some .nsubj &&
      subject.node.row.grammar.category == .lex .NOUN &&
      predicate.node.row.grammar.category == .lex .VERB &&
      predicate.node.row.grammar.dependency.isNone &&
      stop.node.row.grammar.category == .lex .PUNCT do throw .wrongSource
  let some [negative,modal,action] := predicate.children | throw .invalidTree
  unless negative.node.row.grammar.category == .lex .ADV &&
      negative.operation.toOption == some .negation &&
      modal.node.row.grammar.category == .lex .AUX &&
      modal.node.row.grammar.dependency == some .aux && modal.modality == some kind &&
      action.node.row.grammar.category == .lex .VERB && action.node.row.grammar.dependency.isNone &&
      [negative,modal,action].all (·.node.children.isEmpty) do throw .wrongSource
  let some [modifier,nominal] := subject.children | throw .missingField
  let some [possessor,particle] := modifier.children | throw .missingField
  let some [country,holder] := possessor.children | throw .missingField
  unless modifier.node.row.grammar.dependency == some .nmod &&
      modifier.node.row.grammar.adjunction &&
      !nominal.node.row.grammar.adjunction &&
      nominal.node.row.grammar.dependency.isNone &&
      particle.node.row.grammar.category == .lex .PART &&
      country.node.row.grammar.dependency == some .nmod &&
      (← possessor.nominalHead).id == holder.id do throw .wrongSource
  let interest ← nominal.nominalHead
  let some membership := possessor.node.row.input | throw .missingEvidence
  let relation := interest.node.row.input
  let .ok plan := interpret root | throw .invalidTree
  unless (← query s membership).id == holder.id &&
      plan.inputs == membership :: relation.toList do throw .wrongSource
  if let some name := relation then
    unless (← query s name).id == interest.id do throw .wrongSource
  let holderClass ← holder.objectId
  let citations := holder.node.row.grammar.references.filterMap fun link =>
    match link with | .exported term => some term | _ => none
  match citations with
  | [] => pure ()
  | [citation] =>
    let cited ← holder.resolve citation
    unless cited.origin.identity == some holderClass do throw .wrongSource
  | _ => throw .conflict
  return ⟨subject,holder,country,interest,modal,action,holderClass,← country.objectId,
    ← interest.objectId,membership,relation,plan⟩

def Hit.passiveRight [DecidableEq E] {owner : Lean.Name}
    (root : Hit s owner) : Except Failure (PassivePosition s) :=
  root.passivePosition .right

structure ProtectionEvidence (T : Type) where
  membership : FactKey T
  relation : Option (FactKey T)
  infringement : FactKey T

def PassivePosition.demands (p : PassivePosition s) (time : T) (event person : ObjectId)
    (particular : Option ObjectId := none) : Except Failure (ProtectionEvidence T) := do
  unless particular.isSome == p.relation.isSome do throw .wrongSource
  let site := s.record.site
  return {
    membership := ⟨site,p.holder.id,time,.membership person p.country p.holderClass⟩
    relation := particular.map fun item =>
      ⟨site,p.interest.id,time,.association person p.category item⟩
    infringement := ⟨site,p.action.id,time,.interference event person p.category particular⟩ }

/-- The existence of a right and the report about its observance are
independent. Missing evidence of interference cannot certify observance. -/
structure ProtectionReport where
  applicable : FactStatus
  observance : FactStatus
  deriving DecidableEq, Repr

def PassivePosition.evaluate [DecidableEq T] (p : PassivePosition s) (time : T)
    (event person : ObjectId) (particular : Option ObjectId) (force : FactStatus)
    (facts : Observations T) : Except Failure ProtectionReport := do
  let keys ← p.demands time event person particular
  let evidence : Facts := fun name =>
    if name == p.membership then keys.membership.read facts
    else if p.relation == some name then
      (keys.relation.map (·.read facts)).getD .undetermined
    else .undetermined
  return ⟨force.and (p.plan.evaluate evidence),(keys.infringement.read facts).not⟩

end CnLaw.Syntax.Static
