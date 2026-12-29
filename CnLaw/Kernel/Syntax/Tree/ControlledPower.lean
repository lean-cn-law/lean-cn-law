import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Kernel.Syntax.Tree.Nominal

/-! A controlled action, its legal qualifications and a separately marked
consequence. Authorization is not an observation of performance. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization

variable {E T : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure Consequence (s : Selected db key) where
  private mk ::
  marker : Cursor s
  kind : NKind
  action : Cursor s
  target : Cursor s

structure ControlledPower (s : Selected db key) where
  private mk ::
  subject : Cursor s
  modal : Cursor s
  implementation : Cursor s
  modes : List (Cursor s)
  purpose : Cursor s
  basis : Cursor s
  theme : Cursor s
  consequence : Option (Consequence s)

omit [DecidableEq E] in
private def Cursor.isWord (c : Cursor s) (pos : UD.UPOS) : Bool :=
  c.node.children.isEmpty && c.node.row.grammar.category == .lex pos

omit [DecidableEq E] in
private def complementModes (x : Cursor s) : Except Failure (List (Cursor s)) := do
  let g := x.node.row.grammar
  unless g.dependency == some .xcomp && g.category == .lex .VERB && !g.adjunction do
    throw .wrongSource
  let some parts := x.children | throw .invalidTree
  if let [one] := parts then
    unless one.node.row.grammar.dependency.isNone && !one.node.row.grammar.adjunction &&
      one.isWord .VERB do throw .wrongSource
    return [one]
  let some group := x.coordination | throw .wrongSource
  unless group.modifiers.isEmpty && x.node.row.group == some .any &&
    group.members.all (fun m => m.isWord .VERB) do throw .wrongSource
  return group.members

omit [DecidableEq E] in
private def following (branch parent : Cursor s) : Except Failure (Option (Consequence s)) := do
  let some parts := parent.children | throw .invalidTree
  let [prior,marker,next] := parts | throw .wrongSource
  let g := next.node.row.grammar
  unless prior.id == branch.id && g.dependency == some .conj && !g.adjunction &&
      g.category == .lex .VERB && [none,some UD.DepRel.cc].contains marker.node.row.grammar.dependency &&
      (marker.isWord .ADV || marker.isWord .CCONJ) do throw .wrongSource
  let some (.normativeTrigger (.authorizedExercise kind)) := marker.binding.bind (·.meaning)
    | throw .missingEvidence
  let some [verb,target] := next.children | throw .wrongSource
  unless verb.isWord .VERB && verb.node.row.grammar.dependency.isNone &&
      !verb.node.row.grammar.adjunction && target.node.row.grammar.dependency == some .obj do throw .wrongSource
  return some ⟨marker,kind,verb,target⟩

omit [DecidableEq E] in
private def oblique (c : Cursor s) : Except Failure (Cursor s × Cursor s) := do
  let g := c.node.row.grammar
  unless g.dependency == some .obl && g.category == .lex .ADP && g.adjunction do
    throw .wrongSource
  let some [prep,noun] := c.children | throw .wrongSource
  unless prep.isWord .ADP && prep.node.row.grammar.dependency.isNone &&
    noun.node.row.grammar.dependency == some .obl &&
    noun.node.row.grammar.category == .lex .NOUN do throw .wrongSource
  return (prep,noun)

/-- The grammatical subject is explicitly marked as the theme. Neither
the holder nor the person performing the transaction occurs as an agent
in this clause. Both questions refer to the concrete item, not its domain. -/
structure ThemePermission (s : Selected db key) where
  private mk ::
  theme : Cursor s
  action : Cursor s
  basis : Cursor s
  category : ObjectId
  operation : ObjectId
  law : ObjectId
  provision : ObjectId

def Cursor.themePermission (clause : Cursor s) : Except Failure (ThemePermission s) := do
  unless clause.node.row.grammar.category == .S do throw .wrongSource
  let some parts := clause.children | throw .invalidTree
  let [theme,body] := parts.filter (fun c => !c.isWord .PUNCT) | throw .missingField
  let t := theme.node.row.grammar
  let g := body.node.row.grammar
  unless t.category == .lex .NOUN && t.dependency == some .nsubj && !t.adjunction &&
      (theme.binding.bind (·.meaning)) == some (.participantRole .theme) &&
      g.category == .lex .VERB && g.dependency.isNone && !g.adjunction do throw .wrongSource
  let some [modal,scope,action] := body.children | throw .missingField
  unless modal.node.row.grammar.dependency == some .aux && !modal.node.row.grammar.adjunction &&
      (modal.isWord .AUX || modal.isWord .VERB) && modal.modality == some .permission &&
      action.isWord .VERB && action.node.row.grammar.dependency.isNone &&
      !action.node.row.grammar.adjunction do throw .wrongSource
  let (prep,basis) ← oblique scope
  unless (prep.binding.bind (·.meaning)) == some (.legalBasis .sourceRequired) do
    throw .missingEvidence
  let some law ← basis.nominalModifier .nmod | throw .missingField
  return ⟨theme,action,basis,← (← theme.nominalHead).objectId,← action.objectId,
    ← (← law.nominalHead).objectId,← (← basis.nominalHead).objectId⟩

def ThemePermission.holding (p : ThemePermission s) (event : T) (holder item : ObjectId) :
    FactKey T := ⟨s.record.site,p.theme.id,event,.association holder p.category item⟩

def ThemePermission.authority (p : ThemePermission s) (event : T) (holder item : ObjectId) :
    FactKey T := ⟨s.record.site,p.basis.id,event,.applicability p.law p.provision p.operation holder item⟩

def ThemePermission.status [DecidableEq T] (p : ThemePermission s) (event : T)
    (holder item : ObjectId) (facts : Observations T) : FactStatus :=
  ((p.holding event holder item).read facts).and ((p.authority event holder item).read facts)

omit [DecidableEq E] in
theorem ThemePermission.established_iff [DecidableEq T] (p : ThemePermission s) (event : T)
    (holder item : ObjectId) (facts : Observations T) :
    p.status event holder item facts = .established ↔
      (p.holding event holder item).read facts = .established ∧
      (p.authority event holder item).read facts = .established := by
  simp only [status, FactStatus.and_eq_established_iff]

/- Start at the exercise phrase, not a descendant chosen by spelling.
The same complement and trigger rules apply under a numbered heading. -/
omit [DecidableEq E] in
private def controlled (branch body subject : Cursor s) (heading : Option (Cursor s)) :
    Except Failure (ControlledPower s) := do
  let some parent := branch.parent? | throw .invalidTree
  let mut consequence ← if branch.id == body.id then pure none else following branch body
  unless (body.id == branch.id || parent.id == body.id) &&
      branch.node.row.grammar.category == .lex .VERB &&
      branch.node.row.grammar.dependency.isNone && !branch.node.row.grammar.adjunction do throw .wrongSource
  let some parts := branch.children | throw .invalidTree
  let mut modal := heading
  let mut goal := none
  let mut basis := none
  let mut theme := none
  let mut action := none
  let mut modes := []
  for c in parts do
    let g := c.node.row.grammar
    if c.isWord .PUNCT then continue
    if g.dependency == some .aux && !g.adjunction &&
        (c.isWord .AUX || c.isWord .VERB) then
      if modal.isSome then throw .conflict
      modal := some c
    else if g.dependency == some .obl && g.category == .lex .ADP && g.adjunction then
      let (prep,noun) ← oblique c
      match prep.binding.bind (·.meaning) with
      | some (.participantRole .goal) =>
        if goal.isSome then throw .conflict
        goal := some noun
      | some (.participantRole .theme) =>
        if theme.isSome then throw .conflict
        theme := some noun
      | some (.legalBasis .sourceRequired) =>
        if basis.isSome then throw .conflict
        basis := some noun
      | _ => throw .missingEvidence
    else if g.category == .lex .VERB && g.dependency.isNone && !g.adjunction then
      if action.isSome then throw .conflict
      let some [verb,x] := c.children | throw .wrongSource
      unless verb.isWord .VERB && !verb.node.row.grammar.adjunction &&
          verb.node.row.grammar.dependency.isNone do throw .wrongSource
      action := some verb
      if x.node.row.grammar.dependency == some .xcomp then
        modes ← complementModes x
      else
        unless x.node.row.grammar.category == .lex .VERB &&
          x.node.row.grammar.dependency.isNone && !x.node.row.grammar.adjunction do throw .wrongSource
        if consequence.isSome then throw .conflict
        let some (first :: _) := x.children | throw .wrongSource
        consequence ← following first x
        modes ← complementModes first
    else throw .wrongSource
  let (some m,some a,some p,some b,some t) := (modal,action,goal,basis,theme)
    | throw .missingField
  unless m.modality == some .power || m.modality == some .permission do throw .wrongSource
  return ⟨subject,m,a,modes,p,b,t,consequence⟩

omit [DecidableEq E] in
def Cursor.controlledPower (branch : Cursor s) : Except Failure (ControlledPower s) := do
  let some parent := branch.parent? | throw .invalidTree
  let body := if parent.node.row.grammar.category == .S then branch else parent
  let some clause := body.parent? | throw .invalidTree
  unless clause.node.row.grammar.category == .S && !body.node.row.grammar.adjunction &&
    body.node.row.grammar.dependency.isNone && body.node.row.grammar.category == .lex .VERB do
    throw .wrongSource
  let some parts := clause.children | throw .invalidTree
  let [subject] := parts.filter (·.node.row.grammar.dependency == some .nsubj) | throw .missingField
  unless parts.all (fun c => c.id == subject.id || c.id == body.id ||
    c.isWord .PUNCT) do throw .wrongSource
  controlled branch body subject none

omit [DecidableEq E] in
def PowerItem.controlledPower (power : PowerItem s) (branch : Cursor s) :
    Except Failure (ControlledPower s) := do
  let some subject := power.subject | throw .missingEvidence
  let some parts := power.item.children | throw .invalidTree
  let [body] := parts.filter (fun c => !c.isWord .PUNCT &&
    !c.isWord .NUM) | throw .wrongSource
  controlled branch body subject (some power.modality)

/-- A factual question cannot be transferred to another controller, object,
owner, event or selected mode. The site and occurrence remain in FactKey. -/
structure ExerciseInstance (T : Type) where
  event : T
  actor : ObjectId
  item : ObjectId
  owner : Option ObjectId
  mode : ObjectId
  deriving DecidableEq

structure ExerciseDemand (T : Type) where
  private mk ::
  stipulatedActor : ObjectId
  scope : FactKey (ExerciseInstance T)
  purpose : FactKey (ExerciseInstance T)
  qualifications : List (FactKey (ExerciseInstance T))
  authority : FactKey (ExerciseInstance T)
  allowed : FactKey (ExerciseInstance T)
  performed : FactKey (ExerciseInstance T)
  fulfillment : Option (FactKey (ExerciseInstance T))

structure ExerciseResult where
  authorized : FactStatus
  exercised : FactStatus
  due : Option FactStatus
  fulfilled : Option FactStatus
  deriving DecidableEq

def ExerciseDemand.evaluate [DecidableEq T] (d : ExerciseDemand T)
    (facts : Observations (ExerciseInstance T)) : ExerciseResult :=
  let required := d.scope :: d.purpose :: d.authority :: d.allowed :: d.qualifications
  let actor := FactStatus.ofBool (d.scope.instanceId.actor == d.stipulatedActor)
  let authorized := actor.and (FactStatus.all (required.map (·.read facts)))
  let exercised := authorized.and (d.performed.read facts)
  ⟨authorized, exercised, d.fulfillment.map fun _ => exercised,
    d.fulfillment.map fun k => k.read facts⟩

theorem ExerciseDemand.exercised_iff [DecidableEq T] (d : ExerciseDemand T)
    (facts : Observations (ExerciseInstance T)) :
    (d.evaluate facts).exercised = .established ↔
      (d.evaluate facts).authorized = .established ∧ d.performed.read facts = .established := by
  exact FactStatus.and_eq_established_iff _ _

/-- Ask about one actual method. Missing performance evidence remains
unknown even when every legal prerequisite is established. -/
def ControlledPower.demands (p : ControlledPower s) (observedCase : ExerciseInstance T) :
    Except Failure (ExerciseDemand T) := do
  let keyAt := fun (node : Cursor s) (role : FactRole) =>
    (⟨s.record.site,node.id,observedCase,role⟩ : FactKey (ExerciseInstance T))
  let actor ← (← p.subject.nominalHead).objectId
  let [mode] := p.modes.filter (fun c => c.objectId.toOption == some observedCase.mode)
    | throw .wrongSource
  let some purpose ← p.purpose.nominalModifier .nmod | throw .missingField
  let some qualifier ← purpose.nominalModifier .amod | throw .missingField
  let some law ← p.basis.nominalModifier .nmod | throw .missingField
  let head ← p.theme.nominalHead
  let category ← head.objectId
  let mut required := [keyAt head (.association observedCase.actor category observedCase.item)]
  if let some owner ← p.theme.nominalModifier .nmod then
    let some person := observedCase.owner | throw .missingEvidence
    let identity ← (← owner.nominalHead).objectId
    required := keyAt owner (.association person identity observedCase.item) :: required
  if let some kind ← p.theme.nominalModifier .amod then
    let some person := observedCase.owner | throw .missingEvidence
    required := keyAt kind (.association person (← kind.objectId) observedCase.item) :: required
  let fulfillment ← match p.consequence with
    | none => pure none
    | some c => pure (some (keyAt c.action (.relation observedCase.actor (← c.action.objectId)
        (← (← c.target.nominalHead).objectId))))
  return {
    stipulatedActor := actor
    scope := keyAt p.subject (.association observedCase.actor actor observedCase.item)
    purpose := keyAt p.purpose (.relation (← (← purpose.nominalHead).objectId)
      (← qualifier.objectId) (← (← p.purpose.nominalHead).objectId))
    qualifications := required.reverse
    authority := keyAt p.basis (.relation (← law.objectId)
      (← (← p.basis.nominalHead).objectId) observedCase.mode)
    allowed := keyAt mode (.relation observedCase.actor observedCase.mode observedCase.item)
    performed := keyAt p.implementation (.relation observedCase.actor observedCase.mode observedCase.item)
    fulfillment }

end CnLaw.Syntax.Static
