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
  let labels := children.map fun node =>
    let g := node.node.row.grammar
    let label : PhraseStructure.Tree.Label Label Unit := match node.node.row.shape with
      | .token _ => .terminal g ()
      | .branch _ => .phrase g g.attachment
    (label, g.category == .lex .VERB)
  let layout ← CoordinationLayout.fromLabels? (fun g : Label => some g.category)
    Label.dependency Label.distribution labels
  guard layout.shared.isEmpty
  layout.members.mapM (children[·]?)

private def oblique (phrase : Cursor s) : Option (ArgumentStructure.ThetaRole × Cursor s) := do
  let g := phrase.node.row.grammar
  guard (g.category == .lex .ADP && g.attachment == .adjunction && g.dependency == some .obl)
  let [adp,noun] ← phrase.children | none
  guard (noun.node.row.grammar.dependency == some .obl)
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

end CnLaw.Syntax.Static
