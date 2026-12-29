import CnLaw.Kernel.Syntax.Tree.Collective
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Kernel.Normative.EffectVerification

/-! A simple enumerated competence can justify a later act only in
its own effective window. Evidence of procedure remains independent. -/
namespace CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization CnLaw.Authorization CnLaw.LawSource
variable {E : Type} [DecidableEq E] {db : Registry E}
  {key other : ProvisionId} {s : Selected db key}

structure Grant (s : Selected db key) where
  private mk ::
  item : PowerItem s
  exercise : Exercise s
  actor : ObjectId
  action : ObjectId
  target : ObjectId

/-- Resolve exactly one direct action on a single, unqualified object.
A conditioned grant needs its own conditions and cannot be consumed here. -/
def Cursor.simpleGrant (list : Cursor s) (action target : ObjectId) :
    Except Failure (Grant s) := do
  let some items := list.children | throw .invalidTree
  let locations ← s.locations
  let mut found := none
  for item in items do
    let some address := item.node.row.grammar.address | throw .wrongSource
    let some located := locations.cursor? address | throw .wrongSource
    unless located.id == item.id do throw .wrongSource
    for i in [item.node.start:item.id] do
      let some c := Cursor.at? s i | throw .invalidTree
      unless c.node.row.grammar.category == .lex .VERB && c.node.children.isEmpty &&
          c.identity == some action do continue
      let [name] := c.node.row.names | throw .conflict
      let power ← list.powerItem address
      let x ← power.action name
      unless x.action.id == i && x.conditions.isEmpty && x.qualifications.isEmpty &&
          x.prohibitions.isEmpty do throw .wrongSource
      let [arg] := x.arguments | throw .conflict
      unless arg.node.row.grammar.dependency == some .obj && arg.node.children.isEmpty do
        throw .wrongSource
      if (← arg.objectId) != target then continue
      let some subject := power.subject | throw .missingEvidence
      let actor ← subject.objectId
      if found.isSome then throw .conflict
      found := some (⟨power,x,actor,action,target⟩ : Grant s)
  let some grant := found | throw .missingEvidence
  return grant

def Selected.active (selected : Selected db key) (choice : Edition.WindowLookup E) : Bool :=
  match choice with
  | .unique edition ref => decide (selected.edition = edition) && selected.ref == ref
  | _ => false

/-- The origin and the direct competence must belong to the same authority
and edition. The caller supplies a clock lookup (e.g. selectionAtLegalDay
or selectionAtObservation), never a presumed current edition. -/
def Grant.directPowerAt {Instant Matter : Type} {origin : Selected db other}
    (grant : Grant s) (order holder : Cursor origin)
    (lookup : Instant → Edition.WindowLookup E) (now : Instant)
    (withinScope : Instant → Matter → FactStatus) :
    Except Failure (Chain Instant ObjectId ObjectId ObjectId Matter) := do
  let active := fun t => s.active (lookup t) && origin.active (lookup t)
  unless active now do throw .outside
  let basis : Origin ObjectId ObjectId := ⟨← order.objectId,← holder.objectId,origin.record.site.source⟩
  let permits := fun t request => if active t then withinScope t request else .undetermined
  let reading : Interpretation.Reading SourceText :=
    { source := s.record.site.source
      methods := [.literal]
      conclusion := "选定列举项明确规定该主体的行为及直接对象。"
      scopeNote := "只核直接职权，适用范围、个案凭证及程序另核。" }
  return ⟨basis, ⟨reading, grant.actor, permits⟩, []⟩

/-- An event tied to a collective rule uses the action and participant
from that rule. Credential, matter and tally must all independently hold. -/
def Collective.authorizedAt {Instant Role EventId : Type} (rule : Collective s)
    (chain : Chain Instant ObjectId ObjectId ObjectId ObjectId) (order : ObjectId)
    (lookup : Instant → Edition.WindowLookup E)
    (applicable : SourceText → Instant → FactStatus) (role : Role)
    (credential : Objects.Occurrence Instant Role ObjectId EventId ObjectId → Instant → ObjectId → FactStatus)
    (event : Objects.Occurrence Instant Role ObjectId EventId ObjectId) (now : Instant)
    (matter target : ObjectId) (evidence : DecisionEvidence) : Option FactStatus := do
  guard (s.active (lookup now))
  let verified := EffectVerification.authorized chain order applicable role rule.action
    credential event now matter
  let some actor := event.participants role | return .undetermined
  return verified.and (rule.evaluate matter (some actor) event.action target evidence)

end CnLaw.Syntax.Static
