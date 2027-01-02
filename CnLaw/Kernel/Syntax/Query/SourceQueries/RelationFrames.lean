import CnLaw.Kernel.Syntax.Query.ConditionCompiler

/-! Structural source relation frames and their legal validity. -/
namespace CnLaw.Syntax

open CnLaw.Organization
open Objects (ObjectId)

/-- A semantic slot retains its actual source occurrence and typed identity;
neither spelling, declaration name nor the order of the roles is semantic. -/
structure SourceRelationBinding where
  binding : SourceBinding ObjectId
  slot : SourceRelationSlot
  deriving BEq

def SourceRelationBinding.source (role : SourceRelationBinding) : GornAddress :=
  role.binding.source

def SourceRelationBinding.declaration (role : SourceRelationBinding) : Lean.Name :=
  role.binding.declaration

def SourceRelationBinding.identity (role : SourceRelationBinding) : ObjectId :=
  role.binding.value

structure SourceRelationFrame where
  relation : SourceRelationBinding
  participants : List SourceRelationBinding
  attributes : List SourceRelationBinding
  deriving BEq

/-- Select one relation in the actual constituent. Multiple identity
markers are ambiguous, duplicate named roles or attributes are rejected,
and an untyped marked node cannot fabricate an object. -/
def ClauseTree.relationFrameAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option SourceRelationFrame := do
  let some part := tree.subtreeAt path | none
  let mut bindings : List SourceRelationBinding := []
  for (relative, _, label) in sourceOccurrences part do
    if let some slot := label.cat.relationSlot then
      let some binding := (sourceBindingOf (path * relative) label).bind SourceBinding.object? | none
      guard (!(bindings.any (·.slot == slot)))
      bindings := bindings ++ [⟨binding, slot⟩]
  let [relation] := bindings.filter (·.slot == .identity) | none
  let participants := bindings.filter fun b => match b.slot with
    | .participant _ => true
    | _ => false
  guard !participants.isEmpty
  let attributes := bindings.filter fun b => match b.slot with
    | .attribute _ => true
    | _ => false
  return ⟨relation, participants, attributes⟩

/-- The source occurrence and interpretation produce the same temporal
relation representation as all other claims. No author repeats the
participants, attribute values or their source positions. -/
def SourceRelationFrame.interpretedDuring (frame : SourceRelationFrame)
    (reading : CnLaw.LegalModel.ConceptReading)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (Instant : Type) (clock : CnLaw.TemporalValidity.EditionClock Instant) :
    CnLaw.Objects.TemporalObjectRelation Instant ObjectId (Option ObjectId)
      ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
  CnLaw.Objects.TemporalObjectRelation.interpretedDuring clock window reading
    frame.relation.identity
    (frame.participants.filterMap fun b => match b.slot with
      | .participant role => some (role, b.identity)
      | _ => none)
    (frame.attributes.filterMap fun b => match b.slot with
      | .attribute key => some (key, b.identity)
      | _ => none)

/-- A fixed source declaration can certify the whole relation frame once;
a dynamic or amended source must independently resolve its own frame. -/
def ClauseTree.temporalRelation (tree : ClauseTree Component)
    (reading : CnLaw.LegalModel.ConceptReading)
    (window : CnLaw.TemporalValidity.ProvisionWindow)
    (valid : tree.matchesReading reading = true ∧ (tree.relationFrameAt? ⟨[]⟩).isSome = true) :
    (Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
      CnLaw.Objects.TemporalObjectRelation Instant ObjectId (Option ObjectId)
        ObjectId ObjectId ObjectId CnLaw.LawSource.SourceText :=
  (tree.relationFrameAt? ⟨[]⟩).get valid.2 |>.interpretedDuring reading window

end CnLaw.Syntax
