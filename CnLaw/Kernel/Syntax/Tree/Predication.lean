import CnLaw.Kernel.Syntax.Tree.Nominal

/-! Bind a transitive predicate at its actual position. Coordination can
share an argument without transferring another conjunct's modal operator. -/
namespace CnLaw.Syntax.Static

variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure Predication (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Cursor s
  object : Cursor s
  modal : Option (Cursor s)

def Predication.modality (p : Predication s) : Option NKind :=
  p.modal.bind Cursor.modality

/-- Start at the named verbal leaf. Stop at the first clause. A local
object overrides an inherited one. An attachment or subordinate event
cannot borrow its host's participants. Multiple modal scopes require
a separate interpretation and are not silently collapsed. -/
def Cursor.predication (verb : Cursor s) : Except Failure (Predication s) := do
  unless verb.node.children.isEmpty do throw .wrongSource
  let mut current := verb
  let mut object : Option (Cursor s) := none
  let mut modal : Option (Cursor s) := none
  for _ in [verb.id:s.record.tree.index.nodes.size] do
    let g := current.node.row.grammar
    unless g.category == .lex .VERB && g.attachment == .projection &&
        [none,some UD.DepRel.conj].contains g.dependency do throw .wrongSource
    let some parent := current.parent? | throw .invalidTree
    let some parts := parent.children | throw .invalidTree
    if parent.node.row.grammar.category == .S then
      let [subject] := parts.filter (·.node.row.grammar.dependency == some .nsubj)
        | throw .missingField
      let some target := object | throw .missingField
      return ⟨verb,subject,target,modal⟩
    if parts.any (·.node.row.grammar.dependency == some .nsubj) then throw .wrongSource
    match parts.filter (·.node.row.grammar.dependency == some .obj) with
    | [] => pure ()
    | [target] => if object.isNone then object := some target
    | _ => throw .conflict
    for part in parts do
      let label := part.node.row.grammar
      if label.category == .lex .AUX && part.modality.isSome then
        if modal.isSome then throw .conflict
        modal := some part
    current := parent
  throw .invalidTree

end CnLaw.Syntax.Static
