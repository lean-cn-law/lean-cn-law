import CnLaw.Kernel.Syntax.Tree.Static

/-! Exhaustive checks for a supplied article. Point selection never calls
this module. The roster of interpretations is data, not a legal proof. -/
namespace CnLaw.Syntax.Static

variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}

/-- Check local bindings and same-instrument term citations. External
citations need their own destination and window via resolveIn. -/
def Selected.auditLocal (s : Selected db key) : Except Failure Unit := do
  for i in [:s.record.tree.index.nodes.size] do
    let some c := Cursor.at? s i | throw .invalidTree
    let label := c.node.row.grammar
    for reading in label.readings do
      let _ ← c.referents reading.key
    for link in label.references do
      match link with
      | .exported name => discard <| c.resolve name
      | .descendant name _ => discard <| c.descendant name
      | .alias .. => discard <| c.bound
      | .alternatives roster => unless roster.valid do throw .conflict
      | .parent _ | .inherited _ | .term _ | .temporalConcept _ | .termAtType _
      | .quantifiedObjects _ => pure ()

/-- Compare every edition against a separately registered archive.
An inactive sentence must have neither an entry nor a corpus witness.
A missing address inside its lifetime is not evidence of repeal. -/
def Article.auditHistory (a : Article E Label Bindings) (archive : Registry E) :
    Except Failure Unit := do
  let pin := fun key e => (archive.reference e).bind (archive.corpus key)
  let entries ← a.entries pin
  for (sentence, entry) in a.sentences.zip entries do
    let plan ← entry.plan.get
    for (edition, i) in a.domain.editions.zipIdx do
      unless a.domain.ordinal? edition == some i do throw .conflict
      let some ref := archive.reference edition | throw .missingEvidence
      let id := entry.identity
      if a.scope.contains i && sentence.scope.contains i then
        let site ← entry.declared edition
        let tree ← plan.treeAt edition
        let selected ← select archive id (.unique edition ref)
        unless validate selected site tree.rows do throw .wrongSource
        selected.auditLocal
      else
        if (archive.corpus id ref).isSome then throw .wrongSource
        let .error .absent := archive.record id edition | throw .wrongSource

end CnLaw.Syntax.Static
