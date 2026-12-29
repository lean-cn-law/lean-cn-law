import CnLaw.Kernel.Syntax.Source.Lineage
import CnLaw.Kernel.Syntax.Tree.Competition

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
      | .alternatives _ | .inherited _ => discard <| c.readingAnchor
      | .parent _ | .term _ | .temporalConcept _ | .termAtType _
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

private structure Endpoint where
  address : ArticleId × Lean.Name
  inserted : Bool
  program : Program Label Bindings

private def Article.endpoints (a : Article E Label Bindings) (archive : Registry E)
    (edition : E) : Except Failure (List Endpoint) := do
  let some i := a.domain.ordinal? edition | throw .missingEvidence
  let some ref := archive.reference edition | throw .missingEvidence
  unless ref.instrument == a.instrument do throw .wrongSource
  let entries ← a.entries fun key e => (archive.reference e).bind (archive.corpus key)
  let mut points := []
  for (sentence, entry) in a.sentences.zip entries do
    if a.scope.contains i && sentence.scope.contains i then
      let selected ← select archive entry.identity (.unique edition ref)
      let site ← entry.declared edition
      let tree ← (← entry.plan.get).treeAt edition
      unless validate selected site tree.rows do throw .wrongSource
      points := ⟨(site.position.article,sentence.owner), sentence.inserted && sentence.scope.first == i,
        tree.rows⟩ :: points
    else if (archive.corpus entry.identity ref).isSome then throw .wrongSource
  return points

/-- An omitted transition requires the same article, sentence, tokens,
dependencies and semantic bindings. Revisions require explicit events. -/
def Article.checkTransition (a : Article E Label Bindings) (archive : Registry E)
    (prior next : E) (events : List (Lineage (ArticleId × Lean.Name))) : Bool := Id.run do
  if archive.reference prior == archive.reference next then return false
  let .ok old := a.endpoints archive prior | return false
  let .ok current := a.endpoints archive next | return false
  let added := (current.filter (·.inserted)).map (·.address)
  return Lineage.complete (old.map (·.address)) (current.map (·.address)) added events fun x y =>
    old.any fun left => left.address == x && current.any fun right =>
      right.address == y && decide (left.program = right.program)

end CnLaw.Syntax.Static
