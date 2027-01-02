import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Kernel.Syntax.Source.Lineage
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Reference.Competition.Selected
import CnLaw.Kernel.Syntax.Tree.Quantity

/-! Exhaustive checks for a supplied article. Point selection never calls
this module. The roster of interpretations is data, not a legal proof. -/
namespace CnLaw.Syntax.Static

variable {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId}

/-- A bare field is scoped to this sentence. A qualified field keeps its
written owner. No reuse of an identically named neighbour is implicit. -/
private def Selected.fieldName (s : Selected db key) (name : Lean.Name) : Except Failure Lean.Name := do
  if name.isAnonymous then throw .missingField
  if !name.getPrefix.isAnonymous then return name
  let some root := s.record.tree.index.nodes.back? | throw .invalidTree
  let some owner := root.row.names.head? | throw .missingField
  return owner ++ name

/-- A temporal concept is supplied by this occurrence or by its explicit
term citation. Even a second occurrence with the same value is insufficient. -/
def Cursor.conceptIdentity {s : Selected db key} (c : Cursor s) :
    Except Failure Objects.ObjectId := do
  let refs := c.node.row.grammar.references
  let [written] := refs.filterMap (fun link => match link with
    | .temporalConcept name => some name | _ => none) | throw .missingField
  let exports := refs.filterMap fun link => match link with
    | .exported name => some name | _ => none
  match exports with
  | [] =>
    let hit ← query s (← s.fieldName written)
    unless hit.id == c.id do throw .wrongSource
    let some id := hit.cursor.identity | throw .missingEvidence
    return id
  | [name] =>
    let citation ← c.resolve name
    let hit ← query citation.target (← citation.target.fieldName written)
    unless hit.id == citation.origin.id do throw .wrongSource
    let some id := hit.cursor.identity | throw .missingEvidence
    return id
  | _ => throw .conflict

/-- Resolve the named model on the selected tree, without applying a
per-clause function or reading the model from a different edition. -/
def Cursor.typedTarget {s : Selected db key} (c : Cursor s) : Except Failure (Cursor s) := do
  let [name] := c.node.row.grammar.references.filterMap (fun link => match link with
    | .termAtType name => some name | _ => none) | throw .missingField
  let some root := s.record.tree.index.nodes.back? | throw .invalidTree
  if root.row.names.head? == some name then
    let localName ← s.fieldName name
    if localName != name && s.record.tree.index.named.contains localName then throw .conflict
    return (← query s name).cursor
  return (← query s (← s.fieldName name)).cursor

/-- A use of another sentence's definition never supplies a source
position. A local use must select its own active occurrence. -/
inductive TermTarget (s : Selected db key) where
  | occurrence (cursor : Cursor s)
  | definition (binding : SourcePayloadBinding)

def Cursor.termTarget {s : Selected db key} (c : Cursor s) : Except Failure (TermTarget s) := do
  let [name] := c.node.row.grammar.references.filterMap (fun link => match link with
    | .term name => some name | _ => none) | throw .missingField
  let target ← s.fieldName name
  let some root := s.record.tree.index.nodes.back? | throw .invalidTree
  let some owner := root.row.names.head? | throw .missingField
  if owner.isPrefixOf target then return .occurrence (← query s target).cursor
  let [binding] ← db.model key s.edition target | throw .conflict
  return .definition binding

/-- Check local bindings and same-instrument term citations. External
citations need their own destination and window via resolveIn. -/
def Selected.auditLocal (s : Selected db key) : Except Failure Unit := do
  if s.record.tree.index.nodes.any (·.row.grammar.address.isSome) then
    discard <| s.locations
  let mut checkedAttachments := false
  for i in [:s.record.tree.index.nodes.size] do
    let some c := Cursor.at? s i | throw .invalidTree
    let label := c.node.row.grammar
    if !label.details.argumentSources.isEmpty then c.auditArgumentSource
    match label.details.deadlineSource with
    | none => pure ()
    | some (.specifiedBy _) => discard <| c.specifiedDeadline
    | some (.expiredFrom _) => c.auditExpirySource
    if !checkedAttachments && !label.details.syntaxCandidates.isEmpty then
      discard <| s.attachments
      checkedAttachments := true
    for (name,_) in label.segments do
      let term ← s.term name
      unless term.origin.id == i && !term.segments.isEmpty do throw .wrongSource
    for reading in label.readings do
      let _ ← c.referents reading.key
    for link in label.references do
      match link with
      | .exported name => discard <| c.resolve name
      | .descendant name _ => discard <| c.descendant name
      | .alias name .. =>
        unless c.node.row.names.contains name do throw .wrongSource
        let [_] ← db.model key s.edition name | throw .conflict
      | .alternatives _ | .inherited _ =>
        let (anchor,declared) ← c.selectedReadingDeclaration
        if let .eventDeadline _ := declared then discard <| anchor.deadlinePeriodSource
      | .temporalConcept _ => discard <| c.conceptIdentity
      | .termAtType _ => discard <| c.typedTarget
      | .quantifiedObjects name =>
        let hit ← query s (← s.fieldName name)
        unless hit.id == i do throw .wrongSource
        let some binding := hit.cursor.binding | throw .missingEvidence
        unless (binding.meaning.bind (·.quantifier?)).isSome do throw .missingEvidence
      | .parent levels =>
        -- Every non-root row has one parent in a certified postorder tree.
        unless i + 1 < s.record.tree.index.nodes.size do throw .missingField
        if levels != 0 then
          let mut remaining := levels + 1
          for j in [i+1:s.record.tree.index.nodes.size] do
            if let some node := s.record.tree.index.nodes[j]? then
              if node.start <= i then
                remaining := remaining - 1
                if remaining == 0 then break
          unless remaining == 0 do throw .missingField
      | .term _ => discard <| c.termTarget

/-- Compare every edition against a separately registered archive.
An inactive sentence must have neither an entry nor a corpus witness.
A missing address inside its lifetime is not evidence of repeal. -/
def Article.auditHistory (a : Article E Label Bindings) (archive : Registry E)
    (checkSource : ∀ {key : ProvisionId}, Selected archive key → Except Failure Unit := fun _ => pure ()) :
    Except Failure Unit := do
  let pin := fun key e => (archive.reference e).bind (archive.corpus key)
  let entries ← a.entries pin
  for entry in entries do
    let plan ← entry.plan.get
    for (edition, i) in a.domain.editions.zipIdx do
      unless a.domain.ordinal? edition == some i do throw .conflict
      let some ref := archive.reference edition | throw .missingEvidence
      let id := entry.identity
      match entry.declared edition with
      | .ok site =>
        let tree ← plan.treeAt edition
        let selected ← select archive id (.unique edition ref)
        unless validate selected site tree.rows do throw .wrongSource
        selected.auditLocal
        checkSource selected
      | .error .absent =>
        if (archive.corpus id ref).isSome then throw .wrongSource
        let .error .absent := archive.record id edition | throw .wrongSource
      | .error issue => throw issue

/-- Verify an explicitly selected set of compiled source owners against the
independent corpus. Each represented physical document is complete; callers
requiring the entire instrument also check the independent document inventory.
No source trees are reconstructed for other editions during selection. -/
def Corpus.auditRegistered (archive : Corpus.CorpusData E)
    (reference : E → Option Edition.Reference) (articles : List (Article E Label Bindings)) :
    Except Failure Unit := do
  let db ← Corpus.registryFor archive reference articles
  for e in archive.editions do
    unless Corpus.coversRegistered archive articles e do throw .wrongSource
  for article in articles do
    article.auditHistory db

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
  for entry in entries do
    match entry.declared edition with
    | .ok site =>
      let [sentence] := (a.activeSentences i).filter (fun s => a.key s.owner == entry.identity) | throw .conflict
      let selected ← select archive entry.identity (.unique edition ref)
      let tree ← (← entry.plan.get).treeAt edition
      unless validate selected site tree.rows do throw .wrongSource
      points := ⟨(site.position.article,sentence.owner), sentence.inserted && sentence.scope.first == i,
        tree.rows⟩ :: points
    | .error .absent =>
      if (archive.corpus entry.identity ref).isSome then throw .wrongSource
    | .error issue => throw issue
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
