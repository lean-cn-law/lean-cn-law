import CnLaw.Syntax.Article
import Linglib.Core.Data.RoseTree.ReplaceAt

/-! AI: Explicit continuity of a checked syntax fragment between retained source editions.
Textual/grammatical continuity is not a proof that an interpretation survives. -/
namespace CnLaw.Syntax

/-- AI: Full ordered shape, including dependency labels, anchors and phrase boundaries. -/
inductive ShapeMark where
  | dependency (relation : UD.DepRel)
  | enter (kind : PhraseKind)
  | leave
  | terminal (text : String) (slot : Option Lean.Name)
  | trace (index : Nat)
  | bind (index : Nat)
  deriving DecidableEq

def Tree.shape (tree : Tree) : List ShapeMark :=
  tree.fold fun label children =>
    (label.cat.dependency.toList.map ShapeMark.dependency) ++ match label with
    | .terminal category text => [.terminal text category.slot]
    | .phrase category _ =>
      .enter (category.kind.getD .sentence) :: (children.flatten ++ [.leave])
    | .trace index _ => [.trace index]
    | .bind index _ => .bind index :: (children.flatten ++ [.leave])

/-- AI: A zero-based child path within one checked quotation. -/
abbrev ChildPath := List Nat

structure SyntaxFrame where
  role : PhraseKind
  parentDependency : Option UD.DepRel
  child : Nat
  previous : List (List ShapeMark)
  next : List (List ShapeMark)
  deriving DecidableEq

structure Location where
  fragment : Tree
  offset : Nat
  parents : List SyntaxFrame

/-- AI: Compute the quotation offset and sibling context at the supplied path. -/
def Tree.locate? (tree : Tree) : ChildPath → Option Location
  | [] => some ⟨tree, 0, []⟩
  | child :: path => do
    let RoseTree.node (.phrase category _) siblings := tree | none
    let some role := category.kind | none
    let branch ← siblings[child]?
    let found ← Tree.locate? branch path
    let before := siblings.take child
    let after := siblings.drop (child + 1)
    let earlier := before.foldl (fun total sibling =>
      total + (String.join (Tree.tokens sibling)).length) 0
    return ⟨found.fragment, earlier + found.offset,
      ⟨role, category.dependency, child, before.map Tree.shape, after.map Tree.shape⟩ :: found.parents⟩

/-- AI: Linglib performs the structural substitution. Review annotations on
ancestors of the revised constituent are cleared, as they describe the prior text. -/
def Tree.replaceAt? (tree : Tree) (replacement : Tree) (path : ChildPath) : Option Tree := do
  let _ ← Tree.locate? tree path
  let substituted := RoseTree.replaceAt tree ⟨path⟩ replacement
  path.inits.dropLast.foldlM (fun (current : Tree) ancestorPath => do
    let address : GornAddress := ⟨ancestorPath⟩
    let RoseTree.node (.phrase category kind) children ← current[address]? | none
    let refreshed : Tree := PhraseStructure.Tree.phrase { category with review := none } kind children
    return RoseTree.replaceAt current address refreshed) substituted

private def sameLocation (before after : CnLaw.LawSource.Provision) : Bool :=
  before.law == after.law && before.article == after.article && before.paragraph == after.paragraph

/-- AI: Rebuild only the chosen branch and bind the entire resulting tree to the next edition's
exact quotation. This does not carry over any interpretation or previous proof. -/
def ReadingTree.replaceForEdition? (before : ReadingTree) (changed : ChildPath) (replacement : Tree)
    (nextReading : CnLaw.LegalModel.ConceptReading) : Option ReadingTree := do
  unless sameLocation before.reading.source.provision nextReading.source.provision &&
      before.reading.source.provision.edition != nextReading.source.provision.edition do none
  let nextTree ← before.tree.replaceAt? replacement changed
  ReadingTree.bind? nextTree nextReading

structure SubtreeTransition where
  priorSource : CnLaw.LawSource.SourceText
  nextSource : CnLaw.LawSource.SourceText
  priorSpan : Nat × Nat
  nextSpan : Nat × Nat
  sameWording : Bool
  sameShape : Bool
  pathChanged : Bool
  contextChanged : Bool

private def comparedFragments? (before after : ReadingTree) (fromPath toPath : ChildPath) :
    Option SubtreeTransition := do
  let oldSource := before.reading.source
  let newSource := after.reading.source
  unless oldSource.provision.law == newSource.provision.law &&
      oldSource.provision.edition != newSource.provision.edition do none
  let a ← before.tree.locate? fromPath
  let b ← after.tree.locate? toPath
  let aText := String.join a.fragment.tokens
  let bText := String.join b.fragment.tokens
  return ⟨oldSource, newSource, (a.offset, a.offset + aText.length),
    (b.offset, b.offset + bText.length), aText == bText, a.fragment.shape == b.fragment.shape,
    fromPath != toPath, a.parents != b.parents⟩

/-- Without a shared clause identity two bare trees must retain their address. -/
def ReadingTree.compareFragment? (before after : ReadingTree) (fromPath toPath : ChildPath) :
    Option SubtreeTransition := do
  guard (sameLocation before.reading.source.provision after.reading.source.provision)
  comparedFragments? before after fromPath toPath

/-- AI: Clause-level provenance alongside the fragment transition. Reviewers can see
that an identical subtree may be exposed under a different set of edition-bound readings. -/
structure ArticleFragmentTransition where
  syntaxChange : SubtreeTransition
  priorReadingIds : List String
  nextReadingIds : List String

/-- AI: Use the common authored clause key, never a textual search or list position, to
align clauses across versions. Paths within an edited clause must be supplied explicitly. -/
def Article.compareFragmentAcross? (article : Article Edition) (key : Lean.Name)
    (before after : Edition) (fromPath toPath : ChildPath) : Option ArticleFragmentTransition := do
  let [prior] := (article before).filter (·.key == key) | none
  let [next] := (article after).filter (·.key == key) | none
  let change ← comparedFragments? prior.tree next.tree fromPath toPath
  return ⟨change, prior.subreadings.map (·.2.id), next.subreadings.map (·.2.id)⟩

/-- AI: Guard each replacement by the old subtree's full shape, not just its position.
Several edits from one legal event use paths into the same preceding tree. -/
structure SubtreeEdit where
  path : ChildPath
  expected : List ShapeMark
  replacement : Tree

private def pathPrefix : ChildPath → ChildPath → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: aa, b :: bb => a == b && pathPrefix aa bb

private def disjointEdits : List SubtreeEdit → Bool
  | [] => true
  | first :: later =>
    later.all (fun edit =>
      !pathPrefix first.path edit.path && !pathPrefix edit.path first.path) &&
      disjointEdits later

/-- AI: Rebuild only branches with edits. Stale or overlapping paths fail, and the
final tree must reproduce the exact quotation of the target edition. -/
def ReadingTree.applyEdits? (before : ReadingTree) (edits : List SubtreeEdit)
    (nextReading : CnLaw.LegalModel.ConceptReading) : Option ReadingTree := do
  unless sameLocation before.reading.source.provision nextReading.source.provision &&
      before.reading.source.provision.edition != nextReading.source.provision.edition &&
      disjointEdits edits do none
  let nextTree ← edits.foldlM (fun tree edit => do
    let old ← tree.locate? edit.path
    unless old.fragment.shape == edit.expected do none
    tree.replaceAt? edit.replacement edit.path) before.tree
  ReadingTree.bind? nextTree nextReading

/-- AI: One effective event for an affected sentence, with the expected predecessor
and the new source reading. Unaffected sentences need not store a row. -/
structure SentenceAmendment (Instant : Type) where
  id : String
  authority : CnLaw.LawSource.SourceText
  effective : Instant
  predecessor : CnLaw.LawSource.SourceText
  edits : List SubtreeEdit
  result : CnLaw.LegalModel.ConceptReading

/-- AI: Replay a single sentence's effective changes in recorded order. Equal instants
preserve that explicit order; a missing predecessor is an error, not a fallback.
This internal step does not establish that the recorded history is complete. -/
private def ReadingTree.replayThrough? [LE Instant] [DecidableLE Instant]
    (initial : ReadingTree) (events : List (SentenceAmendment Instant)) (when_ : Instant) :
    Option ReadingTree := do
  let mut prior : Option Instant := none
  let mut current := initial
  for event in events do
    if let some t := prior then
      unless t ≤ event.effective do none
    prior := some event.effective
    if event.effective ≤ when_ then
      unless event.id != "" && event.authority.quotation != "" &&
          current.reading.source == event.predecessor do none
      current ← current.applyEdits? event.edits event.result
  return current

/-- AI: The bounds come from checked coverage of this sentence's amendment
history, not from the last amendment's date. The upper bound is inclusive. -/
inductive SentenceHistoryResult where
  | reconstructed (tree : ReadingTree)
  | outsideVerifiedCoverage
  | inconsistentHistory

/-- AI: Reconstruct only inside the externally verified history interval. Coverage
must be for this exact sentence and baseline; it is not inferred from a nonempty
event list. Recorded order is used only for ties within that verified history. -/
def ReadingTree.reconstructWithin [LE Instant] [DecidableLE Instant]
    (initial : ReadingTree) (events : List (SentenceAmendment Instant))
    (verifiedFrom verifiedThrough query : Instant) : SentenceHistoryResult :=
  if verifiedFrom ≤ query ∧ query ≤ verifiedThrough then
    if events.all (fun e => decide (verifiedFrom ≤ e.effective)) then
      match initial.replayThrough? events query with
      | some tree => .reconstructed tree
      | none => .inconsistentHistory
    else .inconsistentHistory
  else .outsideVerifiedCoverage

/-- A clause key is local to the article in its own edition. This address is
resolved against the actual tree, never against a caller-supplied quotation. -/
abbrev ClauseAddress := CnLaw.ArticleId × Lean.Name

/-- One event links groups, not the Cartesian product of all their members.
A split or merger records provenance only. It does not transfer interpretations. -/
inductive Lineage (α : Type) where
  | retained (prior next : α)
  | revised (prior next : α)
  | inserted (next : α)
  | removed (prior : α)
  | split (prior : α) (first second : α) (others : List α := [])
  | merged (first second : α) (next : α) (others : List α := [])

def Lineage.ends : Lineage α → List α × List α
  | .retained a b | .revised a b => ([a], [b])
  | .inserted b => ([], [b])
  | .removed a => ([a], [])
  | .split a b c ds => ([a], b :: c :: ds)
  | .merged a b c ds => (a :: b :: ds, [c])

abbrev ClauseLineage := Lineage ClauseAddress

private def clauseAddress (row : SentenceProjection) : ClauseAddress :=
  (row.source.provision.article, row.legacyDeclarationKey)

/-- Audit both editions independently. No inference from adjacent numbers.
Only an unchanged tree at the same authored key and article can be implicit.
Callers supply the complete review projections of the affected articles. -/
def ClauseLineage.complete (projections : List ArticleProjection)
    (prior next : CnLaw.Edition.Reference) (events : List ClauseLineage) : Bool := Id.run do
  if prior.instrument != next.instrument || prior.key == next.key then return false
  let atEdition := fun (ref : CnLaw.Edition.Reference) =>
    (projections.flatMap (·.sentences)).filter fun row =>
      let p := row.source.provision
      p.law == .registered ref.instrument && p.edition == ref.key
  let old := atEdition prior
  let new := atEdition next
  if old.isEmpty || new.isEmpty then return false
  -- A whole-clause check must not silently ignore a subtree transition.
  if old.any (fun row => row.branches.any (·.1 == next)) ||
      new.any (fun row => row.branches.any (·.1 == prior)) then return false
  let added := (new.filter (·.inserted)).map clauseAddress
  if added.any fun address => old.any fun row => clauseAddress row == address then return false
  let events := events ++ added.map Lineage.inserted
  let left := events.flatMap (·.ends.1)
  let right := events.flatMap (·.ends.2)
  let oldKeys := old.map clauseAddress
  let newKeys := new.map clauseAddress
  if [oldKeys, newKeys, left, right].any (fun xs => xs.eraseDups.length != xs.length) ||
      !left.all oldKeys.contains || !right.all newKeys.contains then return false
  let unchanged := fun (a b : ClauseAddress) =>
    old.any fun x => clauseAddress x == a && new.any fun y =>
      clauseAddress y == b && x.source.quotation == y.source.quotation &&
      x.tree.shape == y.tree.shape
  for event in events do
    if let .retained a b := event then
      if !unchanged a b then return false
  let implicitOld := oldKeys.filter (!left.contains ·)
  let implicitNew := newKeys.filter (!right.contains ·)
  return implicitOld.length == implicitNew.length &&
    implicitOld.all fun k => implicitNew.contains k && unchanged k k

/-- A named sentence and a zero-based child path. [] selects the whole clause. -/
structure LineageNode where
  article : CnLaw.ArticleId
  clause : Lean.Name
  path : ChildPath := []
  deriving DecidableEq

/-- The caller supplies independently checked source sentences in projection order.
Missing evidence differs from a verified empty side of an insertion or removal. -/
structure LineageSide where
  edition : CnLaw.Edition.Reference
  archive : Option (List CnLaw.LawSource.SourceText)
  projections : List ArticleProjection

private def LineageSide.rows (side : LineageSide) : List SentenceProjection :=
  (side.projections.flatMap (·.sentences)).filter fun row =>
    let p := row.source.provision
    p.law == .registered side.edition.instrument && p.edition == side.edition.key

private def LineageSide.fragment? (side : LineageSide) (address : LineageNode) :
    Option Location := do
  let [row] := side.rows.filter (fun r => clauseAddress r == (address.article, address.clause)) | none
  row.tree.locate? address.path

/-- Every selected root or subtree must resolve, and its text must cover
a disjoint part of the source. Never silently discard an unresolved mark. -/
private def LineageSide.covered (side : LineageSide) (nodes : List LineageNode) : Bool := Id.run do
  let rows := side.rows
  if side.edition.key.isEmpty || side.archive != some (rows.map (·.source)) then return false
  if (rows.map clauseAddress).eraseDups.length != rows.length then return false
  if !nodes.all (fun n => (side.fragment? n).isSome) then return false
  for row in rows do
    let selected := nodes.filter fun n => clauseAddress row == (n.article, n.clause)
    if selected.isEmpty || String.join row.tree.tokens != row.source.quotation then return false
    let locations := (selected.filterMap side.fragment?).mergeSort (fun a b => a.offset ≤ b.offset)
    let mut offset := 0
    for position in locations do
      let width := (String.join position.fragment.tokens).length
      if width == 0 || position.offset != offset then return false
      offset := offset + width
    if offset != row.source.quotation.length then return false
  return true

structure LineagePlan where
  prior : LineageSide
  next : LineageSide
  changes : List (Lineage LineageNode)

/-- A marker describes provenance only. Only explicit retained pairs require
identical wording and shape. It does not equate the parties to a split or merger. -/
def LineagePlan.complete (plan : LineagePlan) : Bool := Id.run do
  if plan.changes.isEmpty || plan.prior.edition.instrument.isEmpty ||
      plan.prior.edition.instrument != plan.next.edition.instrument ||
      plan.prior.edition.key == plan.next.edition.key then return false
  if !plan.prior.covered (plan.changes.flatMap (·.ends.1)) ||
      !plan.next.covered (plan.changes.flatMap (·.ends.2)) then return false
  for event in plan.changes do
    if let .retained a b := event then
      let some x := plan.prior.fragment? a | return false
      let some y := plan.next.fragment? b | return false
      if x.fragment.shape != y.fragment.shape then return false
  return true

/-- Match local endpoints only within the requested pair of editions.
No clause imports or names its counterpart. The two archive lists are
independent inputs to the test, not authored lists of links. -/
def LineagePlan.fromTrees? (prior next : LineageSide) : Option LineagePlan := do
  let collect := fun (side : LineageSide) (peer : CnLaw.Edition.Reference) =>
    side.rows.flatMap fun row => row.branches.filterMap fun (other, mark) =>
      if other != peer then none else
      some (mark.group, mark.change,
        (⟨row.source.provision.article, row.legacyDeclarationKey, mark.path⟩ : LineageNode))
  let left := collect prior next.edition
  let right := collect next prior.edition
  let mut changes : List (Lineage LineageNode) := (next.rows.filter (·.inserted)).map fun row =>
    .inserted ⟨row.source.provision.article, row.legacyDeclarationKey, []⟩
  for group in ((left ++ right).map Prod.fst).eraseDups do
    guard (!group.isAnonymous)
    let endpoints := fun (rows : List (Lean.Name × BranchChange × LineageNode)) =>
      rows.filterMap fun (g, k, n) => if g == group then some (k,n) else none
    let a := endpoints left
    let b := endpoints right
    let [kind] := ((a ++ b).map Prod.fst).eraseDups | none
    let event : Lineage LineageNode ← match kind, a.map Prod.snd, b.map Prod.snd with
      | .retained, [x], [y] => pure (.retained x y)
      | .revised, [x], [y] => pure (.revised x y)
      | .inserted, [], [y] => pure (.inserted y)
      | .removed, [x], [] => pure (.removed x)
      | .split, [x], y :: z :: rest => pure (.split x y z rest)
      | .merged, x :: y :: rest, [z] => pure (.merged x y z rest)
      | _, _, _ => none
    changes := event :: changes
  let plan : LineagePlan := ⟨prior, next, changes.reverse⟩
  guard plan.complete
  return plan

/-- Compatibility fixture for previously explicit event groups. A missing endpoint or
overlapping parent and child prevents elaboration, including in CI fixtures. -/
macro "article_lineage " name:ident " from " prior:term:max " to " next:term:max
    " where " events:term : command => `(
  def $name : LineagePlan := ⟨$prior, $next, $events⟩
  #guard LineagePlan.complete $name)

end CnLaw.Syntax
