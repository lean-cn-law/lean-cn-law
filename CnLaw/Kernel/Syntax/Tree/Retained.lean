import CnLaw.Kernel.Syntax.Tree.Core
import CnLaw.Kernel.Temporal.Edition.Ordinals

namespace CnLaw.Syntax
open CnLaw.LegalModel

def ClauseTree.withAuthoredSource (tree : ClauseTree Component) (article : Option CnLaw.ArticleId)
    (address : CnLaw.LawSource.ArticlePosition) : ClauseTree Component :=
  ClauseTree.annotate (fun c =>
    let note := c.note.getD { description := "" }
    { c with note := some { note with sourceAddress := some (article, address) } }) tree

/-- Edition-specific native metadata shares the same source children.
An override changes only the linguistic category, attachment and dependency. -/
structure RetainedPhraseLabel where
  category : PhraseStructure.Cat
  attachment : PhraseStructure.Tree.PhraseKind
  dependency : Option UD.DepRel := none

namespace RetainedPhraseLabel

def apply (label : RetainedPhraseLabel) (tree : ClauseTree Component) : Option (ClauseTree Component) :=
  match tree.value with
  | .phrase cat _ =>
    let kind := if label.category == .S then
      some (if label.attachment == .adjunction then .modifier else .sentence)
      else none
    let metadata : ClauseCategory Component :=
      { cat with
        linguistic := some label.category
        dependency := none
        kind := kind }
    let native : ClauseTree Component := RoseTree.node (.phrase metadata label.attachment) tree.children
    let actual := label.dependency.map (native.withDependency ·) |>.getD native
    let role : Option RetainedRoleSelection := do
      let original ← ClauseTree.reviewPhraseKind tree.value false
      let selected ← ClauseTree.reviewPhraseKind actual.value (actual.children.any (·.value.cat.dependency == some .conj))
      return ⟨original, selected⟩
    some (actual.annotate fun category => { category with retainedRole := role })
  | _ => none
end RetainedPhraseLabel

structure RetainedPhraseLabelWindow where
  first : Nat
  last : Nat
  label : RetainedPhraseLabel

/-- Zero denotes the unchanged authored header; positive ordinals denote one
verified override. Overlap or invalid bounds is not a default selection. -/
private def retainedLabelOrdinal (size index : Nat) (rows : List RetainedPhraseLabelWindow) : Option Nat :=
  if index >= size || rows.any (fun row => row.first > row.last || row.last >= size) then none
  else match rows.zipIdx.filter (fun (row, _) => row.first <= index && index <= row.last) with
    | [] => some 0
    | [(_, ordinal)] => some (ordinal + 1)
    | _ => none

/-- A retained sentence is a shared structural plan, not a function that hides
all version choices. Fixed subtrees remain single objects; only selected
children enter the native tree. The two options distinguish unknown from
explicit absence. -/
inductive RetainedNode (Edition : Type) (Component : Type u) where
  | fixedTree (tree : ClauseTree Component)
  | alternatives (equal : DecidableEq Edition)
      (ranges : List (Option (List Edition) × Option (ClauseTree Component)))
  | restricted (domain : CnLaw.Edition.RetainedEditionDomain Edition)
      (first last : Nat) (child : RetainedNode Edition Component)
  | assembled (children : List (RetainedNode Edition Component))
      (build : List (ClauseTree Component) → ClauseTree Component)
  | labelled (domain : CnLaw.Edition.RetainedEditionDomain Edition)
      (rows : List RetainedPhraseLabelWindow) (child : RetainedNode Edition Component)
  | sourced (child : RetainedNode Edition Component) (article : Option CnLaw.ArticleId)
      (addressAt : Edition → Option CnLaw.LawSource.ArticlePosition)

/-- Exact choices of a selected structure, encoded in preorder. Arity markers
and the explicit absence marker preserve distinct child arrangements. Source
positions are part of the key, independently of the printing. -/
inductive RetainedShapeMark where
  | fixed
  | alternative (ordinal : Nat)
  | label (ordinal : Nat)
  | assembled (arity : Nat)
  | absent
  | sourced (article : Option CnLaw.ArticleId) (address : CnLaw.LawSource.ArticlePosition)
  deriving DecidableEq

abbrev RetainedShape := List RetainedShapeMark

/- Metadata selection uses direct mutual structural recursion on the plan and
its child list. In particular the kernel never has to unfold a sizeOf-based
well-founded recursion proof while evaluating a concrete edition. -/
mutual
private def RetainedNode.shapeCore (edition : Edition) : RetainedNode Edition Component → Option (Option RetainedShape)
  | .fixedTree _ => some (some [.fixed])
  | .alternatives equal ranges =>
      letI := equal
      if ranges.any (fun row => (row.1.getD []).isEmpty) then none
      else match ranges.zipIdx.filter (fun (row, _) => (row.1.getD []).contains edition) with
        | [((_, child), ordinal)] => some (child.map fun _ => [.alternative ordinal])
        | _ => none
  | .restricted domain first last child =>
      let index := domain.ordinals.ordinal edition
      if last >= domain.ordinals.size || first > last || index >= domain.ordinals.size then none
      else if first <= index && index <= last then shapeCore edition child else some none
  | .assembled children _ => do
      let selected ← shapeList edition children
      return some (.assembled selected.length :: selected.flatMap (·.getD [.absent]))
  | .labelled domain rows child => do
      let ordinal ← retainedLabelOrdinal domain.ordinals.size (domain.ordinals.ordinal edition) rows
      let selected ← shapeCore edition child
      return selected.map fun shape => .label ordinal :: shape
  | .sourced child article addressAt => do
      match ← shapeCore edition child with
      | none => return none
      | some shape =>
        let address ← addressAt edition
        return some (.sourced article address :: shape)
private def RetainedNode.shapeList (edition : Edition) : List (RetainedNode Edition Component) → Option (List (Option RetainedShape))
  | [] => some []
  | child :: rest => do
      let selected ← shapeCore edition child
      let others ← shapeList edition rest
      return selected :: others
end

def RetainedNode.shapeAt (node : RetainedNode Edition Component) (edition : Edition) :
    Option (Option RetainedShape) := shapeCore edition node

/- A native realization reads only the chosen structural key, not the edition
catalog. Matching choices therefore cannot realize different trees for one plan. -/
mutual
private def RetainedNode.realizeKeyAux : RetainedNode Edition Component → RetainedShape →
    Option (Option (ClauseTree Component) × RetainedShape)
  | node, marks =>
    match marks with
    | .absent :: rest => some (none, rest)
    | _ => match node with
      | .fixedTree tree =>
        match marks with | .fixed :: rest => some (some tree, rest) | _ => none
      | .alternatives _ ranges =>
        match marks with
        | .alternative ordinal :: rest => do
          let (_, child) ← ranges[ordinal]?
          let tree ← child
          return (some tree, rest)
        | _ => none
      | .restricted _ _ _ child => realizeKeyAux child marks
      | .assembled children build =>
        match marks with
        | .assembled arity :: rest => if arity != children.length then none else do
          let (selected, remaining) ← realizeKeyList children rest
          return (some (build selected), remaining)
        | _ => none
      | .labelled _ rows child =>
        match marks with
        | .label ordinal :: rest => do
          let (selected, remaining) ← realizeKeyAux child rest
          let tree ← selected
          if ordinal == 0 then return (some tree, remaining)
          match rows[ordinal - 1]? with
          | none => none
          | some row => (row.label.apply tree).map fun result => (some result, remaining)
        | _ => none
      | .sourced child article _ =>
        match marks with
        | .sourced actual address :: rest => if article != actual then none else do
          let (tree, remaining) ← realizeKeyAux child rest
          let tree ← tree
          return (some (tree.withAuthoredSource article address), remaining)
        | _ => none
private def RetainedNode.realizeKeyList : List (RetainedNode Edition Component) → RetainedShape →
    Option (List (ClauseTree Component) × RetainedShape)
  | [], marks => some ([], marks)
  | child :: rest, marks => do
      let (tree, remaining) ← realizeKeyAux child marks
      let (others, final) ← realizeKeyList rest remaining
      return (tree.toList ++ others, final)
end

def RetainedNode.realizeKey? (node : RetainedNode Edition Component) (shape : RetainedShape) :
    Option (ClauseTree Component) := do
  let (tree, rest) ← node.realizeKeyAux shape
  if rest.isEmpty then tree else none

/-- Only the unique selected edition's tree is materialized. -/
def RetainedNode.select (node : RetainedNode Edition Component) (edition : Edition) :
    Option (Option (ClauseTree Component)) :=
  match node.shapeAt edition with
  | none => none
  | some none => some none
  | some (some shape) => (node.realizeKey? shape).map some

instance : CoeFun (RetainedNode Edition Component)
    (fun _ => Edition → Option (Option (ClauseTree Component))) := ⟨RetainedNode.select⟩

/-- The correctness property that licenses group-wise structural checking.
It follows from the fact that a canonical key is the sole input to realization. -/
theorem RetainedNode.select_eq_of_shape_eq (node : RetainedNode Edition Component)
    {first second : Edition} (same : node.shapeAt first = node.shapeAt second) :
    node.select first = node.select second := by
  simp only [RetainedNode.select, same]

structure RetainedSelection (Component : Type u) where
  shape : RetainedShape
  realize : Unit → Option (ClauseTree Component)

private def representatives [DecidableEq Key] (rows : List (Edition × Key)) : List (Edition × Key) :=
  (rows.map Prod.snd).eraseDups.filterMap fun key => rows.find? (fun row => decide (row.2 = key))

private theorem representatives_cover [DecidableEq Key] {rows : List (Edition × Key)} {edition : Edition} {key : Key}
    (present : (edition,key) ∈ rows) : ∃ rep ∈ representatives rows, rep.2 = key ∧ rep ∈ rows := by
  have keyMem : key ∈ rows.map Prod.snd := List.mem_map.mpr ⟨(edition,key), present, rfl⟩
  have dedup : key ∈ (rows.map Prod.snd).eraseDups := List.mem_eraseDups.mpr keyMem
  let check := fun row : Edition × Key => decide (row.2 = key)
  have existsCheck : (rows.find? check).isSome := List.find?_isSome.mpr ⟨(edition,key), present, by simp [check]⟩
  cases found : rows.find? check with
  | none => simp [found] at existsCheck
  | some rep =>
    have same : rep.2 = key := by simpa [check] using List.find?_some found
    have real : rep ∈ rows := List.mem_of_find?_eq_some found
    refine ⟨rep, ?_, same, real⟩
    unfold representatives
    exact List.mem_filterMap.mpr ⟨key, dedup, found⟩

private def RetainedNode.shapeRows (node : RetainedNode Edition Component) (editions : List Edition) :
    List (Edition × RetainedShape) :=
  editions.filterMap fun edition => (node.shapeAt edition).join.map (edition, ·)

/-- Realize one representative per distinct canonical structure, not one tree
per registered edition. Equality of keys is exact DecidableEq. -/
def RetainedNode.structuralSelections (node : RetainedNode Edition Component)
    (editions : List Edition) : List (Edition × RetainedSelection Component) :=
  (representatives (node.shapeRows editions)).map fun (edition, shape) =>
    (edition, ⟨shape, fun _ => node.realizeKey? shape⟩)

/-- Every actual selected structural choice is covered by a retained representative. -/
theorem RetainedNode.structuralSelections_cover (node : RetainedNode Edition Component)
    {editions : List Edition} {edition : Edition} {shape : RetainedShape}
    (member : edition ∈ editions) (known : node.shapeAt edition = some (some shape)) :
    ∃ row ∈ node.structuralSelections editions, row.2.shape = shape := by
  have present : (edition, shape) ∈ node.shapeRows editions := by
    unfold RetainedNode.shapeRows
    exact List.mem_filterMap.mpr ⟨edition, member, by simp [known]⟩
  obtain ⟨rep, repMem, same, _⟩ := representatives_cover present
  unfold RetainedNode.structuralSelections
  exact ⟨(rep.1, ⟨rep.2, fun _ => node.realizeKey? rep.2⟩), List.mem_map.mpr ⟨rep, repMem, rfl⟩, same⟩

def RetainedNode.structuralRepresentatives (node : RetainedNode Edition Component)
    (editions : List Edition) : List Edition :=
  (node.structuralSelections editions).map Prod.fst
structure RetainedNode.Branch (Edition : Type) (Component : Type u) where
  first : Edition
  through : Option Edition
  node : Option (ClauseTree Component)

def RetainedNode.fixed (node : ClauseTree Component) : RetainedNode Edition Component :=
  .fixedTree node

/-- Resolve the edition type from the existing instrument's family. -/
def RetainedNode.fixedFor (_ : CnLaw.Edition.Family Edition)
    (node : ClauseTree Component) : RetainedNode Edition Component :=
  RetainedNode.fixed node

/-- AI: Use the same registered range semantics as an article or sentence. The
explicit end may not leap over a gap of unverified edition windows. -/
def RetainedNode.byEdition [DecidableEq Edition] [Hashable Edition]
    [CnLaw.TemporalValidity.BoundaryClock Time] [DecidableEq Time] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] (defaults : CnLaw.Edition.ArticleDefaults Edition Time)
    (branches : List (RetainedNode.Branch Edition Component)) : RetainedNode Edition Component :=
  let family := defaults.family
  let lookup := defaults.preparedWindows
  let ranges : List (Option (List Edition) × Option (ClauseTree Component)) :=
    branches.map fun branch =>
      let editions := match branch.through with
        | none => some (lookup.recordedFrom branch.first)
        | some last => do
          let interval ← family.between? branch.first last
          let _ ← lookup.retainedWindow? interval
          some interval
      (editions, branch.node)
  .alternatives inferInstance ranges

/-- A node interval is relative to its sentence. Only a verified edition
outside the interval is absent. Unknown or reversed bounds fail selection. -/
def RetainedNode.within (domain : CnLaw.Edition.RetainedEditionDomain Edition)
    (first last : Option Edition) (node : RetainedNode Edition Component) :
    RetainedNode Edition Component :=
  let start := (first.map domain.ordinals.ordinal).getD 0
  let stop := (last.map domain.ordinals.ordinal).getD (domain.ordinals.size - 1)
  .restricted domain start stop node

def RetainedNode.during [DecidableEq Edition] [Hashable Edition]
    [CnLaw.TemporalValidity.BoundaryClock Time] [DecidableEq Time] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)]
    (defaults : CnLaw.Edition.ArticleDefaults Edition Time)
    (editions : List Edition) (first last : Option Edition) (node : ClauseTree Component)
    (window : (defaults.family.retainedWindow? defaults.windows editions).isSome = true := by decide) :
    RetainedNode Edition Component :=
  within (CnLaw.Edition.RetainedEditionDomain.checked defaults.preparedWindows editions window) first last (fixed node)

/-- AI: Assemble the children only after edition selection. A missing or
ambiguous child fails assembly; only an explicitly absent child is omitted.
The caller's native constructor preserves the parent's category and annotations. -/
def RetainedNode.assemble (children : List (RetainedNode Edition Component))
    (build : List (ClauseTree Component) → ClauseTree Component) :
    RetainedNode Edition Component :=
  .assembled children build

def RetainedNode.phrase (kind : PhraseKind) (description : String)
    (children : List (RetainedNode Edition Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : RetainedNode Edition Component :=
  assemble children fun selected => .phrase kind description selected model examples scope

/-- Use the same registered bounds as retained children. An unknown explicit
end remains outside the domain and is rejected by label selection. -/
def RetainedPhraseLabelWindow.within (domain : CnLaw.Edition.RetainedEditionDomain Edition)
    (first last : Option Edition) (label : RetainedPhraseLabel) : RetainedPhraseLabelWindow :=
  { first := (first.map domain.ordinals.ordinal).getD 0
    last := (last.map domain.ordinals.ordinal).getD (domain.ordinals.size - 1)
    label := label }

/-- Reuse the existing ordinal domain. The source children are neither
copied nor materialized to select the active label. -/
def RetainedNode.withLabels (node : RetainedNode Edition Component)
    (domain : CnLaw.Edition.RetainedEditionDomain Edition)
    (rows : List RetainedPhraseLabelWindow) : RetainedNode Edition Component :=
  .labelled domain rows node

def RetainedNode.withAuthoredSource (node : RetainedNode Edition Component) (article : Option CnLaw.ArticleId)
    (addressAt : Edition → Option CnLaw.LawSource.ArticlePosition) : RetainedNode Edition Component :=
  .sourced node article addressAt
/-- AI: Check reference endpoints and segmented exports after selecting each retained tree, but
before layout can hide an unresolvable candidate. Source coverage independently
rejects missing or ambiguous edition branches. -/
def validateRetainedSyntaxReferences {Edition : Type} [DecidableEq Edition]
    (key : Lean.Name) (family : CnLaw.Edition.Family Edition) (editions : List Edition)
    (syntaxAt : RetainedNode Edition ReviewTypeBinding) : Lean.Elab.Command.CommandElabM Unit := do
  let issues := (syntaxAt.structuralSelections editions).flatMap fun (edition, selected) =>
    match family.reference? edition with
    | some ref =>
        match selected.realize () with
        | some tree => (tree.syntaxReferenceProblems ++ tree.termPartProblems).map fun problem => s!"{ref.key}: {problem}"
        | none => [s!"{ref.key}: selected structural key has no native realization"]
    | none => []
  unless issues.isEmpty do
    throwError "{key}: {String.intercalate "; " issues}"

end CnLaw.Syntax
