import CnLaw.Kernel.Syntax.Source.Article

namespace CnLaw.Syntax

/-- Zero-based child paths relative to the inspected parent, including punctuation. -/
structure SharedAdjunctAttachment where
  source : List Nat
  target : List Nat
  distribution : AdjunctDistribution
  deriving DecidableEq, Repr

private def coordinationCategory? (tree : Tree) : Option UD.UPOS := do
  let .phrase cat _ := tree.value | none
  match cat.linguistic with
  | some .S => some .VERB
  | some (.lex pos) =>
    guard ([UD.UPOS.NOUN, .PROPN, .PRON, .VERB, .ADJ, .ADV, .ADP, .NUM].contains pos)
    return if [.PROPN, .PRON].contains pos then .NOUN else pos
  | _ => none

/-- The declared parent determines its grammatical category. Nominalized
adjectives and pronominal members can be nominal conjuncts; adjectival
predicates can be verbal conjuncts. A marked role and constituent geometry
remain required. An unmarked verb is not a nominal merely because it has
a legal-object identity. -/
private def coordinationCompatible (parent member : UD.UPOS) : Bool :=
  parent == member ||
    (parent == .NOUN && [.PROPN, .PRON, .ADJ].contains member) ||
    (parent == .VERB && member == .ADJ)

private def sameProjection (pos : UD.UPOS) (tree : Tree) : Bool :=
  match tree.value with
  | .phrase _ .projection => (coordinationCategory? tree).any (coordinationCompatible pos)
  | _ => false

private def labelIsAdjunct (label : PhraseStructure.Tree.Label Category Word) : Bool :=
  match label with
  | .phrase _ .adjunction => true
  | _ => false

private def isAdjunct (tree : Tree) : Bool := labelIsAdjunct tree.value

private def labelAttachedPunctuation (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel) (label : PhraseStructure.Tree.Label Category Word) : Bool :=
  match label with
  | .terminal cat _ => linguistic cat == some (.lex .PUNCT) && dependency cat == some .punct
  | _ => false

private def attachedPunctuation (tree : Tree) : Bool :=
  labelAttachedPunctuation ReviewCategory.linguistic ReviewCategory.dependency tree.value

-- A lexical member is an occurrence, not a projection group.
private def lexicalMember (pos : UD.UPOS) (tree : Tree) : Bool :=
  match tree.value with
  | .terminal cat _ => match cat.linguistic with
    | some (.lex member) => coordinationCompatible pos member
    | _ => false
  | _ => false

/-- One native coordination layout, including a prefix of shared modifiers.
Member indices and modifier indices are paths in the same original parent.
No dependent can be silently omitted from a member-only projection. -/
structure CoordinationLayout where
  members : List Nat
  shared : List (Nat × AdjunctDistribution)
  deriving BEq

/-- The direct native child labels determine the same ordered member and
shared-modifier layout for typed and review trees. The caller's eligibility
policy alone may distinguish lexical classes (for mixed observed conditions,
all actual condition classes are eligible). No descendant is projected. -/
def CoordinationLayout.fromLabels? {Category : Type u} {Word : Type v}
    (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel)
    (distribution : Category → AdjunctDistribution)
    (children : List (PhraseStructure.Tree.Label Category Word × Bool)) :
    Option CoordinationLayout := do
  let constituents := children.zipIdx.filter fun ((label, _), _) =>
    match label with
    | .terminal cat _ => linguistic cat != some (.lex .CCONJ) && linguistic cat != some (.lex .PUNCT)
    | _ => true
  let modifiers := constituents.takeWhile (fun (part, _) => labelIsAdjunct part.1)
  let members := constituents.drop modifiers.length
  match members with
  | (first, i) :: second :: rest =>
    if let some (_, start) := modifiers.head? then
      guard (children.zipIdx.all fun ((label, _), index) =>
        index ≤ start || index ≥ i ||
          (match label with
           | .terminal cat _ => linguistic cat != some (.lex .PUNCT) ||
               labelAttachedPunctuation linguistic dependency label
           | _ => true))
    let checkMember := fun (part : PhraseStructure.Tree.Label Category Word × Bool) =>
      !labelIsAdjunct part.1 && part.2
    guard (checkMember first && (dependency first.1.cat).isNone &&
      (second :: rest).all (fun (part, _) =>
        checkMember part && dependency part.1.cat == some .conj))
    return ⟨i :: (second :: rest).map Prod.snd,
      modifiers.map (fun (part, index) => (index, distribution part.1.cat))⟩
  | _ => none

def Tree.coordinationLayout? (tree : Tree) : Option CoordinationLayout := do
  let pos ← coordinationCategory? tree
  CoordinationLayout.fromLabels? ReviewCategory.linguistic ReviewCategory.dependency
    (fun cat => (cat.review.map (·.adjunctDistribution)).getD .unresolved)
    (tree.children.map fun part => (part.value, sameProjection pos part || lexicalMember pos part))

/-- Read actual pure direct conjuncts; a consumer which does not read
their shared modifiers must not accidentally discard them. -/
def Tree.coordinationMembers (tree : Tree) : Option (List Nat) := do
  let layout ← tree.coordinationLayout?
  guard layout.shared.isEmpty
  return layout.members

private def sharedEdges (group : List Nat) (members : List Nat)
    (modifiers : List (Nat × AdjunctDistribution)) : List SharedAdjunctAttachment :=
  modifiers.flatMap fun (source, mode) =>
    match mode with
    | .distributive => members.map fun target => ⟨[source], group ++ [target], mode⟩
    | .collective | .unresolved => [⟨[source], group, mode⟩]

/-- The governing projection recognizes grammatical arguments, rather than
guessing a head from surface order. -/
def predicateProjectionArgumentRole (role : UD.DepRel) : Bool :=
  decide role.IsCore || [.obl, .advmod, .amod, .nmod, .acl, .advcl, .aux].contains role

/-- Common head-child geometry for raw and typed projections. Callers retain
their own evidence policy for transparent siblings; neither searches for a
different head when that policy rejects the unique candidate. -/
def predicateProjectionChild? {Child : Type u} {Category : Type v} {Word : Type w}
    (label : Child → PhraseStructure.Tree.Label Category Word)
    (linguistic : Category → Option PhraseStructure.Cat)
    (dependency : Category → Option UD.DepRel)
    (hasChildren : Child → Bool) (sentence : Bool)
    (transparent : Child → Bool) (children : List Child) : Option Nat := do
  let candidates := children.zipIdx.filter fun (child, _) =>
    let value := label child
    (linguistic value.cat == some (.lex .VERB) ||
      (sentence && linguistic value.cat == some .S)) &&
      (dependency value.cat).isNone && hasChildren child && !labelIsAdjunct value
  let [(_, index)] := candidates | none
  guard (children.zipIdx.all fun (sibling, i) => i == index || transparent sibling)
  return index

/- Find the actual coordination reached through an unambiguous chain
of same-category head projections. Intervening adjuncts do not hide
the coordination, but an overt competing head, unrelated conjunct,
dependent clause or unattached punctuation breaks the chain. -/
mutual
  private def Tree.projectedCoordination? : Tree → Option (List Nat × CoordinationLayout)
    | RoseTree.node label children => do
      let tree : Tree := RoseTree.node label children
      match tree.coordinationLayout? with
      | some layout => return ([], layout)
      | none =>
        let pos ← coordinationCategory? tree
        if pos == .VERB && children.any (fun child =>
          sameProjection .VERB child && child.value.cat.linguistic == some (.lex .VERB) &&
          child.value.cat.dependency.isNone) then
          let head ← predicateProjectionChild? (fun (child : Tree) => child.value) ReviewCategory.linguistic
            ReviewCategory.dependency (fun child => !child.children.isEmpty) false
            (fun child => isAdjunct child || attachedPunctuation child ||
              (child.value.cat.linguistic != some .S &&
                child.value.cat.dependency.any predicateProjectionArgumentRole)) children
          projectedChildCoordination? pos 0 children (some head)
        else projectedChildCoordination? pos 0 children none

  private def projectedChildCoordination? (pos : UD.UPOS) (index : Nat) :
      List Tree → Option Nat → Option (List Nat × CoordinationLayout)
    | [], _ => none
    | child :: rest, selected => do
      if selected.any (· != index) || (selected.isNone && (isAdjunct child || attachedPunctuation child)) then
        projectedChildCoordination? pos (index + 1) rest selected
      else
        guard (selected.isSome || rest.all fun sibling => isAdjunct sibling || attachedPunctuation sibling)
        guard (sameProjection pos child && child.value.cat.dependency.isNone &&
          child.value.cat.linguistic != some .S)
        let (path, layout) ← child.projectedCoordination?
        return (index :: path, layout)
end

/-- The same native layout supports modifiers preceding direct conjuncts and
a run of adjacent modifiers preceding a nested coordination. Group attachment
is preserved for collective or unresolved readings. -/
def Tree.localSharedAdjunctAttachments (parent : Tree) : List SharedAdjunctAttachment :=
  -- An adjunct can itself have internal coordination and attachments.
  -- Its external role does not change the syntax it governs inside.
  if (coordinationCategory? parent).isNone then [] else
  match parent.coordinationLayout? with
  | some layout => sharedEdges [] layout.members layout.shared
  | none =>
    let children := parent.children.zipIdx.filter (fun (part, _) => !attachedPunctuation part)
    (children.foldl (fun (pending, edges) (part, i) =>
      if isAdjunct part then (pending ++ [(part, i)], edges)
      else
        let newEdges := match Tree.coordinationLayout? part with
          | some layout => sharedEdges [i] layout.members (pending.map fun (adjunct, j) =>
              (j, (adjunct.value.cat.review.map (·.adjunctDistribution)).getD .unresolved))
          | none => if pending.isEmpty then [] else
            match Tree.projectedCoordination? part with
            | none => []
            | some (path, layout) => sharedEdges (i :: path) layout.members (pending.map fun (adjunct, j) =>
                (j, (adjunct.value.cat.review.map (·.adjunctDistribution)).getD .unresolved))
        ([], edges ++ newEdges)) ([], [])).2

/-- Inspect all predicate parents while retaining distinct full occurrence paths. -/
def Tree.sharedAdjunctAttachments (tree : Tree) : List SharedAdjunctAttachment :=
  tree.positionedSubtrees.flatMap fun (path, parent) =>
    (Tree.localSharedAdjunctAttachments parent).map fun edge =>
      { edge with source := path.toList ++ edge.source, target := path.toList ++ edge.target }

/-- Every locally derived attachment originates at an immediate child. -/
private theorem sharedEdges_source_length
    (group : List Nat) (members : List Nat) (modifiers : List (Nat × AdjunctDistribution)) :
    ∀ edge ∈ sharedEdges group members modifiers, edge.source.length = 1 := by
  intro edge h
  unfold sharedEdges at h
  obtain ⟨⟨source, mode⟩, _, h⟩ := List.mem_flatMap.mp h
  cases mode
  · simp only [List.mem_map] at h
    obtain ⟨target, _, rfl⟩ := h
    rfl
  · simp only [List.mem_singleton] at h
    subst edge
    rfl
  · simp only [List.mem_singleton] at h
    subst edge
    rfl

theorem Tree.localSharedAdjunctAttachments_source_length (tree : Tree) :
    ∀ edge ∈ tree.localSharedAdjunctAttachments, edge.source.length = 1 := by
  unfold Tree.localSharedAdjunctAttachments
  split
  · simp
  · split
    · exact sharedEdges_source_length _ _ _
    · rename_i h
      generalize (List.filter (fun part : Tree × Nat => !attachedPunctuation part.1) tree.children.zipIdx) = children
      generalize hinit : ([], []) = initial
      have init : ∀ edge ∈ (initial : List (Tree × Nat) × List SharedAdjunctAttachment).2, edge.source.length = 1 := by
        rw [← hinit]
        simp
      clear hinit
      induction children generalizing initial with
      | nil => exact init
      | cons child children ih =>
        simp only [List.foldl_cons]
        apply ih
        rcases initial with ⟨pending, edges⟩
        rcases child with ⟨part, i⟩
        dsimp
        split
        · exact init
        · intro edge he
          rw [List.mem_append] at he
          rcases he with he | he
          · exact init edge he
          · split at he
            · exact sharedEdges_source_length _ _ _ edge he
            · split at he
              · simp at he
              · split at he
                · simp at he
                · exact sharedEdges_source_length _ _ _ edge he

/-- A one-child source query may skip every descendant without losing or
duplicating any attachment: local edges are precisely the singleton-source
part of the complete graph, in the same occurrence order. -/
theorem Tree.localSharedAdjunctAttachments_eq_filter (tree : Tree) :
    tree.sharedAdjunctAttachments.filter (fun edge => edge.source.length == 1) =
      tree.localSharedAdjunctAttachments := by
  cases tree with
  | node label children =>
    simp only [Tree.sharedAdjunctAttachments, RoseTree.positionedSubtrees_node,
      List.flatMap_cons, GornAddress.toList_one, List.nil_append, List.filter_append]
    have root : (Tree.localSharedAdjunctAttachments (RoseTree.node label children)).filter
        (fun edge => edge.source.length == 1) =
        Tree.localSharedAdjunctAttachments (RoseTree.node label children) := by
      apply List.filter_eq_self.mpr
      intro edge h
      simp [Tree.localSharedAdjunctAttachments_source_length (RoseTree.node label children) edge h]
    have rest : ((RoseTree.positionedSubtreesList children).flatMap fun (path, parent) =>
        (Tree.localSharedAdjunctAttachments parent).map fun edge =>
          { edge with source := path.toList ++ edge.source, target := path.toList ++ edge.target }).filter
            (fun edge => edge.source.length == 1) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro edge h
      obtain ⟨⟨path, parent⟩, hp, h⟩ := List.mem_flatMap.mp h
      obtain ⟨localEdge, hl, rfl⟩ := List.mem_map.mp h
      obtain ⟨j, q, c, rfl, _, _⟩ := RoseTree.mem_positionedSubtreesList.mp hp
      have hlen := Tree.localSharedAdjunctAttachments_source_length parent localEdge hl
      simp [hlen]
    simp only [rest, List.append_nil]
    simpa using root

/-- Keep the public list of child indices, delegating traversal to Linglib. -/
def Tree.atPath? (tree : Tree) (path : List Nat) : Option Tree :=
  tree.subtreeAt ⟨path⟩

/-- Compute attachments from this projection's selected edition and occurrence
geometry. This neither adds conditions to the legal model nor proves them. -/
def SentenceProjection.sharedAdjunctAttachments (sentence : SentenceProjection) :
    List SharedAdjunctAttachment :=
  sentence.tree.sharedAdjunctAttachments


/-- Closest enclosing clause in this realization, including the node itself. -/
def ClauseTree.enclosingClauseAt? (tree : ClauseTree Component) (path : GornAddress) : Option GornAddress := do
  guard (tree.subtreeAt path).isSome
  return ← ((List.range (path.depth + 1)).reverse.map path.take).find? fun p =>
    (tree.subtreeAt p).any (fun clause => clause.value.cat.linguistic == some .S)

/-- A subjectless complete clause may share an overt subject only through
the actual distributive coordination containing it. A local overt subject,
a dependent clause, and an unrelated sibling never borrow that subject. -/
def ClauseTree.coordinatedClauseSubject? (tree : ClauseTree Component)
    (path : GornAddress) : Option GornAddress := do
  let some (origin : ClauseTree Component) := tree.subtreeAt path | none
  let isSubject := fun (node : ClauseTree Component) =>
    [some UD.DepRel.nsubj, some UD.DepRel.csubj].contains node.value.cat.dependency
  guard (origin.value.cat.linguistic == some .S && !origin.children.any isSubject)
  let rec walk (fuel : Nat) (current : GornAddress) (inGroup : Bool) : Option GornAddress := do
    match fuel with
    | 0 => none
    | fuel + 1 =>
      guard (current.depth > 0)
      let parentPath := current.take (current.depth - 1)
      let index ← current.toList.getLast?
      let some (parent : ClauseTree Component) := tree.subtreeAt parentPath | none
      let some (child : ClauseTree Component) := parent.children[index]? | none
      let layout := ((ClauseTree.layout parent).tree? ((ClauseTree.components parent).map (·.text))).bind Tree.coordinationLayout?
      if let some group := layout then
        guard (group.members.contains index && group.shared.all (fun (_, mode) => mode == .distributive))
        walk fuel parentPath true
      else do
        guard (inGroup && parent.value.cat.linguistic == some .S &&
          child.value.cat.dependency.isNone)
        guard ((parent.children.filter isSubject).length == 1)
        guard (parent.children.zipIdx.all fun (sibling, i) =>
          i == index || isSubject sibling ||
            (sibling.children.isEmpty && sibling.value.cat.fields.isEmpty &&
              sibling.value.cat.payloads.isEmpty &&
              sibling.value.cat.linguistic == some (.lex .PUNCT)))
        return parentPath
  walk path.depth path false

/-- Resolve overt arguments of one clause in the supplied source tree. An
embedded clause can fill an argument position, but owns its own arguments. -/
def ClauseTree.argumentsAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option (List (UD.DepRel × GornAddress)) := do
  let some clause := tree.subtreeAt path | none
  guard (clause.value.cat.linguistic == some .S)
  let walk : Bool → List (UD.DepRel × List Nat) := clause.fold fun label children => fun (isRoot : Bool) =>
    let below := fun _ : Unit => children.zipIdx.flatMap fun (child, i) =>
      (child false : List (UD.DepRel × List Nat)).map fun (rel, localPath) => (rel, i :: localPath)
    if isRoot then below () else
      match label.cat.dependency with
      | some rel => if decide rel.IsCore || rel == .obl then [(rel, [])] else []
      | none => if label.cat.linguistic == some (.lex .VERB) then below () else []
  return (walk true).map fun (rel, localPath) => (rel, ⟨path.toList ++ localPath⟩)

/-- A relative clause and its coordinated members share their nominal
attachment. The external head alone does not identify a missing argument. -/
def ClauseTree.relativeHeadAt? (tree : ClauseTree Component) (path : GornAddress) :
    Option GornAddress := do
  let some clause := tree.subtreeAt path | none
  guard (clause.value.cat.linguistic == some .S)
  let attachment ← if clause.value.cat.dependency == some .acl then pure path.toList else do
    guard (!path.toList.isEmpty && (clause.value.cat.dependency.isNone || clause.value.cat.dependency == some .conj))
    let some group := tree.subtreeAt ⟨path.toList.dropLast⟩ | none
    guard (group.value.cat.linguistic == some .S && group.value.cat.dependency == some .acl &&
      group.children.any (fun ch => ch.value.cat.linguistic == some .S && ch.value.cat.dependency == some .conj))
    pure path.toList.dropLast
  guard (!attachment.isEmpty)
  let some mother := tree.subtreeAt ⟨attachment.dropLast⟩ | none
  let category ← mother.value.cat.linguistic
  guard (category == .lex .NOUN || category == .lex .PROPN)
  let daughters ← mother.children.mapM fun child =>
    child.value.cat.linguistic.map fun c => PhraseStructure.Tree.terminal c ()
  let head ← PhraseStructure.Tree.headIndex? (PhraseStructure.Tree.node category daughters)
  return ⟨attachment.dropLast ++ [head]⟩
/-- A shared modifier reaches every actual head by exactly one explicitly
distributive native attachment. This is a structural check, not a legal
assertion of a qualification or membership. -/
def SharedAdjunctAttachment.distributesTo (edges : List SharedAdjunctAttachment)
    (source : List Nat) (heads : List (List Nat)) : Bool :=
  let relevant := edges.filter (fun edge => edge.source == source)
  let covers := fun (edge : SharedAdjunctAttachment) (head : List Nat) =>
    head.take edge.target.length == edge.target
  !relevant.isEmpty && !heads.isEmpty &&
    relevant.all (fun edge => edge.distribution == .distributive && heads.any (covers edge)) &&
    heads.all (fun head => (relevant.filter (fun edge => covers edge head)).length == 1)

end CnLaw.Syntax
