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

private def isAdjunct (tree : Tree) : Bool :=
  match tree.value with
  | .phrase _ .adjunction => true
  | _ => false

private def attachedPunctuation (tree : Tree) : Bool :=
  match tree.value with
  | .terminal cat _ => cat.linguistic == some (.lex .PUNCT) && cat.dependency == some .punct
  | _ => false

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

def Tree.coordinationLayout? (tree : Tree) : Option CoordinationLayout := do
  let pos ← coordinationCategory? tree
  let constituents := tree.children.zipIdx.filter fun (part, _) =>
    match part.value with
    | .terminal cat _ => cat.linguistic != some (.lex .CCONJ) && cat.linguistic != some (.lex .PUNCT)
    | _ => true
  let modifiers := constituents.takeWhile (fun (part, _) => isAdjunct part)
  let members := constituents.drop modifiers.length
  match members with
  | (first, i) :: second :: rest =>
    if let some (_, start) := modifiers.head? then
      guard (tree.children.zipIdx.all fun (child, index) =>
        index ≤ start || index ≥ i ||
          (match child.value with
           | .terminal cat _ => cat.linguistic != some (.lex .PUNCT) || attachedPunctuation child
           | _ => true))
    let checkMember := fun part => !isAdjunct part && (sameProjection pos part || lexicalMember pos part)
    guard (checkMember first && first.value.cat.dependency.isNone &&
      (second :: rest).all (fun (part, _) =>
        checkMember part && part.value.cat.dependency == some .conj))
    return ⟨i :: (second :: rest).map Prod.snd,
      modifiers.map (fun (part, index) =>
        (index, (part.value.cat.review.map (·.adjunctDistribution)).getD .unresolved))⟩
  | _ => none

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

/-- The same native layout supports modifiers preceding direct conjuncts and
a run of adjacent modifiers preceding a nested coordination. Group attachment
is preserved for collective or unresolved readings. -/
private def Tree.directSharedAdjunctAttachments (parent : Tree) : List SharedAdjunctAttachment :=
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
          | none => []
          | some layout => sharedEdges [i] layout.members (pending.map fun (adjunct, j) =>
              (j, (adjunct.value.cat.review.map (·.adjunctDistribution)).getD .unresolved))
        ([], edges ++ newEdges)) ([], [])).2

/-- Inspect all predicate parents while retaining distinct full occurrence paths. -/
def Tree.sharedAdjunctAttachments (tree : Tree) : List SharedAdjunctAttachment :=
  tree.positionedSubtrees.flatMap fun (path, parent) =>
    (Tree.directSharedAdjunctAttachments parent).map fun edge =>
      { edge with source := path.toList ++ edge.source, target := path.toList ++ edge.target }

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
