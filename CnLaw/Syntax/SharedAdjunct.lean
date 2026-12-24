import CnLaw.Syntax.Article

namespace CnLaw.Syntax

/-- Zero-based child paths relative to the inspected parent, including punctuation. -/
structure SharedAdjunctAttachment where
  source : List Nat
  target : List Nat
  distribution : AdjunctDistribution
  deriving DecidableEq, Repr

private def predicateProjection (tree : Tree) : Bool :=
  match tree.value with
  | .phrase cat .projection => cat.linguistic == some (.lex .VERB)
  | _ => false

private def isAdjunct (tree : Tree) : Bool :=
  match tree.value with
  | .phrase _ .adjunction => true
  | _ => false

private def attachedPunctuation (tree : Tree) : Bool :=
  match tree.value with
  | .terminal cat _ => cat.linguistic == some (.lex .PUNCT) && cat.dependency == some .punct
  | _ => false

-- A coordinated bare verb is a predicate occurrence, but it is not a
-- predicate group and cannot itself be searched for eligible siblings.
private def lexicalPredicate (tree : Tree) : Bool :=
  match tree.value with
  | .terminal cat _ => cat.linguistic == some (.lex .VERB)
  | _ => false

private def predicateMembers (tree : Tree) : Option (List Nat) := do
  if !predicateProjection tree then none else
  let members := tree.children.zipIdx.filter fun (part, _) =>
    match part.value with
      | .terminal cat _ => cat.linguistic != some (.lex .CCONJ) && cat.linguistic != some (.lex .PUNCT)
      | _ => true
  match members with
  | (first, i) :: second :: rest =>
    let checkMember := if predicateProjection first then predicateProjection else lexicalPredicate
    if checkMember first && first.value.cat.dependency.isNone &&
        (second :: rest).all (fun (part, _) =>
          checkMember part && part.value.cat.dependency == some .conj) then
      some (i :: (second :: rest).map Prod.snd)
    else none
  | _ => none

/-- Examine a single predicate parent. Only a run of explicit adjunct siblings,
separated by attached punctuation at most, directly before an explicit predicate group
is eligible. Group attachment is retained for non-distributive or undecided
readings; only a supplied distributive reading reaches individual conjuncts.
This records syntax paths, not evidence of any legal condition or permission. -/
private def Tree.directSharedAdjunctAttachments (parent : Tree) : List SharedAdjunctAttachment :=
  if !predicateProjection parent then [] else
  let children := parent.children.zipIdx.filter (fun (part, _) => !attachedPunctuation part)
  (children.foldl (fun (pending, edges) (part, i) =>
    if isAdjunct part then (pending ++ [(part, i)], edges)
    else
      let newEdges := match predicateMembers part with
        | none => []
        | some members => pending.flatMap fun (adjunct, j) =>
          let mode := (adjunct.value.cat.review.map (·.adjunctDistribution)).getD .unresolved
          match mode with
          | .distributive => members.map fun k => ⟨[j], [i, k], mode⟩
          | .collective | .unresolved => [⟨[j], [i], mode⟩]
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
end CnLaw.Syntax
