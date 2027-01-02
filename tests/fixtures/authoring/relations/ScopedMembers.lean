import CnLaw.Kernel.Syntax.Model.ScopedMembers
import CnLaw.Kernel.Syntax.Query.SourceQueries

open CnLaw.Syntax

private abbrev Binding := String ⊕ Nat

private def owner (spelling identity : String) (modifier : Bool := true) :
    RoseTree (SelectedNode Binding) :=
  .node { isModifier := modifier } [.node {spelling, binding := some (.inl identity)} []]

private def member (identity : Nat) : RoseTree (SelectedNode Binding) :=
  .node {spelling := "同字名称", binding := some (.inr identity)} []

private def extract (tree : RoseTree (SelectedNode Binding)) : Option (List Nat) :=
  SelectedNode.scopedMembers id
    (fun spelling identity => spelling == identity)
    (fun identity => if identity == 1 then "甲" else "乙") tree

#guard extract (.node {} [owner "甲" "甲", member 1]) == some [1]
#guard extract (.node {} [owner "甲" "乙", member 2]) == none
#guard extract (.node {} [owner "甲" "甲", member 2]) == none
#guard extract (.node {} [owner "甲" "甲" false, member 1]) == none
#guard extract (.node {} [owner "甲" "甲", owner "乙" "乙", member 1]) == none


private def token (spelling : String) (binding : Option Nat := none) :
    RoseTree (SelectedNode Nat) :=
  .node { spelling, binding } []

private def governors (tree : RoseTree (SelectedNode Nat)) : List Nat :=
  tree.values.filterMap (·.binding)

#guard (SelectedNode.governedBranches governors
    (.node {} [token "condition", token "governor" (some 1), token "target"])).any
  fun (conditions, heads, target) =>
    conditions.map (·.value.spelling) == ["condition"] && heads == [1] &&
      target.children.map (·.value.spelling) == ["target"]

#guard (SelectedNode.governedBranches governors
    (.node {} [token "first" (some 1), token "second" (some 2), token "target"])).isNone
#guard (SelectedNode.governedBranches governors (.node {} [token "target"])).isNone

#guard SelectedNode.ownedMembers id
    (fun spelling identity => spelling == identity) (fun _ _ => true)
    (.node {} [.node {} [owner "甲" "甲", member 1], .node {} [owner "乙" "乙", member 2]]) ==
  some [("甲", 1), ("乙", 2)]

/-- The actual numbered source is resolved before selecting a typed operand.
Printed labels are not authority for scope or order. -/
private def sourceItem (address : CnLaw.LawSource.ArticlePosition) (label verb : String)
    (article : Option CnLaw.ArticleId := some 900) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  PhraseStructure.Tree.node {
    linguistic := some (.lex .VERB)
    note := some { description := "", sourceAddress := some (article, address) }
  } [ClauseTree.writtenToken .PUNCT label, ClauseTree.writtenToken .VERB verb]

private def sourceGroup (items : List (ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) :=
  ClauseTree.nativePhrase .VERB .projection [ClauseTree.writtenToken .VERB "exercise",
    ClauseTree.nativePhrase .VERB .projection items]

private def numberedSource := sourceGroup
  [sourceItem (.sentence "1" 1 [1]) "(different label)" "first",
   sourceItem (.sentence "1" 1 [2]) "" "second"]

#guard (numberedSource.numberedItemsAt? ⟨[1]⟩).any fun items =>
  items.map (fun (path, _, _) => path.toList) == [[1, 0], [1, 1]] &&
  items.map (fun (_, label, _) => label) == ["(different label)", ""] &&
  items.map (fun (_, _, item) => item.components.map (·.text)) ==
    [["(different label)", "first"], ["", "second"]]
-- Relative and explicitly checked source siblings share one parent;
-- two incompatible explicit article identities cannot form a group.
#guard ((sourceGroup [sourceItem (.sentence "1" 1 [1]) "" "first" none,
  sourceItem (.sentence "1" 1 [2]) "" "second" (some 900)]).numberedItemsAt? ⟨[1]⟩).isSome
#guard ((sourceGroup [sourceItem (.sentence "1" 1 [1]) "" "first" none,
  sourceItem (.sentence "1" 1 [2]) "" "second" (some 900),
  sourceItem (.sentence "1" 1 [3]) "" "third" (some 901)]).numberedItemsAt? ⟨[1]⟩).isNone
#guard (numberedSource.numberedItemsAt? ⟨[]⟩).isNone
#guard (numberedSource.numberedItemsAt? ⟨[0]⟩).isNone
#guard ((sourceGroup [sourceItem (.sentence "1" 1 [1]) "(one)" "first",
  sourceItem (.sentence "1" 1 [3]) "(two)" "second"]).numberedItemsAt? ⟨[1]⟩).isNone
#guard ((sourceGroup [sourceItem (.sentence "1" 1 [1]) "(one)" "first",
  sourceItem (.sentence "1" 1 [1]) "(two)" "second"]).numberedItemsAt? ⟨[1]⟩).isNone
#guard ((sourceGroup [sourceItem (.sentence "1" 1 [1]) "(one)" "first",
  sourceItem (.sentence "2" 1 [2]) "(two)" "second"]).numberedItemsAt? ⟨[1]⟩).isNone
#guard ((sourceGroup [sourceItem (.sentence "1" 1 [3, 1]) "(one)" "first",
  sourceItem (.sentence "1" 1 [4, 2]) "(two)" "second"]).numberedItemsAt? ⟨[1]⟩).isNone

/-- Shared nominal qualification follows the very same distributive
attachment geometry as other modifiers. It never creates an additional
head or borrows another constituent's owner. -/
private def sharedNominalFixture
    (mode : AdjunctDistribution) (fault : Nat := 0) (direct : Bool := false) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let bound := fun pos text name =>
    (ClauseTree.writtenToken pos text).withObjectBinding (some (name, (⟨name.toString⟩ : CnLaw.Objects.ObjectId)))
  let ownerId := if fault == 4 then `first else `owner
  let ownerCategory : ClauseCategory CnLaw.LegalModel.ReviewTypeBinding :=
    { linguistic := some (.lex .NOUN)
      dependency := some (if fault == 1 then .obj else .nmod)
      note := some { description := "", adjunctDistribution := mode } }
  let owner := if fault == 3 then
      PhraseStructure.Tree.node ownerCategory [bound .PROPN "owner" ownerId]
    else PhraseStructure.Tree.adjoin ownerCategory [bound .PROPN "owner" ownerId]
  let first := bound .NOUN "first" `first
  let second := (bound .NOUN "second" `second).withDependency (if fault == 2 then .obj else .conj)
  let members := [first, ClauseTree.writtenToken .CCONJ "and", second]
  if direct then ClauseTree.nativePhrase .NOUN .projection (owner :: members)
  else ClauseTree.nativePhrase .NOUN .projection [owner, ClauseTree.nativePhrase .NOUN .projection members]

#guard (sharedNominalFixture .distributive).nominalFrames.any fun frames =>
  frames.map (fun frame => (frame.head.key, frame.headBinding.source.toList,
    (frame.modifierAt? .nmod).map (fun binding => (binding.value.key, binding.source.toList)))) ==
    [("first", [1, 0], some ("owner", [0, 0])),
     ("second", [1, 2], some ("owner", [0, 0]))]
#guard (sharedNominalFixture .collective).nominalFrames.isNone
#guard (sharedNominalFixture .unresolved).nominalFrames.isNone
#guard [1, 2, 3, 4].all fun fault => (sharedNominalFixture .distributive fault).nominalFrames.isNone

-- The same institution can qualify both offices within a containing
-- nominal. Keep their separate governed occurrences when rebasing.
#guard
  let group := (sharedNominalFixture .distributive).withDependency .nmod
  let offices := PhraseStructure.Tree.adjoin group.value.cat group.children
  let candidate : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
    (ClauseTree.writtenToken .NOUN "candidate").withObjectBinding
      (some (`candidate, ⟨"candidate"⟩))
  (ClauseTree.nativePhrase .NOUN .projection [offices, candidate]).nominalFrames.any fun frames =>
    match frames with
    | [frame] => frame.qualifications.map (fun edge =>
        (edge.governed.source.toList, edge.modifier.source.toList)) ==
        [([1], [0, 1, 0]), ([0, 1, 0], [0, 0, 0]),
         ([1], [0, 1, 2]), ([0, 1, 2], [0, 0, 0])]
    | _ => false

-- The numbered reader uses the original source head and modifier, not role
-- tags in a projected operand type. The same selected ObjectIds cannot
-- authorize a collective reading, wrong attachment or incomplete selection.
private def numberedNominalFixture (mode : AdjunctDistribution) (fault : Nat := 0) :=
  let bound := fun pos text name =>
    (ClauseTree.writtenToken pos text).withObjectBinding (some (name, (⟨name.toString⟩ : CnLaw.Objects.ObjectId)))
  let otherOwner := PhraseStructure.Tree.adjoin {
    linguistic := some (.lex .NOUN), dependency := some .nmod
  } [bound .PROPN "other" `other]
  let other := ClauseTree.nativePhrase .NOUN .projection [otherOwner, bound .NOUN "third" `third]
  sourceGroup [
    PhraseStructure.Tree.node {
      linguistic := some (.lex .NOUN)
      note := some { description := "", sourceAddress := some (some 900, .sentence "1" 1 [1]) }
    } [ClauseTree.writtenToken .PUNCT "a)", sharedNominalFixture mode fault],
    PhraseStructure.Tree.node {
      linguistic := some (.lex .NOUN)
      note := some { description := "", sourceAddress := some (some 900, .sentence "1" 1 [2]) }
    } [ClauseTree.writtenToken .PUNCT "b)", other]]

private def selectedNominal (values : List String := ["owner", "first", "second"])
    (origin : GornAddress := ⟨[1]⟩) (label : String := "a)") (shift : Bool := false) :
    NumberedSource CnLaw.Objects.ObjectId :=
  let token := fun (name : Option String) =>
    RoseTree.node { binding := name.map (fun x => (⟨x⟩ : CnLaw.Objects.ObjectId)) } []
  let empty := token none
  let first := RoseTree.node {} [
    empty,
    RoseTree.node {} [
      RoseTree.node {} [token values[0]?],
      RoseTree.node {} [token values[1]?, empty, token values[2]?]]]
  let first := if shift then RoseTree.node {} (empty :: first.children)
    else RoseTree.node {} (first.children ++ (values.drop 3).map (fun x => token (some x)))
  let second := RoseTree.node {} [
    empty, RoseTree.node {} [RoseTree.node {} [token (some "other")], token (some "third")]]
  ⟨some origin, [(label, first), ("b)", second)]⟩

#guard ((numberedNominalFixture .distributive).numberedQualifiedMembers? (selectedNominal) .nmod).map
  (List.map (List.map (fun (owner, member) => (owner.key, member.key)))) ==
    some [[("owner", "first"), ("owner", "second")], [("other", "third")]]
#guard ((numberedNominalFixture .collective).numberedQualifiedMembers? (selectedNominal) .nmod).isNone
#guard ((numberedNominalFixture .unresolved).numberedQualifiedMembers? (selectedNominal) .nmod).isNone
#guard [1, 2, 3, 4].all fun fault =>
  ((numberedNominalFixture .distributive fault).numberedQualifiedMembers? (selectedNominal) .nmod).isNone
#guard ((numberedNominalFixture .distributive).numberedQualifiedMembers?
  (selectedNominal ["owner", "first"]) .nmod).isNone
#guard ((numberedNominalFixture .distributive).numberedQualifiedMembers?
  (selectedNominal ["owner", "first", "second", "unrelated"]) .nmod).isNone
#guard ((numberedNominalFixture .distributive).numberedQualifiedMembers?
  (selectedNominal (origin := ⟨[]⟩)) .nmod).isNone
#guard ((numberedNominalFixture .distributive).numberedQualifiedMembers?
  (selectedNominal (label := "b)")) .nmod).isNone

#guard ((numberedNominalFixture .distributive).numberedQualifiedMembers?
  (selectedNominal (shift := true)) .nmod).isNone

-- Actual numbered predicates use the same frame reader as named coordinated
-- phrases: identical lexical spelling or object identity is not a role tag.
private def numberedPredicateFixture (fault : Bool := false)
    (mode : Option AdjunctDistribution := none) (attached : Bool := true)
    (objectFault : Bool := false) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let bound := fun pos text name =>
    (ClauseTree.writtenToken pos text).withObjectBinding (some (name, (⟨name.toString⟩ : CnLaw.Objects.ObjectId)))
  let clause := fun verb target role =>
    ClauseTree.nativePhrase .VERB .projection [
      bound .VERB "act" verb, (bound .NOUN "object" target).withDependency role]
  let item := fun n children => PhraseStructure.Tree.node {
    linguistic := some (.lex .VERB)
    note := some { description := "", sourceAddress := some (some 900, .sentence "1" 1 [n]) }
  } children
  let shared := match mode with
    | none => []
    | some distribution =>
      [PhraseStructure.Tree.adjoin {
         linguistic := some (.lex .ADP), note := some { description := "", adjunctDistribution := distribution }
       } [ClauseTree.writtenToken .ADP "under"],
       if attached then (ClauseTree.writtenToken .PUNCT ",").withDependency .punct
       else ClauseTree.writtenToken .PUNCT "."]
  sourceGroup [
    item 1 ([ClauseTree.writtenToken .PUNCT "A)"] ++ shared ++ [clause `act `one .obj,
      ClauseTree.writtenToken .CCONJ "and",
      (clause `act `two (if objectFault then .obl else .obj)).withDependency (if fault then .obj else .conj)]),
    item 2 [ClauseTree.writtenToken .PUNCT "B)", clause `act `three .obj]]

#guard (numberedPredicateFixture).numberedPredicateItemsAt? ⟨[1]⟩ |>.any fun items =>
  items.map (fun (_, label, frames) =>
    (label, frames.map (List.map (fun frame => (frame.headSource.toList, frame.predicate.map (·.key)))))) ==
      [("A)", some [([1, 0, 1, 0], some "act"), ([1, 0, 3, 0], some "act")]),
       ("B)", some [([1, 1, 1, 0], some "act")])]
#guard ((numberedPredicateFixture true).numberedPredicateItemsAt? ⟨[1]⟩).any fun items =>
  (items.head?.bind (fun (_, _, frames) => frames)).isNone &&
    (items[1]?.bind (fun (_, _, frames) => frames)).isSome
#guard ((numberedPredicateFixture).numberedPredicateItemsAt? ⟨[]⟩).isNone

-- A numbered item can carry a shared modifier directly above its clauses.
-- The same attachment graph supplies every actual occurrence, never a
-- neighboring numbered item. Non-distributive readings remain unresolved.
#guard (numberedPredicateFixture (mode := some .distributive)).numberedPredicateItemsAt? ⟨[1]⟩ |>.any fun items =>
  items.map (fun (_, _, frames) => frames.map (List.map (fun frame =>
    (frame.source.toList, (numberedPredicateFixture (mode := some .distributive)).sharedPredicateScopesAt
      frame.source |>.map GornAddress.toList)))) ==
      [some [([1, 0, 3], [[1, 0, 1]]), ([1, 0, 5], [[1, 0, 1]])],
       some [([1, 1], [])]]
#guard [AdjunctDistribution.collective, .unresolved].all fun mode =>
  ((numberedPredicateFixture (mode := some mode)).numberedPredicateItemsAt? ⟨[1]⟩).any fun items =>
    (items.head?.bind (fun (_, _, frames) => frames)).isNone &&
    (items[1]?.bind (fun (_, _, frames) => frames)).isSome
#guard ((numberedPredicateFixture (mode := some .distributive) (attached := false)).numberedPredicateItemsAt? ⟨[1]⟩).any fun items =>
  (items.head?.bind (fun (_, _, frames) => frames)).isNone &&
    (items[1]?.bind (fun (_, _, frames) => frames)).isSome

-- Identical action and object spellings are insufficient: each predicate
-- must preserve its own independently bound native object role.
private def numberedObjectKeys (fault : Bool) :=
  (numberedPredicateFixture (objectFault := fault)).numberedPredicateItemsAt? ⟨[1]⟩ |>.map
    (List.map fun (_, _, frames) => frames.map (List.map fun (frame : SourcePredicateFrame) =>
      (frame.headSource.toList, (frame.membersAt? .obj).map (List.map CnLaw.Objects.ObjectId.key))))

#guard numberedObjectKeys false ==
  some [some [([1, 0, 1, 0], some ["one"]), ([1, 0, 3, 0], some ["two"])],
        some [([1, 1, 1, 0], some ["three"])]]
#guard numberedObjectKeys true ==
  some [some [([1, 0, 1, 0], some ["one"]), ([1, 0, 3, 0], none)],
        some [([1, 1, 1, 0], some ["three"])]]
#guard (numberedPredicateFixture (objectFault := false)).components.map (·.text) ==
  (numberedPredicateFixture (objectFault := true)).components.map (·.text)

-- A direct conjunct can itself contain a coordination. Its outer shared
-- modifier attaches once to that conjunct, not separately to the nested
-- predicates as if they were its sisters.
private def nestedFirstSharedFixture : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let verb := ClauseTree.nativePhrase .VERB .projection
  let act := fun text => verb [ClauseTree.writtenToken .VERB text]
  let comma := (ClauseTree.writtenToken .PUNCT ",").withDependency .punct
  let scope := PhraseStructure.Tree.adjoin {
    linguistic := some (.lex .ADP)
    note := some { description := "", adjunctDistribution := .distributive }
  } [ClauseTree.writtenToken .ADP "scope"]
  let inside := verb [act "first", comma, (act "second").withDependency .conj]
  verb [scope, comma, inside, comma, (act "third").withDependency .conj]

#guard (nestedFirstSharedFixture.layout.tree? (nestedFirstSharedFixture.components.map (·.text))).any
  fun tree => tree.sharedAdjunctAttachments ==
    [⟨[0], [2], .distributive⟩, ⟨[0], [4], .distributive⟩]

-- The original shared modifier checker is reused for direct nominal
-- conjuncts, with exactly the same rejection of collective or bad scope.
#guard (sharedNominalFixture .distributive (direct := true)).nominalFrames.any fun frames =>
  frames.map (fun frame => (frame.head.key, frame.headBinding.source.toList,
    (frame.modifierAt? .nmod).map (fun binding => (binding.value.key, binding.source.toList)))) ==
    [("first", [1], some ("owner", [0, 0])),
     ("second", [3], some ("owner", [0, 0]))]
#guard (sharedNominalFixture .collective (direct := true)).nominalFrames.isNone
#guard (sharedNominalFixture .unresolved (direct := true)).nominalFrames.isNone
#guard [1, 2, 3, 4].all fun fault =>
  (sharedNominalFixture .distributive fault (direct := true)).nominalFrames.isNone

-- Coordinated lexical heads share the actual later grammatical object.
-- The same head-and-argument resolver reads both actions, without the
-- author supplying separate action tags or duplicated target lists.
private def lexicalPredicateFixture (objectFault : Bool := false) (conjFault : Bool := false) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let bound := fun pos text name =>
    (ClauseTree.writtenToken pos text).withObjectBinding (some (name, (⟨name.toString⟩ : CnLaw.Objects.ObjectId)))
  let verb := ClauseTree.nativePhrase .VERB .projection
  let heads := verb [bound .VERB "act" `act, ClauseTree.writtenToken .CCONJ "and",
    (bound .VERB "act" `act).withDependency (if conjFault then .obj else .conj)]
  let paired := verb [heads, (bound .NOUN "object" `shared).withDependency (if objectFault then .obl else .obj)]
  let independent := verb [bound .VERB "act" `act, (bound .NOUN "object" `other).withDependency .obj]
  let item := fun n children => PhraseStructure.Tree.node {
    linguistic := some (.lex .VERB)
    note := some { description := "", sourceAddress := some (some 900, .sentence "1" 1 [n]) }
  } children
  sourceGroup [item 1 [ClauseTree.writtenToken .PUNCT "a)", paired],
    item 2 [ClauseTree.writtenToken .PUNCT "b)", independent]]

private def lexicalObjectPaths (fault : Bool) (conjFault : Bool := false) :=
  (lexicalPredicateFixture fault conjFault).numberedPredicateItemsAt? ⟨[1]⟩ |>.map
    (List.map fun (_, _, frames) => frames.map (List.map fun (frame : SourcePredicateFrame) =>
      (frame.headSource.toList, (frame.memberBindingsAt? .obj).map
        (List.map (fun (binding : SourceBinding (Option CnLaw.Objects.ObjectId)) =>
          (binding.source.toList, binding.value.map CnLaw.Objects.ObjectId.key))))))

#guard lexicalObjectPaths false ==
  some [some [([1, 0, 1, 0, 0], some [([1, 0, 1, 1], some "shared")]),
              ([1, 0, 1, 0, 2], some [([1, 0, 1, 1], some "shared")])],
        some [([1, 1, 1, 0], some [([1, 1, 1, 1], some "other")])]]
#guard lexicalObjectPaths true ==
  some [some [([1, 0, 1, 0, 0], none), ([1, 0, 1, 0, 2], none)],
        some [([1, 1, 1, 0], some [([1, 1, 1, 1], some "other")])]]
#guard (lexicalPredicateFixture).predicateFrameAt? ⟨[1, 0]⟩ |>.isNone
#guard (lexicalPredicateFixture false true).numberedPredicateItemsAt? ⟨[1]⟩ |>.any fun items =>
  (items.head?.bind (fun (_, _, frames) => frames)).isNone &&
    (items[1]?.bind (fun (_, _, frames) => frames)).isSome

-- Category-valued source references remain grammatical members even if
-- their own isolated layout cannot reconstruct the enclosing source.
private def categoryToken (name : Lean.Name) (category : CnLaw.Objects.ObjectId) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  (ClauseTree.writtenToken .PROPN name.toString).withSourcePayload name none
    (some (.category ⟨"fixture.classification"⟩ category))

private def categoryCoordination : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  ClauseTree.nativePhrase .NOUN .projection [
    categoryToken `first ⟨"first"⟩, ClauseTree.writtenToken .CCONJ "or",
    (categoryToken `second ⟨"second"⟩).withDependency .conj]

#guard categoryCoordination.nominalArgumentBindings?.any fun argument =>
  argument.frames.isEmpty && argument.members.map (fun binding =>
    (binding.source.toList, binding.value, binding.referent)) ==
    [([0], none, some (.category ⟨"fixture.classification"⟩ ⟨"first"⟩)),
     ([2], none, some (.category ⟨"fixture.classification"⟩ ⟨"second"⟩))]

-- The nominal head list may be established while a qualification still
-- requires separate resolution. A real category or predicative modifier
-- must have an exact distributive edge to each head, never a guessed one.
private def sharedReferenceNominal (mode : AdjunctDistribution) (predicative : Bool)
    (wrongRole : Bool := false) : ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let scope := if predicative then
    PhraseStructure.Tree.adjoin {
      linguistic := some (.lex .VERB), dependency := some (if wrongRole then .obj else .acl),
      note := some { description := "", adjunctDistribution := mode }
    } [(categoryToken `issuer ⟨"issuer"⟩).withDependency .nsubj,
      (ClauseTree.writtenToken .VERB "issue").withObjectBinding (some (`issue, ⟨"issue"⟩))]
  else
    PhraseStructure.Tree.adjoin {
      linguistic := some (.lex .NOUN), dependency := some (if wrongRole then .obj else .nmod),
      note := some { description := "", adjunctDistribution := mode }
    } [categoryToken `issuer ⟨"issuer"⟩]
  let heads := ClauseTree.nativePhrase .NOUN .projection [
    (ClauseTree.writtenToken .NOUN "first").withObjectBinding (some (`first, ⟨"first"⟩)),
    ClauseTree.writtenToken .CCONJ "and",
    ((ClauseTree.writtenToken .NOUN "second").withObjectBinding (some (`second, ⟨"second"⟩))).withDependency .conj]
  ClauseTree.nativePhrase .NOUN .projection [scope, heads]

#guard [false, true].all fun predicative =>
  (sharedReferenceNominal .distributive predicative).nominalArgumentBindings?.any fun argument =>
    argument.members.map (fun binding => (binding.source.toList, binding.value.map CnLaw.Objects.ObjectId.key)) ==
      [([1,0], some "first"), ([1,2], some "second")] &&
    if predicative then argument.frames.isEmpty else
      argument.frames.length == 2 && argument.frames.all fun frame =>
        frame.attachments.any fun edge =>
          edge.governed == frame.headBinding && edge.role == .nmod && edge.attachment.toList == [0] &&
          match edge.facet with
          | .bound binding => binding.value.isNone &&
              binding.referent == some (.category ⟨"fixture.classification"⟩ ⟨"issuer"⟩)
          | .predication _ => false

#guard (sharedReferenceNominal .distributive true).nominalMembersWithAttachments.any fun members =>
  members.length == 2 && members.all fun member =>
    member.frame?.isNone && member.attachments.any fun edge =>
      edge.attachment.toList == [0] && edge.governedSource == member.headSource &&
        (match edge.facet with | some (.predication none) => true | _ => false)

#guard (sharedNominalFixture .distributive).nominalArgumentBindings?.any fun argument =>
  argument.members == argument.frames.map (·.headBinding.optionalObject)
#guard [1, 2, 3, 4].all fun fault =>
  (sharedNominalFixture .distributive fault).nominalArgumentBindings?.isNone
#guard [AdjunctDistribution.collective, .unresolved].all fun mode =>
  (sharedNominalFixture mode).nominalArgumentBindings?.isNone
#guard [false, true].all fun predicative =>
  [AdjunctDistribution.collective, .unresolved].all fun mode =>
    (sharedReferenceNominal mode predicative).nominalArgumentBindings?.isNone
#guard [false, true].all fun predicative =>
  (sharedReferenceNominal .distributive predicative true).nominalArgumentBindings?.isNone

-- An explicitly marked unbound support verb is transparent to the same
-- native predicate resolver. Do not infer this from the lexical spelling.
private def supportPredicateFixture (boundSupport : Bool := false)
    (wrongRole : Bool := false) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  let bound := fun pos text name =>
    (ClauseTree.writtenToken pos text).withObjectBinding (some (name, (⟨name.toString⟩ : CnLaw.Objects.ObjectId)))
  let verb := ClauseTree.nativePhrase .VERB .projection
  let support := if boundSupport then bound .VERB "perform" `independentSupport
    else ClauseTree.writtenToken .VERB "perform"
  let heads := verb [bound .VERB "modify" `change, ClauseTree.writtenToken .CCONJ "and",
    (bound .VERB "supplement" `supplement).withDependency .conj]
  verb [(bound .NOUN "law" `law).withDependency .obj,
    support.withDependency (if wrongRole then .obj else .compound),
    verb [(bound .ADV "partially" `partial).withDependency .advmod, heads]]

#guard (supportPredicateFixture).predicateFramesAt? ⟨[]⟩ |>.any fun frames =>
  frames.map (fun frame => (frame.headSource.toList, frame.predicate.map CnLaw.Objects.ObjectId.key,
    (frame.memberBindingsAt? .obj).map (List.map (fun binding => binding.source.toList)))) ==
      [([2,1,0], some "change", some [[0]]), ([2,1,2], some "supplement", some [[0]])]
#guard (supportPredicateFixture true).predicateFramesAt? ⟨[]⟩ |>.isNone
#guard (supportPredicateFixture false true).predicateFramesAt? ⟨[]⟩ |>.isNone

-- A04: the same source-frame and selected-payload reader preserves local
-- normative modality; an independent prohibition is not a failed grant.
private def modalAction (name : Lean.Name) (kind : CnLaw.NKind) :=
  (ClauseTree.writtenToken .VERB "act" : ClauseTree CnLaw.LegalModel.ReviewTypeBinding).withSourcePayload
    name (some ⟨name.toString⟩) none (some (.modality kind))

private def modalBranch (name : Lean.Name) (kind : CnLaw.NKind) (additional : Option CnLaw.NKind := none) :=
  ClauseTree.nativePhrase .VERB .projection
    ((additional.toList.map fun other => ((ClauseTree.writtenToken .AUX "aux").withSourcePayload
      `extra none none (some (.modality other))).withDependency .aux) ++
      [modalAction name kind,
       ((ClauseTree.writtenToken .NOUN "object").withObjectBinding
          (some (`object, ⟨"object"⟩))).withDependency .obj])

private def modalItem (n : Nat) (branch : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) :=
  PhraseStructure.Tree.node {
    linguistic := some (.lex .VERB)
    note := some { description := "", sourceAddress := some (some 900, .sentence "1" 1 [n]) }
  } [ClauseTree.writtenToken .PUNCT (toString n), branch]

-- Obtain the selected payload at each actual occurrence, not a hand-supplied
-- list of action identities. Only this test fixture constructs the selection.
private def modalSelection (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
    (wrong : Bool := false) : Option (NumberedSource SourcePayloadBinding) := do
  let some items := tree.numberedItemsAt? ⟨[1]⟩ | none
  return ⟨some ⟨[1]⟩, items.map fun (_, label, item) => (label,
    item.fold (β := RoseTree (SelectedNode SourcePayloadBinding)) fun node children =>
      let binding := node.cat.payloads.head?
      let binding := if wrong then binding.map (fun b => { b with declaration := some `forged }) else binding
      .node {binding} children)⟩

private def independentModes := sourceGroup [
  modalItem 1 (modalBranch `power .power), modalItem 2 (modalBranch `duty .duty),
  modalItem 3 (modalBranch `right .right), modalItem 4 (modalBranch `prohibit .prohibition)]

private def modalRead (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) (wrong : Bool := false) :=
  (modalSelection tree wrong).bind tree.numberedNormativeGroups?

#guard (modalRead independentModes).any fun items =>
  items.map (·.item.toList) == [[1,0],[1,1],[1,2],[1,3]] &&
  items.map (fun item => item.groups.map (fun groups => groups.flatMap fun group =>
    group.sourceFrames.map (·.modality?))) ==
    [some [some .power], some [some .duty], some [some .right], some [some .prohibition]] &&
  items.all fun item => item.contrasts.isEmpty && item.groups.any (fun groups =>
    groups.all (fun group => group.restrictions.isEmpty && group.targetIdentities == [⟨"object"⟩]))
#guard (modalSelection independentModes |>.bind independentModes.numberedGovernedItems?).isNone
#guard (modalRead independentModes true).isNone
-- A numbered roster requires multiple real siblings. Keep a valid independent
-- second item so that malformed modality and contrast checks reach the reader.
private def controlItem := modalItem 2 (modalBranch `control .power)
#guard (modalRead (sourceGroup [modalItem 1 (modalBranch `ambiguous .power (some .power)), controlItem])).isNone

private def contrastedModes (second : CnLaw.NKind) := sourceGroup [modalItem 1
  (PhraseStructure.Tree.node {
      linguistic := some (.lex .VERB), link := some (.contrast, some 0, some 2)
    } [modalBranch `first .power, ClauseTree.writtenToken .CCONJ "but", modalBranch `second second]), controlItem]

-- Structural contrast and independent modal meanings stay intact even when
-- a specialized grant-plus-prohibition reader can consume the actual link.
#guard [CnLaw.NKind.prohibition, .duty].all fun mode =>
  (modalRead (contrastedModes mode)).any fun items => match items with
    | [item, control] => item.contrasts.map (fun (a,b) => (a.toList,b.toList)) == [([1,0,1,0],[1,0,1,2])] &&
      item.groups.any (fun groups => groups.length == 2 && groups.all (·.restrictions.isEmpty) &&
        groups.flatMap (fun group => group.sourceFrames.map (·.modality?)) == [some .power, some mode]) &&
      control.item.toList == [1,1] && control.contrasts.isEmpty &&
      control.groups.any (fun groups => groups.length == 1 && groups.all (·.restrictions.isEmpty) &&
        groups.flatMap (fun group => group.sourceFrames.map (·.modality?)) == [some .power])
    | _ => false
#guard (modalSelection (contrastedModes .prohibition) |>.bind
    (contrastedModes .prohibition).numberedGovernedItems?).any fun items => match items with
  | [(_, .governed [clause]), (_, .governed [control])] => clause.restrictions.length == 1 &&
    clause.actions == [⟨"first"⟩] && clause.sourceFrames.map (·.modality?) == [some .power, some .prohibition] &&
    control.restrictions.isEmpty && control.actions == [⟨"control"⟩] &&
    control.sourceFrames.map (·.modality?) == [some .power]
  | _ => false
#guard (modalSelection (contrastedModes .duty) |>.bind
    (contrastedModes .duty).numberedGovernedItems?).isNone

-- A contradictory local modality and a repeated equal local modality both
-- fail the structural reader; neither is reinterpreted as absence.
#guard (modalRead (sourceGroup [modalItem 1 (modalBranch `contradictory .power (some .duty)), controlItem])).isNone
-- A neighboring item's selected payload cannot certify this item, even
-- with the original roster labels and matching object spelling.
#guard (do
  let selected : NumberedSource SourcePayloadBinding ← modalSelection independentModes
  let first : String × RoseTree (SelectedNode SourcePayloadBinding) ← selected.items[0]?
  let second : String × RoseTree (SelectedNode SourcePayloadBinding) ← selected.items[1]?
  let swapped := {selected with items := [(first.1,second.2),(second.1,first.2)] ++ selected.items.drop 2}
  independentModes.numberedNormativeGroups? swapped).isNone
#guard (do
  let selected ← modalSelection independentModes
  independentModes.numberedNormativeGroups? { selected with origin := some ⟨[]⟩ }).isNone
