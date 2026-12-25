import CnLaw.Kernel.Syntax.Model.ScopedMembers
import CnLaw.Kernel.Syntax.Query.Evidence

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
private def sourceItem (address : CnLaw.LawSource.ArticlePosition) (label verb : String) :
    ClauseTree CnLaw.LegalModel.ReviewTypeBinding :=
  PhraseStructure.Tree.node {
    linguistic := some (.lex .VERB)
    note := some { description := "", sourceAddress := some (900, address) }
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
    (mode : AdjunctDistribution) (fault : Nat := 0) :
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
  let group := ClauseTree.nativePhrase .NOUN .projection [first, ClauseTree.writtenToken .CCONJ "and", second]
  ClauseTree.nativePhrase .NOUN .projection [owner, group]

#guard (sharedNominalFixture .distributive).nominalFrames.any fun frames =>
  frames.map (fun frame => (frame.head.key, frame.headBinding.source.toList,
    (frame.modifierAt? .nmod).map (fun binding => (binding.value.key, binding.source.toList)))) ==
    [("first", [1, 0], some ("owner", [0, 0])),
     ("second", [1, 2], some ("owner", [0, 0]))]
#guard (sharedNominalFixture .collective).nominalFrames.isNone
#guard (sharedNominalFixture .unresolved).nominalFrames.isNone
#guard [1, 2, 3, 4].all fun fault => (sharedNominalFixture .distributive fault).nominalFrames.isNone
