import CnLaw.Kernel.Syntax.Model.ScopedMembers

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
