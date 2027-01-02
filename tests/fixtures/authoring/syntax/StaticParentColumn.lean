import CnLaw.Kernel.Syntax.Tree.Static

namespace StaticParentColumnFixture
open CnLaw CnLaw.Syntax.Static

private def leaf (word : String) : Row Unit Unit := {shape := .token word, grammar := ()}
private def branch (n : Nat) : Row Unit Unit := {shape := .branch n, grammar := ()}

-- Compare against the old linear postorder search on ordinary checked
-- source geometry. Names, text offsets and ordering are not changed.
private def oldParent (index : Index Unit Unit) (i : Nat) : Option Nat := do
  for j in [i+1:index.nodes.size] do
    let n ← index.nodes[j]?
    if n.children.contains i then return j
  none

private def checks : Bool := (show Option Bool from do
  let tree ← certify [leaf "a",leaf "b",branch 2,leaf "c",branch 2]
  let index := tree.index
  return index.text == "abc" && index.parents == #[2,2,4,4,5] &&
    (List.range 6).all (fun i => ParentColumn.at? index.parents i == oldParent index i) &&
    ParentColumn.at? index.parents 4 == none && ParentColumn.at? index.parents 5 == none &&
    index.nodes[2]?.any (fun row => row.start == 0 && row.first == 0 && row.stop == 2 && row.children == [0,1]) &&
    index.nodes[4]?.any (fun row => row.start == 0 && row.first == 0 && row.stop == 3 && row.children == [2,3])).getD false
#guard checks

private def selectedChecks : Bool := (show Option Bool from do
  let token := fun word => ({shape := .token word, grammar := {category := .lex .NOUN}} : Row Label Bindings)
  let group := ({shape := .branch 2, grammar := {category := .lex .NOUN}} : Row Label Bindings)
  let sentence := ({shape := .branch 2, grammar := {category := .S}} : Row Label Bindings)
  let tree ← certify [token "a",token "b",group,token "c",sentence]
  let key : ProvisionId := ⟨"fixture"⟩
  let ref : Edition.Reference := ⟨"fixture","initial"⟩
  let site : Site := ⟨key,⟨"fixture","digest",1,[1]⟩,.paragraph "1",
    LawSource.SourceText.inEdition ref 1 "1" "abc"⟩
  let archive : Archive Bool Label Bindings :=
    { reference := fun _ => some ref
      corpus := fun _ _ => some site
      record := fun _ _ => .ok ⟨site,tree⟩ }
  let selected ← (select archive key (.unique false ref)).toOption
  for i in [0:tree.index.nodes.size] do
    let c ← Cursor.at? selected i
    guard (c.parent?.map (·.id) == ParentColumn.at? tree.index.parents i)
    if let some parent := c.parent? then
      guard (parent.node.children.contains i && parent.node.start ≤ c.node.start)
  let root ← Cursor.at? selected 4
  let forged := tree.index.parents.set! 0 4
  let rebuilt ← ParentColumn.build tree.index.nodes (·.children)
  return root.parent?.isNone && (Cursor.at? selected 5).isNone &&
    ParentColumn.at? forged 0 == some 4 && rebuilt == tree.index.parents && forged != rebuilt).getD false
#guard selectedChecks

-- A different in-bounds parent array cannot be certified for the same
-- selected raw rows. This is the existing Prepared evidence contract.
example (tree : Prepared Label Bindings) (other : Index Label Bindings)
    (claimed : prepare tree.rows = some other) : other.parents = tree.index.parents := by
  exact congrArg Index.parents (Option.some.inj (claimed.symm.trans tree.checked))

-- The constructor checks exactly the input edges, including those that a
-- caller could otherwise forge in an unvalidated raw index.
#guard ParentColumn.build (#[[],[],[0,1]] : Array (List Nat)) id == some #[2,2,3]
#guard (ParentColumn.build (#[[],[0],[0,1]] : Array (List Nat)) id).isNone -- multiple parents
#guard (ParentColumn.build (#[[],[0,0]] : Array (List Nat)) id).isNone -- duplicate edge
#guard (ParentColumn.build (#[[1],[0]] : Array (List Nat)) id).isNone -- cycle / backward edge
#guard (ParentColumn.build (#[[0]] : Array (List Nat)) id).isNone -- self parent
#guard (ParentColumn.build (#[[],[2]] : Array (List Nat)) id).isNone -- out of range
#guard (ParentColumn.build (#[[],[]] : Array (List Nat)) id).isNone -- dangling root
#guard (ParentColumn.build (#[] : Array (List Nat)) id).isNone
#guard ParentColumn.at? #[0] 0 == none -- malformed raw self edge
#guard ParentColumn.at? #[7,2] 0 == none -- malformed raw edge
#guard ParentColumn.at? #[1,2] 1 == none -- root
#print axioms CnLaw.Syntax.Static.ParentColumn.build_exact

end StaticParentColumnFixture
