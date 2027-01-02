-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

/-! Test-only positions projected from the certified static source index.
The original tree is not reconstructed, and no legal semantics are inferred. -/
namespace CnLaw.Semantics.Constitution.Tests.Sources.Geometry
open CnLaw.Syntax.Static

structure Position where
  id : Nat
  parent : Option Nat
  first : Nat
  stop : Nat
  phrase : Bool

structure View where
  positions : List Position
  characters : Array Char

def View.text (geometry : View) (position : Position) : String :=
  String.ofList (geometry.characters.extract position.first position.stop).toList

def ofIndex (index : Index Label Bindings) : Option View := do
  guard (!index.nodes.isEmpty)
  let characters := index.text.toList.toArray
  let mut parents : Array (Option Nat) := Array.replicate index.nodes.size none
  for id in [:index.nodes.size] do
    let node ← index.nodes[id]?
    guard (node.first ≤ node.stop && node.stop ≤ characters.size)
    for child in node.children do
      guard (child < id && child < parents.size && (parents[child]?).join.isNone)
      parents := parents.set! child (some id)
  let positions ← (List.range index.nodes.size).mapM fun id => do
    let node ← index.nodes[id]?
    let parent ← parents[id]?
    guard (parent.isSome == (id + 1 < index.nodes.size))
    return { id, parent, first := node.first, stop := node.stop, phrase := !node.children.isEmpty }
  return ⟨positions,characters⟩

def View.markerUnder (geometry : View) (phrase marker : String) : Bool :=
  geometry.positions.any fun owner => owner.phrase && geometry.text owner == phrase &&
    geometry.positions.any (fun leaf => !leaf.phrase && geometry.text leaf == marker && leaf.parent == some owner.id)

def View.scopedMarker (geometry : View) (phrase marker : String)
    (siblings : List String) (within : Bool) : Bool :=
  geometry.positions.any fun owner =>
    let expectedParent := if within then some owner.id else owner.parent
    owner.phrase && owner.parent.isSome && geometry.text owner == phrase &&
    geometry.positions.any (fun leaf => !leaf.phrase && geometry.text leaf == marker && leaf.parent == some owner.id) &&
    siblings.all (fun name => geometry.positions.any (fun child =>
      child.parent == expectedParent && geometry.text child == name))

def View.hasSpan (v : View) (word : String) : Bool :=
  v.positions.any fun p => v.text p == word

def View.siblings (v : View) (a b : String) : Bool :=
  v.positions.any fun left =>
    left.parent.isSome && v.text left == a && v.positions.any fun right =>
      left.id != right.id && left.parent == right.parent && v.text right == b

def View.tokens (v : View) : List String :=
  (v.positions.filter (!·.phrase)).map v.text

-- Character offsets must not be mistaken for UTF-8 byte offsets.
#guard (View.text ⟨[],"甲𠮷乙".toList.toArray⟩ ⟨0,none,1,2,false⟩) == "𠮷"
#guard (ofIndex ({} : Index Label Bindings)).isNone

end CnLaw.Semantics.Constitution.Tests.Sources.Geometry
