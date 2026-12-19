import Dependency
import Lean

/-! AI: Check the package's compiled phrase tree using Linglib's graph representation.
Edges describe containment, not inferred grammatical heads or a legal interpretation. -/
namespace LinglibPilot
open Lean

structure CompiledNode where
  parent : Option Nat
  word : Option String
  deriving FromJson

structure CompiledSentence where
  law : String
  edition : String
  article : String
  paragraph : String
  key : String
  quotation : String
  nodes : Array CompiledNode
  deriving FromJson

def checkCompiled (row : CompiledSentence) : Bool :=
  let n := row.nodes.size
  if h : 0 < n then
    let root : Fin n := ⟨0, h⟩
    let vertices := List.finRange n
    let nodes := row.nodes
    let result : Option Bool := do
      guard ((nodes[root]).parent.isNone && (nodes[root]).word.isNone)
      let arcs ← (vertices.drop 1).mapM fun v => do
        let p ← (nodes[v]).parent
        if hp : p < n then
          guard (p < v.val)
          return (⟨p, hp⟩, v, ())
        else none
      let hasChild (p : Fin n) := arcs.any (fun (head, _, _) => head == p)
      guard (vertices.all fun v =>
        match (nodes[v]).word with
        | some w => !w.isEmpty && !hasChild v
        | none => hasChild v)
      return graphIsTree root arcs &&
        String.join (nodes.toList.filterMap CompiledNode.word) == row.quotation
    result.getD false
  else false

def checkProjection (path : String) : IO Unit := do
  let source ← IO.FS.readFile path
  let rows : Array CompiledSentence ←
    match Json.parse source >>= fromJson? with
    | .ok rows => pure rows
    | .error problem => throw (IO.userError problem)
  if rows.isEmpty then throw (IO.userError "no compiled syntax rows")
  let identities := rows.toList.map fun row => (row.law, row.edition, row.article, row.paragraph, row.key)
  if !(decide identities.Nodup) then
    throw (IO.userError "duplicate compiled sentence identity")
  for row in rows do
    unless checkCompiled row do
      throw (IO.userError s!"compiled syntax mismatch at {row.law}/{row.edition}/{row.article}/{row.paragraph}/{row.key}")
  IO.println s!"Linglib: {rows.size} compiled syntax trees and ordered source quotations verified."

end LinglibPilot

def main : List String → IO Unit
  | [path] => LinglibPilot.checkProjection path
  | _ => throw (IO.userError "provide exactly one compiled syntax export")
