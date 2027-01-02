import CnLaw.Kernel.Syntax.Tree.Predication.ProofAssembly

namespace CnLaw.Syntax.Static.SparseWitnessChecks
open CnLaw

def label : Label := Artifact.literalLabel (.lex .NOUN) none false .unresolved

def program (firstName : Lean.Name) : Program Label Bindings :=
  [Artifact.literalRow (.token "alpha") label [firstName] none,
   Artifact.literalRow (.token "beta") label [`second] none,
   Artifact.literalRow (.branch 2) (Artifact.literalLabel .S none false .unresolved) [`root] none]

def prepared : Prepared Label Bindings :=
  (certify (program `first)).get (by decide +kernel)
def other : Prepared Label Bindings :=
  (certify (program `foreign)).get (by decide +kernel)

def sparse : prepared.index.CheckedSparseRows [1,0] :=
  checked_sparse_rows% prepared.index at [1,0]

theorem exactSparse : prepared.index.sparseRowsAt [1,0] = some sparse.val :=
  sparse.property

example : prepared.index.sparseRowsAt [9] = none := by
  have absent : (prepared.index.sparseRowsAt [9]).isNone = true := by decide +kernel
  cases found : prepared.index.sparseRowsAt [9] <;> simp_all

-- The exact same candidate is not evidence for a different order.
theorem wrongOrder : prepared.index.sparseRowsAt [0,1] ≠ some sparse.val := by
  intro claimed
  have texts := congrArg
    (Option.map (List.map fun row : Occurrence Label Bindings => row.row.shape)) claimed
  have lhs : (prepared.index.sparseRowsAt [0,1]).map
      (List.map fun row : Occurrence Label Bindings => row.row.shape) =
      some [Shape.token "alpha",Shape.token "beta"] := by decide +kernel
  have rhs : (some sparse.val).map
      (List.map fun row : Occurrence Label Bindings => row.row.shape) =
      some [Shape.token "beta",Shape.token "alpha"] := by decide +kernel
  rw [lhs,rhs] at texts
  contradiction

-- Equal text and equal coordinate do not authorize a different row.
theorem foreignRow : other.index.sparseRowsAt [1,0] ≠ some sparse.val := by
  intro claimed
  have names := congrArg
    (Option.map (List.map fun row : Occurrence Label Bindings => row.row.names)) claimed
  have lhs : (other.index.sparseRowsAt [1,0]).map
      (List.map fun row : Occurrence Label Bindings => row.row.names) =
      some [[`second],[`foreign]] := by decide +kernel
  have rhs : (some sparse.val).map
      (List.map fun row : Occurrence Label Bindings => row.row.names) =
      some [[`second],[`first]] := by decide +kernel
  rw [lhs,rhs] at names
  contradiction

#print axioms exactSparse
#print axioms wrongOrder
#print axioms foreignRow


private def shapeProjection (rows : List (Occurrence Label Bindings)) :
    List (Shape × Nat) := rows.map fun row => (row.row.shape,row.start)

theorem exactCompact : (prepared.index.sparseRowsAt [1,0]).map shapeProjection =
    some [(.token "beta",1),(.token "alpha",0)] :=
  checked_sparse_rows% prepared.index at [1,0]
    projecting shapeProjection as [(.token "beta",1),(.token "alpha",0)]

theorem fullCompactAgreement :
    shapeProjection sparse.val = [(.token "beta",1),(.token "alpha",0)] :=
  Option.some.inj ((sparse.project shapeProjection).symm.trans exactCompact)

example {db : Registry Bool} {key : ProvisionId} {s : Selected db key}
    (same : s.record.tree.index = prepared.index) :
    ∃ cursors : List (Cursor s), ([1,0] : List Nat).mapM (Cursor.at? s) = some cursors ∧
      cursors.map (·.id) = [1,0] ∧
      shapeProjection (cursors.map (·.node)) = [(.token "beta",1),(.token "alpha",0)] := by
  fail_if_success
    have bad := checked_sparse_rows% prepared.index at [1,0]
      projecting shapeProjection as [(.token "alpha",0),(.token "beta",1)]
  fail_if_success
    have bad := checked_sparse_rows% prepared.index at [9]
      projecting shapeProjection as [(.token "alpha",0)]
  fail_if_success
    have bad := s.cursors_fromProjection other.index same [1,0] shapeProjection
      [(.token "beta",1),(.token "alpha",0)]
      (checked_sparse_rows% other.index at [1,0]
        projecting shapeProjection as [(.token "beta",1),(.token "alpha",0)])
  exact s.cursors_fromProjection prepared.index same [1,0] shapeProjection
    [(.token "beta",1),(.token "alpha",0)] exactCompact

#print axioms exactCompact
#print axioms fullCompactAgreement


-- Arbitrary roster positions are certified by the same mapM evidence,
-- including an out-of-range position (which does not invent a row).
theorem firstExact : prepared.index.nodes[1]? = sparse.val[0]? := by
  simpa using sparse.lookupAt 0
theorem secondExact : prepared.index.nodes[0]? = sparse.val[1]? := by
  simpa using sparse.lookupAt 1
theorem missingAt : sparse.val[9]? = none := by
  have actual := sparse.lookupAt 9
  simpa using actual.symm

#print axioms firstExact
#print axioms secondExact
#print axioms missingAt


-- The same authenticated batch hydrates actual arbitrary selected cursors
-- in its checked order and with its checked literal source row.
example {db : Registry Bool} {key : ProvisionId} {s : Selected db key}
    (same : s.record.tree.index = prepared.index) :
    ∃ c : Cursor s, c.id = 1 ∧ c.node.row.shape = .token "beta" := by
  let row := sparse.val[0]?.get (by decide +kernel)
  have found : sparse.val[0]? = some row := (Option.some_get _).symm
  let cursor := sparse.cursorAt s same 0 1 row (by decide +kernel) found
  fail_if_success
    have bad := sparse.cursorAt s same 0 0 row (by decide +kernel) found
  let otherRow := sparse.val[1]?.get (by decide +kernel)
  fail_if_success
    have bad := sparse.cursorAt s same 0 1 otherRow (by decide +kernel) rfl
  refine ⟨cursor,rfl,?_⟩
  change row.row.shape = .token "beta"
  decide +kernel


private abbrev markerBinding : SourcePayloadBinding :=
  ⟨some `marker,none,none,some (.viewpoint .perfective)⟩
private def roleProgram : Program Label Bindings :=
  [Artifact.literalRow (.token "prior") (Artifact.literalLabel (.lex .ADV) (some .advmod)
    false .unresolved) [`marker] (some [markerBinding]),
   Artifact.literalRow (.token "result") label [`result] none,
   Artifact.literalRow (.branch 2) (Artifact.literalLabel .S none false .unresolved) [`root] none]
private def rolePrepared : Prepared Label Bindings :=
  (certify roleProgram).get (by decide +kernel)
private def roleRows : rolePrepared.index.CheckedSparseRows [0,1,2] :=
  checked_sparse_rows% rolePrepared.index at [0,1,2]
private def roleRow : Occurrence Label Bindings := roleRows.val[0]?.get (by decide +kernel)
private abbrev roleCursor {db : Registry Bool} {key : ProvisionId} (s : Selected db key)
    (same : s.record.tree.index = rolePrepared.index) : Cursor s :=
  roleRows.cursorAt s same 0 0 roleRow (by decide +kernel) (Option.some_get _).symm

theorem generatedSourceRole {db : Registry Bool} {key : ProvisionId} (s : Selected db key)
    (same : s.record.tree.index = rolePrepared.index) :
    Cursor.roleMeaningsIn [roleCursor s same] .advmod (fun _ => true) =
      .ok [(roleCursor s same,markerBinding)] := by
  -- Actual role reader, not a token or spelling match. Wrong role and
  -- wrong accepted filter cannot receive a positive role receipt.
  fail_if_success
    have bad : Cursor.roleMeaningsIn [roleCursor s same] .obj (fun _ => true) =
        .ok [(roleCursor s same,markerBinding)] :=
      assemble_source_fact rolePrepared.index, [0,1,2], s, same, (fun _ => true)
  fail_if_success
    have bad : Cursor.roleMeaningsIn [roleCursor s same] .advmod (fun _ => false) =
        .ok [(roleCursor s same,markerBinding)] :=
      assemble_source_fact rolePrepared.index, [0,1,2], s, same, (fun _ => false)
  fail_if_success
    have bad : (roleCursor s same).node.row.grammar.category = .lex .NOUN :=
      assemble_source_fact rolePrepared.index, [0,1,2], s, same, (fun _ => true)
  fail_if_success
    have bad : (roleCursor s same).node.row.grammar.category = .lex .ADV :=
      assemble_source_fact other.index, [0,1], s, same, (fun _ => true)
  exact assemble_source_fact rolePrepared.index, [0,1,2], s, same, (fun _ => true)

#print axioms generatedSourceRole


-- A previously authenticated arbitrary cursor is not required to reduce to
-- the generated cursor constructor. It must have the same selected source
-- and exact coordinate, and the actual payload and role remain checked.
theorem generatedAnchoredSourceRole {db : Registry Bool} {key : ProvisionId}
    (s : Selected db key) (same : s.record.tree.index = rolePrepared.index)
    (cursor other : Cursor s) (coordinate : cursor.id = 0) :
    Cursor.roleMeaningsIn [cursor] .advmod (fun _ => true) = .ok [(cursor,markerBinding)] := by
  fail_if_success
    have bad : Cursor.roleMeaningsIn [other] .advmod (fun _ => true) = .ok [(other,markerBinding)] :=
      assemble_source_fact_at rolePrepared.index, [0,1,2], s, same, (fun _ => true), other, coordinate
  fail_if_success
    have bad : Cursor.roleMeaningsIn [cursor] .obj (fun _ => true) = .ok [(cursor,markerBinding)] :=
      assemble_source_fact_at rolePrepared.index, [0,1,2], s, same, (fun _ => true), cursor, coordinate
  exact assemble_source_fact_at rolePrepared.index, [0,1,2], s, same, (fun _ => true), cursor, coordinate

#print axioms generatedAnchoredSourceRole

end CnLaw.Syntax.Static.SparseWitnessChecks
