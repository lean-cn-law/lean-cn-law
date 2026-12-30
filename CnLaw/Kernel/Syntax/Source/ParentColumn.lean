/-! The reverse direction of the checked postorder child edges. This is one
column of the selected source index, not another tree or another edition. -/
namespace CnLaw.Syntax.Static.ParentColumn

private def assign (table : Array Nat) (edge : Nat × Nat) : Option (Array Nat) :=
  if h : edge.1 < table.size then
    if edge.1 < edge.2 ∧ edge.2 < table.size ∧ table[edge.1] = table.size then
      some (table.set edge.1 edge.2 h)
    else none
  else none

private theorem assign_spec {table next : Array Nat} {i p : Nat}
    (done : assign table (i,p) = some next) :
    next.size = table.size ∧ next[i]? = some p ∧ table[i]? = some table.size ∧
      ∀ j, j ≠ i → next[j]? = table[j]? := by
  unfold assign at done
  split at done
  · rename_i h
    split at done
    · rename_i valid
      have eq : table.set i p h = next := Option.some.inj done
      subst next
      refine ⟨by simp, Array.getElem?_set_self h, ?_, ?_⟩
      · simpa [h] using congrArg some valid.2.2
      · intro j ne
        exact Array.getElem?_set_ne h (Ne.symm ne)
    · contradiction
  · contradiction

private theorem fold_spec (edges : List (Nat × Nat)) (table result : Array Nat)
    (done : edges.foldlM assign table = some result) :
    result.size = table.size ∧ ∀ i p, p < table.size →
      (result[i]? = some p ↔ table[i]? = some p ∨ (i,p) ∈ edges) := by
  induction edges generalizing table result with
  | nil =>
    simp at done
    subst result
    simp
  | cons edge edges ih =>
    rcases edge with ⟨child,parent⟩
    simp only [List.foldlM_cons] at done
    cases h : assign table (child,parent) with
    | none => simp [h] at done
    | some next =>
      simp only [h] at done
      obtain ⟨size, hit, vacant, other⟩ := assign_spec h
      obtain ⟨resultSize, spec⟩ := ih next result done
      refine ⟨resultSize.trans size, ?_⟩
      intro i p bound
      rw [spec i p (by simpa [size] using bound)]
      by_cases same : i = child
      · subst i
        simp [hit, vacant, List.mem_cons, eq_comm]
        omega
      · rw [other i same]
        simp [List.mem_cons, same]

private def step (children : α → List Nat) (state : Array Nat × Nat) (node : α) :
    Option (Array Nat × Nat) := do
  let (table,parent) := state
  let next ← (children node).foldlM (fun table child => assign table (child,parent)) table
  return (next,parent+1)

/-- A specification over direct source edges, used in proof only. The
runtime builder streams the existing array and never materializes this list. -/
private def edges (children : α → List Nat) : List α → Nat → List (Nat × Nat)
  | [], _ => []
  | node :: rest, parent => (children node).map (fun child => (child,parent)) ++
    edges children rest (parent+1)

private theorem fold_edges (children : α → List Nat) (nodes : List α)
    (table : Array Nat) (parent : Nat) :
    (nodes.foldlM (step children) (table,parent)).map Prod.fst =
      (edges children nodes parent).foldlM assign table := by
  induction nodes generalizing table parent with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.foldlM_cons, edges, List.foldlM_append, List.foldlM_map, step]
    cases h : (children node).foldlM (fun t child => assign t (child,parent)) table with
    | none => simp [h]
    | some output => simpa using ih output (parent+1)

private theorem mem_edges (children : α → List Nat) (nodes : List α)
    (base child parent : Nat) :
    (child,parent) ∈ edges children nodes base ↔
      ∃ i node, nodes[i]? = some node ∧ parent = base+i ∧ child ∈ children node := by
  induction nodes generalizing base with
  | nil => simp [edges]
  | cons node rest ih =>
    rw [edges, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨i,member,equal⟩ | ⟨i,other,found,position,member⟩)
      · cases equal
        exact ⟨0,node,by simp,by simp,member⟩
      · exact ⟨i+1,other,by simpa using found,by omega,member⟩
    · rintro ⟨i,other,found,position,member⟩
      cases i with
      | zero =>
        simp at found
        subst other
        left
        exact ⟨child,member,by simp [position]⟩
      | succ i =>
        right
        exact ⟨i,other,by simpa using found,by omega,member⟩

/-- All entries except the unique final root must have an actual parent.
The array size is the root sentinel, which cannot be a valid parent id. -/
def build (nodes : Array α) (children : α → List Nat) : Option (Array Nat) :=
  ((nodes.foldlM (step children) (Array.replicate nodes.size nodes.size,0)).map Prod.fst).filter
    (fun table => nodes.size > 0 && table.size == nodes.size &&
      table[nodes.size-1]? == some nodes.size && table.all (· < nodes.size) 0 (nodes.size-1))

/-- Each successful cell is exactly a direct child edge of the input nodes.
No lookup can manufacture an edge, and every input edge is represented.
Both bounds and duplicate input edges are checked by the same builder. -/
theorem build_exact {nodes : Array α} {children : α → List Nat} {table : Array Nat}
    (built : build nodes children = some table) (child parent : Nat) (bound : parent < nodes.size) :
    table[child]? = some parent ↔ ∃ node, nodes[parent]? = some node ∧ child ∈ children node := by
  have h := Option.eq_some_of_filter_eq_some built
  rw [← Array.foldlM_toList, fold_edges] at h
  have spec := (fold_spec (edges children nodes.toList 0)
    (Array.replicate nodes.size nodes.size) table h).2 child parent (by simpa using bound)
  rw [spec]
  simp only [Array.getElem?_replicate]
  have empty : (if child < nodes.size then some nodes.size else none) ≠ some parent := by
    split <;> simp [Nat.ne_of_gt bound]
  simp only [empty, false_or]
  rw [mem_edges]
  constructor
  · rintro ⟨i,node,found,position,member⟩
    simp at position
    subst i
    exact ⟨node,by simpa using found,member⟩
  · rintro ⟨node,found,member⟩
    exact ⟨parent,node,by simpa using found,by simp,member⟩

/-- Constant-time lookup in the same selected postorder index. -/
def at? (table : Array Nat) (child : Nat) : Option Nat := do
  let parent ← table[child]?
  if child < parent && parent < table.size then some parent else none

end CnLaw.Syntax.Static.ParentColumn
