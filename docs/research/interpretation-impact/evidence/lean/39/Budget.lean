namespace Budget39
variable {X I V A : Type}

/-- An observable change on one coordinate, holding all other coordinates fixed. -/
def isolates (attr : X → I → V) (out : X → A) (i : I) (x y : X) :=
  attr x i ≠ attr y i ∧ (∀ j, j ≠ i → attr x j = attr y j) ∧ out x ≠ out y

def seen (attr : X → I → V) (out : X → A) (xs : List X) (i : I) :=
  ∃ x ∈ xs, ∃ y ∈ xs, isolates attr out i x y

theorem lengths {B : Type} (p : B → Bool) (xs : List B) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter,h] <;> omega

theorem split {attr : X → I → V} {out : X → A} {xs : List X} {j : I}
    (p : X → Bool) (ok : ∀ a b, isolates attr out j a b → p a = p b)
    (w : seen attr out xs j) :
    seen attr out (xs.filter p) j ∨ seen attr out (xs.filter (fun x => !(p x))) j := by
  obtain ⟨x,hx,y,hy,d⟩ := w
  have eq := ok x y d
  cases h : p x with
  | true => exact .inl ⟨x,List.mem_filter.mpr ⟨hx,h⟩,y,List.mem_filter.mpr ⟨hy,eq.symm.trans h⟩,d⟩
  | false =>
    have u := eq.symm.trans h
    exact .inr ⟨x,List.mem_filter.mpr ⟨hx,by simp [h]⟩,y,List.mem_filter.mpr ⟨hy,by simp [u]⟩,d⟩

/-- No independence or full Cartesian product is assumed. -/
theorem budget (attr : X → I → V) (out : X → A) (n : Nat)
    (axes : List I) (xs : List X) (someRow : ∃ x, x ∈ xs)
    (nodup : axes.Nodup) (fuel : axes.length ≤ n)
    (cover : ∀ i ∈ axes, seen attr out xs i) :
    axes.length + 1 ≤ xs.length := by
  classical
  induction n generalizing axes xs with
  | zero =>
    obtain ⟨x,hx⟩ := someRow
    have := List.length_pos_of_mem hx
    omega
  | succ n ih =>
    cases axes with
    | nil =>
      obtain ⟨x,hx⟩ := someRow
      exact List.length_pos_of_mem hx
    | cons i rest =>
      obtain ⟨x,hx,y,hy,d⟩ := cover i (by simp)
      let p := fun w => decide (attr x i = attr w i)
      let l := xs.filter p
      let r := xs.filter (fun w => !(p w))
      have lx : x ∈ l := List.mem_filter.mpr ⟨hx,by simp [p]⟩
      have ry : y ∈ r := List.mem_filter.mpr ⟨hy,by simp [p,d.1]⟩
      let q := fun j => decide (seen attr out l j)
      have nd := List.nodup_cons.mp nodup
      have more := Nat.le_of_succ_le_succ fuel
      have left := ih (rest.filter q) l ⟨x,lx⟩ (nd.2.filter _)
        (Nat.le_trans (List.length_filter_le _ _) more)
        (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
      have right : ∀ j ∈ rest.filter (fun w => !(q w)), seen attr out r j := by
        intro j hj
        obtain ⟨mem,no⟩ := List.mem_filter.mp hj
        have ne : i ≠ j := fun eq => nd.1 (eq.symm ▸ mem)
        have stay : ∀ a b, isolates attr out j a b → p a = p b := by
          intro a b h
          simp [p,h.2.1 i ne]
        refine (split p stay (cover j (by simp [mem]))).resolve_left ?_
        change (!(decide (seen attr out l j))) = true at no
        simpa using no
      have rr := ih _ r ⟨y,ry⟩ (nd.2.filter _) (Nat.le_trans (List.length_filter_le _ _) more) right
      have a := lengths q rest
      have b : l.length + r.length = xs.length := lengths p xs
      rw [List.length_cons]
      omega

theorem lower (attr : X → I → V) (out : X → A) (axes : List I) (xs : List X)
    (active : ∃ i, i ∈ axes) (nodup : axes.Nodup)
    (cover : ∀ i ∈ axes, seen attr out xs i) :
    axes.length + 1 ≤ xs.length := by
  obtain ⟨i,m⟩ := active
  obtain ⟨x,hx,_⟩ := cover i m
  exact budget attr out axes.length axes xs ⟨x,hx⟩ nodup (Nat.le_refl _) cover

theorem star (attr : X → I → V) (out : X → A) (axes : List I) (base : X) (leaf : I → X)
    (valid : ∀ i ∈ axes, isolates attr out i base (leaf i)) :
    ∃ xs : List X, xs.length = axes.length + 1 ∧ ∀ i ∈ axes, seen attr out xs i := by
  refine ⟨base :: axes.map leaf,by simp,?_⟩
  intro i hi
  exact ⟨base,by simp,leaf i,List.mem_cons_of_mem _ (List.mem_map_of_mem hi),valid i hi⟩
end Budget39

#print axioms Budget39.lengths
#print axioms Budget39.split
#print axioms Budget39.budget
#print axioms Budget39.lower
#print axioms Budget39.star
