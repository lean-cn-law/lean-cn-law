import EvidenceSet

/- Per-input certificates, with truthful answers of unit cost. A list can
   contain repeated questions and even IDs outside the roster. Neither helps.
   This does not price the search for a short certificate. -/
namespace S3Ask

theorem length_bound {xs ys : List Nat} (nx : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nx
    have mem : a ∈ ys := sub (by simp)
    have sub' : xs ⊆ ys.erase a := by
      intro i hi
      have ne : i ≠ a := fun e => fresh (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hi))
    have step := ih nd sub'
    rw [List.length_erase_of_mem mem] at step
    have pos := List.length_pos_iff_exists_mem.mpr ⟨a,mem⟩
    simp only [List.length_cons]
    omega

theorem cut {xs : List Nat} (d : xs.Nodup) (f : Status) :
    (xs.filter f).Nodup := d.sublist List.filter_sublist

theorem split_length (xs : List Nat) (f : Status) :
    (xs.filter f).length + (xs.filter fun x => !(f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> simp [h] <;> omega

theorem choose_with {xs : List Nat} (d : xs.Nodup) {x k : Nat}
    (mem : x ∈ xs) (pos : 0 < k) (enough : k ≤ xs.length) :
    ∃ qs : List Nat, qs ⊆ xs ∧ x ∈ qs ∧ qs.Nodup ∧ qs.length = k := by
  let ys := (xs.erase x).take (k-1)
  have ysx : ys ⊆ xs.erase x := List.take_subset _ _
  have sub : ys ⊆ xs := ysx.trans List.erase_subset
  have ysn : ys.Nodup := (List.Nodup.erase x d).sublist (List.take_sublist ..)
  have fresh : x ∉ ys := fun h => d.not_mem_erase (ysx h)
  have len : ys.length = k-1 := List.length_take_of_le (by
    rw [List.length_erase_of_mem mem]; omega)
  refine ⟨x :: ys,?_,by simp,List.nodup_cons.mpr ⟨fresh,ysn⟩,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with e|m
    · exact e.symm ▸ mem
    · exact sub m
  · simp only [List.length_cons,len]
    omega

def optimum (p : Port) (v : Status) (m : Nat) :=
  (∃ q, fixes p v q ∧ q.length = m) ∧ ∀ q, fixes p v q → m ≤ q.length

theorem yes_cost (p : Port) (v : Status) (nd : p.ids.Nodup) (pos : 0 < p.k)
    (ok : can p v) : optimum p v p.k := by
  constructor
  · obtain ⟨x,hx,hv⟩ := ok.2
    have hx' : x ∈ alive p v :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1,hv⟩
    obtain ⟨q,sub,hit,d,len⟩ := choose_with (cut nd v) hx' pos ok.1
    refine ⟨q,(positive p v q ok).mpr ⟨?_,x,hx,by simp [low,hit,hv]⟩,len⟩
    rw [← len]
    apply length_bound d
    intro i hi
    have keep := List.mem_filter.mp (sub hi)
    exact List.mem_filter.mpr ⟨keep.1,by simp [low,hi,keep.2]⟩
  · intro q test
    have len := ((positive p v q ok).mp test).1
    apply Nat.le_trans len
    apply length_bound (cut nd (low v q))
    intro i hi
    have kept := (List.mem_filter.mp hi).2
    exact Classical.byContradiction fun miss => by simp [low,miss] at kept

def failed (p : Port) (v : Status) := p.ids.filter fun i => !(v i)
def quota (p : Port) := p.ids.length + 1 - p.k

theorem count_fails (p : Port) (v : Status) :
    (alive p v).length < p.k ↔ quota p ≤ (failed p v).length := by
  have partition := split_length p.ids v
  unfold alive failed quota
  omega

theorem no_cost_bound (p : Port) (v : Status) (q : List Nat) (nd : p.ids.Nodup)
    (no : ¬can p v) (test : fixes p v q) :
    ((alive p v).length < p.k ∧ quota p ≤ q.length) ∨
    ((¬∃ x ∈ candidates p, v x = true) ∧ (candidates p).length ≤ q.length) := by
  have blocked := (negative p v q no).mp test
  by_cases e : (alive p (high v q)).length < p.k
  · have many := (count_fails ..).mp e
    have sub : failed p (high v q) ⊆ failed p v ∧ failed p (high v q) ⊆ q := by
      have both : ∀ i ∈ failed p (high v q), i ∈ failed p v ∧ i ∈ q := by
        intro i hi
        have h := List.mem_filter.mp hi
        by_cases hit : i ∈ q
        · exact ⟨List.mem_filter.mpr ⟨h.1,by simpa [high,hit] using h.2⟩,hit⟩
        · simp [high,hit] at h
      exact ⟨fun i hi => (both i hi).1,fun i hi => (both i hi).2⟩
    have d : (failed p (high v q)).Nodup := cut nd _
    exact .inl ⟨(count_fails ..).mpr (Nat.le_trans many (length_bound d sub.1)),
      Nat.le_trans many (length_bound d sub.2)⟩
  · have gone : ∀ x ∈ candidates p, x ∈ q ∧ v x ≠ true := by
      intro x hx
      have ne : high v q x ≠ true := fun good =>
        blocked ⟨Nat.le_of_not_gt e,x,hx,good⟩
      by_cases hit : x ∈ q
      · exact ⟨hit,by simpa [high,hit] using ne⟩
      · simp [high,hit] at ne
    exact .inr ⟨fun ⟨x,hx,hv⟩ => (gone x hx).2 hv,
      length_bound (cut nd _) (fun x hx => (gone x hx).1)⟩

theorem short_by_count (p : Port) (v : Status) (nd : p.ids.Nodup)
    (no : ¬can p v) (small : (alive p v).length < p.k) :
    ∃ q, fixes p v q ∧ q.length = quota p := by
  let q := (failed p v).take (quota p)
  have sub : q ⊆ failed p v := List.take_subset _ _
  have d : q.Nodup := (cut nd _).sublist (List.take_sublist ..)
  have len : q.length = quota p := List.length_take_of_le ((count_fails ..).mp small)
  refine ⟨q,(negative p v q no).mpr ?_,len⟩
  intro yes
  apply Nat.not_lt_of_ge yes.1
  apply (count_fails ..).mpr
  rw [← len]
  apply length_bound d
  intro i hi
  have x := List.mem_filter.mp (sub hi)
  exact List.mem_filter.mpr ⟨x.1,by simpa [high,hi] using x.2⟩

theorem short_by_pool (p : Port) (v : Status)
    (no : ¬can p v) (noneLive : ¬∃ x ∈ candidates p, v x = true) :
    fixes p v (candidates p) := by
  apply (negative p v _ no).mpr
  rintro ⟨_,x,hx,ok⟩
  exact noneLive ⟨x,hx,by simpa [high,hx] using ok⟩

-- Use only attainable failures in the minimum. The other route may
-- be cheaper but false on the actual input.
def noCost (p : Port) (v : Status) : Nat :=
  if (alive p v).length < p.k then
    if (candidates p).any v then quota p else min (quota p) (candidates p).length
  else (candidates p).length

theorem no_cost (p : Port) (v : Status) (nd : p.ids.Nodup) (no : ¬can p v) :
    optimum p v (noCost p v) := by
  constructor
  · by_cases few : (alive p v).length < p.k
    · have choice := short_by_count p v nd no few
      by_cases live : (candidates p).any v = true
      · simpa [noCost,few,live] using choice
      · have dead := mt List.any_eq_true.mpr live
        by_cases smaller : quota p ≤ (candidates p).length
        · simpa [noCost,few,live,Nat.min_eq_left smaller] using choice
        · exact ⟨_,short_by_pool p v no dead,by
            simp [noCost,few,live,Nat.min_eq_right (Nat.le_of_not_ge smaller)]⟩
    · have dead : ¬∃ x ∈ candidates p, v x = true :=
        fun h => no ⟨Nat.le_of_not_gt few,h⟩
      exact ⟨_,short_by_pool p v no dead,by simp [noCost,few]⟩
  · intro q good
    rcases no_cost_bound p v q nd no good with ⟨few,lb⟩ | ⟨dead,lb⟩
    · unfold noCost
      rw [ite_eq_left few]
      split
      · exact lb
      · exact Nat.le_trans (Nat.min_le_left ..) lb
    · have h := mt List.any_eq_true.mp dead
      unfold noCost
      split
      · exact Nat.le_trans (Nat.min_le_right ..) lb
      · exact lb

end S3Ask
