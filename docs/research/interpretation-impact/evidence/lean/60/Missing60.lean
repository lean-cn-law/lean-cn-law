import Std

namespace Missing60

variable {S O A K V : Type}

/-- Sufficiency is relative to the supplied feasible states. -/
def Sufficient (domain : List S) (obs : S → O) (answer : S → A) : Prop :=
  ∀ x ∈ domain, ∀ y ∈ domain, obs x = obs y → answer x = answer y

def Conflict (domain : List S) (obs : S → O) (answer : S → A) (x y : S) : Prop :=
  x ∈ domain ∧ y ∈ domain ∧ obs x = obs y ∧ answer x ≠ answer y

def enrich (obs : S → O) (readout : K → S → V) (ks : List K) (x : S) : O × List V :=
  (obs x, ks.map fun k => readout k x)

def Covers (domain : List S) (obs : S → O) (answer : S → A)
    (readout : K → S → V) (ks : List K) : Prop :=
  ∀ x y, Conflict domain obs answer x y → ∃ k ∈ ks, readout k x ≠ readout k y

theorem enrich_eq (obs : S → O) (readout : K → S → V) (ks : List K) (x y : S) :
    enrich obs readout ks x = enrich obs readout ks y ↔
      obs x = obs y ∧ ∀ k ∈ ks, readout k x = readout k y := by
  simp only [enrich, Prod.mk.injEq, List.map_inj_left]

theorem empty_iff_absent (xs : List S) : xs = [] ↔ ∀ x, x ∉ xs := by
  constructor
  · exact fun hn _ hm => List.ne_nil_of_mem hm hn
  · intro hn
    cases xs with
    | nil => rfl
    | cons x xs => exact False.elim (hn x List.mem_cons_self)

theorem empty_of_spec [DecidableEq A] (domain : List S) (obs : S → O) (answer : S → A)
    (rows : List (S × S))
    (spec : ∀ x y, (x, y) ∈ rows ↔ Conflict domain obs answer x y) :
    rows = [] ↔ Sufficient domain obs answer := by
  constructor
  · intro hn x hx y hy ho
    exact Decidable.byContradiction fun ha =>
      List.ne_nil_of_mem ((spec x y).mpr ⟨hx, hy, ho, ha⟩) hn
  · intro hs
    apply (empty_iff_absent rows).mpr
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, ho, ha⟩ := (spec x y).mp hp
    exact ha (hs x hx y hy ho)

/-- Keep ordered pairs in domain traversal order. Neither states nor keys need equality. -/
def conflicts [DecidableEq O] [DecidableEq A] (domain : List S)
    (obs : S → O) (answer : S → A) : List (S × S) :=
  domain.flatMap fun x =>
    (domain.filter fun y => decide (obs x = obs y ∧ answer x ≠ answer y)).map fun y => (x, y)

theorem mem_conflicts [DecidableEq O] [DecidableEq A] (domain : List S)
    (obs : S → O) (answer : S → A) (x y : S) :
    (x, y) ∈ conflicts domain obs answer ↔ Conflict domain obs answer x y := by
  unfold conflicts
  constructor
  · intro hp
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    change (a, b) = (x, y) at he
    cases he
    obtain ⟨hmem, htest⟩ := List.mem_filter.mp hb
    exact ⟨ha, hmem, of_decide_eq_true htest⟩
  · rintro ⟨hx, hy, ho, ha⟩
    apply List.mem_flatMap.mpr
    refine ⟨x, hx, List.mem_map.mpr ⟨y, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨hy, decide_eq_true ⟨ho, ha⟩⟩

theorem conflicts_empty [DecidableEq O] [DecidableEq A] (domain : List S)
    (obs : S → O) (answer : S → A) :
    conflicts domain obs answer = [] ↔ Sufficient domain obs answer :=
  empty_of_spec domain obs answer _ (mem_conflicts domain obs answer)

/-- Filter a shared conflict table, retaining every still indistinguishable pair. -/
def remaining [DecidableEq V] (rows : List (S × S)) (readout : K → S → V)
    (ks : List K) : List (S × S) :=
  rows.filter fun p => ks.all fun k => decide (readout k p.1 = readout k p.2)

theorem mem_remaining [DecidableEq O] [DecidableEq A] [DecidableEq V]
    (domain : List S) (obs : S → O) (answer : S → A) (readout : K → S → V)
    (ks : List K) (x y : S) :
    (x, y) ∈ remaining (conflicts domain obs answer) readout ks ↔
      Conflict domain obs answer x y ∧ ∀ k ∈ ks, readout k x = readout k y := by
  simp only [remaining, List.mem_filter, mem_conflicts, List.all_eq_true, decide_eq_true_eq]

theorem remaining_empty [DecidableEq O] [DecidableEq A] [DecidableEq V]
    (domain : List S) (obs : S → O) (answer : S → A) (readout : K → S → V)
    (ks : List K) :
    remaining (conflicts domain obs answer) readout ks = [] ↔
      Sufficient domain (enrich obs readout ks) answer := by
  apply empty_of_spec
  intro x y
  rw [mem_remaining]
  unfold Conflict
  rw [enrich_eq]
  constructor
  · rintro ⟨⟨hx, hy, ho, ha⟩, hall⟩
    exact ⟨hx, hy, ⟨ho, hall⟩, ha⟩
  · rintro ⟨hx, hy, ⟨ho, hall⟩, ha⟩
    exact ⟨⟨hx, hy, ho, ha⟩, hall⟩

theorem remaining_empty_iff_covers [DecidableEq O] [DecidableEq A] [DecidableEq V]
    (domain : List S) (obs : S → O) (answer : S → A) (readout : K → S → V)
    (ks : List K) :
    remaining (conflicts domain obs answer) readout ks = [] ↔
      Covers domain obs answer readout ks := by
  rw [empty_iff_absent]
  constructor
  · intro hn x y hbad
    cases he : (ks.any fun k => decide (readout k x ≠ readout k y)) with
    | true =>
      obtain ⟨k, hk, hne⟩ := List.any_eq_true.mp he
      exact ⟨k, hk, of_decide_eq_true hne⟩
    | false =>
      apply False.elim
      apply hn (x, y)
      refine (mem_remaining domain obs answer readout ks x y).mpr ⟨hbad, ?_⟩
      intro k hk
      exact Decidable.byContradiction fun hne => List.any_eq_false.mp he k hk (decide_eq_true hne)
  · rintro hit ⟨x, y⟩ hp
    obtain ⟨hbad, hall⟩ := (mem_remaining domain obs answer readout ks x y).mp hp
    obtain ⟨k, hk, hne⟩ := hit x y hbad
    exact hne (hall k hk)

/-- Each position is skipped or kept. A plan preserves catalog order. -/
def selections : List K → List (List K)
  | [] => [[]]
  | k :: ks =>
    let tail := selections ks
    tail ++ tail.map (fun rest => k :: rest)

theorem mem_selections (catalog ks : List K) :
    ks ∈ selections catalog ↔ List.Sublist ks catalog := by
  induction catalog generalizing ks with
  | nil => simp [selections]
  | cons k catalog ih =>
    rw [selections, List.mem_append, List.mem_map, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨rest, hr, he⟩)
      · exact Or.inl ((ih ks).mp h)
      · exact Or.inr ⟨rest, he.symm, (ih rest).mp hr⟩
    · rintro (h | ⟨rest, he, hr⟩)
      · exact Or.inl ((ih ks).mpr h)
      · exact Or.inr ⟨rest, (ih rest).mpr hr, he.symm⟩

def feasible [DecidableEq V] (rows : List (S × S)) (readout : K → S → V)
    (catalog : List K) : List (List K) :=
  (selections catalog).filter fun ks => (remaining rows readout ks).isEmpty

theorem mem_feasible [DecidableEq O] [DecidableEq A] [DecidableEq V]
    (domain : List S) (obs : S → O) (answer : S → A) (readout : K → S → V)
    (catalog ks : List K) :
    ks ∈ feasible (conflicts domain obs answer) readout catalog ↔
      List.Sublist ks catalog ∧ Sufficient domain (enrich obs readout ks) answer := by
  rw [feasible, List.mem_filter, mem_selections, List.isEmpty_iff, remaining_empty]

theorem feasible_nonempty [DecidableEq V] (rows : List (S × S))
    (readout : K → S → V) (catalog : List K)
    (h : (remaining rows readout catalog).isEmpty = true) :
    feasible rows readout catalog ≠ [] := by
  have hm : catalog ∈ selections catalog :=
    (mem_selections catalog catalog).mpr (List.Sublist.refl catalog)
  exact List.ne_nil_of_mem (show catalog ∈ feasible rows readout catalog from
    List.mem_filter.mpr ⟨hm, h⟩)

/-- The failure branch never generates subsets. The success branch has a proved nonempty list. -/
def search [DecidableEq V] (rows : List (S × S)) (readout : K → S → V)
    (catalog : List K) (cost : List K → Nat) : Except (S × S) (List K) :=
  let rest := remaining rows readout catalog
  if h : rest.isEmpty = true then
    .ok (List.minOn cost (feasible rows readout catalog) (feasible_nonempty rows readout catalog h))
  else
    .error (rest.head (fun he => h (List.isEmpty_iff.mpr he)))

def solve [DecidableEq O] [DecidableEq A] [DecidableEq V] (domain : List S)
    (obs : S → O) (answer : S → A) (readout : K → S → V)
    (catalog : List K) (cost : List K → Nat) : Except (S × S) (List K) :=
  search (conflicts domain obs answer) readout catalog cost

theorem search_ok [DecidableEq V] {rows : List (S × S)} {readout : K → S → V}
    {catalog ks : List K} {cost : List K → Nat}
    (h : search rows readout catalog cost = .ok ks) :
    ks ∈ feasible rows readout catalog ∧
      ∀ alt ∈ feasible rows readout catalog, cost ks ≤ cost alt := by
  simp only [search] at h
  split at h
  · injection h with he
    subst ks
    exact ⟨List.minOn_mem, fun _ hm => List.apply_minOn_le_of_mem hm⟩
  · cases h

theorem search_error [DecidableEq V] {rows : List (S × S)} {readout : K → S → V}
    {catalog : List K} {cost : List K → Nat} {p : S × S}
    (h : search rows readout catalog cost = .error p) :
    p ∈ remaining rows readout catalog := by
  simp only [search] at h
  split at h
  · cases h
  · injection h with he
    subst p
    exact List.head_mem _

theorem solve_ok [DecidableEq O] [DecidableEq A] [DecidableEq V]
    {domain : List S} {obs : S → O} {answer : S → A} {readout : K → S → V}
    {catalog ks : List K} {cost : List K → Nat}
    (h : solve domain obs answer readout catalog cost = .ok ks) :
    List.Sublist ks catalog ∧ Sufficient domain (enrich obs readout ks) answer ∧
      ∀ alt, List.Sublist alt catalog →
        Sufficient domain (enrich obs readout alt) answer → cost ks ≤ cost alt := by
  unfold solve at h
  obtain ⟨hm, hmin⟩ := search_ok h
  obtain ⟨hsub, hs⟩ := (mem_feasible domain obs answer readout catalog ks).mp hm
  refine ⟨hsub, hs, ?_⟩
  intro alt ha ht
  exact hmin alt ((mem_feasible domain obs answer readout catalog alt).mpr ⟨ha, ht⟩)

/-- If cost depends only on membership, comparison extends to any order and repetitions. -/
theorem solve_ok_by_membership [DecidableEq O] [DecidableEq A] [DecidableEq V] [DecidableEq K]
    {domain : List S} {obs : S → O} {answer : S → A} {readout : K → S → V}
    {catalog ks : List K} {cost : List K → Nat}
    (h : solve domain obs answer readout catalog cost = .ok ks)
    (price : ∀ us vs, (∀ k, k ∈ us ↔ k ∈ vs) → cost us = cost vs) :
    ∀ alt : List K, alt ⊆ catalog →
      Sufficient domain (enrich obs readout alt) answer → cost ks ≤ cost alt := by
  intro alt hsub hs
  let ordered := catalog.filter fun k => decide (k ∈ alt)
  have same : ∀ k, k ∈ ordered ↔ k ∈ alt := by
    intro k
    simp only [ordered, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hk => ⟨hsub hk, hk⟩⟩
  rw [← price ordered alt same]
  apply (solve_ok h).2.2 ordered List.filter_sublist
  intro x hx y hy he
  obtain ⟨ho, hall⟩ := (enrich_eq obs readout ordered x y).mp he
  exact hs x hx y hy ((enrich_eq obs readout alt x y).mpr
    ⟨ho, fun k hk => hall k ((same k).mpr hk)⟩)

theorem solve_error [DecidableEq O] [DecidableEq A] [DecidableEq V]
    {domain : List S} {obs : S → O} {answer : S → A} {readout : K → S → V}
    {catalog : List K} {cost : List K → Nat} {p : S × S}
    (h : solve domain obs answer readout catalog cost = .error p) :
    Conflict domain obs answer p.1 p.2 ∧
      (∀ k ∈ catalog, readout k p.1 = readout k p.2) ∧
      ∀ alt : List K, alt ⊆ catalog → ¬ Sufficient domain (enrich obs readout alt) answer := by
  unfold solve at h
  obtain ⟨hbad, hall⟩ :=
    (mem_remaining domain obs answer readout catalog p.1 p.2).mp (search_error h)
  refine ⟨hbad, hall, ?_⟩
  intro alt hsub hs
  obtain ⟨hx, hy, ho, ha⟩ := hbad
  exact ha (hs p.1 hx p.2 hy ((enrich_eq obs readout alt p.1 p.2).mpr
    ⟨ho, fun k hk => hall k (hsub hk)⟩))

theorem solve_error_iff [DecidableEq O] [DecidableEq A] [DecidableEq V]
    (domain : List S) (obs : S → O) (answer : S → A) (readout : K → S → V)
    (catalog : List K) (cost : List K → Nat) :
    (∃ p, solve domain obs answer readout catalog cost = .error p) ↔
      ∀ alt : List K, alt ⊆ catalog → ¬ Sufficient domain (enrich obs readout alt) answer := by
  constructor
  · rintro ⟨p, hp⟩
    exact (solve_error hp).2.2
  · intro hn
    cases h : solve domain obs answer readout catalog cost with
    | error p => exact ⟨p, rfl⟩
    | ok ks =>
      obtain ⟨hsub, hs, _⟩ := solve_ok h
      exact False.elim (hn ks hsub.subset hs)

/- Synthetic example. Only the second entry of the target varies. -/
def toyAnswer (x : Nat) : List Nat := [10, x]

def toyReadout (k x : Nat) : Nat :=
  if k = 0 then x else if x + 1 = k then 1 else 0

def toyCost (ks : List Nat) : Nat :=
  (ks.map fun k => if k = 0 then 5 else 1).sum

theorem toy_pairs :
    conflicts [0, 1, 2] (fun _ => ()) toyAnswer =
      [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] := by
  rfl

theorem toy_minimum :
    solve [0, 1, 2] (fun _ => ()) toyAnswer toyReadout [0, 1, 2] toyCost = .ok [1, 2] := by
  rfl

theorem toy_stuck :
    solve [0, 1, 2] (fun _ => ()) toyAnswer toyReadout [1] toyCost = .error (1, 2) := by
  rfl

theorem toy_no_extra :
    solve [0, 1, 2] id toyAnswer toyReadout [] toyCost = .ok [] := by
  rfl

end Missing60

#print axioms Missing60.enrich_eq
#print axioms Missing60.empty_iff_absent
#print axioms Missing60.empty_of_spec
#print axioms Missing60.mem_conflicts
#print axioms Missing60.conflicts_empty
#print axioms Missing60.mem_remaining
#print axioms Missing60.remaining_empty
#print axioms Missing60.remaining_empty_iff_covers
#print axioms Missing60.mem_selections
#print axioms Missing60.mem_feasible
#print axioms Missing60.feasible_nonempty
#print axioms Missing60.search_ok
#print axioms Missing60.search_error
#print axioms Missing60.solve_ok
#print axioms Missing60.solve_ok_by_membership
#print axioms Missing60.solve_error
#print axioms Missing60.solve_error_iff
#print axioms Missing60.toy_pairs
#print axioms Missing60.toy_minimum
#print axioms Missing60.toy_stuck
#print axioms Missing60.toy_no_extra
