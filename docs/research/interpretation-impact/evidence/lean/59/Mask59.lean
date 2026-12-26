import Std

namespace Mask59

universe u v

abbrev Mask := List Bool

-- Specification: the initial one and all internal false-to-true transitions.
def firstBit : Mask → Nat
  | [] => 0
  | false :: _ => 0
  | true :: _ => 1

def rises : Mask → Nat
  | [] => 0
  | false :: t => rises t + firstBit t
  | true :: t => rises t

def blocks (m : Mask) : Nat := rises m + firstBit m

def accepts (n k : Nat) (m : Mask) : Bool :=
  decide (m.length = n ∧ blocks m ≤ k)

def checkBlocks (m : Mask) (r : Nat) : Bool :=
  decide (blocks m = r)

theorem blocks_zero_iff (m : Mask) : blocks m = 0 ↔ true ∉ m := by
  induction m with
  | nil => simp [blocks, rises, firstBit]
  | cons b t ih =>
    cases b with
    | false =>
      change blocks t = 0 ↔ true ∉ (false :: t)
      simpa using ih
    | true =>
      change rises t + 1 = 0 ↔ true ∉ (true :: t)
      simp

theorem block_bounds (m : Mask) :
    2 * rises m ≤ m.length ∧ 2 * blocks m ≤ m.length + 1 := by
  induction m with
  | nil => simp [blocks, rises, firstBit]
  | cons b t ih =>
    cases b with
    | false =>
      change 2 * blocks t ≤ t.length + 1 ∧ 2 * blocks t ≤ t.length + 1 + 1
      constructor <;> omega
    | true =>
      change 2 * rises t ≤ t.length + 1 ∧ 2 * (rises t + 1) ≤ t.length + 1 + 1
      constructor <;> omega

-- gen n prev k grows the next n bits with k new openings available.
def gen : Nat → Bool → Nat → List Mask
  | 0, _, _ => [[]]
  | n + 1, false, 0 =>
      (gen n false 0).map (List.cons false)
  | n + 1, false, k + 1 =>
      (gen n false (k + 1)).map (List.cons false) ++
      (gen n true k).map (List.cons true)
  | n + 1, true, k =>
      (gen n false k).map (List.cons false) ++
      (gen n true k).map (List.cons true)

def enumerate (n k : Nat) : List Mask := gen n false k

theorem mem_branch (b c : Bool) (m : Mask) (ms : List Mask) :
    (b :: m) ∈ ms.map (List.cons c) ↔ b = c ∧ m ∈ ms := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    cases he
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hm⟩
    exact List.mem_map.mpr ⟨m, hm, rfl⟩

theorem mem_gen (n : Nat) (prev : Bool) (k : Nat) (m : Mask) :
    m ∈ gen n prev k ↔
      m.length = n ∧ (if prev then rises m else blocks m) ≤ k := by
  induction n generalizing prev k m with
  | zero => cases m <;> cases prev <;> simp [gen, blocks, rises, firstBit]
  | succ n ih =>
    cases m with
    | nil => cases prev <;> cases k <;> simp [gen, List.mem_map]
    | cons b t =>
      cases prev <;> cases b <;> cases k <;>
        simp only [gen, List.mem_append, mem_branch, ih] <;>
        simp [blocks, rises, firstBit]

theorem mem_enumerate (n k : Nat) (m : Mask) :
    m ∈ enumerate n k ↔ m.length = n ∧ blocks m ≤ k := by
  simpa [enumerate] using mem_gen n false k m

theorem accepts_iff (n k : Nat) (m : Mask) :
    accepts n k m = true ↔ m ∈ enumerate n k := by
  rw [mem_enumerate]
  simp [accepts]

theorem budget_iff (m : Mask) (k : Nat) :
    m ∈ enumerate m.length k ↔ blocks m ≤ k := by
  simp [mem_enumerate]

theorem blocks_eq_iff (m : Mask) (r : Nat) :
    blocks m = r ↔ m ∈ enumerate m.length r ∧
      ∀ k : Nat, k < r → m ∉ enumerate m.length k := by
  simp only [budget_iff]
  constructor
  · intro h
    subst r
    exact ⟨Nat.le_refl _, fun k hk hle => by omega⟩
  · rintro ⟨h, hmin⟩
    have hn : ¬ blocks m < r := fun hl => hmin (blocks m) hl (Nat.le_refl _)
    omega

theorem checkBlocks_iff (m : Mask) (r : Nat) :
    checkBlocks m r = true ↔ blocks m = r := by
  simp [checkBlocks]

-- Only injectivity on the actual inputs is needed.
theorem nodup_map_on {α : Type u} {β : Type v} (f : α → β) (xs : List α)
    (hd : xs.Nodup) (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y, hy, he⟩ := List.mem_map.mp h
      have hyx : y = x := hi y (List.mem_cons.mpr (Or.inr hy)) x
        (List.mem_cons.mpr (Or.inl rfl)) he
      exact hd.1 (hyx ▸ hy)
    · apply ih hd.2
      intro a ha b hb he
      exact hi a (List.mem_cons.mpr (Or.inr ha)) b (List.mem_cons.mpr (Or.inr hb)) he

theorem branch_nodup (b : Bool) (ms : List Mask) (hd : ms.Nodup) :
    (ms.map (List.cons b)).Nodup := by
  apply nodup_map_on _ _ hd
  intro a _ c _ he
  exact (List.cons.inj he).2

theorem split_nodup (xs ys : List Mask) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.map (List.cons false) ++ ys.map (List.cons true)).Nodup := by
  induction xs with
  | nil => simpa using branch_nodup true ys hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.map_cons, List.cons_append, List.nodup_cons]
    constructor
    · intro h
      rcases List.mem_append.mp h with h0 | h1
      · exact hx.1 ((mem_branch false false x xs).mp h0).2
      · have he := ((mem_branch false true x ys).mp h1).1
        cases he
    · exact ih hx.2

theorem gen_nodup (n : Nat) (prev : Bool) (k : Nat) : (gen n prev k).Nodup := by
  induction n generalizing prev k with
  | zero => simp [gen]
  | succ n ih =>
    cases prev with
    | false =>
      cases k with
      | zero =>
        rw [gen]
        exact branch_nodup false _ (ih false 0)
      | succ k =>
        rw [gen]
        exact split_nodup _ _ (ih false (k + 1)) (ih true k)
    | true =>
      rw [gen]
      exact split_nodup _ _ (ih false k) (ih true k)

theorem enumerate_nodup (n k : Nat) : (enumerate n k).Nodup :=
  gen_nodup n false k

-- The largest possible number of blocks is at most ceil(n / 2).
theorem mem_full (n k : Nat) (h : n ≤ 2 * k) (m : Mask) :
    m ∈ enumerate n k ↔ m.length = n := by
  rw [mem_enumerate]
  constructor
  · exact fun hm => hm.1
  · intro hm
    refine ⟨hm, ?_⟩
    have hb := (block_bounds m).2
    omega

theorem gen_length_full (n : Nat) (prev : Bool) (k : Nat)
    (h : n ≤ 2 * k + (if prev then 1 else 0)) :
    (gen n prev k).length = 2 ^ n := by
  induction n generalizing prev k with
  | zero => simp [gen]
  | succ n ih =>
    cases prev with
    | false =>
      cases k with
      | zero => simp at h
      | succ k =>
        simp at h
        have hf := ih false (k + 1) (by simp <;> omega)
        have ht := ih true k (by simp <;> omega)
        rw [gen, List.length_append, List.length_map, List.length_map, hf, ht,
          Nat.pow_succ, Nat.mul_two]
    | true =>
      simp at h
      have hf := ih false k (by simp <;> omega)
      have ht := ih true k (by simp <;> omega)
      rw [gen, List.length_append, List.length_map, List.length_map, hf, ht,
        Nat.pow_succ, Nat.mul_two]

theorem enumerate_length_full (n k : Nat) (h : n ≤ 2 * k) :
    (enumerate n k).length = 2 ^ n := by
  exact gen_length_full n false k (by simpa using h)

-- Source offsets are retained even if every source element is identical.
def pickFrom {α : Type u} : Nat → List α → Mask → List (Nat × α)
  | _, [], _ => []
  | _, _ :: _, [] => []
  | i, x :: xs, true :: m => (i, x) :: pickFrom (i + 1) xs m
  | i, _ :: xs, false :: m => pickFrom (i + 1) xs m

theorem pickFrom_before {α : Type u} (xs : List α) (m : Mask) (i j : Nat)
    (a : α) (h : j < i) : (j, a) ∉ pickFrom i xs m := by
  induction xs generalizing m i with
  | nil => simp [pickFrom]
  | cons x xs ih =>
    cases m with
    | nil => simp [pickFrom]
    | cons b t =>
      have hn := ih t (i + 1) (by omega)
      have hne : j ≠ i := by omega
      cases b <;> simp [pickFrom, hn, hne]

theorem mem_pickFrom {α : Type u} (xs : List α) (m : Mask) (i j : Nat) (a : α) :
    (i + j, a) ∈ pickFrom i xs m ↔ xs[j]? = some a ∧ m[j]? = some true := by
  induction xs generalizing m i j with
  | nil => simp [pickFrom]
  | cons x xs ih =>
    cases m with
    | nil => simp [pickFrom]
    | cons b t =>
      cases j with
      | zero =>
        have hn := pickFrom_before xs t (i + 1) i a (Nat.lt_succ_self i)
        cases b <;> simp [pickFrom, hn, eq_comm]
      | succ j =>
        have he : i + (j + 1) = i + 1 + j := by omega
        have hne : i + 1 + j ≠ i := by omega
        rw [he]
        cases b <;> simp [pickFrom, hne, ih]

theorem pickFrom_empty_iff {α : Type u} (xs : List α) (i : Nat) (m : Mask)
    (hm : m.length = xs.length) : pickFrom i xs m = [] ↔ blocks m = 0 := by
  rw [blocks_zero_iff]
  induction xs generalizing i m with
  | nil =>
    cases m with
    | nil => simp [pickFrom]
    | cons b t => simp at hm
  | cons x xs ih =>
    cases m with
    | nil => simp at hm
    | cons b t =>
      have ht : t.length = xs.length := by simpa using hm
      cases b with
      | false => simpa [pickFrom] using ih (i + 1) t ht
      | true => simp [pickFrom]

theorem pickFrom_injective {α : Type u} (xs : List α) (i : Nat) (s t : Mask)
    (hs : s.length = xs.length) (ht : t.length = xs.length)
    (he : pickFrom i xs s = pickFrom i xs t) : s = t := by
  induction xs generalizing i s t with
  | nil =>
    have hs' : s = [] := by simpa using hs
    have ht' : t = [] := by simpa using ht
    exact hs'.trans ht'.symm
  | cons x xs ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      cases t with
      | nil => simp at ht
      | cons c cs =>
        have hbs : bs.length = xs.length := by simpa using hs
        have hcs : cs.length = xs.length := by simpa using ht
        cases b <;> cases c <;> simp only [pickFrom] at he
        · exact congrArg (List.cons false) (ih (i + 1) bs cs hbs hcs he)
        · have hn := pickFrom_before xs bs (i + 1) i x (Nat.lt_succ_self i)
          rw [he] at hn
          simp at hn
        · have hn := pickFrom_before xs cs (i + 1) i x (Nat.lt_succ_self i)
          rw [← he] at hn
          simp at hn
        · exact congrArg (List.cons true)
            (ih (i + 1) bs cs hbs hcs (List.cons.inj he).2)

def evidence {α : Type u} (xs : List α) (k : Nat) : List (List (Nat × α)) :=
  (enumerate xs.length k).map (pickFrom 0 xs)

theorem mem_evidence {α : Type u} (xs : List α) (k : Nat) (out : List (Nat × α)) :
    out ∈ evidence xs k ↔
      ∃ m : Mask, (m.length = xs.length ∧ blocks m ≤ k) ∧ pickFrom 0 xs m = out := by
  simp only [evidence, List.mem_map, mem_enumerate]

theorem evidence_nodup {α : Type u} (xs : List α) (k : Nat) :
    (evidence xs k).Nodup := by
  unfold evidence
  apply nodup_map_on _ _ (enumerate_nodup xs.length k)
  intro a ha b hb he
  exact pickFrom_injective xs 0 a b ((mem_enumerate xs.length k a).mp ha).1
    ((mem_enumerate xs.length k b).mp hb).1 he

theorem evidence_length_full {α : Type u} (xs : List α) (k : Nat)
    (h : xs.length ≤ 2 * k) : (evidence xs k).length = 2 ^ xs.length := by
  rw [evidence, List.length_map]
  exact enumerate_length_full xs.length k h

-- The length-three gap is minimal. All three raw values may coincide.
theorem one_block_short (m : Mask) (h : m.length ≤ 2) :
    m ∈ enumerate m.length 1 :=
  (mem_full m.length 1 h m).mpr rfl

theorem gap_budget (k : Nat) :
    [true, false, true] ∈ enumerate 3 k ↔ 2 ≤ k :=
  budget_iff [true, false, true] k

theorem gap_witness :
    blocks [true, false, true] = 2 ∧
    [true, false, true] ∉ enumerate 3 1 ∧
    [true, false, true] ∈ enumerate 3 2 ∧
    pickFrom 0 [7, 7, 7] [true, false, true] = [(0, 7), (2, 7)] ∧
    [(0, 7), (2, 7)] ∉ evidence [7, 7, 7] 1 ∧
    [(0, 7), (2, 7)] ∈ evidence [7, 7, 7] 2 := by
  decide

theorem edge_cases :
    enumerate 0 0 = [[]] ∧
    enumerate 3 0 = [[false, false, false]] ∧
    accepts 2 2 [true, false, true] = false ∧
    checkBlocks [true, true, false, true] 2 = true := by
  decide

end Mask59

#print axioms Mask59.blocks_zero_iff
#print axioms Mask59.block_bounds
#print axioms Mask59.mem_branch
#print axioms Mask59.mem_gen
#print axioms Mask59.mem_enumerate
#print axioms Mask59.accepts_iff
#print axioms Mask59.budget_iff
#print axioms Mask59.blocks_eq_iff
#print axioms Mask59.checkBlocks_iff
#print axioms Mask59.nodup_map_on
#print axioms Mask59.branch_nodup
#print axioms Mask59.split_nodup
#print axioms Mask59.gen_nodup
#print axioms Mask59.enumerate_nodup
#print axioms Mask59.mem_full
#print axioms Mask59.gen_length_full
#print axioms Mask59.enumerate_length_full
#print axioms Mask59.pickFrom_before
#print axioms Mask59.mem_pickFrom
#print axioms Mask59.pickFrom_empty_iff
#print axioms Mask59.pickFrom_injective
#print axioms Mask59.mem_evidence
#print axioms Mask59.evidence_nodup
#print axioms Mask59.evidence_length_full
#print axioms Mask59.one_block_short
#print axioms Mask59.gap_budget
#print axioms Mask59.gap_witness
#print axioms Mask59.edge_cases
