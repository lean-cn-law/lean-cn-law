import Std

namespace Scan58

variable {α : Type}

/-- Zero-based occurrence, specified by splitting the original text. -/
def Occurs (t : List α) (i : Nat) (w : List α) : Prop :=
  ∃ l r : List α, l.length = i ∧ t = l ++ (w ++ r)

theorem span {t w : List α} {i : Nat} (hn : w ≠ []) (ho : Occurs t i w) :
    i < i + w.length ∧ i + w.length ≤ t.length := by
  obtain ⟨l, r, hi, ht⟩ := ho
  cases w with
  | nil => exact (hn rfl).elim
  | cons a s =>
    rw [ht]
    simp only [List.length_append, List.length_cons]
    omega

variable [DecidableEq α]

def candidates (t : List α) (d : List (List α)) (i : Nat) : List (List α) :=
  d.filter fun w => decide (w ≠ [] ∧ (t.drop i).take w.length = w)

def scan (t : List α) (d : List (List α)) : List (Nat × List α) :=
  (List.range t.length).flatMap fun i =>
    (candidates t d i).map fun w => (i, w)

theorem at_start {t w : List α} {d : List (List α)} {i : Nat} :
    (i, w) ∈ scan t d ↔ i < t.length ∧ w ∈ candidates t d i := by
  unfold scan
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp h
    cases he
    exact ⟨List.mem_range.mp hj, hv⟩
  · rintro ⟨hi, hw⟩
    exact ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨w, hw, rfl⟩⟩

theorem scan_iff {t w : List α} {d : List (List α)} {i : Nat} :
    (i, w) ∈ scan t d ↔ w ∈ d ∧ w ≠ [] ∧ Occurs t i w := by
  rw [at_start]
  simp only [candidates, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hd, hn, hm⟩
    refine ⟨hd, hn, t.take i, (t.drop i).drop w.length, ?_, ?_⟩
    · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    · have h := List.take_append_drop w.length (t.drop i)
      rw [hm] at h
      rw [h, List.take_append_drop]
  · rintro ⟨hd, hn, ho⟩
    have hb := span hn ho
    refine ⟨Nat.lt_of_lt_of_le hb.1 hb.2, hd, hn, ?_⟩
    obtain ⟨l, r, hi, ht⟩ := ho
    rw [← hi, ht]
    simp

theorem together {t u v : List α} {d : List (List α)} {i j : Nat}
    (valid : ∀ w ∈ d, w ≠ []) (hu : u ∈ d) (hv : v ∈ d)
    (ou : Occurs t i u) (ov : Occurs t j v) :
    (i, u) ∈ scan t d ∧ (j, v) ∈ scan t d :=
  ⟨scan_iff.mpr ⟨hu, valid u hu, ou⟩, scan_iff.mpr ⟨hv, valid v hv, ov⟩⟩

theorem lift_window {t w : List α} {d : List (List α)} {i : Nat}
    (l r : List α) (h : (i, w) ∈ scan t d) :
    (l.length + i, w) ∈ scan (l ++ (t ++ r)) d := by
  obtain ⟨hd, hn, a, b, hi, ht⟩ := scan_iff.mp h
  refine scan_iff.mpr ⟨hd, hn, l ++ a, b ++ r, ?_, ?_⟩
  · rw [List.length_append, hi]
  · simp only [ht, List.append_assoc]

/-- Comparison only. Each step consumes at least one position. -/
def greedyFrom (t : List α) (d : List (List α)) : Nat → Nat → List (Nat × List α)
  | 0, _ => []
  | fuel + 1, i =>
    if i < t.length then
      let best := (candidates t d i).foldl
        (fun (x y : List α) => if x.length < y.length then y else x) []
      if best = [] then greedyFrom t d fuel (i + 1)
      else (i, best) :: greedyFrom t d fuel (i + best.length)
    else []

def greedy (t : List α) (d : List (List α)) : List (Nat × List α) :=
  greedyFrom t d t.length 0

def sample : List Nat := [1, 2, 3, 4]
def keys : List (List Nat) := [[1], [1, 2, 3], [2], [3, 4]]

theorem greedy_miss :
    scan sample keys = [(0, [1]), (0, [1, 2, 3]), (1, [2]), (2, [3, 4])] ∧
    greedy sample keys = [(0, [1, 2, 3])] ∧
    (1, [2]) ∈ scan sample keys ∧ (1, [2]) ∉ greedy sample keys ∧
    (2, [3, 4]) ∈ scan sample keys ∧ (2, [3, 4]) ∉ greedy sample keys := by
  decide

end Scan58

#print axioms Scan58.span
#print axioms Scan58.at_start
#print axioms Scan58.scan_iff
#print axioms Scan58.together
#print axioms Scan58.lift_window
#print axioms Scan58.greedy_miss
