import Paths
namespace Nested

-- Each exception can in turn be defeated by an exception of its own.
def judge : List Bool → Bool
  | [] => false
  | x :: xs => x && !judge xs

def depth : List Bool → Nat
  | [] => 0
  | x :: xs => if x then depth xs + 1 else 0

def odd : Nat → Bool
  | 0 => false
  | n+1 => !odd n

theorem parity (xs : List Bool) : judge xs = odd (depth xs) := by
  induction xs with
  | nil => rfl
  | cons b ys h => cases b <;> simp [judge,depth,odd,h]

theorem depth_le (xs : List Bool) : depth xs ≤ xs.length := by
  induction xs with
  | nil => simp [depth]
  | cons b ys h => cases b <;> simp [depth,h]

def reps (xs : List (List Bool)) := retain depth xs

theorem bound (xs : List (List Bool)) (n : Nat) (size : ∀ x ∈ xs, x.length ≤ n) :
    (reps xs).length ≤ n + 1 := by
  have sub : (reps xs).map depth ⊆ List.range (n+1) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans (depth_le x)
      (size x (contained depth xs hx))))
  simpa only [List.length_map,List.length_range,reps] using (unique depth xs).length_le_of_subset sub

def row (n k : Nat) := List.replicate k true ++ List.replicate (n-k) false

theorem row_length (n k : Nat) (h : k ≤ n) : (row n k).length = n := by
  simp only [row,List.length_append,List.length_replicate]
  omega

theorem row_depth (n k : Nat) : depth (row n k) = k := by
  unfold row
  generalize n - k = m
  induction k with
  | zero => cases m <;> simp [List.replicate_succ,depth]
  | succ k ih => simp [List.replicate_succ,depth,ih]

theorem lower (n : Nat) (ys : List (List Bool))
    (p : Uniform depth (fun w => w.length = n) (fun w => w ∈ ys)) :
    n + 1 ≤ ys.length := by
  have sub : List.range (n+1) ⊆ ys.map depth := by
    intro k hk
    have le : k ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hk)
    obtain ⟨v,hv,eq⟩ := (uniform_iff depth _ _).mp p (row n k) (row_length n k le)
    exact List.mem_map.mpr ⟨v,hv,eq.trans (row_depth n k)⟩
  simpa only [List.length_range,List.length_map] using List.nodup_range.length_le_of_subset sub

theorem sharp (xs : List (List Bool)) (n : Nat)
    (all : ∀ w, w ∈ xs ↔ w.length = n) : (reps xs).length = n+1 := by
  apply Nat.le_antisymm (bound xs n (fun x hx => Nat.le_of_eq ((all x).mp hx)))
  apply lower n
  apply (uniform_iff _ _ _).mpr
  exact fun w hw => retained depth xs w ((all w).mpr hw)

-- The actual selected path must determine the whole observable and not just
-- its Boolean projection. A source may be arbitrary but fixed per depth.
open Safe46
variable {I V : Type}
def policy (old : I → V) (label : Nat → I → V) (valid : I → Prop) :
    Ticket (List Bool) I V := ⟨old,fun w => label (depth w),valid⟩

theorem chain_plan (old : I → V) (label : Nat → I → V) (valid : I → Prop)
    (xs : List (List Bool)) (live : ∃ w, w ∈ xs) :
    let t := policy old label valid
    (∀ i, Need t (fun w => w ∈ xs) i ↔ Need t (fun w => w ∈ reps xs) i) ∧
    Correct t (fun w => w ∈ xs) (Need t (fun w => w ∈ reps xs)) := by
  intro t
  apply exactCover t depth live (fun _ hw => contained depth xs hw) (retained depth xs)
  intro i _ u v _ _ e
  exact congrArg (fun d => label d i) e

def check (xs : List (List Bool)) (old : V) (valid : Bool) (label : Nat → V)
    [DecidableEq V] := keepB valid (reps xs) (fun w => decide (old = label (depth w)))

theorem check_iff [DecidableEq V] (xs : List (List Bool)) (old : V)
    (valid : Bool) (label : Nat → V) :
    check xs old valid label = true ↔ valid = true ∧ (∃ w, w ∈ xs) ∧
      ∀ w ∈ xs, old = label (depth w) := by
  rw [check,keepB_iff]
  constructor
  · rintro ⟨g,⟨x,h⟩,s⟩
    refine ⟨g,⟨x,contained depth xs h⟩,?_⟩
    intro y hy
    obtain ⟨z,hz,eq⟩ := retained depth xs y hy
    rw [← eq]
    exact of_decide_eq_true (s z hz)
  · rintro ⟨g,⟨x,h⟩,s⟩
    obtain ⟨z,hz,_⟩ := retained depth xs x h
    exact ⟨g,⟨z,hz⟩,fun w hw => decide_eq_true (s w (contained depth xs hw))⟩

theorem restored :
    judge [true,false,false] = judge [true,true,true] ∧
    judge [true,true,false] ≠ judge [true,false,false] ∧
    depth [true,false,false] ≠ depth [true,true,true] := by decide

theorem hiddenSuffix :
    depth [false,false] = depth [false,true] ∧
    ([false,false] : List Bool) ≠ [false,true] := by decide

end Nested
