import Frontier
import Core
import Channels

namespace TargetIndex
open Frontier
variable {W I V F : Type}

/- One fibre per fixed problem, old identity and old result. A feasible world
   includes all linked old/new records. S can be incomplete or inconsistent. -/
def Fibre (D : W → Prop) (ban : W → Mask F) (s : Mask F) (w : W) :=
  D w ∧ Alive (ban w) s

def material (D : W → Prop) (ban : W → Mask F) (P : W → Prop) : Family F :=
  fun m => ∃ w, D w ∧ P w ∧ ban w = m

theorem member (D : W → Prop) (ban : W → Mask F) (P : W → Prop) (s : Mask F) :
    May (material D ban P) s ↔ ∃ w, Fibre D ban s w ∧ P w := by
  constructor
  · rintro ⟨_,⟨w,d,h,rfl⟩,a⟩
    exact ⟨w,⟨d,a⟩,h⟩
  · rintro ⟨w,⟨d,a⟩,h⟩
    exact ⟨_,⟨w,d,h,rfl⟩,a⟩

-- A separate colour may be a whole joint answer, a value/ground pair,
-- or any predicate on a single world. This is the exact all-tests condition.
theorem all_colours {Y : Type} (D : W → Prop) (ban : W → Mask F)
    (out : W → Y) (ix : Y → Family F) :
    (∀ y s, May (ix y) s ↔ ∃ w, Fibre D ban s w ∧ out w = y) ↔
    ∀ y, Below (ix y) (material D ban (fun w => out w = y)) ∧
         Below (material D ban (fun w => out w = y)) (ix y) := by
  constructor
  · intro h y
    exact equivalent.mp (fun s => (h y s).trans (member _ _ _ _).symm)
  · intro h y s
    exact (equivalent.mpr (h y) s).trans (member _ _ _ _)

structure Index (I F : Type) where
  live : Family F
  bad : I → Family F

-- The query never receives the new evaluator. Permission is verified separately.
def Skip (b : Index I F) (permit : I → Prop) (s : Mask F) (i : I) :=
  May b.live s ∧ permit i ∧ ¬ May (b.bad i) s

variable (t : Safe46.Ticket W I V) (D : W → Prop) (ban : W → Mask F)
def full : Index I F :=
  ⟨material D ban (fun _ => True),fun i => material D ban (fun w => t.old i ≠ t.fresh w i)⟩

-- The live family is deliberately an under-approximation, the bad family
-- an over-approximation. False negative risk is in the opposite direction.
def Conservative (b : Index I F) :=
  Below b.live (full t D ban).live ∧ ∀ i, Below ((full t D ban).bad i) (b.bad i)

def Faithful (b : Index I F) :=
  Conservative t D ban b ∧ Below (full t D ban).live b.live ∧
    ∀ i, Below (b.bad i) ((full t D ban).bad i)

theorem precise (s : Mask F) (i : I) :
    Skip (full t D ban) t.valid s i ↔ Safe46.Clear t (Fibre D ban s) i := by
  unfold Skip full
  dsimp only
  rw [member,member]
  constructor
  · rintro ⟨⟨w,h,_⟩,p,n⟩
    exact ⟨⟨w,h⟩,p,fun v dv => Classical.byContradiction fun k => n ⟨v,dv,k⟩⟩
  · rintro ⟨⟨w,h⟩,p,k⟩
    exact ⟨⟨w,h,trivial⟩,p,fun ⟨v,dv,n⟩ => n (k v dv)⟩

theorem sound {b : Index I F} (a : Conservative t D ban b)
    {permit : I → Prop} (ok : ∀ i, permit i → t.valid i) {s : Mask F} {i : I}
    (h : Skip b permit s i) : Safe46.Clear t (Fibre D ban s) i :=
  (precise t D ban s i).mp
    ⟨complete.mpr a.1 s h.1,ok i h.2.1,fun u => h.2.2 (complete.mpr (a.2 i) s u)⟩

theorem release {b : Index I F} (a : Conservative t D ban b)
    {permit : I → Prop} (ok : ∀ i, permit i → t.valid i) (s : Mask F) :
    Safe46.Correct t (Fibre D ban s) (fun i => ¬ Skip b permit s i) :=
  (Safe46.correct_iff t _ _).mpr fun _ n h => n (sound t D ban a ok h)

theorem accurate {b : Index I F} (a : Faithful t D ban b) (s : Mask F) (i : I) :
    Skip b t.valid s i ↔ Safe46.Clear t (Fibre D ban s) i := by
  refine ⟨sound t D ban a.1 (fun _ h => h),fun c => ?_⟩
  have h := (precise t D ban s i).mpr c
  exact ⟨complete.mpr a.2.1 s h.1,h.2.1,fun u => h.2.2 (complete.mpr (a.2.2 i) s u)⟩

-- Inclusion-least for this interface: copy the anchored old cell, or reopen it.
-- This does not claim optimality among algorithms that compute a third value.
theorem least {b : Index I F} (a : Faithful t D ban b) (s : Mask F) :
    Safe46.Correct t (Fibre D ban s) (fun i => ¬ Skip b t.valid s i) ∧
    ∀ p, Safe46.Correct t (Fibre D ban s) p →
      ∀ i, (¬ Skip b t.valid s i) → p i :=
  ⟨release t D ban a.1 (fun _ h => h) s,fun p h i n =>
    (Safe46.correct_iff t _ p).mp h i (fun c => n ((accurate t D ban a s i).mpr c))⟩

def shrink (b : Index I F) : Index I F := ⟨Min b.live,fun i => Min (b.bad i)⟩

theorem reduced (l : Below (full t D ban).live (Min (full t D ban).live))
    (k : ∀ i, Below ((full t D ban).bad i) (Min ((full t D ban).bad i))) :
    Faithful t D ban (shrink (full t D ban)) := by
  have down : ∀ A : Family F, Below (Min A) A :=
    fun _ m h => ⟨m,h.1,fun _ x => x⟩
  exact ⟨⟨down _,k⟩,l,fun _ => down _⟩

theorem finite_reduced
    (l : ∃ xs, (full t D ban).live = Rows xs)
    (k : ∀ i, ∃ xs, (full t D ban).bad i = Rows xs) :
    Faithful t D ban (shrink (full t D ban)) := by
  apply reduced
  · obtain ⟨xs,h⟩ := l
    rw [h]; exact finite_cover xs
  · intro i
    obtain ⟨xs,h⟩ := k i
    rw [h]; exact finite_cover xs

-- Reuse an independently proven channel as a conservative supplier of bad rows.
-- If an equal signal could hide a changed target, this construction is invalid.
def channel {Q : Type} (q r : I → W → Q) : Index I F :=
  ⟨material D ban (fun _ => True),fun i => material D ban (fun w => q i w ≠ r i w)⟩

theorem from_channels {Q : Type} {q r : I → W → Q}
    (h : ∀ i, Channel.Covers D (q i) (r i) (fun _ => t.old i) (fun w => t.fresh w i)) :
    Conservative t D ban (channel D ban q r) := by
  refine ⟨fun m l => ⟨m,l,fun _ x => x⟩,?_⟩
  rintro i m ⟨w,d,n,e⟩
  exact ⟨m,⟨w,d,h i w d n,e⟩,fun _ x => x⟩

end TargetIndex
