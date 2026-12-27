import Routing

/- A sparse book for independent registered questions: every OLD bit
   has an anchor. A cross-version edge may only be added for a trusted
   prediction. Without a trusted edge, this particular book provides
   no other route to the destination. -/
namespace Registered
open Signed
variable {I : Type}

inductive Vertex (I : Type) where
  | ref
  | former (i : I)
  | later (i : I)

structure Plan (I : Type) where
  old : I → Bool
  delta : I → Bool
  trusted : I → Prop
  permit : I → Prop

inductive Known (p : Plan I) : Book (Vertex I) where
  | initial (i : I) : Known p .ref (.former i) (p.old i)
  | compare (i : I) (h : p.trusted i) : Known p (.former i) (.later i) (p.delta i)

variable (p : Plan I)
def job : Routing.Job (Vertex I) I := ⟨.ref,.former,.later,p.old,p.permit⟩
def extension (d : I → Bool) : Vertex I → Bool
  | .ref => false
  | .former i => p.old i
  | .later i => bit (p.old i) (d i)

theorem invert (a b : Bool) : bit a (bit a b) = b := by cases a <;> cases b <;> rfl
theorem orient (a : Bool) : bit false a = a := by cases a <;> rfl

theorem anchor : Routing.Anchored (job p) (Known p) := fun i => .step (.initial i)

theorem extensionFits (d : I → Bool) (ok : ∀ i, p.trusted i → d i = p.delta i) :
    Fits (Known p) (extension p d) := by
  intro u v k h
  cases h with
  | initial i => exact orient _
  | compare i h => exact (invert (p.old i) (d i)).trans (ok i h)

theorem live : Live (Known p) := ⟨_,extensionFits p p.delta (fun _ _ => rfl)⟩

theorem sizeOne (i : I) (b : Bool) :
    Walk (Known p) (.former i) (.later i) b ↔ p.trusted i ∧ p.delta i = b := by
  classical
  constructor
  · intro w
    have force (d : I → Bool) (h : ∀ k, p.trusted k → d k = p.delta k) : d i = b :=
      (invert (p.old i) (d i)).symm.trans (sound (extensionFits p d h) w)
    have val := force p.delta (fun _ _ => rfl)
    refine ⟨?_,val⟩
    apply Classical.byContradiction
    intro miss
    have flip := force (fun k => if p.trusted k then p.delta k else !b)
      (fun _ h => ite_eq_left h)
    simp [miss] at flip
  · rintro ⟨ok,rfl⟩
    exact .step (.compare i ok)

theorem minimal (s : I → Prop) :
    Safe46.Correct (Routing.Ticket (job p)) (Fits (Known p)) s ↔
    ∀ i, (¬ p.permit i ∨ ¬ p.trusted i ∨ p.delta i = true) → s i := by
  classical
  rw [Routing.route_iff _ _ (anchor p)]
  have reason (i : I) :
      Routing.Ask (job p) (Known p) i ↔
      (¬ p.permit i ∨ ¬ p.trusted i ∨ p.delta i = true) := by
    change (¬ (Live (Known p) ∧ p.permit i ∧
       Walk (Known p) (.former i) (.later i) false)) ↔ _
    rw [sizeOne]
    by_cases v : p.permit i <;> by_cases t : p.trusted i <;>
      cases d : p.delta i <;> simp [live p,v,t]
  exact ⟨fun h i obs => h i ((reason i).2 obs),fun h i q => h i ((reason i).1 q)⟩

-- The *actual* new answer is an external fixed target. This checks the
-- alignment premise instead of defining the answer to equal the detector.
def record (fresh : I → Bool) : Vertex I → Bool
  | .ref => false
  | .former i => p.old i
  | .later i => fresh i

theorem actual (fresh : I → Bool) :
    Fits (Known p) (record p fresh) ↔
    ∀ i, p.trusted i → (p.delta i = true ↔ p.old i ≠ fresh i) := by
  constructor
  · intro f i h
    have z : bit (p.old i) (fresh i) = p.delta i := f _ _ _ (.compare i h)
    rw [← z,bit_one]
  · intro test u v k h
    cases h with
    | initial i => exact orient _
    | compare i t =>
      change bit (p.old i) (fresh i) = p.delta i
      have eq := (bit_one (p.old i) (fresh i)).trans (test i t).symm
      revert eq
      cases bit (p.old i) (fresh i) <;> cases p.delta i <;> decide

theorem output (fresh : I → Bool) (h : Fits (Known p) (record p fresh)) (s : I → Prop)
    (openAll : ∀ i, (¬ p.permit i ∨ ¬ p.trusted i ∨ p.delta i = true) → s i) :
    Safe46.replay (Routing.Ticket (job p)) s (record p fresh) = fresh := by
  have eq := ((minimal p s).2 openAll).2 _ h
  apply eq.trans
  funext i
  exact orient _

end Registered
