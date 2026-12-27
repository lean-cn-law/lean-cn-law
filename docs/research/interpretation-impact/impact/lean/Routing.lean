import Core
import Signed

namespace Routing
open Signed
variable {X I : Type}

-- Each output has an old recorded bit and a query about a new bit.
-- The reference vertex fixes orientation only. Any two possible
-- labellings related by a global negation give the same readings.
structure Job (X I : Type) where
  ref : X
  src : I → X
  dst : I → X
  old : I → Bool
  permit : I → Prop

variable (j : Job X I) (e : Book X)
def Ticket : Safe46.Ticket (X → Bool) I Bool where
  old := j.old
  valid := j.permit
  fresh f i := bit (f j.ref) (f (j.dst i))

def Anchored : Prop := ∀ i, Walk e j.ref (j.src i) (j.old i)
def Ask (i : I) := ¬ (Live e ∧ j.permit i ∧ Walk e (j.src i) (j.dst i) false)

theorem left_cancel (a b c : Bool) : bit a b = bit a c ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem compare (a : Anchored j e) (l : Live e) (i : I) (b : Bool) :
    Walk e (j.src i) (j.dst i) b ↔
    ∀ f, Fits e f → bit (j.old i) ((Ticket j).fresh f i) = b := by
  rw [entails_iff l]
  have eq (f : X → Bool) (hf : Fits e f) :
      bit (j.old i) ((Ticket j).fresh f i) = bit (f (j.src i)) (f (j.dst i)) := by
    change bit (j.old i) (bit (f j.ref) (f (j.dst i))) = _
    rw [← sound hf (a i),bit_swap (f j.ref) (f (j.src i)),← bit_comp]
  exact ⟨fun h f hf => (eq f hf).trans (h f hf),
         fun h f hf => (eq f hf).symm.trans (h f hf)⟩

theorem clear (a : Anchored j e) (i : I) :
    Safe46.Clear (Ticket j) (Fits e) i ↔
    Live e ∧ j.permit i ∧ Walk e (j.src i) (j.dst i) false := by
  constructor
  · rintro ⟨l,p,h⟩
    exact ⟨l,p,(compare j e a l i false).2 fun f hf => (bit_zero _ _).mpr (h f hf)⟩
  · rintro ⟨l,p,w⟩
    exact ⟨l,p,fun f hf => (bit_zero _ _).mp ((compare j e a l i false).1 w f hf)⟩

theorem ask_iff (a : Anchored j e) (i : I) :
    Ask j e i ↔ Safe46.Need (Ticket j) (Fits e) i := not_congr (clear j e a i).symm

theorem route_iff (a : Anchored j e) (s : I → Prop) :
    Safe46.Correct (Ticket j) (Fits e) s ↔ ∀ i, Ask j e i → s i := by
  rw [Safe46.correct_iff]
  exact ⟨fun h i q => h i ((ask_iff j e a i).1 q),
         fun h i q => h i ((ask_iff j e a i).2 q)⟩

theorem least (a : Anchored j e) :
    Safe46.Correct (Ticket j) (Fits e) (Ask j e) ∧
    ∀ s, Safe46.Correct (Ticket j) (Fits e) s → ∀ i, Ask j e i → s i :=
  ⟨(route_iff j e a _).2 fun _ h => h,fun _ => (route_iff j e a _).1⟩

-- A narrower real model may impose extra constraints. Only sufficiency
-- transfers to it without a matching lower bound.
theorem soundOn (a : Anchored j e) {D : (X → Bool) → Prop}
    (sub : Safe46.Sub D (Fits e)) (l : Safe46.Live D) :
    Safe46.Correct (Ticket j) D (Ask j e) :=
  (Safe46.correct_iff _ _ _).2 fun i n => (ask_iff j e a i).2
    (fun c => n (Safe46.subset_clear _ sub l c))

theorem permissionMissing (i : I) (h : ¬ j.permit i) : Ask j e i := fun t => h t.2.1
theorem noLive (h : ¬ Live e) (i : I) : Ask j e i := fun t => h t.1

theorem unlinked (a : Anchored j e) (l : Live e) (i : I)
    (n : ¬ Related e (j.src i) (j.dst i)) :
    Recheck.Mixed (Fits e) (fun _ => ()) (fun f => bit (j.old i) ((Ticket j).fresh f i)) () := by
  obtain ⟨f,g,hf,hg,ne⟩ := ambiguous l n
  have eq (v : X → Bool) (h : Fits e v) :
      bit (j.old i) ((Ticket j).fresh v i) = bit (v (j.src i)) (v (j.dst i)) := by
    change bit (j.old i) (bit (v j.ref) (v (j.dst i))) = _
    rw [← sound h (a i),bit_swap (v j.ref) (v (j.src i)),← bit_comp]
  exact Recheck.mixed_of_diff (Fits e) (fun _ => ())
    (fun v => bit (j.old i) ((Ticket j).fresh v i)) f g hf hg rfl
    (fun h => ne ((eq f hf).symm.trans (h.trans (eq g hg))))

-- Removing evidence can only increase the safe recheck perimeter.
theorem retract {sub : Book X}
    (inc : ∀ x y b, sub x y b → e x y b) (l : Live e)
    (a : Anchored j e) (a' : Anchored j sub) (i : I) :
    Ask j e i → Ask j sub i := by
  have d : Safe46.Sub (Fits e) (Fits sub) :=
    fun _ hf u v b h => hf u v b (inc u v b h)
  intro k
  apply (ask_iff j sub a' i).2
  exact fun q => (ask_iff j e a i).1 k (Safe46.subset_clear _ d l q)

end Routing
