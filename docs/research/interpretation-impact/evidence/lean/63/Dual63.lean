import Margins63
import Envelope63

/-! A negative test is a *verified Boolean fact*, not a missing value.
Pairing it with its positive counterpart recovers equality-based classification.
A common decoder for a joint family may require more than case-wise formulas. -/
namespace Dual63
open Margins63
variable {X K G : Type}

def signed (o : X → Row K) (x : X) (kb : K × Bool) :=
  o x kb.1 == kb.2
def twice (s : List K) := (s.map (·,true)) ++ (s.map (·,false))
def key (o : X → Row K) (s : List K) (x : X) := s.map (o x)

variable {s : List K} {o : X → Row K} {x y : X}

theorem same : key o s x = key o s y ↔ ∀ k ∈ s, o x k = o y k := by
  induction s with
  | nil => simp [key]
  | cons a t ih =>
    unfold key at *
    simp [ih]

theorem signed_le :
    Le (twice s) (signed o x) (signed o y) ↔ key o s x = key o s y := by
  rw [same]
  constructor
  · intro l k m
    have mem : (k,o x k) ∈ twice s := by
      cases h : o x k <;> simp [twice,m]
    have v := l _ mem (by simp [signed])
    exact (show o y k = o x k from eq_of_beq v).symm
  · intro e z m
    obtain ⟨k,b⟩ := z
    have q : k ∈ s := by
      rcases List.mem_append.mp m with a|a <;>
        obtain ⟨i,u,h⟩ := List.mem_map.mp a <;> cases h <;> exact u
    intro h
    unfold signed at *
    dsimp only at h ⊢
    rw [← e k q]
    exact h

theorem signed_exact (t : X → G → Prop) :
    (∀ g, Sep (twice s) (signed o) (fun x => t x g)) ↔
      ∃ d, Envelope63.Works (key o s) t d := by
  rw [Envelope63.decoder]
  constructor
  · intro h a b e g
    exact ⟨fun z => Classical.byContradiction
      fun n => polarity.mp (h g) a b z n (signed_le.mpr e),
      fun z => Classical.byContradiction
      fun n => polarity.mp (h g) b a z n (signed_le.mpr e.symm)⟩
  · intro h g
    exact polarity.mpr fun a b z n l => n ((h a b (signed_le.mp l) g).mp z)

theorem local_to_plan (edge : X → X → Prop) (g₀ : G) :
    (∀ t : X → G → Prop, PeerA63.LocalOK (key o s) edge t →
       ∀ g, Sep (twice s) (signed o) (fun x => t x g)) ↔
    PeerA63.Connected (key o s) edge := by
  simp only [signed_exact,Envelope63.decoder]
  exact PeerA63.exactCriterion _ _ g₀

theorem both_signs (p : X → Prop) :
    (PeerC63.Gen (fun x k => o x k = true) p ∧
     PeerC63.Gen (fun x k => o x k = true) (fun x => ¬ p x)) ↔
    ∃ ks, ∀ u v, Le ks (o u) (o v) → (p u ↔ p v) := by
  rw [← finite_language,← finite_language]
  constructor
  · rintro ⟨⟨a,h⟩,⟨b,k⟩⟩
    refine ⟨a ++ b,fun u v l => ⟨?_,?_⟩⟩
    · intro z
      exact Classical.byContradiction fun n =>
        polarity.mp h u v z n (restrict (fun _ m => List.mem_append_left _ m) l)
    · intro z
      exact Classical.byContradiction fun n =>
        polarity.mp k u v n (fun g => g z) (restrict (fun _ m => List.mem_append_right _ m) l)
  · rintro ⟨ks,h⟩
    exact ⟨⟨ks,polarity.mpr fun u v z n l => n ((h u v l).mp z)⟩,
           ⟨ks,polarity.mpr fun u v z n l => n fun a => z ((h u v l).mpr a)⟩⟩

theorem one_bit :
    (∃ d, Envelope63.Works (key (fun x : Bool => fun _ : Unit => x) [()])
        (fun x b => x = b) d) ∧
    ¬ PeerC63.Gen (fun x : Bool => fun _ : Unit => x = true) (fun x => x = false) := by
  constructor
  · apply Envelope63.decoder.mpr
    intro x y e b
    have eq : x = y := same.mp e () (by simp)
    rw [eq]
  · intro h
    obtain ⟨_,u⟩ := PeerC63.criterion _ _ |>.mp h
    exact Bool.false_ne_true (u false true rfl fun _ _ _ => rfl).symm

theorem no_uniform (o : X → Row Nat) (t : X → G → Prop) :
    (¬ ∃ n : Nat, ∀ g, Sep (twice (List.range n)) (signed o) (fun x => t x g)) ↔
      ∃ z, PeerB63.Boundary o t z := by
  rw [← PeerB63.boundary_iff]
  apply not_congr
  simp only [signed_exact,Envelope63.decoder]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n, fun a b e => funext (fun g => propext ?_)⟩
    exact h a b (same.mpr fun k m => e k (List.mem_range.mp m)) g
  · rintro ⟨n,h⟩
    refine ⟨n,fun a b e g => ?_⟩
    exact iff_of_eq (congrFun (h a b fun k hk => same.mp e k (List.mem_range.mpr hk)) g)
end Dual63
