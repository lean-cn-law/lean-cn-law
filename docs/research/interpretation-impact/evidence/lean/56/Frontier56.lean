import Gate56
import Bits54
import Hidden55
import Adaptive56

namespace Frontier56
open Basis50 Colour54
variable {W P F O G Q B I R : Type} (ok : P → Prop) (uses : P → F → Prop)
  (L : W → P → Prop) (obs : W → O)

-- At most n: an unused slot contributes no parse, unlike an empty dictionary.
abbrev Pack (F : Type) (n : Nat) := (m : Fin (n+1)) × (Fin m.val → F → Prop)
def result {n : Nat} (d : Pack F n) := family ok uses d.2
def bound (n : Nat) := ∀ w, ∃ m ≤ n, (∀ p, L w p → ok p) ∧ colours ok uses (L w) (Fin m)
def identify (n b : Nat) :=
  ∃ (e : W → Fin (2^b)) (make : O → Fin (2^b) → Pack F n),
    ∀ w, result ok uses (make (obs w) (e w)) = L w

theorem pack (n : Nat) :
    bound ok uses L n ↔ ∀ w, ∃ d : Pack F n, result ok uses d = L w := by
  constructor
  · intro h w
    obtain ⟨m,le,okm⟩ := h w
    obtain ⟨d,a⟩ := (Colour54.exact _ _ _ _).mpr okm
    exact ⟨⟨⟨m,Nat.lt_succ_of_le le⟩,d⟩,a⟩
  · intro h w
    obtain ⟨⟨m,d⟩,a⟩ := h w
    exact ⟨m.val,Nat.le_of_lt_succ m.isLt,(Colour54.exact _ _ _ _).mp ⟨d,a⟩⟩

-- Decoder existence. The sender knows the world, not just the observed fragment.
theorem split (n b : Nat) :
    identify ok uses L obs n b ↔ bound ok uses L n ∧ Bits54.known obs L b := by
  constructor
  · rintro ⟨e,g,h⟩
    exact ⟨(pack _ _ _ _).mpr (fun w => ⟨_,h w⟩),e,fun o m => result ok uses (g o m),h⟩
  · rintro ⟨h,e,d,t⟩
    have pool := (pack ok uses L n).mp h
    have choose (o : O) (m : Fin (2^b)) :
        ∃ v : Pack F n, ∀ w, obs w = o → e w = m → result ok uses v = L w := by
      by_cases a : ∃ w, obs w = o ∧ e w = m
      · obtain ⟨x,rfl,rfl⟩ := a
        obtain ⟨v,p⟩ := pool x
        refine ⟨v,?_⟩
        intro w r s
        exact p.trans ((t x).symm.trans (by rw [← r,← s]; exact t w))
      · exact ⟨⟨0,fun _ _ => False⟩,fun w u v => False.elim (a ⟨w,u,v⟩)⟩
    exact ⟨e,fun o m => Classical.choose (choose o m),
      fun w => Classical.choose_spec (choose (obs w) (e w)) w rfl rfl⟩

theorem price (n b : Nat) (size : O → Nat)
    (r : ∀ o, Fin (size o) → Bits54.Fiber obs o)
    (all : ∀ o, Bits54.covers (Bits54.localTarget obs L o) (r o))
    (sep : ∀ o, Bits54.distinct (Bits54.localTarget obs L o) (r o)) :
    identify ok uses L obs n b ↔ bound ok uses L n ∧ ∀ o, size o ≤ 2^b := by
  rw [split,Bits54.grouped obs L size r all sep]

theorem zero (n : Nat) :
    identify ok uses L obs n 0 ↔
      bound ok uses L n ∧ ∀ x y, obs x = obs y → L x = L y := by
  rw [split,Bits54.zeroBits]

-- Hidden dependency graphs. No extra bits, and no fabricated states.
variable (D : W → G → Prop) (f : W → Q → B) (dep : G → I → Q → Prop)
  (k : Nat) (reads : R → Q → Prop) (rs : List R)
abbrev Record := {z : W × (Q → B) // Hidden55.live D f dep k reads rs z.1 z.2}
def answer (z : Record D f dep k reads rs) := L z.val.1
def seen (z : Record D f dep k reads rs) := z.val.2

theorem hiddenGate (n : Nat) :
    identify ok uses (answer L D f dep k reads rs) (seen D f dep k reads rs) n 0 ↔
    bound ok uses (answer L D f dep k reads rs) n ∧
    ∀ t : Hidden55.Test (I := I) D L k, ∃ r ∈ rs, Hidden55.survives D L f dep k reads t r := by
  rw [zero,← Hidden55.transversal]
  apply and_congr_right
  intro _
  constructor
  · intro a
    refine ⟨fun y p => ∃ x, Hidden55.live D f dep k reads rs x y ∧ L x p,?_⟩
    intro w y h
    apply funext
    intro p
    apply propext
    constructor
    · rintro ⟨x,hx,z⟩
      have e : L x = L w := a ⟨(x,y),hx⟩ ⟨(w,y),h⟩ rfl
      exact e ▸ z
    · exact fun z => ⟨w,h,z⟩
  · rintro ⟨d,g⟩ x y e
    change x.val.2 = y.val.2 at e
    exact (g _ _ x.property).symm.trans ((congrArg d e).trans (g _ _ y.property))

-- Width and zero-question stopping coincide on precisely the same fiber.
theorem stop (tol : (P → Prop) → Prop)
    (down : ∀ s r : P → Prop, (∀ a, s a → r a) → tol r → tol s)
    (ask : Q → W → Bool) :
    Open56.feasible obs L tol ↔
      ∀ o, Adaptive56.wins ask L tol (fun w => obs w = o) 0 := by
  rw [Open56.optimum _ _ _ down]
  simp only [Adaptive56.dual,Adaptive56.force,Adaptive56.bad]
  constructor
  · rintro a _ ⟨⟨w,rfl⟩,b⟩
    exact b (a w)
  · intro a w
    exact Classical.byContradiction fun b => a (obs w) ⟨⟨w,rfl⟩,b⟩
end Frontier56
#print axioms Frontier56.pack
#print axioms Frontier56.split
#print axioms Frontier56.price
#print axioms Frontier56.zero
#print axioms Frontier56.hiddenGate
#print axioms Frontier56.stop
