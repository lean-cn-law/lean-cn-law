import Profile59
import Touch59
namespace Preserve59
open Surface59 Share59 Address59 Arms59 Envelope59 Profile59
-- Executable canonical answer code without first deciding which split to license.
def anyOff {n : Nat} (a : Fin n → Bool) :=
  (List.finRange n).any (fun i => !(a i))
theorem off {n : Nat} (a : Fin n → Bool) :
    anyOff a = true ↔ ∃ i, a i = false := by simp [anyOff]
def compress (l s r : Txt) (x : Env) :=
  let a := byRow l s r x
  let b := byCol l s r x
  if anyOff a && anyOff b then some (a,b) else none
theorem executed (l s r : Txt) (x : Env) : compress l s r x = code l s r x := by
  have bridge : (anyOff (byRow l s r x) && anyOff (byCol l s r x)) = true ↔
      mixed (byRow l s r x) (byCol l s r x) := by simp [off,mixed]
  by_cases h : mixed (byRow l s r x) (byCol l s r x) <;>
    simp only [compress,code,signature,bridge,h,↓reduceIte]
theorem equality (l s r : Txt) (x y : Env) :
    compress l s r x = compress l s r y ↔
      ∀ c, pool l s r c → ans x c = ans y c := by
  rw [executed,executed,unchosen]

variable {I W Y : Type}
def Stable (m : I → W → Env) (law : I → W → Y) (k : Arm → Prop) : Prop :=
  ∀ i u v, (∀ a, k a → m i u a = m i v a) → law i u = law i v
def Pivot (m : I → W → Env) (law : I → W → Y) (k : Arm → Prop) (a : Arm) : Prop :=
  ∃ i u v, (∀ b, k b → b ≠ a → m i u b = m i v b) ∧ law i u ≠ law i v
def Least (m : I → W → Env) (law : I → W → Y) (k : Arm → Prop) : Prop :=
  Stable m law k ∧ ∀ j : Arm → Prop, (∀ a, j a → k a) → Stable m law j → ∀ a, k a → j a

-- An exactness criterion on a restricted population of inputs. No product assumption.
theorem pivots (m : I → W → Env) (law : I → W → Y) (k : Arm → Prop) (safe : Stable m law k) :
    Least m law k ↔ ∀ a, k a → Pivot m law k a := by
  constructor
  · intro best a included
    apply Classical.byContradiction
    intro no
    let j := fun b => k b ∧ b ≠ a
    have sub : ∀ b, j b → k b := fun _ h => h.1
    have yes : Stable m law j := by
      intro i u v agree
      exact Classical.byContradiction (fun bad =>
        no ⟨i,u,v,fun b hb ne => agree b ⟨hb,ne⟩,bad⟩)
    exact (best.2 j sub yes a included).2 rfl
  · intro all
    refine ⟨safe,?_⟩
    intro j sub smaller a included
    apply Classical.byContradiction
    intro no
    obtain ⟨i,u,v,same,bad⟩ := all a included
    exact bad (smaller i u v fun b hb => same b (sub b hb) (fun eq => no (eq ▸ hb)))

-- A single nonempty selection for each interpretation works for all facts.
def Licensed (l s r : Txt) (m : I → W → Env) (law : I → W → Y) :=
  ∀ i, ∃ c, pool l s r c ∧ ∃ project : (Bool → Prop) → Y,
    ∀ w, law i w = project (ans (m i w) c)
theorem joint (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) (m : I → W → Env) (law : I → W → Y)
    (bound : Licensed l s r m law) :
    Stable m law (stock l s r) ∧
    (Least m law (stock l s r) ↔ ∀ a ∈ fields l s r, Pivot m law (stock l s r) a) ∧
    ∀ i u v, compress l s r (m i u) = compress l s r (m i v) → law i u = law i v := by
  have lift : ∀ i u v, (∀ c, pool l s r c → ans (m i u) c = ans (m i v) c) → law i u = law i v := by
    intro i u v eq
    obtain ⟨c,ok,p,h⟩ := bound i
    rw [h,h,eq _ ok]
  have st : Stable m law (stock l s r) := fun i u v eq =>
    lift i u v ((fromText _ _ _ hl hr).1 _ _ eq)
  exact ⟨st,pivots _ _ _ st,fun i u v e => lift i u v ((equality _ _ _ _ _).mp e)⟩

-- A tied pair of side values defeats a lower bound inferred from the axes alone.
theorem tied :
    (∀ a : Bool, ∃ x : Bool, (x || x) = a) ∧
    (∀ a b : Bool, a = b → (a || a) = (b || b)) ∧
    ¬ (∀ a b x y : Bool, a = x → (a || b) = (x || y)) := by decide
end Preserve59
#print axioms Preserve59.off
#print axioms Preserve59.executed
#print axioms Preserve59.equality
#print axioms Preserve59.pivots
#print axioms Preserve59.joint
#print axioms Preserve59.tied
