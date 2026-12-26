namespace Expand19
open Source19
variable {F G X : Type}

-- Each high-level occurrence can be replaced by its own scoped rule.
def expand (meaning : F → Rule G) : Rule F → Rule G
  | .atom i => meaning i
  | .both a b => .both (expand meaning a) (expand meaning b)
  | .any a b => .any (expand meaning a) (expand meaning b)
  | .exceptIf a b => .exceptIf (expand meaning a) (expand meaning b)

theorem footprint (m : F → Rule G) (a : Rule F) :
    reads (expand m a) = (reads a).flatMap (fun i => reads (m i)) := by
  induction a with
  | atom i => simp [reads,expand]
  | both _ _ l r | any _ _ l r | exceptIf _ _ l r =>
    simp [reads,expand,l,r,List.flatMap_append]

theorem substSemantics (m : F → Rule G) (r : G → Bool) (a : Rule F) :
    eval r (expand m a) = eval (fun i => eval r (m i)) a := by
  induction a with
  | atom i => rfl
  | both _ _ l r | any _ _ l r | exceptIf _ _ l r =>
    simp only [expand,eval,l,r]

theorem sound (m : F → Rule G) (a : Rule F) (D : X → Prop)
    (raw : X → G → Bool) (law : X → F → Bool)
    (ok : ∀ x, D x → ∀ i ∈ reads a, eval (raw x) (m i) = law x i) :
    ∀ x, D x → eval (raw x) (expand m a) = eval (law x) a := by
  intro x d
  rw [substSemantics]
  exact sufficient _ _ _ (ok x d)

-- Certificates for permitted fact patterns. Syntactic dependencies may be redundant.
theorem transfer (m : F → Rule G) (a : Rule F) (D : X → Prop)
    (raw : X → G → Bool) (law : X → F → Bool)
    (ok : ∀ x, D x → ∀ i ∈ reads a, eval (raw x) (m i) = law x i)
    (x y : X) (p : D x) (q : D y)
    (eq : ∀ i ∈ (reads a).flatMap (fun i => reads (m i)), raw x i = raw y i) :
    eval (law x) a = eval (law y) a := by
  rw [← sound m a D raw law ok x p,← sound m a D raw law ok y q]
  apply sufficient
  rw [footprint]
  exact eq

-- A label that hides a legal qualification cannot implement the general guard.
theorem proxy (tag : Bool) :
    ¬ ∃ classify : Bool → Bool,
      ∀ qualified : Bool, (true && !(classify tag)) = (true && !qualified) := by
  rintro ⟨classify,h⟩
  have n := (h true).symm.trans (h false)
  exact Bool.noConfusion n

-- Under a domain certificate a proxy can suffice, even when the hidden field is not fixed.
theorem whenProxy (T N P Z : X → Bool) (D : X → Prop) :
    (∀ x, D x → (T x && !(N x || P x)) = (T x && !(N x || Z x))) ↔
    (∀ x, D x → T x = true → N x = false → P x = Z x) := by
  constructor
  · intro h x d t n
    simpa [t,n] using h x d
  · intro h x d
    cases t : T x with
    | false => rfl
    | true =>
      cases n : N x with
      | true => rfl
      | false => rw [h x d t n]
end Expand19

#print axioms Expand19.footprint
#print axioms Expand19.substSemantics
#print axioms Expand19.sound
#print axioms Expand19.transfer
#print axioms Expand19.proxy
#print axioms Expand19.whenProxy
