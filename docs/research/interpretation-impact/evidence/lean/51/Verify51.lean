import Books51
import Grid49
namespace Verify51
open Text31 Books51 Source48 Compact30 Limit49 Grid49 Uniform49
variable {K J W V Q B U : Type}
def bits (names xs : List Head) := names.map fun h => decide (h ∈ xs)
def namesAll (names : List Head) (b : Book K J) :=
  ∀ r ∈ b.rules, r.title ∈ names

theorem memberTitle (names : List Head) (b : Book K J) (good : namesAll names b)
    (a : Head) (hit : a ∈ outputs b) : a ∈ names := by
  obtain ⟨r,m,t⟩ := List.mem_flatMap.mp hit
  have e := ((Anchor50.surface r b.facts (fun j => b.facts j = true)
    (fun _ => Iff.rfl) a).mp t).1
  rw [e]
  exact good _ m

theorem atBit (xs ys names : List Head) :
    bits names xs = bits names ys ↔ ∀ a ∈ names, (a ∈ xs ↔ a ∈ ys) := by
  induction names with
  | nil => simp [bits]
  | cons a t ih =>
    change (decide (a ∈ xs) :: bits t xs = decide (a ∈ ys) :: bits t ys) ↔ _
    rw [List.cons.injEq,ih,List.forall_mem_cons]
    simp

theorem flags (names : List Head) (b c : Book K J)
    (f : namesAll names b) (g : namesAll names c) :
    bits names (outputs b) = bits names (outputs c) ↔ emits b = emits c := by
  rw [atBit]
  constructor
  · intro h
    exact funext fun a => propext
      ⟨fun p => (h a (memberTitle names b f a p)).mp p,
       fun p => (h a (memberTitle names c g a p)).mpr p⟩
  · intro e a _
    exact Iff.of_eq (congrFun e a)

variable (D : W → Prop) (law : W → Claim K → Prop) (b : W → Book K J)
    (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
    (p : Nat → Stream → Bool) (z : Stream → W × (Q → B))
    (o : Nat → Stream → U) (names : List Head)
def vector (x : Stream) := bits names (outputs (b (z x).1))
structure Coding : Prop where
  inside : ∀ x, actual (domain p) x → valid D R (z x)
  onto : ∀ w, valid D R w → ∃ x, actual (domain p) x ∧ z x = w
  observation : ∀ x y, actual (domain p) x → actual (domain p) y →
    ((∀ i, o i x = o i y) ↔ packet v S (z x) = packet v S (z y))

theorem decoded (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x))
    (x y : Stream) (u : D (z x).1) (w : D (z y).1) :
    vector b z names x = vector b z names y ↔
      answer law (z x).1 = answer law (z y).1 := by
  unfold vector
  rw [flags names _ _ (cat _ u) (cat _ w),
      bookExact _ _ (fit _ u),bookExact _ _ (fit _ w)]
  exact Iff.rfl

theorem transfer (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x))
    (c : Coding D v R S p z o) :
    reliable D (answer law) v R S ↔ separate (domain p) (vector b z names) o := by
  constructor
  · intro h x y dx dy eq
    have a := c.inside x dx
    have d := c.inside y dy
    exact (decoded D law b z names fit cat x y a.1 d.1).mpr
      (h _ _ a d ((c.observation x y dx dy).mp eq))
  · intro h u w du dw e
    obtain ⟨x,dx,rfl⟩ := c.onto u du
    obtain ⟨y,dy,rfl⟩ := c.onto w dw
    exact (decoded D law b z names fit cat x y du.1 dw.1).mp
      (h x y dx dy ((c.observation x y dx dy).mpr e))

variable [DecidableEq U] (r : Nat → Nat)
theorem finiteGate (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x))
    (c : Coding D v R S p z o)
    (wid : ∀ n, width p (vector b z names) o n (r n))
    (nest : nested (domain p)) :
    (∃ n, check p (vector b z names) o n (r n) = true) ↔
      ∀ u t, (∃ x, admits D v R S x u t) → ∃ a, release D b v R S u t a := by
  rw [← stopping _ _ _ _ wid nest,← transfer _ _ _ _ _ _ _ _ _ _ fit cat c]
  exact whole _ _ _ _ _ _ fit

theorem observed (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x)) (c : Coding D v R S p z o)
    (wid : ∀ n, width p (vector b z names) o n (r n)) (nest : nested (domain p))
    (pass : ∃ n, check p (vector b z names) o n (r n) = true)
    (u : V) (t : Q → B) (x : W) (real : admits D v R S x u t) :
    release D b v R S u t (compiled b x) ∧ compiled b x = answer law x ∧
    ∀ y, admits D v R S y u t → answer law y = compiled b x := by
  obtain ⟨a,h⟩ := (finiteGate D law b v R S p z o names r fit cat c wid nest).mp
    pass u t ⟨x,real⟩
  have g := ((single _ _ _ _ _ _ fit u t a).mp h).2
  have e : compiled b x = answer law x := bookExact _ _ (fit x real.1)
  exact ⟨(e.trans (g x real)).symm ▸ h,e,fun y q => (g y q).trans (e.trans (g x real)).symm⟩
end Verify51

#print axioms Verify51.memberTitle
#print axioms Verify51.atBit
#print axioms Verify51.flags
#print axioms Verify51.decoded
#print axioms Verify51.transfer
#print axioms Verify51.finiteGate
#print axioms Verify51.observed
