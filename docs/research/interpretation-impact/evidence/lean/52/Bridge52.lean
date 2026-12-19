import Opt52
import Verify51
namespace Bridge52
open Source48 Books51 Text31 Verify51 Tree52 Opt52
variable {K J W Q : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (R : W → (Q → Bool) → Prop) (names : List Head)
  (qs : List Q) (price : Q → Nat) (xs : List (W × (Q → Bool)))

def answerBits (z : W × (Q → Bool)) := bits names (outputs (b z.1))
def fixed := reliable D (answer law) (fun _ => ()) R (fun q => q ∈ qs)
def optimize := plan Prod.snd (answerBits b names) price qs [] xs

theorem allPool (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (listOK : ∀ z, z ∈ xs ↔ valid D R z) :
    sufficient Prod.snd (answerBits b names) qs xs ↔ fixed D law R qs := by
  have eq (x y : W × (Q → Bool)) (dx : valid D R x) (dy : valid D R y) :
      answerBits b names x = answerBits b names y ↔ answer law x.1 = answer law y.1 := by
    unfold answerBits
    rw [flags names _ _ (cat _ dx.1) (cat _ dy.1),bookExact _ _ (fit _ dx.1),
      bookExact _ _ (fit _ dy.1)]
    exact Iff.rfl
  constructor
  · intro h x y dx dy key
    exact (eq x y dx dy).mp (h x ((listOK _).mpr dx) y ((listOK _).mpr dy)
       ((Separate47.sameKey _ _ _ _ _).mp key).2)
  · intro h x mx y my e
    have d := (listOK _).mp mx
    have g := (listOK _).mp my
    exact (eq x y d g).mpr (h x y d g ((Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,e⟩))

/-- Once an initial observation is fixed in D, adaptive questions can
reduce price but cannot resolve a collision on the whole allowed pool. -/
theorem cannotLearn (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (listOK : ∀ z, z ∈ xs ↔ valid D R z) :
    optimize b names qs price xs = none ↔ ¬fixed D law R qs := by
  rw [optimize,impossible,allPool D law b R names qs xs fit cat listOK]

theorem cheapest (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (listOK : ∀ z, z ∈ xs ↔ valid D R z)
    (h : fixed D law R qs) :
    ∃ k t, optimize b names qs price xs = some (k,t) ∧
      good Prod.snd (answerBits b names) price qs xs k t ∧
      ∀ j, doable Prod.snd (answerBits b names) price qs xs j → k ≤ j := by
  cases eq : optimize b names qs price xs with
  | none => exact ((cannotLearn _ _ _ _ _ _ _ _ fit cat listOK).mp eq h).elim
  | some kt =>
    obtain ⟨k,t⟩ := kt
    exact ⟨k,t,rfl,optimal _ _ _ _ _ _ _ _ eq⟩
end Bridge52

#print axioms Bridge52.allPool
#print axioms Bridge52.cannotLearn
#print axioms Bridge52.cheapest
