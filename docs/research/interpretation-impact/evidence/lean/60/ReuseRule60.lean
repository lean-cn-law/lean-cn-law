import Revoke59
import CnLaw.Kernel.Interpretation
import Lane60
namespace ReuseRule60
open Revoke59 CnLaw.Interpretation Lane60
variable {W B Y : Type}
-- Versions can change both the feasible domain and the answer function.
def response (d : W → Prop) (key : W → B) (out : W → Y) (pick : B → Prop) (y : Y) :=
  ∃ x, d x ∧ pick (key x) ∧ out x = y
def lifted (d : W → Prop) (out : W → Y) (z : W × Y) := d z.1 ∧ out z.1 = z.2
def carried (a b : W → Prop) (key : W → B) (f g : W → Y) :=
  ∀ x, b x → ∃ z, a z ∧ key z = key x ∧ f z = g x

theorem lift_eq (d : W → Prop) (key : W → B) (out : W → Y) (pick : B → Prop) (y : Y) :
    answers (lifted d out) (fun z => key z.1) Prod.snd pick y ↔ response d key out pick y := by
  constructor
  · rintro ⟨⟨x,u⟩,⟨dx,h⟩,p,e⟩
    exact ⟨x,dx,p,h.trans e⟩
  · rintro ⟨x,dx,p,h⟩
    exact ⟨(x,y),⟨dx,h⟩,p,rfl⟩
theorem oneWay (a b : W → Prop) (key : W → B) (f g : W → Y) :
    (∀ pick y, response b key g pick y → response a key f pick y) ↔ carried a b key f g := by
  have v := allSelections (lifted a f) (lifted b g) (fun z => key z.1) Prod.snd
  simp only [lift_eq] at v
  rw [v]
  constructor
  · intro h x bx
    obtain ⟨z,⟨az,fz⟩,k,u⟩ := h (x,g x) ⟨bx,rfl⟩
    exact ⟨z.1,az,k,fz.trans u⟩
  · rintro h ⟨x,y⟩ ⟨bx,e⟩
    obtain ⟨z,az,k,r⟩ := h x bx
    exact ⟨(z,y),⟨az,r.trans e⟩,k,rfl⟩
theorem bothWays (a b : W → Prop) (key : W → B) (f g : W → Y) :
    (∀ p, response a key f p = response b key g p) ↔
    carried a b key f g ∧ carried b a key g f := by
  rw [← oneWay,← oneWay]
  constructor
  · intro h
    exact ⟨fun p y t => by rwa [h p],fun p y t => by rwa [← h p]⟩
  · rintro ⟨v,u⟩ p
    exact funext fun y => propext ⟨u p y,v p y⟩

-- Anchor both readings to the same file. Disagreement during an active joint motion
-- is exactly the existence of a valid pivot in the common domain.
def jointReading (r : Policy60.Reading) (x : File) := result x r
theorem witness (d : File → Prop) (r s : Policy60.Reading) :
    (∃ expected, DisagreeOn d (fun x => jointReading r x = expected)
        (fun x => jointReading s x = expected)) ↔
    r ≠ s ∧ ∃ x, d x ∧ on x := by
  constructor
  · rintro ⟨v,x,m,h⟩
    have ne : result x r ≠ result x s := by
      unfold jointReading at h
      intro q
      simp only [q] at h
      exact h.elim (fun t => t.2 t.1) (fun t => t.2 t.1)
    have z := (pivotIff x r s).mp ne
    exact ⟨z.1,x,m,z.2⟩
  · rintro ⟨u,x,m,o⟩
    exact ⟨result x r,x,m,Or.inl ⟨rfl,Ne.symm ((pivotIff _ _ _).mpr ⟨u,o⟩)⟩⟩
theorem allFiles (answerA answerB : W → Y) (h : ∀ x, answerA x = answerB x)
    (d : W → Prop) (key : W → B) :
    ∀ p, response d key (answerA : W → Y) p = response d key answerB p := by
  rw [funext h]
  exact fun _ => rfl
end ReuseRule60

#print axioms ReuseRule60.lift_eq
#print axioms ReuseRule60.oneWay
#print axioms ReuseRule60.bothWays
#print axioms ReuseRule60.witness
#print axioms ReuseRule60.allFiles
