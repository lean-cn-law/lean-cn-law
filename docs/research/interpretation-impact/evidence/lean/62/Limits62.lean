import Plans62
import Weak62
/-!
Constructed stress cases. Worlds some false and some true support opposite
answers. The third world none supports both. The labels are technical.
-/
namespace Limits62
open Release62 PeerC62 After62 Plans62
def lo (w : Option Bool) := ∃ b, w = some b
def hi (_ : Option Bool) := True
def f : Empty → Option Bool → Prop := fun i => nomatch i
def e (k : Bool) (w : Option Bool) := w ≠ some k
def q (g : Bool) (w : Option Bool) := w = none ∨ w = some g
def both (_ : Bool) := True
def empty (_ : Bool) := False

theorem upper : Fits lo hi f hi := ⟨fun _ _ => trivial,fun _ _ => trivial,fun i => nomatch i⟩
theorem lower : Fits lo hi f lo := ⟨fun _ a => a,fun _ _ => trivial,fun i => nomatch i⟩

theorem before : Ready lo hi f e q both empty := by
  intro X hx
  have p (w) : Pass e empty w := fun _ h => False.elim h
  have a (k : Bool) : X (some k) := hx.1 _ ⟨k,rfl⟩
  exact ⟨⟨some true,a _,p _⟩,fun g =>
    ⟨fun _ => ⟨some g,a _,p _,.inr rfl⟩,fun _ => trivial⟩⟩

theorem after : Post lo hi f e q both both := by
  have t : Pass e both none := by intro k _; simp [e]
  refine ⟨⟨none,trivial,t⟩,?_⟩
  rintro X _ ⟨w,wx,p⟩ g
  cases w with
  | none => exact ⟨fun _ => ⟨none,wx,t,.inl rfl⟩,fun _ => trivial⟩
  | some a => exact False.elim (p a trivial rfl)

theorem hole (k : Bool) : ¬Post lo hi f e q both (fun j => both j ∧ j ≠ k) := by
  intro h
  have p : Pass e (fun j => both j ∧ j ≠ k) (some k) := by
    intro j v a
    exact v.2 (Option.some.inj a).symm
  obtain ⟨w,⟨b,hb⟩,pw,z⟩ := (h.2 lo lower ⟨some k,⟨k,rfl⟩,p⟩ (!k)).mp trivial
  rcases z with eq|eq
  · rw [eq] at hb
    cases hb
  · exact pw (!k) ⟨trivial,by cases k <;> decide⟩ eq

theorem not_convex :
    Post lo hi f e q both empty ∧ DeleteOne (Post lo hi f e q both) both ∧
    ¬Min (Post lo hi f e q both) both ∧ ¬Ready lo hi f e q both both := by
  have z := ((prior_iff upper).mp before).1
  refine ⟨z,⟨after,fun k _ => hole k⟩,?_,?_⟩
  · intro h
    exact h.2 empty (fun _ _ => trivial) z false trivial
  · intro h
    obtain ⟨w,⟨b,v⟩,p⟩ := (h lo lower).1
    exact p b trivial v

/-- Each compatible pool supports a result, yet no particular witness is mandatory. -/
def blank (_ : Bool) := False
def allB (_ : Bool) := True
def witness (_ : Unit) (_ : Bool) := True
theorem group_only :
    (∀ X, Fits blank allB witness X → Hit X allB) ∧
    ¬∃ w, ∀ X, Fits blank allB witness X → X w := by
  constructor
  · exact fun _ hx => hx.2.2 ()
  · rintro ⟨w,h⟩
    let x := fun v => v ≠ w
    have m : Fits blank allB witness x :=
      ⟨fun _ a => False.elim a,fun _ _ => trivial,
        fun _ => ⟨!w,by unfold x; cases w <;> decide,trivial⟩⟩
    exact h x m rfl

/-- If all that is known is that only zero or both bits can hold,
independent-coordinate tests allow a spurious gain. -/
def pair (x : Bool → Bool) := x false = x true
def mixed (x : Bool → Bool) := x false = true ∧ x true = false
theorem linked :
    (∀ x, pair x → ¬mixed x) ∧
    (∀ k b : Bool, ∃ x, pair x ∧ x k = b) ∧ (∃ x, mixed x) := by
  refine ⟨?_,fun _ b => ⟨fun _ => b,rfl,rfl⟩,⟨fun b => !b,rfl,rfl⟩⟩
  rintro x h ⟨a,b⟩
  exact Bool.false_ne_true (b.symm.trans ((show x false = x true from h).symm.trans a))

/-- If observation of both polarities is legal and truthful, it can decide
a target which has no positive certificate at the negative world. -/
theorem signed_only :
    ¬Weak62.Pos allB (fun (_ : Unit) (w : Bool) => w = true) (· = false) false ∧
    Weak62.Pos allB (Weak62.Signed (fun (_ : Unit) (w : Bool) => w = true)) (· = false) false := by
  constructor
  · intro a
    have h := a true trivial (fun _ _ => rfl)
    cases h
  · refine (Weak62.signed_weakest (U := allB) (e := fun (_ : Unit) (w : Bool) => w = true)
      (· = false) false).mpr ?_
    intro v _ h
    cases v with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true ((h ()).mpr rfl))
end Limits62
