import Scope6
/- Strong and weak non-vacuity on an open registry are different.
   The example contains two nonempty but incompatible statements. -/
namespace S6.Trail
variable {N J W E : Type} (a : Trail N E J) (closed : N → Prop)
  (s : E → Prop) (k : Nat) (d : W → Prop) (r : E → W → Prop)

theorem identityLoss (z : k = 0 ∨ ¬Nonempty J) (w : W) :
    (a.observe k d r).May s w ↔ d w ∧ ∀ e, s e → r e w := by
  constructor
  · rintro ⟨_,u,_,h⟩
    refine ⟨u,fun e v => h e v ?_⟩
    rintro ⟨i,j,_⟩
    rcases z with v|v
    · have h' := i.isLt
      omega
    · exact v ⟨j⟩
  · rintro ⟨u,h⟩
    exact ⟨fun _ => none,u,trivial,fun e t _ => h e t⟩

theorem frozen (z : k = 0 ∨ ¬Nonempty J) (p : W → Prop) :
    a.Assured closed s k d r p ↔ (a.observe k d r).Release s p := by
  refine ⟨fun v => v _ (a.actual closed),?_⟩
  intro h t _
  have f : ∀ w, (t.observe k d r).May s w ↔ (a.observe k d r).May s w :=
    fun w => (t.identityLoss s k d r z w).trans (a.identityLoss s k d r z w).symm
  obtain ⟨⟨w,q⟩,b⟩ := h
  exact ⟨⟨w,(f w).mpr q⟩,fun x l => b x ((f x).mp l)⟩

-- A claim can be consistently allowed in some completion. A robust
-- release also needs its live premise in EVERY completion.
theorem union (w : W) :
    (∃ t, a.Completion closed t ∧ (t.observe k d r).May s w) ↔
      ((a.fill closed).observe k d r).May s w := by
  constructor
  · rintro ⟨t,v,q⟩
    exact t.enlarge s k d r
      (fun j e _ h => (a.sharp closed j e).mpr (a.upper closed v h)) w q
  · exact fun h => ⟨_,a.greatest closed,h⟩

theorem intersection (w : W) :
    (∀ t, a.Completion closed t → (t.observe k d r).May s w) ↔
      (a.observe k d r).May s w :=
  ⟨fun h => h _ (a.actual closed),
   fun h _ v => a.enlarge s k d r (fun _ _ _ => a.low closed v) w h⟩
end S6.Trail

namespace S6.Opposed
def base : Trail Bool Bool Unit := ⟨id,fun _ _ => False,fun _ _ => False⟩
def inspected (e : Bool) := e = false
def all (_ : Bool) := True
def wants (e w : Bool) := w = e
theorem incompatible (k : Nat) : ¬ (base.observe k all wants).Live all := by
  rintro ⟨w,_,_,_,q⟩
  have rwant : ∀ e, w = e := by
    intro e
    apply q e trivial
    rintro ⟨_,_,_,_,_,o⟩
    exact o
  exact Bool.noConfusion ((rwant false).symm.trans (rwant true))

theorem enough (k : Nat) (w : Bool) :
    (base.observe k all wants).May (base.protectedBy inspected all) w ↔ w = false := by
  constructor
  · rintro ⟨_,_,_,q⟩
    apply q false
    · refine ⟨trivial,?_⟩
      intro n p
      cases p with
      | start => rfl
      | up _ h => exact False.elim h
    · rintro ⟨_,_,_,_,_,o⟩
      exact o
  · intro h
    refine ⟨fun _ => none,trivial,trivial,?_⟩
    intro e c _
    have fixed : e = false := c.2 _ .start
    exact h.trans fixed.symm

theorem apparent :
    (∀ e, ∃ w, wants e w) ∧
    (∀ w, (∃ t, base.Completion inspected t ∧ (t.observe 1 all wants).May all w) ↔ w = false) ∧
    ¬ base.Assured inspected all 1 all wants (· = false) := by
  refine ⟨fun e => ⟨e,rfl⟩,?_,fun h => incompatible 1 (h _ (base.actual inspected)).1⟩
  intro w
  exact (base.union inspected all 1 all wants w).trans
    ((base.secure inspected all 1 all wants () (by decide) w).trans (enough 1 w))

theorem budgetMatters :
    (base.observe 0 all wants).May (base.protectedBy inspected all) false ∧
    ¬ ((base.fill inspected).observe 0 all wants).May all false := by
  refine ⟨(enough 0 _).mpr rfl,?_⟩
  intro h
  have t := ((base.fill inspected).identityLoss all 0 all wants (.inl rfl) false).mp h
  exact incompatible 0 ⟨false,(base.identityLoss all 0 all wants (.inl rfl) false).mpr t⟩
end S6.Opposed
