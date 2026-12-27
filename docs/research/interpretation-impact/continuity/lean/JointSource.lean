import Groups48
import ReleaseAudit
namespace Trace46
open Audit46 Fault38
variable {X A W E V : Type} (f : Packet X A W E V)
abbrev Family (E : Type) := (E → Prop) → Prop
def active (q : E) := q ∈ (tab f).menu
def mayRead (m : Family E) (x : OpenExt.State X) (r : E → Bool) :=
  possible f.seen (active f) (fun _ => m) x r
def compatible (m : Family E) (w : W) (r : E → Bool) :=
  possible f.model.read (active f) (fun _ => m) w r
def unique (m : Family E) :=
  safe f.domain f.truth f.seen (active f) (fun _ => m)
def rowsUnique (m : Family E) :=
  safe (fun w => w ∈ f.rows) f.model.target f.model.read (active f) (fun _ => m)

theorem agree {x w} (t : tied f x w) (m : Family E) (r : E → Bool) :
    mayRead f m x r ↔ compatible f m w r := by
  constructor
  · rintro ⟨b,h,u⟩
    exact ⟨b,h,fun q v n => (u q v n).trans (t.2 q v)⟩
  · rintro ⟨b,h,u⟩
    exact ⟨b,h,fun q v n => (u q v n).trans (t.2 q v).symm⟩

theorem project (c : Evidence f) (m : Family E) :
    unique f m ↔ rowsUnique f m := by
  constructor
  · intro h a b r ha hb pa pb
    obtain ⟨x,hx,t⟩ := (represent f c).2 a ha
    obtain ⟨y,hy,u⟩ := (represent f c).2 b hb
    exact t.1.symm.trans ((h x y r hx hy ((agree f t m r).2 pa)
      ((agree f u m r).2 pb)).trans u.1)
  · intro h x y r hx hy px py
    obtain ⟨a,ha,t⟩ := (represent f c).1 x hx
    obtain ⟨b,hb,u⟩ := (represent f c).1 y hy
    exact t.1.trans ((h a b r ha hb ((agree f t m r).1 px)
      ((agree f u m r).1 py)).trans u.1.symm)

-- Includes pairs of masks that disagree about which sources failed.
theorem collisionTest (c : Evidence f) (m : Family E) :
    unique f m ↔ ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
      ∀ s t, m s → m t → separates f.model.read (active f) s t a b := by
  rw [project f c]
  exact criterion _ _ _ _ _

variable {I : Type} (dep : I → E → Prop) (k : Nat)
def damage : Family E := fun b => ∃ xs : List I, xs.length ≤ k ∧ b = Groups48.hit dep xs
def survives :=
  ∀ a b, a ∈ f.rows → b ∈ f.rows → f.model.target a ≠ f.model.target b →
    ∀ xs : List I, xs.length ≤ 2*k →
      ∃ q, active f q ∧ f.model.read a q ≠ f.model.read b q ∧ ¬ Groups48.hit dep xs q

theorem priceOfFault (c : Evidence f) :
    unique f (damage dep k) ↔ survives f dep k := by
  let label := fun w v => f.model.target w = v
  have lab (a b) : label a = label b ↔ f.model.target a = f.model.target b := by
    constructor
    · intro h
      exact Eq.mp (congrFun h (f.model.target a)) rfl |>.symm
    · intro h
      simp only [label,h]
  rw [project f c]
  have liftEq : rowsUnique f (damage dep k) ↔ Groups48.robust
      (fun w => w ∈ f.rows) label f.model.read (active f) dep k := by
    constructor
    · intro h a b r l u s t
      exact (lab a b).2 (h a b r l u s t)
    · intro h a b r l u s t
      exact (lab a b).1 (h a b r l u s t)
  rw [liftEq,Groups48.correction]
  constructor
  · intro h a b ha hb ne xs le
    apply Classical.byContradiction
    intro no
    apply h a b ha hb (fun e => ne ((lab a b).mp e)) xs le
    intro q aq nq
    exact Classical.byContradiction fun miss => no ⟨q,aq,nq,miss⟩
  · intro h a b ha hb ne xs le cov
    obtain ⟨q,aq,nq,miss⟩ := h a b ha hb (fun e => ne ((lab a b).mpr e)) xs le
    exact miss (cov q aq nq)

-- Shared omissions are possible even when every collected signal is true to its source.
theorem blind {a b} (ha : a ∈ f.rows) (hb : b ∈ f.rows) (diff : f.model.target a ≠ f.model.target b)
    (same : ∀ q, active f q → f.model.read a q = f.model.read b q)
    (c : Evidence f) : ¬ unique f (damage dep k) := by
  intro h
  obtain ⟨q,act,nq,_⟩ := (priceOfFault f dep k c).mp h a b ha hb diff [] (Nat.zero_le _)
  exact nq (same q act)
end Trace46
