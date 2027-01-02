import Limit

namespace Policy
variable {W Q V : Type} (m u : Model W Q V)

-- Only visited tests need permission. Each observation uses the same
-- evidence object under the supplied identification of x and y.
def along (x y : W) : Plan Q V → Prop
  | .stop _ => True
  | .ask q l r => q ∈ u.menu ∧ m.read x q = u.read y q ∧
      u.price q ≤ m.price q ∧ if m.read x q then along x y l else along x y r

theorem transport (x y : W) (p : Plan Q V) (a : along m u x y p) :
    legal u y p ∧ run u y p = run m x p ∧ cost u y p ≤ cost m x p := by
  induction p with
  | stop v => exact ⟨trivial,rfl,Nat.le_refl _⟩
  | ask q l r il ir =>
    rw [along] at a
    obtain ⟨h,e,c,k⟩ := a
    cases t : m.read x q with
    | true =>
      simp [t] at k
      obtain ⟨ok,val,le⟩ := il k
      simp only [legal,run,cost,← e,t,ite_true]
      exact ⟨⟨h,ok⟩,val,Nat.add_le_add c le⟩
    | false =>
      simp [t] at k
      obtain ⟨ok,val,le⟩ := ir k
      simp only [legal,run,cost,← e,t,Bool.false_eq_true,ite_false]
      exact ⟨⟨h,ok⟩,val,Nat.add_le_add c le⟩

def preserved (d : List W) (p : Plan Q V) (y : W) :=
  ∃ x ∈ d, m.target x = u.target y ∧ along m u x y p

-- For a previously certified frozen policy, exact residual obligations.
-- Preserved is sufficient, not necessary. A changed path can still pass.
theorem residual (d e : List W) (p : Plan Q V) (b : Nat) (old : fits m d p b) :
    fits u e p b ↔
      ∀ y ∈ e, ¬preserved m u d p y → good u p y ∧ cost u y p ≤ b := by
  constructor
  · exact fun h y hy _ => h y hy
  intro fresh y hy
  by_cases saved : preserved m u d p y
  · obtain ⟨x,hx,t,a⟩ := saved
    obtain ⟨ok,v,le⟩ := transport m u x y p a
    obtain ⟨⟨_,out⟩,co⟩ := old x hx
    exact ⟨⟨ok,v.trans (out.trans t)⟩,Nat.le_trans le co⟩
  · exact fresh y hy saved

theorem shrink {d e : List W} (sub : e ⊆ d) (p : Plan Q V) (b : Nat)
    (h : fits m d p b) : fits m e p b :=
  fun y hy => h y (sub hy)

-- When the task only gets harder, the old lower bound transports too.
def harder (d e : List W) :=
  ∀ p b, fits u e p b → fits m d p b

theorem expand {d e : List W} (sub : d ⊆ e) : harder m m d e :=
  fun p b h => shrink m sub p b h

theorem pin_optimum (d e : List W) (b : Nat)
    (prior : optimum m d b) (hard : harder m u d e) (new : attainable u e b) :
    optimum u e b := by
  refine ⟨new,?_⟩
  rintro a ⟨p,h⟩
  exact prior.2 _ ⟨p,hard p a h⟩

-- certify a particular plan at a given cost using one lower-budget test.
def optimalPlan (d : List W) (p : Plan Q V) (b : Nat) :=
  fits m d p b ∧ ∀ a, attainable m d a → b ≤ a

theorem reuse_iff [DecidableEq V] [Inhabited V]
    (d e : List W) (p : Plan Q V) (b : Nat) (old : fits m d p b) :
    optimalPlan u e p b ↔
    (∀ y ∈ e, ¬preserved m u d p y → good u p y ∧ cost u y p ≤ b) ∧
    (b = 0 ∨ can u e (b-1) = false) := by
  rw [← residual m u d e p b old]
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨ok,((adjacent u e b).1 ⟨⟨p,ok⟩,h⟩).2⟩
  · rintro ⟨ok,h⟩
    exact ⟨ok,((adjacent u e b).2 ⟨(certified u e _).2 ⟨p,ok⟩,h⟩).2⟩

-- Each epoch has a known optimum. Product certainty across epochs supports
-- addition; if the same hidden world must persist, this lower bound can fail.
def pairFits (d e : List W) (p r : Plan Q V) (b : Nat) :=
  ∀ x ∈ d, ∀ y ∈ e,
    good m p x ∧ good u r y ∧ cost m x p + cost u y r ≤ b

theorem witness (d : List W) (b : Nat) (live : ∃ w ∈ d, True)
    (opt : optimum m d b) (p : Plan Q V) (ok : ∀ w ∈ d, good m p w) :
    ∃ x ∈ d, b ≤ cost m x p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w,hw,_⟩ := live
  have pos : 0 < b := by
    have low : ¬ b ≤ cost m w p := fun h => no ⟨w,hw,h⟩
    omega
  have le : b ≤ b-1 := opt.2 _ ⟨p,fun x hx => by
    have a : ¬ b ≤ cost m x p := fun h => no ⟨x,hx,h⟩
    exact ⟨ok x hx,by omega⟩⟩
  omega

theorem product_optimum (d e : List W) (a b : Nat)
    (dx : ∃ w ∈ d, True) (dy : ∃ w ∈ e, True)
    (oa : optimum m d a) (ob : optimum u e b) :
    (∃ p r, pairFits m u d e p r (a+b)) ∧
      ∀ p r k, pairFits m u d e p r k → a+b ≤ k := by
  constructor
  · obtain ⟨p,hp⟩ := oa.1
    obtain ⟨r,hr⟩ := ob.1
    exact ⟨p,r,fun x hx y hy => ⟨(hp x hx).1,(hr y hy).1,
      Nat.add_le_add (hp x hx).2 (hr y hy).2⟩⟩
  · intro p r k ok
    obtain ⟨x,hx,_⟩ := dx
    obtain ⟨y,hy,_⟩ := dy
    obtain ⟨v,hv,va⟩ := witness m d a ⟨x,hx,trivial⟩ oa p (fun w h => (ok w h y hy).1)
    obtain ⟨w,hw,wb⟩ := witness u e b ⟨y,hy,trivial⟩ ob r (fun z h => (ok x hx z h).2.1)
    exact Nat.le_trans (Nat.add_le_add va wb) (ok v hv w hw).2.2

-- Two fixed routes pay on opposite states. Under a shared state their
-- separate worst paths cannot occur together.
theorem incompatible_peaks :
    (∀ x : Bool, (if x then 1 else 0) + (if x then 0 else 1) = 1) ∧
      (∃ x : Bool, (if x then 1 else 0) = 1) ∧
      (∃ x : Bool, (if x then 0 else 1) = 1) := by decide
end Policy
