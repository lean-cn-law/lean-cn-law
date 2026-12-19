import Arms59
namespace Envelope59
open Share59 Address59 Arms59 Surface59
abbrev Choices := Frame → Prop
abbrev Family := Choices → Prop
abbrev Env := Arm → Bool
def eval (x : Env) (f : Frame) := x (headArm f) || x (tailArm f)
def ans (x : Env) (c : Choices) (v : Bool) : Prop := ∃ f, c f ∧ eval x f = v
def active (F : Family) (d : Arm) : Prop := ∃ c, F c ∧ ∃ f, c f ∧ hit f d
def stable (F : Family) (K : Arm → Prop) : Prop :=
  ∀ x y : Env, (∀ a, K a → x a = y a) → ∀ c, F c → ans x c = ans y c
def zero : Env := fun _ => false
def one (a : Arm) : Env := fun b => decide (a = b)
theorem absent (c : Choices) : ¬ ans zero c true := by
  rintro ⟨_,_,h⟩
  contradiction

theorem shows (F : Family) (a : Arm) :
    active F a ↔ ∃ c, F c ∧ ans (one a) c true := by
  simp only [active,ans,eval,one,Bool.or_eq_true,decide_eq_true_eq,hit]

theorem complete (F : Family) (K : Arm → Prop) :
    stable F K ↔ ∀ a, active F a → K a := by
  constructor
  · intro h a hot
    obtain ⟨c,m,p⟩ := (shows F a).mp hot
    apply Classical.byContradiction
    intro no
    apply absent c
    rw [h zero (one a) _ c m]
    · exact p
    · intro b yes
      have ne : a ≠ b := fun he => no (he.symm ▸ yes)
      simp [zero,one,ne]
  · intro h x y same c ok
    have eq (f : Frame) (hf : c f) : eval x f = eval y f := by
      have l := same _ (h _ ⟨c,ok,f,hf,Or.inl rfl⟩)
      have r := same _ (h _ ⟨c,ok,f,hf,Or.inr rfl⟩)
      simp only [eval,l,r]
    funext b
    apply propext
    constructor
    · rintro ⟨f,m,z⟩
      exact ⟨_,m,(eq f m).symm.trans z⟩
    · rintro ⟨f,m,z⟩
      exact ⟨_,m,(eq f m).trans z⟩

def exact (F : Family) (K : Arm → Prop) :=
  stable F K ∧ ∀ J, stable F J → ∀ a, K a → J a
theorem criterion (F : Family) (K : Arm → Prop) :
    exact F K ↔ ∀ a, K a ↔ active F a := by
  constructor
  · rintro ⟨h,m⟩ a
    exact ⟨m _ ((complete F _).mpr fun _ v => v) a,(complete F _).mp h a⟩
  · intro h
    exact ⟨(complete _ _).mpr fun a => (h a).mpr,
       fun j s a k => (complete F j).mp s a ((h a).mp k)⟩

def pool (l s r : Txt) (c : Choices) : Prop :=
  (∃ f, c f) ∧ ∀ f, c f → atCut l s r f
def stock (l s r : Txt) (d : Arm) := d ∈ fields l s r

theorem fromText (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) :
    exact (pool l s r) (stock l s r) := by
  refine (criterion _ _).mpr fun a => ?_
  rw [stock,occurs _ _ _ hl hr]
  constructor
  · rintro ⟨f,h,m⟩
    exact ⟨fun g => g = f,⟨⟨_,rfl⟩,fun g eq => eq.symm ▸ h⟩,f,rfl,m⟩
  · rintro ⟨c,⟨_,h⟩,f,u,m⟩
    exact ⟨f,h f u,m⟩

-- Precise for narrower families once every used arm survives somewhere.
theorem transfer (l s r : Txt) (hl : l ≠ []) (hr : r ≠ [])
    (F : Family) (inside : ∀ c, F c → pool l s r c) :
    stable F (stock l s r) ∧
    (exact F (stock l s r) ↔ ∀ d ∈ fields l s r, active F d) := by
  have sub (a : Arm) (act : active F a) : stock l s r a := by
    obtain ⟨c,ok,k⟩ := act
    exact (complete _ _).mp (fromText _ _ _ hl hr).1 a ⟨c,inside _ ok,k⟩
  refine ⟨(complete _ _).mpr sub,?_⟩
  rw [criterion]
  exact ⟨fun m d => (m d).mp,fun m d => ⟨m d,sub d⟩⟩
end Envelope59
#print axioms Envelope59.absent
#print axioms Envelope59.shows
#print axioms Envelope59.complete
#print axioms Envelope59.criterion
#print axioms Envelope59.fromText
#print axioms Envelope59.transfer
