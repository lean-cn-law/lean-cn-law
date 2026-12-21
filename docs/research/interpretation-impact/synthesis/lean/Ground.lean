import Trust

/- A trace records only the root occurrences supporting this derivation.
   The inference license may itself be represented by a premise. Primitive
   rules must be justified separately. A derivation must be finite even
   if its possible rule graph contains cycles. -/
namespace S5Ground
structure Rules (I A : Type) where
  fact : I → A → Prop
  step : A → A → A → Prop

namespace Rules
variable {I A : Type} (r : Rules I A)

inductive Trace : A → List I → Prop
  | start {i a} : r.fact i a → Trace a [i]
  | apply {a b c u v} : r.step a b c → Trace a u → Trace b v → Trace c (u ++ v)

def Clear (up : I → Prop) (s : List I) := ∀ i ∈ s, up i
def Has (up : I → Prop) (a : A) := ∃ s, r.Trace a s ∧ Clear up s
def Closed (up : I → Prop) (p : A → Prop) :=
  (∀ i a, up i → r.fact i a → p a) ∧ (∀ a b c, r.step a b c → p a → p b → p c)

variable (up : I → Prop) (p : A → Prop)
theorem least (h : r.Closed up p) {a : A} {s : List I} (d : r.Trace a s) :
    Clear up s → p a := by
  induction d with
  | start f => exact fun g => h.1 _ _ (g _ List.mem_cons_self) f
  | apply f _ _ l v =>
    exact fun g => h.2 _ _ _ f (l (fun _ m => g _ (List.mem_append_left _ m)))
      (v (fun _ m => g _ (List.mem_append_right _ m)))

theorem derived : r.Closed up (r.Has up) := by
  constructor
  · intro i a g f
    exact ⟨[i],.start f,by simpa [Clear] using g⟩
  · rintro a b c t ⟨u,i,g⟩ ⟨v,j,h⟩
    refine ⟨u ++ v,.apply t i j,?_⟩
    intro x m
    exact (List.mem_append.mp m).elim (g x) (h x)

theorem independent (a : A) :
    r.Has up a ↔ ∀ q, r.Closed up q → q a := by
  constructor
  · rintro ⟨u,d,k⟩ q closed
    exact r.least up q closed d k
  · exact fun f => f _ (r.derived up)

theorem noRoot (empty : ∀ i a, up i → ¬ r.fact i a) (a : A) : ¬r.Has up a :=
  fun h => (r.independent up a).mp h (fun _ => False)
    ⟨fun i x q f => empty i x q f,fun _ _ _ _ q _ => q⟩

-- The certificate for the claimed set s must have a real derivation
-- needing no roots outside s. Conversely this suffices for ALL outages.
theorem necessary (s : List I) (a : A) :
    (∀ ok : I → Prop, Clear ok s → r.Has ok a) ↔
      ∃ t, r.Trace a t ∧ t ⊆ s := by
  constructor
  · exact fun f => f (fun i => i ∈ s) (fun _ v => v)
  · rintro ⟨t,d,l⟩ ok g
    exact ⟨t,d,fun i v => g i (l v)⟩

def Served (routes : List (List I)) (ok : I → Prop) := ∃ s ∈ routes, Clear ok s
variable (routes : List (List I)) (a : A)
theorem catalogue :
    (∀ ok, Served routes ok ↔ r.Has ok a) ↔
      (∀ s ∈ routes, ∃ t, r.Trace a t ∧ t ⊆ s) ∧
      (∀ t, r.Trace a t → ∃ s ∈ routes, s ⊆ t) := by
  constructor
  · intro v
    refine ⟨fun s m => (r.necessary s a).mp (fun k g => (v k).mp ⟨s,m,g⟩),?_⟩
    intro t d
    exact (v (fun i => i ∈ t)).mpr ⟨t,d,fun _ h => h⟩
  · rintro ⟨f,g⟩ ok
    constructor
    · rintro ⟨s,i,h⟩
      exact (r.necessary s a).mpr (f s i) ok h
    · rintro ⟨t,d,l⟩
      obtain ⟨s,i,j⟩ := g t d
      exact ⟨s,i,fun _ m => l _ (j m)⟩

-- This is the operational bridge. No circular use of an outcome,
-- a target constraint, or its observed occurrence is required.
variable {W E H : Type} (m : S5Trust.Model W E H) (menu : E → Prop)
    (real : W → Prop) (ok : H → I → Prop) (key : E → A) (truth : W → A → Prop)
def Licence :=
  (∀ x, real x → m.scope x ∧ ∃ h, m.fault h ∧ r.Closed (ok h) (truth x)) ∧
  (∀ e, menu e → ∀ h, m.fault h → m.intact h e → r.Has (ok h) (key e)) ∧
  (∀ e, menu e → ∀ x, real x → truth x (key e) → m.allow e x)

theorem represented (l : r.Licence m menu real ok key truth) : m.Adequate menu real := by
  intro x v
  obtain ⟨d,h,q,c⟩ := l.1 x v
  exact ⟨h,d,q,fun e b u => l.2.2 e b x v
    ((r.independent _ _).mp (l.2.1 e b h q u) _ c)⟩

theorem external (target : W → Prop) (l : r.Licence m menu real ok key truth)
    (proof : m.Release menu target) : ∀ x, real x → target x :=
  m.sound _ _ _ (r.represented m menu real ok key truth l) proof

end Rules
end S5Ground
