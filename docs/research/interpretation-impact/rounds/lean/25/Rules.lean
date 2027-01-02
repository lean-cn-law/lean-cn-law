namespace Rules25
variable {K : Type}

structure Policy (A : Type) where
  must : A → Prop
  forbid : A → Prop
  grant : A → Prop
  rule : List A → A → Prop

def fits (p : Policy K) (s : K → Prop) :=
  (∀ a, p.must a → s a) ∧ (∀ a, p.forbid a → ¬ s a) ∧
  (∀ xs a, p.rule xs a → (∀ b ∈ xs, s b) → s a)

inductive Steps (p : Policy K) (extra : K → Prop) : K → Prop where
  | source {a} : p.must a → Steps p extra a
  | ask {a} : extra a → Steps p extra a
  | fire {xs a} : p.rule xs a → (∀ b ∈ xs, Steps p extra b) → Steps p extra a

def feasible (p : Policy K) (e : K → Prop) :=
  ∃ s, fits p s ∧ ∀ a, e a → s a
def clean (p : Policy K) (e : K → Prop) :=
  ∀ a, Steps p e a → ¬ p.forbid a
def zero (_ : K) := False
def live (p : Policy K) := ∃ s, fits p s
def mustHave (p : Policy K) (a : K) := ∀ s, fits p s → s a
def excluded (p : Policy K) (a : K) := ∀ s, fits p s → ¬ s a
def optional (p : Policy K) (a : K) :=
  p.grant a ∧ (∃ s, fits p s ∧ s a) ∧ ∃ t, fits p t ∧ ¬ t a

theorem least (p : Policy K) (e s : K → Prop) (h : fits p s)
    (u : ∀ a, e a → s a) (a : K) (r : Steps p e a) : s a := by
  induction r with
  | source m => exact h.1 _ m
  | ask m => exact u _ m
  | fire q _ ih => exact h.2.2 _ _ q ih

theorem construct (p : Policy K) (e : K → Prop) (ok : clean p e) :
    fits p (Steps p e) :=
  ⟨fun _ h => .source h,fun a f s => ok a s f,fun _ _ q k => .fire q k⟩

theorem joint (p : Policy K) (e : K → Prop) : feasible p e ↔ clean p e := by
  constructor
  · rintro ⟨s,h,u⟩ a t f
    exact h.2.1 a f (least p e s h u a t)
  · exact fun h => ⟨_,construct p e h,fun _ t => .ask t⟩

theorem consistent (p : Policy K) : live p ↔ clean p zero := by
  rw [← joint]
  exact ⟨fun ⟨s,h⟩ => ⟨s,h,fun _ h => False.elim h⟩,fun ⟨s,h,_⟩ => ⟨s,h⟩⟩

theorem forced (p : Policy K) (l : live p) (a : K) :
    mustHave p a ↔ Steps p zero a :=
  ⟨fun h => h _ (construct p zero ((consistent p).mp l)),
   fun t s h => least p zero s h (fun _ z => False.elim z) a t⟩

theorem possible (p : Policy K) (a : K) :
    (∃ s, fits p s ∧ s a) ↔ clean p (fun b => b = a) := by
  rw [← joint]
  exact ⟨fun ⟨s,h,t⟩ => ⟨s,h,fun _ e => e.symm ▸ t⟩,fun ⟨s,h,u⟩ => ⟨s,h,u a rfl⟩⟩

theorem veto (p : Policy K) (a : K) :
    excluded p a ↔ ¬ clean p (fun b => b = a) := by
  rw [← possible]
  exact ⟨fun h ⟨s,w,t⟩ => h s w t,fun h s w t => h ⟨s,w,t⟩⟩

theorem permission (p : Policy K) (l : live p) (a : K) :
    optional p a ↔ p.grant a ∧ clean p (fun b => b = a) ∧ ¬ Steps p zero a := by
  rw [← possible]
  constructor
  · rintro ⟨g,b,s,c,h⟩
    exact ⟨g,b,fun t => h ((forced p l a).mpr t s c)⟩
  · rintro ⟨g,b,t⟩
    exact ⟨g,b,_,construct p zero ((consistent p).mp l),t⟩

theorem continued (p : Policy K) (l : live p) (old : K → Prop) (a : K) :
    (old a ∧ ∀ s, fits p s → s a) ↔ old a ∧ Steps p zero a :=
  and_congr_right (fun _ => forced p l a)

theorem dropped (p : Policy K) (old : K → Prop) (a : K) :
    (old a ∧ ∀ s, fits p s → ¬ s a) ↔ old a ∧ ¬ clean p (fun b => b = a) :=
  and_congr_right (fun _ => veto p a)

theorem silence (p : Policy K) (l : live p) (a : K) (g : ¬ p.grant a)
    (u : clean p (fun b => b = a)) (v : ¬ Steps p zero a) :
    ¬ optional p a ∧ ¬ mustHave p a ∧ ¬ excluded p a :=
  ⟨fun h => g h.1,fun h => v ((forced p l a).mp h),fun h => (veto p a).mp h u⟩

theorem cycleNoSeed {p : Policy K} {u : K → Prop}
    (no : ∀ x, p.must x → ¬ u x)
    (loop : ∀ xs a, p.rule xs a → u a → ∃ b ∈ xs, u b) :
    ∀ a, Steps p zero a → ¬ u a := by
  intro a t
  induction t with
  | source m => exact no _ m
  | ask z => exact False.elim z
  | fire h _ ih =>
    intro d
    obtain ⟨b,i,r⟩ := loop _ _ h d
    exact ih b i r
end Rules25

#print axioms Rules25.least
#print axioms Rules25.construct
#print axioms Rules25.joint
#print axioms Rules25.consistent
#print axioms Rules25.forced
#print axioms Rules25.possible
#print axioms Rules25.veto
#print axioms Rules25.permission
#print axioms Rules25.continued
#print axioms Rules25.dropped
#print axioms Rules25.silence
#print axioms Rules25.cycleNoSeed
