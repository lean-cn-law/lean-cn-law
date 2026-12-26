namespace Bridge26
open Cover26 Search26 Rules25
variable {K X : Type}
def supported (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (s : K → Prop) :=
  ∃ group, link a b ok group ∧ sub group s

theorem mustGroup (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop)
    (p : Policy K) (l : live p) :
    (∀ s, fits p s → supported a b ok s) ↔
      ∃ group, link a b ok group ∧ ∀ i, group i → mustHave p i := by
  constructor
  · intro h
    obtain ⟨g,w,r⟩ := h _ (construct p zero ((consistent p).mp l))
    exact ⟨g,w,fun i u => (forced p l i).mpr (r i u)⟩
  · rintro ⟨g,w,r⟩ s f
    exact ⟨g,w,fun i u => r i u s f⟩

theorem canGroup (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (p : Policy K) :
    (∃ s, fits p s ∧ supported a b ok s) ↔ ∃ g, link a b ok g ∧ clean p g := by
  constructor
  · rintro ⟨s,f,g,w,r⟩
    exact ⟨g,w,(joint p g).mp ⟨s,f,r⟩⟩
  · rintro ⟨g,w,h⟩
    obtain ⟨s,f,d⟩ := (joint p g).mpr h
    exact ⟨s,f,g,w,d⟩

theorem blockedGroups (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop)
    (p : Policy K) (indexed : ∃ g, link a b ok g) :
    ((∃ g, link a b ok g) ∧ ∀ s, fits p s → ¬ supported a b ok s) ↔
      ∀ g, link a b ok g → ¬ clean p g := by
  constructor
  · rintro ⟨_,h⟩ g w t
    obtain ⟨s,f,r⟩ := (canGroup a b ok p).mpr ⟨g,w,t⟩
    exact h s f r
  · intro h
    refine ⟨indexed,?_⟩
    intro s f q
    obtain ⟨g,w,t⟩ := (canGroup a b ok p).mp ⟨s,f,q⟩
    exact h g w t

theorem computed [DecidableEq K] (a : X → Bool) (b : K → X → Bool)
    (ok : (K → Prop) → Prop) (pool : List K) (panel : List X)
    (compat : K → Bool) (auth : List K → Bool)
    (cover : ∀ s, ok s → sub s (sel pool))
    (necessary : ∀ s, ok s → ∀ i, s i → compat i = true)
    (authOK : ∀ t, auth t = true ↔ ok (sel t))
    (rep : representative (fun x => a x = true) (fun i x => b i x = true) pool panel)
    (c : Fix25.Code K) :
    (∃ s, fits (Fix25.spec c) s ∧ supported (fun x => a x = true) (fun i x => b i x = true) ok s) ↔
      (gen (Compose26.keep pool panel a b compat) (runCheck a b auth panel)).any
        (fun t => Fix25.test c t) = true := by
  rw [canGroup,List.any_eq_true]
  have z := Compose26.screened pool panel a b ok compat cover necessary auth authOK rep
  constructor
  · rintro ⟨s,h,q⟩
    obtain ⟨t,i,rfl⟩ := (z s).mpr h
    exact ⟨t,i,(Fix25.solves _ _).mpr ((joint _ _).mpr q)⟩
  · rintro ⟨t,i,h⟩
    exact ⟨sel t,(z _).mp ⟨t,i,rfl⟩,(joint _ _).mp ((Fix25.solves _ _).mp h)⟩

theorem together :
    Fix25.test Class25.pair [0] = true ∧ Fix25.test Class25.pair [1] = true ∧
    (gen [0,1] (runCheck (fun _ : Nat => true) (fun i x => i == x)
      (fun _ => true) [0,1])).any (fun t => Fix25.test Class25.pair t) = false := by decide
end Bridge26

#print axioms Bridge26.mustGroup
#print axioms Bridge26.canGroup
#print axioms Bridge26.blockedGroups
#print axioms Bridge26.computed
#print axioms Bridge26.together
