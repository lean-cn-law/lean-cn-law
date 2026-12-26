namespace Cover26
variable {K X : Type}
def sub (s t : K → Prop) := ∀ i, s i → t i
def unionOf (b : K → X → Prop) (s : K → Prop) (x : X) := ∃ i, s i ∧ b i x
def exactOn (a : X → Prop) (b : K → X → Prop) (s : K → Prop) :=
  ∀ x, a x ↔ unionOf b s x
def own (a : X → Prop) (b : K → X → Prop) (s : K → Prop) :=
  ∀ i, s i → ∃ x, a x ∧ b i x ∧ ∀ j, s j → b j x → j = i
def minimal (a : X → Prop) (b : K → X → Prop) (s : K → Prop) :=
  exactOn a b s ∧ ∀ t, sub t s → exactOn a b t → sub s t
def link (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (s : K → Prop) :=
  (∃ x, a x) ∧ ok s ∧ minimal a b s

theorem monotone (b : K → X → Prop) {s t : K → Prop} (h : sub s t) :
    sub (unionOf b s) (unionOf b t) := by
  rintro x ⟨i,u,v⟩
  exact ⟨i,h i u,v⟩

theorem privateIff (a : X → Prop) (b : K → X → Prop) (s : K → Prop) :
    minimal a b s ↔ exactOn a b s ∧ own a b s := by
  constructor
  · rintro ⟨e,m⟩
    refine ⟨e,?_⟩
    intro i hi
    let t := fun j => s j ∧ j ≠ i
    have ts : sub t s := fun _ h => h.1
    apply Classical.byContradiction
    intro n
    have q : exactOn a b t := by
      intro x
      refine ⟨?_,fun u => (e x).mpr (monotone b ts x u)⟩
      intro hx
      apply Classical.byContradiction
      intro no
      have uniq : ∀ j, s j → b j x → j = i := fun j h v =>
        Classical.byContradiction (fun u => no ⟨j,⟨h,u⟩,v⟩)
      obtain ⟨j,h,v⟩ := (e x).mp hx
      exact n ⟨x,hx,uniq j h v ▸ v,uniq⟩
    exact (m t ts q i hi).2 rfl
  · rintro ⟨e,p⟩
    refine ⟨e,?_⟩
    intro t h q i hi
    obtain ⟨x,ax,_,alone⟩ := p i hi
    obtain ⟨j,tj,bj⟩ := (q x).mp ax
    exact alone j (h j tj) bj ▸ tj

theorem evidence (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (s : K → Prop) :
    link a b ok s ↔ (∃ x, a x) ∧ ok s ∧
      (∀ x, a x → ∃ i, s i ∧ b i x) ∧ (∀ i, s i → ∀ x, b i x → a x) ∧ own a b s := by
  rw [link,privateIff]
  constructor
  · rintro ⟨v,f,e,p⟩
    exact ⟨v,f,fun x => (e x).mp,fun i h x u => (e x).mpr ⟨i,h,u⟩,p⟩
  · rintro ⟨v,f,h,r,p⟩
    exact ⟨v,f,fun x => ⟨h x,fun ⟨i,u,w⟩ => r i u x w⟩,p⟩

theorem single (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (i : K) :
    link a b ok (fun j => j = i) ↔ (∃ x, a x) ∧ ok (fun j => j = i) ∧ ∀ x, a x ↔ b i x := by
  constructor
  · rintro ⟨u,h,e,_⟩
    refine ⟨u,h,?_⟩
    simpa [exactOn,unionOf] using e
  · rintro ⟨⟨x,t⟩,h,q⟩
    refine ⟨⟨x,t⟩,h,(privateIff _ _ _).mpr ⟨?_,?_⟩⟩
    · simpa [exactOn,unionOf] using q
    · intro j k
      subst j
      exact ⟨x,t,(q x).mp t,fun _ e _ => e⟩

theorem noEmpty (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (s : K → Prop)
    (h : link a b ok s) : (∃ i, s i) ∧ ∀ i, s i → ∃ x, b i x := by
  obtain ⟨⟨x,v⟩,_,f,_,p⟩ := (evidence _ _ _ _).mp h
  obtain ⟨i,z,_⟩ := f x v
  refine ⟨⟨i,z⟩,?_⟩
  intro j u
  obtain ⟨y,_,r,_⟩ := p j u
  exact ⟨y,r⟩

theorem downward (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop) (s : K → Prop)
    (d : ∀ t, sub t s → ok s → ok t) (h : ok s) :
    minimal a b s ↔ exactOn a b s ∧ ∀ t, sub t s → ok t → exactOn a b t → sub s t :=
  ⟨fun ⟨e,m⟩ => ⟨e,fun t u _ => m t u⟩,fun ⟨e,m⟩ => ⟨e,fun t u => m t u (d t u h)⟩⟩
end Cover26

#print axioms Cover26.monotone
#print axioms Cover26.privateIff
#print axioms Cover26.evidence
#print axioms Cover26.single
#print axioms Cover26.noEmpty
#print axioms Cover26.downward
