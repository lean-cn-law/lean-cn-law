namespace Order41
variable {X : Type}
structure Frame (X : Type) where
  le : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  low : X → Prop
  high : X → Prop
  inc : ∀ x, low x → high x
  upL : ∀ {x y}, le x y → low x → low y
  upU : ∀ {x y}, le x y → high x → high y
variable (p : Frame X) (r : X → Prop)
def model (t : X → Prop) :=
  (∀ x, p.low x → t x) ∧ (∀ x, t x → p.high x) ∧
  ∀ ⦃x y⦄, p.le x y → t x → t y
def good (t : X → Prop) := ∀ x, t x → r x
def hole (x : X) := p.high x ∧ ¬r x
def upstream (x : X) := ∃ y, hole p r y ∧ p.le x y
def safe (x : X) := p.high x ∧ ¬upstream p r x
def add (x z : X) := safe p r z ∨ p.le x z
def asked (q : X → Prop) :=
  ∀ x, hole p r x → ∃ z, q z ∧ p.le x z ∧ upstream p r z
def decides (q : X → Prop) :=
  ∀ s t, model p s → model p t → (∀ z, q z → (s z ↔ t z)) →
    (good r s ↔ good r t)
def top (x : X) := hole p r x ∧ ∀ y, hole p r y → p.le x y → p.le y x

theorem maximalSafe {t : X → Prop} (m : model p t) :
    good r t ↔ ∀ z, t z → safe p r z := by
  constructor
  · intro g z h
    refine ⟨m.2.1 z h, ?_⟩
    rintro ⟨y,d,e⟩
    exact d.2 (g _ (m.2.2 e h))
  · intro a z h
    exact Classical.byContradiction fun n => (a z h).2 ⟨z,⟨(a z h).1,n⟩,p.refl z⟩

theorem safeModel (ok : good r p.low) :
    model p (safe p r) ∧ good r (safe p r) := by
  have m : model p (safe p r) := by
    refine ⟨?_,fun _ h => h.1,?_⟩
    · intro z h
      refine ⟨p.inc z h, ?_⟩
      rintro ⟨y,d,e⟩
      exact d.2 (ok y (p.upL e h))
    · intro x y le h
      refine ⟨p.upU le h.1, ?_⟩
      rintro ⟨z,d,e⟩
      exact h.2 ⟨z,d,p.trans le e⟩
  exact ⟨m,(maximalSafe p r m).mpr (fun _ h => h)⟩

theorem adversary (ok : good r p.low) {x : X} (hx : hole p r x) :
    model p (add p r x) ∧ ¬good r (add p r x) ∧
    ∀ z, ¬ (p.le x z ∧ upstream p r z) → (safe p r z ↔ add p r x z) := by
  have m := (safeModel p r ok).1
  refine ⟨⟨fun z hz => .inl (m.1 z hz),?_,?_⟩,?_,?_⟩
  · rintro z (h|e)
    · exact h.1
    · exact p.upU e hx.1
  · rintro z y e (h|f)
    · exact .inl (m.2.2 e h)
    · exact .inr (p.trans f e)
  · exact fun g => hx.2 (g x (.inr (p.refl x)))
  · intro z miss
    exact ⟨Or.inl,fun h => h.elim id fun e => ⟨p.upU e hx.1,fun v => miss ⟨e,v⟩⟩⟩

theorem screen {t q : X → Prop} (m : model p t) (h : asked p r q) :
    good r t ↔ ∀ z, q z → upstream p r z → ¬ t z := by
  constructor
  · exact fun g z _ u tz => ((maximalSafe p r m).mp g z tz).2 u
  · intro neg x tx
    apply Classical.byContradiction
    intro n
    obtain ⟨z,e,a,b⟩ := h x ⟨m.2.1 x tx,n⟩
    exact neg z e b (m.2.2 a tx)

/-- One common safe baseline forces every correct transcript on it to cover
    the same intervals. This also applies if questions were selected adaptively. -/
theorem sharp (ok : good r p.low) (q : X → Prop) :
    (∀ t, model p t → (∀ z, q z → (safe p r z ↔ t z)) → good r t) ↔
      asked p r q := by
  constructor
  · intro cert x d
    apply Classical.byContradiction
    intro n
    obtain ⟨m,bad,eq⟩ := adversary p r ok d
    exact bad (cert _ m fun z qz => eq z fun h => n ⟨z,qz,h⟩)
  · intro h t m eq
    exact (screen p r m h).mpr fun z qz u tz => ((eq z qz).mpr tz).2 u

theorem exact (q : X → Prop) :
    decides p r q ↔ ¬good r p.low ∨ asked p r q := by
  constructor
  · intro h
    by_cases ok : good r p.low
    · exact Or.inr ((sharp p r ok q).mp fun t m e =>
        (h _ t (safeModel p r ok).1 m e).mp (safeModel p r ok).2)
    · exact Or.inl ok
  · intro d s t ms mt eq
    rcases d with neg|h
    · exact ⟨fun g => (neg fun x a => g _ (ms.1 x a)).elim,
        fun g => (neg fun x a => g _ (mt.1 x a)).elim⟩
    · rw [screen p r ms h,screen p r mt h]
      exact ⟨fun no z a b c => no z a b ((eq z a).mpr c),
        fun no z a b c => no z a b ((eq z a).mp c)⟩

theorem topIff (q : X → Prop)
    (cofinal : ∀ x, hole p r x → ∃ y, top p r y ∧ p.le x y) :
    asked p r q ↔ ∀ y, top p r y → ∃ z, q z ∧ p.le y z ∧ p.le z y := by
  constructor
  · intro h y t
    obtain ⟨z,a,b,w,d,c⟩ := h y t.1
    exact ⟨z,a,b,p.trans c (t.2 _ d (p.trans b c))⟩
  · intro h x d
    obtain ⟨y,t,e⟩ := cofinal x d
    obtain ⟨z,a,b,c⟩ := h y t
    exact ⟨z,a,p.trans e b,y,t.1,c⟩

/-- Finite-height witness, without a finite world assumption. -/
theorem ranked (rank : X → Nat)
    (less : ∀ x y, hole p r x → hole p r y → p.le x y → ¬p.le y x → rank y < rank x)
    (x : X) (d : hole p r x) : ∃ y, top p r y ∧ p.le x y := by
  by_cases t : ∀ y, hole p r y → p.le x y → p.le y x
  · exact ⟨x,⟨d,t⟩,p.refl x⟩
  obtain ⟨y,f⟩ := Classical.not_forall.mp t
  have dy := Classical.byContradiction (p := hole p r y) fun n => f fun a => (n a).elim
  have e := Classical.byContradiction (p := p.le x y) fun n => f fun _ b => (n b).elim
  have lt := less x y d dy e (fun h => f fun _ _ => h)
  obtain ⟨z,u,h⟩ := ranked rank less y dy
  exact ⟨z,u,p.trans e h⟩
termination_by rank x
end Order41

#print axioms Order41.maximalSafe
#print axioms Order41.safeModel
#print axioms Order41.adversary
#print axioms Order41.screen
#print axioms Order41.sharp
#print axioms Order41.exact
#print axioms Order41.topIff
#print axioms Order41.ranked
