namespace Fault38
variable {H G Q A R : Type}

/-- An admissible mask describes all reported coordinates susceptible to one joint event. -/
def fits (f : H → Q → A) (active : Q → Prop) (bad : Q → Prop) (h : H) (y : Q → A) :=
  ∀ q, active q → ¬ bad q → y q = f h q

def possible (f : H → Q → A) (active : Q → Prop) (masks : H → (Q → Prop) → Prop)
    (h : H) (y : Q → A) := ∃ b, masks h b ∧ fits f active b h y

def safe (s : H → Prop) (g : H → G) (f : H → Q → A) (active : Q → Prop)
    (masks : H → (Q → Prop) → Prop) :=
  ∀ h t y, s h → s t → possible f active masks h y → possible f active masks t y → g h = g t

/-- Two worlds share a report iff all jointly clean live coordinates agree. -/
theorem collision (f : H → Q → A) (active b c : Q → Prop) (h t : H) :
    (∃ y, fits f active b h y ∧ fits f active c t y) ↔
      ∀ q, active q → ¬b q → ¬c q → f h q = f t q := by
  classical
  constructor
  · rintro ⟨y,l,r⟩ q a u v
    exact (l q a u).symm.trans (r q a v)
  · intro eq
    refine ⟨fun q => if b q then f t q else f h q,?_,?_⟩
    · intro q _ u
      simp [u]
    · intro q a v
      by_cases u : b q
      · simp [u]
      · simp [u,eq q a u v]

def separates (f : H → Q → A) (live b c : Q → Prop) (h t : H) :=
  ∃ q, live q ∧ ¬b q ∧ ¬c q ∧ f h q ≠ f t q

theorem criterion (s : H → Prop) (g : H → G) (f : H → Q → A) (live : Q → Prop)
    (m : H → (Q → Prop) → Prop) :
    safe s g f live m ↔
      ∀ h t, s h → s t → g h ≠ g t → ∀ b c, m h b → m t c → separates f live b c h t := by
  constructor
  · intro ok h t u v diff b c hb tc
    apply Classical.byContradiction
    intro no
    have same : ∀ q, live q → ¬b q → ¬c q → f h q = f t q :=
      fun q a l r => Classical.byContradiction fun ne => no ⟨q,a,l,r,ne⟩
    obtain ⟨y,l,r⟩ := (collision f live b c h t).mpr same
    exact diff (ok h t y u v ⟨b,hb,l⟩ ⟨c,tc,r⟩)
  · rintro cut h t y u v ⟨b,hb,l⟩ ⟨c,tc,r⟩
    apply Classical.byContradiction
    intro diff
    obtain ⟨q,a,i,j,ne⟩ := cut h t u v diff b c hb tc
    exact ne ((l q a i).symm.trans (r q a j))

theorem supplement (s : H → Prop) (g : H → G) (f : H → Q → A) (old extra : Q → Prop)
    (m : H → (Q → Prop) → Prop) :
    safe s g f (fun q => old q ∨ extra q) m ↔
    ∀ h t, s h → s t → g h ≠ g t → ∀ b c, m h b → m t c →
      ¬ separates f old b c h t → separates f extra b c h t := by
  classical
  rw [criterion]
  constructor
  · intro test h t u v diff b c mb mc miss
    obtain ⟨q,mem,l,r,n⟩ := test h t u v diff b c mb mc
    exact ⟨q,mem.resolve_left (fun o => miss ⟨q,o,l,r,n⟩),l,r,n⟩
  · intro more h t u v diff b c mb mc
    by_cases sep : separates f old b c h t
    · obtain ⟨q,a,l,r,n⟩ := sep
      exact ⟨q,.inl a,l,r,n⟩
    · obtain ⟨q,a,l,r,n⟩ := more h t u v diff b c mb mc sep
      exact ⟨q,.inr a,l,r,n⟩

theorem covers (f : H → Q → A) (live : Q → Prop)
    (m n : H → (Q → Prop) → Prop)
    (cover : ∀ h b, m h b → ∃ c, n h c ∧ ∀ q, b q → c q)
    (h : H) (y : Q → A) (ok : possible f live m h y) : possible f live n h y := by
  obtain ⟨b,hb,l⟩ := ok
  obtain ⟨c,hc,sub⟩ := cover h b hb
  exact ⟨c,hc,fun q a good => l q a fun z => good (sub q z)⟩

theorem conservative (s : H → Prop) (g : H → G) (f : H → Q → A) (live : Q → Prop)
    (m n : H → (Q → Prop) → Prop)
    (cover : ∀ h b, m h b → ∃ c, n h c ∧ ∀ q, b q → c q)
    (ok : safe s g f live n) : safe s g f live m :=
  fun h t y a d u v => ok h t y a d (covers f live m n cover h y u) (covers f live m n cover t y v)

/-- A report can depend on several roots; a failed root taints all its descendants. -/
def hit (dep : Q → R → Prop) (bad : R → Prop) (q : Q) := ∃ r, dep q r ∧ bad r
def lift (dep : Q → R → Prop) (policy : H → (R → Prop) → Prop) (h : H) (b : Q → Prop) :=
  ∃ r, policy h r ∧ b = hit dep r

theorem extraEdges (s : H → Prop) (g : H → G) (f : H → Q → A) (live : Q → Prop)
    (d e : Q → R → Prop) (p : H → (R → Prop) → Prop)
    (inc : ∀ q r, d q r → e q r) (ok : safe s g f live (lift e p)) :
    safe s g f live (lift d p) := by
  apply conservative _ _ _ _ _ _ _ ok
  rintro h _ ⟨r,hr,rfl⟩
  refine ⟨hit e r,⟨r,hr,rfl⟩,?_⟩
  rintro q ⟨i,a,b⟩
  exact ⟨i,inc q i a,b⟩

/-- Pure source copies neither lose nor add separability when all originals survive. -/
theorem copyExact {D : Type} (s : H → Prop) (g : H → G) (f : H → Q → A)
    (m : H → (Q → Prop) → Prop) (owner : D → Q) (onto : ∀ q, ∃ d, owner d = q) :
    safe s g (fun h d => f h (owner d)) (fun _ => True)
      (fun h b => ∃ c, m h c ∧ b = fun d => c (owner d)) ↔ safe s g f (fun _ => True) m := by
  rw [criterion,criterion]
  constructor
  · intro many h t u v ne b c hb hc
    obtain ⟨d,_,l,r,x⟩ := many h t u v ne _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    exact ⟨owner d,trivial,l,r,x⟩
  · rintro one h t u v ne _ _ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    obtain ⟨q,_,l,r,x⟩ := one h t u v ne b c hb hc
    obtain ⟨d,rfl⟩ := onto q
    exact ⟨d,trivial,l,r,x⟩

end Fault38

#print axioms Fault38.collision
#print axioms Fault38.criterion
#print axioms Fault38.supplement
#print axioms Fault38.covers
#print axioms Fault38.conservative
#print axioms Fault38.extraEdges
#print axioms Fault38.copyExact
