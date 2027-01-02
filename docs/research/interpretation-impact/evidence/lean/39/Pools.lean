namespace Pools39
variable {R T Q H G A : Type}
def hit (pool : T → R → Prop) (s : R → Prop) (t : T) := ∃ r, pool t r ∧ s r
def matchesOR (p : T → R → Prop) (y : T → Prop) (s : R → Prop) :=
  ∀ t, hit p s t ↔ y t
def may (p : T → R → Prop) (y : T → Prop) (r : R) :=
  ∀ t, p t r → y t

theorem upper {p : T → R → Prop} {y : T → Prop} {s : R → Prop}
    (ok : ∀ t, hit p s t → y t) (r : R) (sr : s r) : may p y r :=
  fun t m => ok t ⟨r,m,sr⟩

theorem realized {p : T → R → Prop} {y : T → Prop}
    (ok : ∃ s, matchesOR p y s) : matchesOR p y (may p y) := by
  obtain ⟨s,h⟩ := ok
  intro t
  constructor
  · rintro ⟨r,a,b⟩
    exact b t a
  · intro a
    obtain ⟨r,b,c⟩ := (h t).mpr a
    exact ⟨r,b,upper (fun i => (h i).mp) r c⟩

theorem certified (p : T → R → Prop) (y : T → Prop) (d : R → Prop)
    (ok : ∃ s, matchesOR p y s) :
    (∀ s, matchesOR p y s → ∀ r, s r → d r) ↔ ∀ r, may p y r → d r :=
  ⟨fun h => h _ (realized ok),fun h _ m r sr => h r (upper (fun i => (m i).mp) r sr)⟩

theorem forced (p : T → R → Prop) (y : T → Prop) (r : R)
    (ok : ∃ s, matchesOR p y s) :
    (∀ s, matchesOR p y s → s r) ↔
      ∃ t, y t ∧ p t r ∧ ∀ x, p t x → may p y x → x = r := by
  classical
  constructor
  · intro all
    refine Classical.byContradiction fun no => ?_
    let drop := fun x => may p y x ∧ x ≠ r
    have m : matchesOR p y drop := by
      intro t
      constructor
      · rintro ⟨x,a,b⟩
        exact b.1 t a
      · intro yt
        refine Classical.byContradiction fun miss => ?_
        have un : ∀ x, p t x → may p y x → x = r :=
          fun x px mx => Classical.byContradiction fun ne => miss ⟨x,px,mx,ne⟩
        obtain ⟨i,u,v⟩ := (realized ok t).mpr yt
        exact no ⟨t,yt,un i u v ▸ u,un⟩
    exact (all drop m).2 rfl
  · rintro ⟨t,a,_,b⟩ s m
    obtain ⟨x,px,sx⟩ := (m t).mpr a
    exact b x px (upper (fun i => (m i).mp) x sx) ▸ sx

def detects (p : T → R → Prop) (d : R → Prop) :=
  ∀ s, (∀ t, hit p s t → hit p d t) → ∀ x, s x → d x

theorem design (p : T → R → Prop) (d : R → Prop) :
    detects p d ↔ ∀ r, ¬ d r → ∃ t, p t r ∧ ¬ hit p d t := by
  classical
  constructor
  · intro h r outside
    refine Classical.byContradiction fun no => ?_
    apply outside
    refine h (fun x => x = r) ?_ r rfl
    rintro t ⟨x,u,rfl⟩
    exact Classical.byContradiction fun empty => no ⟨t,u,empty⟩
  · intro sep s m x xs
    refine Classical.byContradiction fun outside => ?_
    obtain ⟨t,px,no⟩ := sep x outside
    exact no (m t ⟨x,px,xs⟩)

theorem indistinguishable (p : T → R → Prop) (d : R → Prop) (r : R)
    (invisible : ∀ t, p t r → hit p d t) :
    matchesOR p (hit p d) (fun x => d x ∨ x = r) := by
  intro t
  constructor
  · rintro ⟨x,u,v|rfl⟩
    · exact ⟨x,u,v⟩
    · exact invisible t u
  · rintro ⟨x,u,v⟩
    exact ⟨x,u,.inl v⟩

theorem universal (p : T → R → Prop) :
    (∀ d, detects p d) ↔ ∀ r, ∃ t, p t r ∧ ∀ x, p t x → x = r := by
  classical
  constructor
  · intro all r
    obtain ⟨t,a,b⟩ := (design _ _).mp (all (fun x => x ≠ r)) r (fun n => n rfl)
    exact ⟨t,a,fun x u => Classical.byContradiction fun ne => b ⟨x,u,ne⟩⟩
  · intro single d
    refine (design p d).mpr ?_
    intro r out
    obtain ⟨t,a,b⟩ := single r
    refine ⟨t,a,?_⟩
    rintro ⟨x,u,v⟩
    exact out (b x u ▸ v)

/-- Exact when all per-channel explanations can be jointly combined. -/
theorem robust (s : H → Prop) (g : H → G) (f : H → Q → A) (live : Q → Prop)
    (policy : H → (R → Prop) → Prop) (p : T → R → Prop) (y : Q → T → Prop)
    (ok : ∀ q, ∃ a, matchesOR p (y q) a) :
    (∀ d : Q → R → Prop, (∀ q, matchesOR p (y q) (d q)) →
      Fault38.safe s g f live (Fault38.lift d policy)) ↔
    Fault38.safe s g f live (Fault38.lift (fun q => may p (y q)) policy) :=
  ⟨fun h => h _ (fun q => realized (ok q)),
    fun h d m => Fault38.extraEdges s g f live d (fun q => may p (y q)) policy
      (fun q => upper (fun i => (m q i).mp)) h⟩
end Pools39

#print axioms Pools39.upper
#print axioms Pools39.realized
#print axioms Pools39.certified
#print axioms Pools39.forced
#print axioms Pools39.design
#print axioms Pools39.indistinguishable
#print axioms Pools39.universal
#print axioms Pools39.robust
