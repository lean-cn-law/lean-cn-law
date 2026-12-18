namespace Transfer25
open Rules25 Fix25 Class25
variable {O K W : Type}
def family (link : O → K → Prop) (a : O) (s : K → Prop) := ∃ x, link a x ∧ s x

theorem uniform (p : Policy K) (l : live p) (link : O → K → Prop) (a : O) :
    (∀ s, fits p s → family link a s) ↔ ∃ x, link a x ∧ mustHave p x := by
  constructor
  · intro h
    obtain ⟨x,m,t⟩ := h _ (construct p zero ((consistent p).mp l))
    exact ⟨x,m,(forced p l x).mpr t⟩
  · rintro ⟨x,m,t⟩ s h
    exact ⟨x,m,t s h⟩

theorem allGone (p : Policy K) (link : O → K → Prop) (a : O) :
    (∀ s, fits p s → ¬ family link a s) ↔ ∀ x, link a x → excluded p x := by
  constructor
  · exact fun h x m s f i => h s f ⟨x,m,i⟩
  · exact fun h s f ⟨x,m,i⟩ => h x m s f i

def introduced (p : Policy K) (old : O → Prop) (link : O → K → Prop) (x : K) :=
  (¬ ∃ a, old a ∧ link a x) ∧ optional p x

variable [DecidableEq K]
theorem carry (c : Code K) (l : live (spec c)) (old : O → Prop) (link : O → K → Prop) (a : O) :
    (old a ∧ ∀ s, fits (spec c) s → family link a s) ↔
    old a ∧ ∃ x, link a x ∧ status c x = 1 := by
  simp only [uniform _ l,accepts _ _ l]

theorem retire (c : Code K) (l : live (spec c)) (old : O → Prop) (link : O → K → Prop)
    (a : O) (anchor : ∃ x, link a x) :
    (old a ∧ ∀ s, fits (spec c) s → ¬ family link a s) ↔
    old a ∧ (∃ x, link a x) ∧ ∀ x, link a x → status c x = 2 := by
  simp only [allGone,refuses _ _ l,anchor,true_and]

theorem add (c : Code K) (l : live (spec c)) (old : O → Prop) (link : O → K → Prop) (x : K) :
    introduced (spec c) old link x ↔ (∀ a, old a → ¬ link a x) ∧ status c x = 3 := by
  simp only [introduced,allows _ _ l,not_exists,not_and]

omit [DecidableEq K] in
theorem missingMap (p : Policy K) (link : O → K → Prop) (a : O) (none : ∀ x, ¬ link a x) :
    ∀ s, fits p s → ¬ family link a s := fun _ _ ⟨x,k,_⟩ => none x k

def may (w : W → Prop) (q : W → Prop) := ∃ t, w t ∧ q t
def sure (w : W → Prop) (q : W → Prop) := ∀ t, w t → q t
theorem interval (lo actual hi q : W → Prop)
    (lower : ∀ t, lo t → actual t) (upper : ∀ t, actual t → hi t) :
    (may lo q → may actual q) ∧ (may actual q → may hi q) ∧
    (sure hi q → sure actual q) ∧ (sure actual q → sure lo q) :=
  ⟨fun ⟨t,a,b⟩ => ⟨t,lower t a,b⟩,fun ⟨t,a,b⟩ => ⟨t,upper t a,b⟩,
   fun u t h => u t (upper t h),fun u t h => u t (lower t h)⟩

theorem stableStatus (w : W → Prop) (c : W → Code K) (x : K)
    (nonempty : ∃ t, w t) (alive : ∀ t, w t → live (spec (c t))) :
    sure w (fun t => status (c t) x = 1) ↔
    (∃ t s, w t ∧ fits (spec (c t)) s) ∧
    (∀ t s, w t → fits (spec (c t)) s → s x) := by
  constructor
  · intro h
    obtain ⟨t,i⟩ := nonempty
    obtain ⟨s,a⟩ := alive t i
    exact ⟨⟨t,s,i,a⟩,fun u y j b => (accepts _ _ (alive u j)).mp (h u j) y b⟩
  · exact fun ⟨_,h⟩ t i => (accepts _ _ (alive t i)).mpr (fun s => h t s i)

theorem noUniformAcrossFacts :
    (∀ w : Bool, ∃ x : Bool, x = w) ∧ ¬ ∃ x : Bool, ∀ w : Bool, x = w := by
  refine ⟨fun w => ⟨w,rfl⟩,?_⟩
  rintro ⟨x,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

theorem disjunctionLimit : ¬ ∃ p : Policy Bool, ∀ s, fits p s ↔ s true ∨ s false := by
  rintro ⟨p,h⟩
  have yes := (h (fun x => x = true)).mpr (Or.inl rfl)
  have no := (h (fun x => x = false)).mpr (Or.inr rfl)
  have l : live p := ⟨_,yes⟩
  obtain ⟨x,_,u⟩ := (uniform p l (fun _ _ => True) ()).mp (by
    intro s f
    exact ((h s).mp f).elim (fun i => ⟨true,trivial,i⟩) (fun i => ⟨false,trivial,i⟩))
  exact Bool.false_ne_true (Eq.trans (Eq.symm (u _ no)) (u _ yes))
end Transfer25

#print axioms Transfer25.uniform
#print axioms Transfer25.allGone
#print axioms Transfer25.carry
#print axioms Transfer25.retire
#print axioms Transfer25.add
#print axioms Transfer25.missingMap
#print axioms Transfer25.interval
#print axioms Transfer25.stableStatus
#print axioms Transfer25.noUniformAcrossFacts
#print axioms Transfer25.disjunctionLimit
