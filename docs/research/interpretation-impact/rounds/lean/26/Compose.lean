namespace Compose26
open Cover26 Search26
variable {X J K : Type}

-- Screening is one-sided: a surviving item is only a candidate, not an accepted link.
def keep (pool : List K) (panel : List X) (a : X → Bool) (b : K → X → Bool)
    (compatible : K → Bool) :=
  pool.filter (fun i => compatible i && panel.all (fun x => !b i x || a x))

theorem safe (pool : List K) (panel : List X) (a : X → Bool) (b : K → X → Bool)
    (ok : (K → Prop) → Prop) (compatible : K → Bool)
    (cover : ∀ s, ok s → sub s (sel pool))
    (necessary : ∀ s, ok s → ∀ i, s i → compatible i = true)
    (s : K → Prop) (h : link (fun x => a x = true) (fun i x => b i x = true) ok s) :
    sub s (sel (keep pool panel a b compatible)) := by
  intro i u
  refine List.mem_filter.mpr ⟨cover s h.2.1 i u,?_⟩
  simp only [necessary s h.2.1 i u, Bool.true_and]
  apply List.all_eq_true.mpr
  intro x _
  cases q : b i x with
  | false => simp
  | true =>
    have r := (h.2.2.1 x).mpr ⟨i,u,q⟩
    simp [r]

theorem screened (pool : List K) (panel : List X) (a : X → Bool) (b : K → X → Bool)
    (ok : (K → Prop) → Prop) (compatible : K → Bool)
    (cover : ∀ s, ok s → sub s (sel pool))
    (necessary : ∀ s, ok s → ∀ i, s i → compatible i = true)
    (auth : List K → Bool) (authOK : ∀ t, auth t = true ↔ ok (sel t))
    (rep : representative (fun x => a x = true) (fun i x => b i x = true) pool panel)
    [DecidableEq K] (s : K → Prop) :
    (∃ t ∈ gen (keep pool panel a b compatible) (runCheck a b auth panel), sel t = s) ↔
      link (fun x => a x = true) (fun i x => b i x = true) ok s := by
  have reduced : representative (fun x => a x = true) (fun i x => b i x = true)
      (keep pool panel a b compatible) panel := by
    intro x
    obtain ⟨y,m,r,q⟩ := rep x
    exact ⟨y,m,r,fun i h => q i (List.mem_filter.mp h).1⟩
  rw [complete _ _ _ _ _ _ authOK reduced]
  exact ⟨And.right,fun h => ⟨safe pool panel a b ok compatible cover necessary s h,h⟩⟩

def through (s : J → Prop) (t : J → K → Prop) := fun k => ∃ j, s j ∧ t j k
theorem composeExact (a : X → Prop) (b : J → X → Prop) (c : K → X → Prop)
    (s : J → Prop) (t : J → K → Prop) (u : exactOn a b s)
    (v : ∀ j, s j → exactOn (b j) c (t j)) : exactOn a c (through s t) := by
  intro x
  constructor
  · intro h
    obtain ⟨j,g,m⟩ := (u x).mp h
    obtain ⟨k,w,r⟩ := (v j g x).mp m
    exact ⟨k,⟨j,g,w⟩,r⟩
  · rintro ⟨k,⟨j,g,w⟩,r⟩
    exact (u x).mpr ⟨j,g,(v j g x).mpr ⟨k,w,r⟩⟩

-- A common valid chain does not imply that different middle rules may be chosen independently.
theorem projectedPair :
    (∀ x : Bool, ∃ w : Bool, w = x) ∧ (∀ x : Bool, ∃ w : Bool, (!w) = x) ∧
    ¬ ∃ w : Bool, w = true ∧ (!w) = true := by
  refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨!x,by simp⟩,?_⟩
  rintro ⟨w,e,h⟩
  simp [e] at h

theorem scopeLoss :
    (∀ x : Bool, (∃ y : Bool, x = true ∧ y = true) ↔ (∃ y : Bool, x = true ∧ y = false)) ∧
    ¬ exactOn (fun p : Bool × Bool => p.1 = true ∧ p.2 = true)
      (fun _ : Unit => fun p => p.1 = true ∧ p.2 = false) (fun _ => True) := by
  constructor
  · intro x; simp
  · intro e
    obtain ⟨_,_,_,q⟩ := (e (true,true)).mp ⟨rfl,rfl⟩
    exact Bool.false_ne_true q.symm
end Compose26

#print axioms Compose26.safe
#print axioms Compose26.screened
#print axioms Compose26.composeExact
#print axioms Compose26.projectedPair
#print axioms Compose26.scopeLoss
