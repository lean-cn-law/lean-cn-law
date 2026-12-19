namespace Keys24
variable {K X Y : Type}
-- The outer Option records key/observation applicability, never the payload's missing value.
def work (p q : K → X → Option Y) (k : K) (x : X) :=
  q k x ≠ none ∧ p k x ≠ q k x
def retire (p q : K → X → Option Y) (k : K) (x : X) :=
  q k x = none ∧ p k x ≠ none
def valid (p q : K → X → Option Y) (R : K → X → Prop) :=
  ∀ k x, q k x ≠ none → ¬ R k x → p k x = q k x

theorem least (p q : K → X → Option Y) (R : K → X → Prop) :
    valid p q R ↔ ∀ k x, work p q k x → R k x := by
  constructor
  · rintro h k x ⟨a,b⟩
    exact Classical.byContradiction (fun n => b (h k x a n))
  · intro h k x m n
    exact Classical.byContradiction (fun t => n (h k x ⟨m,t⟩))

theorem split (p q : K → X → Option Y) (k : K) (x : X) :
    p k x ≠ q k x ↔ work p q k x ∨ retire p q k x := by
  by_cases a : q k x = none <;> simp [work,retire,a]

-- For new active keys an unchanged value comes from p, otherwise recompute with q.
-- Target applicability and the recheck oracle are independent inputs to this accounting.
def replay (p q : K → X → Option Y) (R : K → X → Bool) (k : K) (x : X) :=
  match q k x with
  | none => none
  | some v => if R k x then some v else p k x

theorem replayIff (p q : K → X → Option Y) (R : K → X → Bool) :
    (∀ k x, replay p q R k x = q k x) ↔ ∀ k x, work p q k x → R k x = true := by
  rw [← least p q (fun k x => R k x = true)]
  constructor
  · intro h k x active skip
    specialize h k x
    cases t : q k x with
    | none => contradiction
    | some v => simpa [replay,t,skip] using h
  · intro h k x
    cases t : q k x with
    | none => simp [replay,t]
    | some v =>
      cases b : R k x with
      | true => simp [replay,t,b]
      | false =>
        have same := h k x (by simp [t]) (by simp [b])
        simp [replay,t,b,same]

theorem bounded (p q : K → X → Option Y) (gate : K → X → Prop)
    (stable : ∀ k x, ¬ gate k x → p k x = q k x) :
    ∀ k x, work p q k x → gate k x :=
  (least _ _ _).mp (fun k x _ n => stable k x n)

open Edge24 Gen24
def keep (s : List Step) (k : Step) (x : Obs) :=
  if k ∈ s then some (trace k x) else none

theorem drop (k : Step) (x : Obs) :
    ¬ work (keep six) (keep five) k x ∧
    (retire (keep six) (keep five) k x ↔ k = (1,2)) ∧
    (work (keep five) (keep six) k x ↔ k = (1,2)) := by
  have sub : five ⊆ six := by decide
  have gone : (1,2) ∉ five := by decide
  by_cases a : k ∈ five
  · have ne : k ≠ (1,2) := fun h => gone (h ▸ a)
    simp [work,retire,keep,a,sub a,ne]
  · have r : k ∈ six ↔ k = (1,2) := by
      simp only [six,five,List.mem_cons,List.not_mem_nil,or_false] at *
      exact ⟨fun h => h.elim (fun t => False.elim (a (.inl t)))
        (fun h => h.elim id (fun t => False.elim (a (.inr t)))),fun h => .inr (.inl h)⟩
    by_cases ne : k = (1,2)
    · subst k; simp [work,retire,keep,six,gone]
    · simp [work,retire,keep,a,ne,r]
end Keys24

#print axioms Keys24.least
#print axioms Keys24.split
#print axioms Keys24.replayIff
#print axioms Keys24.bounded
#print axioms Keys24.drop
