import Guard

namespace S1Opt
variable {I A : Type}

-- none: this plan is unavailable. An empty optimum is not quoted as zero.
def floorAt (k : Nat) (v : Option Nat) : Prop := ∀ n, v = some n → k ≤ n
def priceOnly (f : I → Option Nat) (k : Nat) : Prop :=
  (∃ i, f i = some k) ∧ ∀ i, floorAt k (f i)
def summary (f : I → Option Nat) (k : Nat) (winners : I → Prop) : Prop :=
  (∃ i, winners i) ∧ ∀ i, floorAt k (f i) ∧ (winners i ↔ f i = some k)

-- These certificates ask about the *published projection*, not whether the
-- per-plan evidence may be dropped from the state for subsequent events.
theorem all_ties (old new : I → Option Nat) (k : Nat) (winners touched : I → Prop)
    (initial : summary old k winners) (same : ∀ i, ¬ touched i → old i = new i) :
    summary new k winners ↔ ∀ i, touched i →
      floorAt k (new i) ∧ (winners i ↔ new i = some k) := by
  classical
  refine ⟨fun h i _ => h.2 i, fun h => ⟨initial.1,?_⟩⟩
  intro i
  by_cases hit : touched i
  · exact h i hit
  · rw [← same i hit]
    exact initial.2 i

theorem amount (old new : I → Option Nat) (k : Nat) (touched : I → Prop)
    (initial : priceOnly old k) (same : ∀ i, ¬ touched i → old i = new i) :
    priceOnly new k ↔ (∀ i, touched i → floorAt k (new i)) ∧
      ((∃ i, ¬ touched i ∧ old i = some k) ∨ ∃ i, touched i ∧ new i = some k) := by
  classical
  constructor
  · rintro ⟨⟨i,h⟩,lo⟩
    refine ⟨fun j _ => lo j,?_⟩
    by_cases hit : touched i
    · exact .inr ⟨i,hit,h⟩
    · exact .inl ⟨i,hit,(same i hit).trans h⟩
  · rintro ⟨lo,attained⟩
    constructor
    · rcases attained with ⟨i,a,b⟩|⟨i,_,b⟩
      · exact ⟨i,(same i a).symm.trans b⟩
      · exact ⟨i,b⟩
    · intro i
      by_cases hit : touched i
      · exact lo i hit
      · rw [← same i hit]
        exact initial.2 i

def price (ps : I → List A) (s : A → S1Guard.Status) (i : I) :=
  (S1Guard.available s (ps i)).map List.length

theorem from_cells (ps : I → List A) (s t : A → S1Guard.Status) (k : Nat)
    (winners : I → Prop) (initial : summary (price ps s) k winners) :
    summary (price ps t) k winners ↔
      ∀ i, (∃ a ∈ ps i, s a ≠ t a) →
        floorAt k (price ps t i) ∧ (winners i ↔ price ps t i = some k) := by
  classical
  apply all_ties _ _ _ _ _ initial
  intro i away
  have eq := (S1Guard.cells_iff s t (ps i)).mpr
    (fun a ha => Classical.byContradiction fun ne => away ⟨a,ha,ne⟩)
  unfold price S1Guard.available
  rw [eq]

theorem same_cost_new_tie :
    let before : Bool → Option Nat := fun b => if b then some 2 else some 1
    let after : Bool → Option Nat := fun _ => some 1
    let w : Bool → Prop := fun b => b = false
    summary before 1 w ∧ priceOnly after 1 ∧ ¬ summary after 1 w := by
  dsimp only
  constructor
  · refine ⟨⟨false,rfl⟩,?_⟩
    intro b
    cases b <;> simp [floorAt]
  constructor
  · exact ⟨⟨false,rfl⟩,by simp [floorAt]⟩
  · intro h
    have wrong := (h.2 true).2.mpr rfl
    cases wrong

theorem unavailable (f : I → Option Nat) :
    (¬ ∃ i n, f i = some n) ↔ ∀ i, f i = none := by
  constructor
  · intro h i
    cases hi : f i with
    | none => rfl
    | some n => exact False.elim (h ⟨i,n,hi⟩)
  · rintro h ⟨i,n,ok⟩
    rw [h] at ok
    cases ok
end S1Opt
