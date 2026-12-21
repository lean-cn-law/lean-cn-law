import Update

namespace S1Future
variable {A K : Type}

def accepted (ps : List (List A)) (s : A → Bool) : Prop :=
  ∃ p ∈ ps, ∀ b ∈ p, s b = true

-- A common partial assignment. Only finitely many cells are read by ps.
-- "none" preserves a cell. Some true/false supplies/withdraws its last support.
def patch (event : A → Option Bool) (s : A → Bool) (b : A) :=
  (event b).getD (s b)

def keep (ps : List (List A)) (b : A) : Prop := ∃ p ∈ ps, b ∈ p

def safe (ps : List (List A)) (key : (A → Bool) → K) :=
  ∀ s t, key s = key t → ∀ e, (accepted ps (patch e s) ↔ accepted ps (patch e t))

def anti (ps : List (List A)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, q ⊆ p → p ⊆ q

-- The catalogue of equal-size, distinct-cell plans may have permutations.
-- A proper contained plan would make at least some coordinates redundant.
theorem exact_probe [DecidableEq A] (ps : List (List A)) (p : List A) (a : A)
    (hp : p ∈ ps) (ha : a ∈ p)
    (must : ∀ q ∈ ps, q ⊆ p → a ∈ q) :
    ∃ e : A → Option Bool, e a = none ∧ (∀ b, ¬ keep ps b → e b = none) ∧
      ∀ s, (accepted ps (patch e s) ↔ s a = true) := by
  classical
  let e : A → Option Bool :=
    fun b => if b = a then none else if keep ps b then some (decide (b ∈ p)) else none
  refine ⟨e, by simp [e], ?_, ?_⟩
  · intro b out
    simp [e,out]
  · intro s
    constructor
    · rintro ⟨q,hq,all⟩
      have sub : q ⊆ p := by
        intro b hb
        by_cases eq : b = a
        · exact eq.symm ▸ ha
        · have relevant : keep ps b := ⟨q,hq,hb⟩
          simpa [patch,e,eq,relevant] using all b hb
      simpa [patch,e] using all a (must q hq sub)
    · intro yes
      refine ⟨p,hp,?_⟩
      intro b hb
      by_cases eq : b = a
      · subst b
        simp [patch,e,yes]
      · have relevant : keep ps b := ⟨p,hp,hb⟩
        simp [patch,e,eq,relevant,hb]

theorem safe_iff [DecidableEq A] (ps : List (List A)) (key : (A → Bool) → K)
    (irredundant : anti ps) :
    safe ps key ↔ ∀ s t, key s = key t → ∀ a, keep ps a → s a = t a := by
  constructor
  · rintro good s t eq a ⟨p,hp,ha⟩
    obtain ⟨e,_,_,cert⟩ := exact_probe ps p a hp ha
      (fun q hq sub => irredundant p hp q hq sub ha)
    have h := good s t eq e
    rw [cert, cert] at h
    cases hs : s a <;> cases ht : t a <;> simp_all
  · intro agree s t eq e
    have same : ∀ p ∈ ps, (∀ a ∈ p, patch e s a = true) ↔ (∀ a ∈ p, patch e t a = true) := by
      intro p hp
      have point : ∀ a ∈ p, patch e s a = patch e t a := fun a ha =>
        congrArg (fun x => (e a).getD x) (agree s t eq a ⟨p,hp,ha⟩)
      exact ⟨fun h a ha => (point a ha).symm.trans (h a ha),
        fun h a ha => (point a ha).trans (h a ha)⟩
    exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,(same p hp).mp h⟩,
      fun ⟨p,hp,h⟩ => ⟨p,hp,(same p hp).mpr h⟩⟩

-- Knowing only the future answer with no further access to the ledger requires
-- a distinct key for each support vector if every cell participates.
theorem injective_key [DecidableEq A] (ps : List (List A)) (key : (A → Bool) → K)
    (normal : anti ps) (all : ∀ a, keep ps a) (ok : safe ps key) :
    ∀ x y, key x = key y → x = y := by
  intro x y h
  exact funext (fun a => (safe_iff ps key normal).mp ok x y h a (all a))

-- If a singleton is already sufficient, a longer alternative containing it
-- can be discarded. The antichain assumption is material.
theorem redundant :
    safe [[false],[false,true]] (fun s : Bool → Bool => s false) ∧
      keep [[false],[false,true]] true := by
  refine ⟨?_,⟨[false,true],by simp,by simp⟩⟩
  intro s t same e
  have law : ∀ v, accepted [[false],[false,true]] (patch e v) ↔ patch e v false = true := by
    intro v
    constructor
    · rintro ⟨p,hp,h⟩
      simp at hp
      rcases hp with rfl|rfl <;> exact h false (by simp)
    · intro h
      exact ⟨[false],by simp,by simpa using h⟩
  rw [law,law]
  change s false = t false at same
  simp [patch,same]
end S1Future
