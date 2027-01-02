-- Standalone mathematical results for M4–M6. No repository imports.
namespace Dispute

-- A case is one admissible interpretation and fact completion, already in scope.
-- "none" is an unresolved outcome. Empty admissibility cannot certify a verdict.
def robust {I : Type} (ok : I → Prop) (value : I → Option Bool) (v : Bool) : Prop :=
  (∃ i, ok i) ∧ ∀ i, ok i → value i = some v

theorem noEmpty {I : Type} (value : I → Option Bool) (v : Bool) :
    ¬ robust (fun _ => False) value v := by
  rintro ⟨⟨_,h⟩,_⟩
  exact h

theorem unresolvedBlocks {I : Type} (ok : I → Prop) (value : I → Option Bool)
    (i : I) (hi : ok i) (miss : value i = none) (v : Bool) :
    ¬ robust ok value v := by
  intro h
  have eq := h.2 i hi
  rw [miss] at eq
  contradiction

-- A safe reuse map may change keys. It has to preserve the actual observed output.
theorem deltaExact {I J : Type} (old : I → Prop) (new : J → Prop)
    (before : I → Option Bool) (after : J → Option Bool) (reuse : J → Prop)
    (v : Bool) (prior : robust old before v)
    (sound : ∀ j, new j → reuse j → ∃ i, old i ∧ after j = before i) :
    robust new after v ↔
      (∃ j, new j) ∧ ∀ j, new j → ¬ reuse j → after j = some v := by
  constructor
  · intro h
    exact ⟨h.1, fun j hj _ => h.2 j hj⟩
  · rintro ⟨h,check⟩
    refine ⟨h, ?_⟩
    intro j hj
    by_cases keep : reuse j
    · obtain ⟨i,hi,eq⟩ := sound j hj keep
      exact eq.trans (prior.2 i hi)
    · exact check j hj keep

-- "cell" can be a partial assignment on any chosen number of coordinates.
-- The theorem concerns coverage within admissibility, including dependent coordinates.
def hits {I K : Type} (ok tested : I → Prop) (cell : K → I → Prop) : Prop :=
  ∀ k, (∃ i, ok i ∧ cell k i) → ∃ i, ok i ∧ tested i ∧ cell k i

def detects {I K : Type} (ok bad : I → Prop) (cell : K → I → Prop) : Prop :=
  ∀ tested, hits ok tested cell → (∃ i, ok i ∧ bad i) → ∃ i, ok i ∧ tested i ∧ bad i

-- Exact guarantee for arbitrary suites. If any failure exists, one realizable cell
-- must force a failure. No independence or uniform probability is assumed.
theorem detectsIff {I K : Type} (ok bad : I → Prop) (cell : K → I → Prop) :
    detects ok bad cell ↔
      ((∃ i, ok i ∧ bad i) → ∃ k, (∃ i, ok i ∧ cell k i) ∧
        ∀ i, ok i → cell k i → bad i) := by
  classical
  constructor
  · intro guaranteed existsBad
    apply Classical.byContradiction
    intro noCell
    have suite : hits ok (fun i => ¬ bad i) cell := by
      intro k realized
      apply Classical.byContradiction
      intro noGood
      apply noCell
      refine ⟨k,realized,?_⟩
      intro i hi member
      exact Classical.byContradiction (fun good => noGood ⟨i,hi,good,member⟩)
    obtain ⟨_,_,good,fail⟩ := guaranteed _ suite existsBad
    exact good fail
  · intro cond tested covers existsBad
    obtain ⟨k,realized,forces⟩ := cond existsBad
    obtain ⟨i,hi,testedI,member⟩ := covers k realized
    exact ⟨i,hi,testedI,forces i hi member⟩

-- A stronger demand: to find a representative of every bad subtype,
-- apply detectsIff separately to each subtype. Pair coverage alone can miss 111.
theorem pairCoverMiss :
    (∀ a b : Bool, ∃ c : Bool, (a && b && c) = false) ∧
    (∀ a c : Bool, ∃ b : Bool, (a && b && c) = false) ∧
    (∀ b c : Bool, ∃ a : Bool, (a && b && c) = false) ∧
    (true && true && true) = true := by decide

-- A sharper rule for deciding whether a single coordinate needs investigation.
-- For an arbitrary group of coordinates "key", the output is fixed on each fiber
-- precisely when disagreements can only arise across different key values.
theorem keyExact {I K Y : Type} (ok : I → Prop) (key : I → K) (out : I → Y) :
    (∀ i j, ok i → ok j → key i = key j → out i = out j) ↔
    (∀ i j, ok i → ok j → out i ≠ out j → key i ≠ key j) := by
  constructor
  · exact fun h i j hi hj d e => d (h i j hi hj e)
  · intro h i j hi hj eq
    exact Classical.byContradiction fun d => h i j hi hj d eq

-- Correlated choices: single-coordinate flips alone are insufficient.
theorem lockedChoices :
    (∀ a b c d : Bool, a = b → c = d → (a = c ∨ b = d) → a = c) ∧
    (∃ a b c d : Bool, a = b ∧ c = d ∧ a ≠ c) := by decide

#print axioms noEmpty
#print axioms unresolvedBlocks
#print axioms deltaExact
#print axioms detectsIff
#print axioms pairCoverMiss
#print axioms keyExact
#print axioms lockedChoices
end Dispute
