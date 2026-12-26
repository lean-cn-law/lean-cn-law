import Guard637

/- A06. A check consumes a current, independently admitted inventory bound.
   The source of that bound is a separate obligation from evaluating rows. -/
namespace A06
open Joint637 S7 S7.Finite

/-- Only the surviving rows to be checked on an old pass. -/
def residual (a b : Bank) (u : Row) : Bank := reduce (Scope.restrictNames a u) b

section General
variable (a b : Bank) (lo hi : Row)

/-- When the justified upper inventory is withdrawn, a compiled plan for
    the smaller inventory is uniformly valid iff both minimal row families
    agree semantically. Otherwise a single old pass refutes reuse.
    The large endpoint and every intermediate inventory are admissible here. -/
theorem revokeCriterion (incl : within lo hi = true)
    (small : Scope.inside (bank b) (holds lo))
    (large : Scope.inside (bank b) (holds hi)) :
    (∀ u, Scope.sub (holds lo) u → Scope.sub u (holds hi) →
      Scope.good (bank a) (bank b) (bank (residual a b lo)) u) ↔
      bank (residual a b lo) = bank (residual a b hi) :=
  (Scope.robust (bank a) (bank b) (holds lo) (holds hi)
    (bank (residual a b lo)) (bank (residual a b hi)) ((S7.Finite.sub lo hi).mp incl)
    (Scope.executableLeast a b lo small) (Scope.executableLeast a b hi large)).2.1

/-- If the minimal rows differ, retaining the smaller check is unsound.
    The witness is an old pass at the large endpoint. -/
theorem unsafeOnRevocation (incl : within lo hi = true)
    (small : Scope.inside (bank b) (holds lo))
    (large : Scope.inside (bank b) (holds hi))
    (ne : bank (residual a b lo) ≠ bank (residual a b hi)) :
    ∃ p, Scope.sub p (holds hi) ∧ (bank a).safe p ∧
      (bank (residual a b lo)).safe p ∧ ¬(bank b).safe p := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply (revokeCriterion a b lo hi incl small large).mp
  intro u _ cap p inside passed
  refine ⟨fun yes => Classical.byContradiction (fun no => ?_), ?_⟩
  · exact none ⟨p,fun i h => cap i (inside i h),passed,yes,no⟩
  · exact fun ok r mem => ok r ((Scope.executableLeast a b lo small).1 r mem)

/-- A current inventory bounds the candidate, and the old pass must be real. -/
theorem residualEq (u p : Row) (cap : Scope.inside (bank b) (holds u))
    (subset : within p u = true) (priorOK : check a p = true) :
    check (residual a b u) p = check b p := by
  apply Bool.eq_iff_iff.mpr
  rw [checked,checked]
  exact (Scope.executableLeast a b u cap).2.1 (holds p)
    ((S7.Finite.sub p u).mp subset) ((checked a p).mp priorOK)

/-- A miss, a stale pass, or a candidate beyond the mask cannot get a free pass.
    Out-of-inventory eligibility is a separate decision made by the recipient. -/
def guarded (u : Row) (reuse : Bool) (p : Row) : Bool :=
  if reuse && within p u then check (residual a b u) p else check b p

theorem guardedEq (u p : Row) (reuse : Bool)
    (cap : Scope.inside (bank b) (holds u))
    (attested : reuse = true → check a p = true) :
    guarded a b u reuse p = check b p := by
  unfold guarded
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨x,y⟩ := h
    exact residualEq a b u p cap y (attested x)
  · rfl

/-- For any downstream reduction over the entire accepted menu (including ties),
    equality holds with identical, independently refreshed metadata and domain. -/
theorem sameReport {R : Type} (u : Row) (reuse : Row → Bool)
    (cap : Scope.inside (bank b) (holds u)) (candidates : List Row)
    (attested : ∀ p ∈ candidates, reuse p = true → check a p = true)
    (report : List Row → R) :
    report (candidates.filter fun p => guarded a b u (reuse p) p) =
    report (candidates.filter (check b)) := by
  exact congrArg report (List.filter_congr fun p hp => guardedEq a b u p (reuse p) cap (attested p hp))

/-- The extra probes of a single memoized phase are inclusion-minimal over
    the permitted new rows. Duplicates are identified semantically. -/
theorem necessaryRows (u : Row) (cap : Scope.inside (bank b) (holds u)) (z : Bank)
    (part : Scope.rowsIn (bank z) (bank b))
    (correct : Scope.good (bank a) (bank b) (bank z) (holds u)) :
    Scope.rowsIn (bank (residual a b u)) (bank z) :=
  (Scope.executableLeast a b u cap).2.2 (bank z) part correct

end General

/-- A trusted live head is an input. An old packet cannot replace that head.
    The key binds the ordered pair, question, subject, universe, and excluded ID. -/
structure Ledger where
  key : String
  generation : Nat
  active : Bool

structure Token where
  key : String
  generation : Nat
  admitted : Bool

def live (head : Ledger) (evidence : Option Token) : Bool :=
  match evidence with
  | none => false
  | some t => head.active && t.admitted && (t.key == head.key) && (t.generation == head.generation)

def inventory (small large : Row) (head : Ledger) (tok : Option Token) : Row :=
  if live head tok then small else large

theorem authentic (h : Ledger) (t : Token) :
    live h (some t) = true ↔ h.active = true ∧ t.admitted = true ∧
      t.key = h.key ∧ t.generation = h.generation := by
  simp [live,and_assoc]

theorem inactive (h : Ledger) (tok : Option Token) (no : h.active = false) :
    live h tok = false := by cases tok <;> simp [live,no]

theorem stale (h : Ledger) (t : Token) (lt : t.generation < h.generation) :
    live h (some t) = false := by
  rw [← Bool.not_eq_true,authentic]
  exact fun v => Nat.ne_of_lt lt v.2.2.2

theorem wrongKey (h : Ledger) (t : Token) (ne : t.key ≠ h.key) :
    live h (some t) = false := by
  rw [← Bool.not_eq_true,authentic]
  exact fun v => ne v.2.2.1

/-- The same decision holds pointwise for any sequence of confirmations,
    revocations and old packet replays. Only the single bad-row test is reused. -/
theorem historyEq (a b : Bank) (small large : Row)
    (lo : Scope.inside (bank b) (holds small))
    (hi : Scope.inside (bank b) (holds large))
    (xs : List (Ledger × Option Token × Bool × Row))
    (checkedOld : ∀ x ∈ xs, x.2.2.1 = true → check a x.2.2.2 = true) :
    (xs.map fun x => guarded a b (inventory small large x.1 x.2.1) x.2.2.1 x.2.2.2) =
    xs.map (fun x => check b x.2.2.2) := by
  apply List.map_congr_left
  intro x mem
  apply guardedEq _ _ _ _ _ _ (checkedOld x mem)
  unfold inventory
  split <;> assumption

/-- Completeness of the inventory cannot be bootstrapped from a row projection.
    For an actually live candidate, both the upper bound and the retirement
    authorization are external premises. -/
theorem inScope (small large p : Row) (h : Ledger) (t : Option Token)
    (known : within p large = true)
    (source : live h t = true → within p small = true) :
    within p (inventory small large h t) = true := by
  unfold inventory
  split
  · exact source ‹_›
  · exact known

end A06
