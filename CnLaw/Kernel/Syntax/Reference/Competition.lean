import Std.Data.HashSet.Basic
import Init.Data.List.FinRange

namespace CnLaw.Syntax.NodeCompetition

structure Candidate (Facts Instant Answer : Type) where
  key : Lean.Name
  applies : Facts → Instant → Prop
  known : Facts → Instant → Answer → Prop

  knownUnique : ∀ facts instant a b, known facts instant a → known facts instant b → a = b

/-- AI: At runtime only the pair of candidate indices is needed. The complete witness
remains a checked proposition, so abstract observations need not be executable. -/
structure Certificate {Facts Instant Answer : Type}
    (candidates : Array (Candidate Facts Instant Answer)) where
  left : Fin candidates.size
  right : Fin candidates.size
  distinct : left ≠ right
  evidence : ∃ facts instant before after,
    (candidates[left]).applies facts instant ∧ (candidates[right]).applies facts instant ∧
    (candidates[left]).known facts instant before ∧ (candidates[right]).known facts instant after ∧
    before ≠ after

/-- Build a comparison when the two known Boolean answers are opposite.
Both readings still need applicability and a proved answer on the same query. -/
def Certificate.opposite {candidates : Array (Candidate Facts Instant Bool)}
    (left right : Fin candidates.size) (distinct : left ≠ right)
    (facts : Facts) (instant : Instant) (before : Bool)
    (leftApplies : candidates[left].applies facts instant)
    (rightApplies : candidates[right].applies facts instant)
    (leftKnown : candidates[left].known facts instant before)
    (rightKnown : candidates[right].known facts instant (!before)) :
    Certificate candidates :=
  ⟨left, right, distinct, facts, instant, before, !before,
    leftApplies, rightApplies, leftKnown, rightKnown, by cases before <;> decide⟩

structure Coverage where
  private mk ::
  candidates : Array Lean.Name
  certified : Array (Nat × Nat)

/-- AI: This inventory comes from typed certificates; it does not inspect terminology exports. -/
def coverage (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) : Coverage :=
  ⟨candidates.map (·.key), certificates.map fun cert =>
    (min cert.left.val cert.right.val, max cert.left.val cert.right.val)⟩

/-- The certified-pair vector has exactly one position per actual checked
certificate. No property of the underlying evidence is needed here. -/
theorem coverage_certified_size (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) :
    (coverage candidates certificates).certified.size = certificates.size := by
  unfold coverage
  exact Array.size_map

/-- Each certified position projects precisely the two normalized indices of
the certificate at that position, without unfolding either candidate or its
existential evidence. The bound follows from the actual map size theorem. -/
theorem coverage_certified_getElem (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) {i : Nat}
    (bound : i < (coverage candidates certificates).certified.size) :
    (coverage candidates certificates).certified[i]'bound =
      (let cert := certificates[i]'(by simpa only [coverage_certified_size] using bound)
       (min cert.left.val cert.right.val, max cert.left.val cert.right.val)) := by
  unfold coverage
  exact Array.getElem_map (fun (cert : Certificate candidates) =>
    (min cert.left.val cert.right.val, max cert.left.val cert.right.val)) (xs := certificates) (i := i) bound


/-- Checked completeness of the actual certified-pair projection. The
proof does not inspect or normalize the evidence payload of a certificate. -/
def coverageComplete (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) : Bool :=
  let pairs := (coverage candidates certificates).certified.toList
  (List.finRange candidates.size).all fun i =>
    (List.finRange candidates.size).all fun j =>
      if i < j then decide ((i.val,j.val) ∈ pairs) else true

theorem coverageComplete_sound (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates))
    (checked : coverageComplete candidates certificates = true) :
    ∀ i j : Fin candidates.size, i < j →
      (i.val,j.val) ∈ (coverage candidates certificates).certified.toList := by
  intro i j lt
  unfold coverageComplete at checked
  have left := List.all_eq_true.mp checked i (List.mem_finRange i)
  have right := List.all_eq_true.mp left j (List.mem_finRange j)
  exact of_decide_eq_true (by simpa only [if_pos lt] using right)

/-- AI: Enumerate each unordered pair once, including non-adjacent interpretations. -/
def missingPairs (record : Coverage) : Array (Lean.Name × Lean.Name) := Id.run do
  let certified : Std.HashSet (Nat × Nat) := record.certified.foldl (fun s pair => s.insert pair) {}
  let mut missing := #[]
  for left in [:record.candidates.size] do
    for right in [left + 1:record.candidates.size] do
      unless certified.contains (left, right) do
        if let (some a, some b) := (record.candidates[left]?, record.candidates[right]?) then
          missing := missing.push (a, b)
  return missing

end CnLaw.Syntax.NodeCompetition
