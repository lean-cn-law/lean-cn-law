import CnLaw.Kernel.Syntax.Reference.Competition

/-! Checked search over explicitly supplied finite fact/instant cases.
No new interpretation evaluator: predicates and their decidability are
those of the existing candidates. An absent proof is not a negative fact. -/
namespace CnLaw.Syntax.NodeCompetition

variable {Facts Instant : Type}
variable {candidates : Array (Candidate Facts Instant Bool)}

/-- Exactly the existing certificate's same-case, same-instant obligation,
with opposite Boolean answers. `applies` includes actual source/context
eligibility, not the conclusion being compared. -/
def OppositeAt (left right : Fin candidates.size)
    (facts : Facts) (instant : Instant) (before : Bool) : Prop :=
  candidates[left].applies facts instant ∧ candidates[right].applies facts instant ∧
  candidates[left].known facts instant before ∧ candidates[right].known facts instant (!before)

/-- A proof of the opposite answers is converted into the existing certificate. -/
def OppositeAt.certificate {left right : Fin candidates.size}
    {facts : Facts} {instant : Instant} {before : Bool}
    (distinct : left ≠ right) (proof : OppositeAt (candidates := candidates) left right facts instant before) :
    Certificate candidates :=
  Certificate.opposite left right distinct facts instant before
    proof.1 proof.2.1 proof.2.2.1 proof.2.2.2

/-- Disjoint source/context windows cannot supply a competition witness,
even if both evaluators have known different conclusions elsewhere. -/
theorem OppositeAt.not_of_disjoint {left right : Fin candidates.size}
    {facts : Facts} {instant : Instant} {before : Bool}
    (disjoint : ¬ (candidates[left].applies facts instant ∧ candidates[right].applies facts instant)) :
    ¬ OppositeAt (candidates := candidates) left right facts instant before :=
  fun h => disjoint ⟨h.1,h.2.1⟩

/-- Assemble computable proof decisions using the actual candidates' two
predicates. The caller supplies executable decisions, not a classical choice. -/
def decideOppositeAt (left right : Fin candidates.size) (facts : Facts)
    (instant : Instant) (before : Bool)
    (applies : ∀ (i : Fin candidates.size) f t, Decidable (candidates[i].applies f t))
    (known : ∀ (i : Fin candidates.size) f t answer, Decidable (candidates[i].known f t answer)) :
    Decidable (OppositeAt (candidates := candidates) left right facts instant before) := by
  unfold OppositeAt
  letI := applies left facts instant
  letI := applies right facts instant
  letI := known left facts instant before
  letI := known right facts instant (!before)
  infer_instance

/-- The decision procedures are required inputs, not classical guesses.
For abstract/uncomputable legal interpretations use the proof constructor. -/
def certificateAt? (left right : Fin candidates.size) (distinct : left ≠ right)
    (facts : Facts) (instant : Instant)
    (positive : Decidable (OppositeAt (candidates := candidates) left right facts instant true))
    (negative : Decidable (OppositeAt (candidates := candidates) left right facts instant false)) : Option (Certificate candidates) :=
  match positive with
  | .isTrue proof => some (OppositeAt.certificate distinct proof)
  | .isFalse _ => match negative with
    | .isTrue proof => some (OppositeAt.certificate distinct proof)
    | .isFalse _ => none

/-- This single-case test is both sound and complete for the *given* two
Boolean-known predicates and supplied effective decision procedures. -/
theorem certificateAt?_isSome (left right : Fin candidates.size) (distinct : left ≠ right)
    (facts : Facts) (instant : Instant)
    (positive : Decidable (OppositeAt (candidates := candidates) left right facts instant true))
    (negative : Decidable (OppositeAt (candidates := candidates) left right facts instant false)) :
    (certificateAt? (candidates := candidates) left right distinct facts instant positive negative).isSome = true ↔
      OppositeAt (candidates := candidates) left right facts instant true ∨ OppositeAt (candidates := candidates) left right facts instant false := by
  cases positive <;> cases negative <;> simp_all [certificateAt?]

/-- Exhaustive over the supplied finite sequence, early-exiting on the
first proof. The decider may use evidence that this case belongs to the
finite, independently admitted sample set. It need not decide arbitrary
unobserved legal facts. No facts or instants are invented here. -/
def findCertificate? (left right : Fin candidates.size) (distinct : left ≠ right) :
    (samples : List (Facts × Instant)) →
    (∀ facts instant, (facts,instant) ∈ samples → ∀ before,
      Decidable (OppositeAt (candidates := candidates) left right facts instant before)) →
    Option (Certificate candidates)
  | [], _ => none
  | (facts,instant) :: rest, decision =>
      match certificateAt? (candidates := candidates) left right distinct facts instant
        (decision facts instant (List.Mem.head _) true)
        (decision facts instant (List.Mem.head _) false) with
      | some proof => some proof
      | none => findCertificate? left right distinct rest
          (fun f t member before => decision f t (List.mem_cons_of_mem _ member) before)

/-- The checked search is complete for the supplied, decidable samples;
a negative result outside them requires a separate domain theorem. -/
theorem findCertificate?_isSome (left right : Fin candidates.size) (distinct : left ≠ right)
    (samples : List (Facts × Instant))
    (decision : ∀ facts instant, (facts,instant) ∈ samples → ∀ before,
      Decidable (OppositeAt (candidates := candidates) left right facts instant before)) :
    (findCertificate? (candidates := candidates) left right distinct samples decision).isSome = true ↔
      ∃ sample ∈ samples, OppositeAt (candidates := candidates) left right sample.1 sample.2 true ∨
        OppositeAt (candidates := candidates) left right sample.1 sample.2 false := by
  induction samples with
  | nil => simp [findCertificate?]
  | cons sample rest ih =>
      rcases sample with ⟨facts,instant⟩
      let here : (facts,instant) ∈ (facts,instant) :: rest := List.Mem.head _
      let tailDecision := fun f t member before =>
        decision f t (List.mem_cons_of_mem _ member) before
      have exactCase := certificateAt?_isSome (candidates := candidates) left right distinct facts instant
        (decision facts instant here true) (decision facts instant here false)
      simp only [findCertificate?]
      cases result : certificateAt? (candidates := candidates) left right distinct facts instant
          (decision facts instant here true) (decision facts instant here false) with
      | none =>
          have no : ¬ (OppositeAt (candidates := candidates) left right facts instant true ∨
              OppositeAt (candidates := candidates) left right facts instant false) := by
            intro h
            have impossible := exactCase.mpr h
            simp [result] at impossible
          have tailExact := ih tailDecision
          constructor
          · intro h
            obtain ⟨witness,member,opposite⟩ := tailExact.mp h
            exact ⟨witness,List.mem_cons_of_mem _ member,opposite⟩
          · rintro ⟨witness,member,opposite⟩
            rcases List.mem_cons.mp member with equal | tail
            · subst witness
              exact (no opposite).elim
            · exact tailExact.mpr ⟨witness,tail,opposite⟩
      | some proof =>
          have yes := exactCase.mp (by simp [result])
          constructor
          · intro _
            exact ⟨(facts,instant),by simp,yes⟩
          · intro _
            rfl

/-- Ruling out competition globally from a finite failed search additionally
requires that every simultaneously applicable case is covered. This is a
separate real domain-completeness theorem, not a property of the search. -/
theorem no_opposition_of_complete_applicable_samples
    (left right : Fin candidates.size) (distinct : left ≠ right)
    (samples : List (Facts × Instant))
    (decision : ∀ facts instant, (facts,instant) ∈ samples → ∀ before,
      Decidable (OppositeAt (candidates := candidates) left right facts instant before))
    (covers : ∀ facts instant, candidates[left].applies facts instant →
      candidates[right].applies facts instant → (facts,instant) ∈ samples)
    (empty : findCertificate? (candidates := candidates) left right distinct samples decision = none) :
    ∀ facts instant before, ¬ OppositeAt (candidates := candidates) left right facts instant before := by
  intro facts instant before h
  have member := covers facts instant h.1 h.2.1
  have witness : OppositeAt (candidates := candidates) left right facts instant true ∨
      OppositeAt (candidates := candidates) left right facts instant false := by
    cases before
    · exact Or.inr h
    · exact Or.inl h
  have found := (findCertificate?_isSome (candidates := candidates) left right distinct samples decision).mpr
    ⟨(facts,instant),member,witness⟩
  simp [empty] at found

/-- Enumerate all unordered pairs once. The result is existing typed
certificates, directly consumable by `coverage`/`missingPairs`. No separate
unproved roster or Boolean coverage flag is introduced. -/
def searchCertificates
    (samples : List (Facts × Instant))
    (decision : ∀ (left right : Fin candidates.size) facts instant,
      (facts,instant) ∈ samples → ∀ before,
      Decidable (OppositeAt (candidates := candidates) left right facts instant before)) : Array (Certificate candidates) := Id.run do
  let mut found := #[]
  for i in [:candidates.size] do
    for j in [i+1:candidates.size] do
      if hi : i < candidates.size then
        if hj : j < candidates.size then
          let left : Fin candidates.size := ⟨i,hi⟩
          let right : Fin candidates.size := ⟨j,hj⟩
          if different : left ≠ right then
            if let some proof := findCertificate? (candidates := candidates) left right different samples (decision left right) then
              found := found.push proof
  return found

end CnLaw.Syntax.NodeCompetition
