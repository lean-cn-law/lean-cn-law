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


-- Both the executable search and proof-bearing finite samples use this single
-- unordered pair enumeration. Neither evaluates unrelated candidate predicates.
private theorem orderedDistinct {n : Nat} {left right : Fin n} (order : left < right) : left ≠ right := by
  intro same
  exact (Nat.ne_of_lt (show left.val < right.val from order)) (congrArg Fin.val same)

private def collectPairs
    (find : (left right : Fin candidates.size) → left ≠ right → Option (Certificate candidates)) :
    Array (Certificate candidates) :=
  ((List.finRange candidates.size).flatMap fun left =>
    (List.finRange candidates.size).filterMap fun right =>
      if order : left < right then find left right (orderedDistinct order) else none).toArray

private theorem mem_collectPairs
    (find : (left right : Fin candidates.size) → left ≠ right → Option (Certificate candidates))
    (left right : Fin candidates.size) (order : left < right) (cert : Certificate candidates)
    (found : find left right (orderedDistinct order) = some cert) :
    cert ∈ (collectPairs find).toList := by
  simp only [collectPairs, List.toList_toArray]
  exact List.mem_flatMap.mpr ⟨left, List.mem_finRange left,
    List.mem_filterMap.mpr ⟨right, List.mem_finRange right, by simpa only [dite_eq_left order] using found⟩⟩

/-- Enumerate all unordered pairs once using the actual candidate decisions. -/
def searchCertificates
    (samples : List (Facts × Instant))
    (decision : ∀ (left right : Fin candidates.size) facts instant,
      (facts,instant) ∈ samples → ∀ before,
      Decidable (OppositeAt (candidates := candidates) left right facts instant before)) : Array (Certificate candidates) :=
  collectPairs (fun left right different =>
    findCertificate? (candidates := candidates) left right different samples (decision left right))

/-- A proved answer of one actual candidate at the shared case and instant.
An absent entry means no supplied proof, never a known negative. -/
structure CaseJudgment (facts : Facts) (instant : Instant) where
  candidate : Fin candidates.size
  answer : Bool
  applicable : candidates[candidate].applies facts instant
  known : candidates[candidate].known facts instant answer

structure CertifiedCase (candidates : Array (Candidate Facts Instant Bool)) where
  facts : Facts
  instant : Instant
  judgments : List (CaseJudgment (candidates := candidates) facts instant)

/-- Generate the existing partial proof row from executable decisions for
the actual candidate array. This is shared by all typed interpretation
families: unknown or inapplicable yields no known answer. -/
def certifyCaseFromDecisions (candidates : Array (Candidate Facts Instant Bool))
    (facts : Facts) (instant : Instant)
    (applies : ∀ i : Fin candidates.size, Decidable (candidates[i].applies facts instant))
    (known : ∀ (i : Fin candidates.size) answer, Decidable (candidates[i].known facts instant answer)) :
    CertifiedCase candidates :=
  ⟨facts,instant,(List.finRange candidates.size).filterMap fun i =>
    letI := applies i
    if ha : candidates[i].applies facts instant then
      letI := known i true
      if yes : candidates[i].known facts instant true then
        some ⟨i,true,ha,yes⟩
      else
        letI := known i false
        if no : candidates[i].known facts instant false then
          some ⟨i,false,ha,no⟩
        else none
    else none⟩

/-- Locate a candidate by its actual roster key, not an author's numbered
pair. The returned index is bounded by the very same candidate array. -/
def candidateIndex? (candidates : Array (Candidate Facts Instant Bool)) (key : Lean.Name) :
    Option (Fin candidates.size) :=
  candidates.findFinIdx? (fun candidate => candidate.key == key)

/-- Use the exact ordered key projection to compute a bounded index without
reducing candidate predicates or the independent source embedded in them. -/
def candidateIndexOfKeys (candidates : Array (Candidate Facts Instant Bool))
    (keys : List Lean.Name) (exactKeys : (candidates.map (·.key)).toList = keys)
    (key : Lean.Name) (present : key ∈ keys) : Fin candidates.size :=
  ⟨keys.findIdx (· == key), by
    have limit : keys.findIdx (· == key) < keys.length :=
      List.findIdx_lt_length_of_exists ⟨key,present,by simp⟩
    have size : candidates.size = keys.length := by simpa using congrArg List.length exactKeys
    exact size.symm ▸ limit⟩

/-- This is the same first matching index as the actual candidate lookup. -/
theorem candidateIndexOfKeys_eq (candidates : Array (Candidate Facts Instant Bool))
    (keys : List Lean.Name) (exactKeys : (candidates.map (·.key)).toList = keys)
    (key : Lean.Name) (present : key ∈ keys) :
    candidateIndex? candidates key = some (candidateIndexOfKeys candidates keys exactKeys key present) := by
  have projected : (candidates.findIdx? (fun c => c.key == key)) =
      keys.findIdx? (· == key) := by
    rw [← exactKeys]
    rcases candidates with ⟨values⟩
    simp [Function.comp_def]
  have computed : keys.findIdx? (· == key) = some (keys.findIdx (· == key)) :=
    List.findIdx?_eq_some_of_exists ⟨key,present,by simp⟩
  have read : (candidateIndex? candidates key).map (·.val) = some (keys.findIdx (· == key)) := by
    rw [candidateIndex?, ← Array.findIdx?_eq_map_findFinIdx?_val, projected, computed]
  cases result : candidateIndex? candidates key with
  | none => simp [result] at read
  | some index =>
    have value : index.val = keys.findIdx (· == key) := by simpa [result] using read
    exact congrArg some (Fin.ext value)

/-- Computational evidence fingerprint: only candidate positions and proved
answers. Facts, effective instants and proof terms remain in the typed row. -/
def CertifiedCase.indexAnswers (sample : CertifiedCase candidates) : List (Nat × Bool) :=
  sample.judgments.map fun j => (j.candidate.val,j.answer)

private def rowOpposes (row : List (Nat × Bool)) (left right : Nat) : Bool :=
  match row.find? (fun j => j.1 == left), row.find? (fun j => j.1 == right) with
  | some l, some r => l.2 != r.2
  | _, _ => false

/-- Complete pair coverage, calculated only from the exact case projection. -/
def projectedCaseCoverage (count : Nat) (rows : List (List (Nat × Bool))) : Bool :=
  (List.range count).all fun left => (List.range count).all fun right =>
    if left < right then rows.any (fun row => rowOpposes row left right) else true

private def CertifiedCase.certificateAt? (sample : CertifiedCase candidates)
    (left right : Fin candidates.size) (different : left ≠ right) :
    Option (Certificate candidates) := do
  let l ← sample.judgments.find? (fun judgment => judgment.candidate.val == left.val)
  let r ← sample.judgments.find? (fun judgment => judgment.candidate.val == right.val)
  if hl : l.candidate = left then
    if hr : r.candidate = right then
      if opposite : l.answer ≠ r.answer then
        let leftApplies : candidates[left].applies sample.facts sample.instant := by
          exact Eq.mp (congrArg (fun i : Fin candidates.size =>
            candidates[i].applies sample.facts sample.instant) hl) l.applicable
        let rightApplies : candidates[right].applies sample.facts sample.instant := by
          exact Eq.mp (congrArg (fun i : Fin candidates.size =>
            candidates[i].applies sample.facts sample.instant) hr) r.applicable
        let leftKnown : candidates[left].known sample.facts sample.instant l.answer := by
          exact Eq.mp (congrArg (fun i : Fin candidates.size =>
            candidates[i].known sample.facts sample.instant l.answer) hl) l.known
        let rightKnown : candidates[right].known sample.facts sample.instant r.answer := by
          exact Eq.mp (congrArg (fun i : Fin candidates.size =>
            candidates[i].known sample.facts sample.instant r.answer) hr) r.known
        some ⟨left,right,different,sample.facts,sample.instant,l.answer,r.answer,
          leftApplies,rightApplies,leftKnown,rightKnown,opposite⟩
      else none
    else none
  else none

private theorem CertifiedCase.certificateAt?_projected (sample : CertifiedCase candidates)
    (left right : Fin candidates.size) (different : left ≠ right) :
    (sample.certificateAt? left right different).isSome =
      rowOpposes sample.indexAnswers left.val right.val := by
  unfold rowOpposes CertifiedCase.indexAnswers
  rw [List.find?_map, List.find?_map]
  unfold CertifiedCase.certificateAt?
  cases hl : sample.judgments.find? (fun j => j.candidate.val == left.val) with
  | none => simp [hl, Function.comp_def]
  | some l =>
    have he : l.candidate = left := Fin.ext (by simpa using (List.find?_some hl))
    cases hr : sample.judgments.find? (fun j => j.candidate.val == right.val) with
    | none => simp [hl, hr, Function.comp_def]
    | some r =>
      have hf : r.candidate = right := Fin.ext (by simpa using (List.find?_some hr))
      by_cases op : l.answer = r.answer <;> simp [hl,hr,Function.comp_def,he,hf,op]

private theorem CertifiedCase.certificateAt?_indices (sample : CertifiedCase candidates)
    (left right : Fin candidates.size) (different : left ≠ right) (cert : Certificate candidates)
    (found : sample.certificateAt? left right different = some cert) :
    cert.left = left ∧ cert.right = right := by
  unfold CertifiedCase.certificateAt? at found
  cases hl : sample.judgments.find? (fun j => j.candidate.val == left.val) with
  | none => simp [hl] at found
  | some l =>
    cases hr : sample.judgments.find? (fun j => j.candidate.val == right.val) with
    | none => simp [hl,hr] at found
    | some r =>
      have he : l.candidate = left := Fin.ext (by simpa using (List.find?_some hl))
      have hf : r.candidate = right := Fin.ext (by simpa using (List.find?_some hr))
      by_cases op : l.answer = r.answer
      · simp [hl,hr,he,hf,op] at found
      · simp [hl,hr,he,hf,op] at found
        cases found
        exact ⟨rfl,rfl⟩

/-- Search an explicitly supplied finite set of already proved partial cases.
It requires no decision procedure for arbitrary legal propositions. One
certificate per unordered pair is selected from the earliest supplied case. -/
def searchCertifiedCases (cases : List (CertifiedCase candidates)) :
    Array (Certificate candidates) :=
  collectPairs (fun left right different =>
    cases.findSome? (fun sample => sample.certificateAt? left right different))

/-- The small structural coverage check is a proved sufficient condition for
complete coverage by the actual typed certificate search. The shared search
still selects the earliest proved witness and preserves all evidence. -/
theorem searchCertifiedCases_complete (cases : List (CertifiedCase candidates))
    (count : Nat) (size : candidates.size = count)
    (checked : projectedCaseCoverage count (cases.map CertifiedCase.indexAnswers) = true) :
    ∀ i j : Fin candidates.size, i < j →
      (i.val,j.val) ∈ (coverage candidates (searchCertifiedCases cases)).certified.toList := by
  intro i j order
  have hi : i.val < count := Eq.mp (congrArg (fun n : Nat => i.val < n) size) i.isLt
  have hj : j.val < count := Eq.mp (congrArg (fun n : Nat => j.val < n) size) j.isLt
  have ord : i.val < j.val := order
  unfold projectedCaseCoverage at checked
  have left := List.all_eq_true.mp checked i.val (List.mem_range.mpr hi)
  have right := List.all_eq_true.mp left j.val (List.mem_range.mpr hj)
  have foundRow : (cases.map CertifiedCase.indexAnswers).any
      (fun row => rowOpposes row i.val j.val) = true := by simpa only [ite_eq_left ord] using right
  obtain ⟨row, rowMem, rowYes⟩ := List.any_eq_true.mp foundRow
  obtain ⟨sample, sampleMem, rowEq⟩ := List.mem_map.mp rowMem
  have has : (sample.certificateAt? i j (orderedDistinct order)).isSome := by
    rw [sample.certificateAt?_projected, rowEq]
    exact rowYes
  let find := fun sample : CertifiedCase candidates => sample.certificateAt? i j (orderedDistinct order)
  have someFound : (cases.findSome? find).isSome :=
    List.findSome?_isSome_iff.mpr ⟨sample,sampleMem,has⟩
  cases result : cases.findSome? find with
  | none => simp [result] at someFound
  | some cert =>
    obtain ⟨actual,_,actualCert⟩ := List.exists_of_findSome?_eq_some result
    have indices := actual.certificateAt?_indices i j (orderedDistinct order) cert actualCert
    have present : cert ∈ (searchCertifiedCases cases).toList := by
      unfold searchCertifiedCases
      exact mem_collectPairs (candidates := candidates)
        (fun (l r : Fin candidates.size) (different : l ≠ r) => cases.findSome?
          (fun (sample : CertifiedCase candidates) => sample.certificateAt? l r different))
        i j order cert result
    unfold coverage
    rw [Array.toList_map]
    apply List.mem_map.mpr
    exact ⟨cert,present,by rw [indices.1,indices.2]; rw [Nat.min_eq_left (Nat.le_of_lt ord),Nat.max_eq_right (Nat.le_of_lt ord)]⟩

end CnLaw.Syntax.NodeCompetition
