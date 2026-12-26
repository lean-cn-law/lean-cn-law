import Std

namespace Refine59

variable {X F V A : Type}

/-- The answer can be a structured object, including its scope and qualifications. -/
structure Problem (X F V A : Type) where
  catalog : List F
  trials : List (X × X)
  observe : F → X → V
  answer : X → A

def Within (d : Problem X F V A) (s : List F) : Prop :=
  ∀ f, f ∈ s → f ∈ d.catalog

def Agree (d : Problem X F V A) (s : List F) (p : X × X) : Prop :=
  ∀ f, f ∈ s → d.observe f p.1 = d.observe f p.2

def Conflict (d : Problem X F V A) (s : List F) (p : X × X) : Prop :=
  d.answer p.1 ≠ d.answer p.2 ∧ Agree d s p

def Enough (d : Problem X F V A) (legal : X × X → Prop) (s : List F) : Prop :=
  ∀ p, legal p → Agree d s p → d.answer p.1 = d.answer p.2

def Identifiable (d : Problem X F V A) (legal : X × X → Prop) : Prop :=
  ∃ s, Within d s ∧ Enough d legal s

def Certificate (d : Problem X F V A) (legal : X × X → Prop) (p : X × X) : Prop :=
  legal p ∧ Conflict d d.catalog p

/-- Validity is needed to interpret an actual failure as a legal obstruction. -/
def ValidTrials (d : Problem X F V A) (legal : X × X → Prop) : Prop :=
  ∀ p, p ∈ d.trials → legal p

/-- A representative may agree on more fields than the original pair. -/
def Covers (d : Problem X F V A) (legal : X × X → Prop) : Prop :=
  ∀ p, legal p → d.answer p.1 ≠ d.answer p.2 →
    ∃ q, q ∈ d.trials ∧ d.answer q.1 ≠ d.answer q.2 ∧
      ∀ f, f ∈ d.catalog → d.observe f p.1 = d.observe f p.2 →
        d.observe f q.1 = d.observe f q.2

theorem exact_trials (d : Problem X F V A) :
    ValidTrials d (fun p => p ∈ d.trials) ∧ Covers d (fun p => p ∈ d.trials) := by
  constructor
  · exact fun _ hp => hp
  · intro p hp hd
    exact ⟨p, hp, hd, fun _ _ he => he⟩

theorem identifiable_iff_catalog (d : Problem X F V A) (legal : X × X → Prop) :
    Identifiable d legal ↔ Enough d legal d.catalog := by
  constructor
  · rintro ⟨s, hin, hs⟩ p hp he
    exact hs p hp (fun f hf => he f (hin f hf))
  · intro hs
    exact ⟨d.catalog, fun _ hf => hf, hs⟩

theorem certificate_blocks (d : Problem X F V A) (legal : X × X → Prop)
    (p : X × X) (hc : Certificate d legal p) : ¬ Identifiable d legal := by
  intro hi
  exact hc.2.1 ((identifiable_iff_catalog d legal).mp hi p hc.1 hc.2.2)

def scan {T : Type} (test : T → Bool) : List T → Option T
  | [] => none
  | x :: xs => if test x = true then some x else scan test xs

theorem scan_some {T : Type} (test : T → Bool) (xs : List T) (x : T)
    (h : scan test xs = some x) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp [scan] at h
  | cons a xs ih =>
    by_cases ha : test a = true
    · rw [scan, ite_eq_left ha] at h
      have e : a = x := Option.some.inj h
      subst x
      exact ⟨by simp, ha⟩
    · rw [scan, ite_eq_right ha] at h
      have hx := ih h
      exact ⟨List.mem_cons.mpr (Or.inr hx.1), hx.2⟩

theorem scan_none {T : Type} (test : T → Bool) (xs : List T) :
    scan test xs = none ↔ ∀ x, x ∈ xs → test x ≠ true := by
  induction xs with
  | nil => simp [scan]
  | cons a xs ih =>
    by_cases ha : test a = true
    · constructor
      · intro h
        rw [scan, ite_eq_left ha] at h
        contradiction
      · intro hall
        exact False.elim (hall a (by simp) ha)
    · rw [scan, ite_eq_right ha, ih]
      constructor
      · intro hall x hx
        rcases List.mem_cons.mp hx with e | h
        · subst x
          exact ha
        · exact hall x h
      · intro hall x hx
        exact hall x (List.mem_cons.mpr (Or.inr hx))

variable [DecidableEq V]

def separator (d : Problem X F V A) (p : X × X) (s : List F) : Option F :=
  scan (fun f => decide (d.observe f p.1 ≠ d.observe f p.2)) s

theorem separator_none (d : Problem X F V A) (p : X × X) (s : List F) :
    separator d p s = none ↔ Agree d s p := by
  unfold separator
  rw [scan_none]
  constructor
  · intro h f hf
    by_cases he : d.observe f p.1 = d.observe f p.2
    · exact he
    · exact False.elim (h f hf (decide_eq_true he))
  · intro h f hf ht
    exact (of_decide_eq_true ht) (h f hf)

theorem separator_some (d : Problem X F V A) (p : X × X) (s : List F) (f : F)
    (h : separator d p s = some f) :
    f ∈ s ∧ d.observe f p.1 ≠ d.observe f p.2 := by
  have hh := scan_some (fun g => decide (d.observe g p.1 ≠ d.observe g p.2)) s f h
  exact ⟨hh.1, of_decide_eq_true hh.2⟩

variable [DecidableEq F] [DecidableEq A]

def conflictTest (d : Problem X F V A) (s : List F) (p : X × X) : Bool :=
  decide (d.answer p.1 ≠ d.answer p.2) && decide (separator d p s = none)

omit [DecidableEq F] in
theorem conflict_test_true (d : Problem X F V A) (s : List F) (p : X × X) :
    conflictTest d s p = true ↔ Conflict d s p := by
  simp [conflictTest, separator_none, Conflict]

def probe (d : Problem X F V A) (s : List F) : Option (X × X) :=
  scan (conflictTest d s) d.trials

omit [DecidableEq F] in
theorem probe_some (d : Problem X F V A) (s : List F) (p : X × X)
    (h : probe d s = some p) : p ∈ d.trials ∧ Conflict d s p := by
  have hh := scan_some (conflictTest d s) d.trials p h
  exact ⟨hh.1, (conflict_test_true d s p).mp hh.2⟩

omit [DecidableEq F] in
theorem probe_none (d : Problem X F V A) (s : List F) :
    probe d s = none ↔ ∀ p, p ∈ d.trials → ¬ Conflict d s p := by
  unfold probe
  rw [scan_none]
  constructor
  · intro h p hp hc
    exact h p hp ((conflict_test_true d s p).mpr hc)
  · intro h p hp ht
    exact h p hp ((conflict_test_true d s p).mp ht)

def advance (d : Problem X F V A) (s : List F) : Option F :=
  match probe d s with
  | none => none
  | some p => separator d p d.catalog

omit [DecidableEq F] in
theorem advance_some (d : Problem X F V A) (s : List F) (f : F)
    (h : advance d s = some f) :
    f ∈ d.catalog ∧ f ∉ s ∧
      ∃ p, p ∈ d.trials ∧ Conflict d s p ∧ d.observe f p.1 ≠ d.observe f p.2 := by
  cases hp : probe d s with
  | none => simp [advance, hp] at h
  | some p =>
    have hs : separator d p d.catalog = some f := by
      simpa only [advance, hp] using h
    have hc := probe_some d s p hp
    have hf := separator_some d p d.catalog f hs
    exact ⟨hf.1, fun hm => hf.2 (hc.2.2 f hm), p, hc.1, hc.2, hf.2⟩

/-- Count unselected occurrences. Duplicates in the catalog are harmless. -/
def room (s : List F) : List F → Nat
  | [] => 0
  | a :: xs => if a ∈ s then room s xs else room s xs + 1

theorem room_empty (xs : List F) : room [] xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [room, ih]

theorem room_change (s xs : List F) (f : F) (fresh : f ∉ s) :
    room (f :: s) xs ≤ room s xs ∧
      (f ∈ xs → room (f :: s) xs < room s xs) := by
  induction xs with
  | nil => simp [room]
  | cons a xs ih =>
    by_cases e : a = f
    · subst a
      have hm : f ∈ f :: s := by simp
      have hle := ih.1
      simp only [room, ite_eq_left hm, ite_eq_right fresh]
      constructor
      · omega
      · intro _
        omega
    · have he : f ≠ a := Ne.symm e
      have hm : a ∈ f :: s ↔ a ∈ s := by simp [e]
      by_cases ha : a ∈ s
      · have hb := hm.mpr ha
        simp only [room, ite_eq_left hb, ite_eq_left ha]
        exact ⟨ih.1, fun h => ih.2 ((List.mem_cons.mp h).resolve_left he)⟩
      · have hb : a ∉ f :: s := fun h => ha (hm.mp h)
        simp only [room, ite_eq_right hb, ite_eq_right ha]
        constructor
        · exact Nat.succ_le_succ ih.1
        · intro h
          exact Nat.succ_lt_succ (ih.2 ((List.mem_cons.mp h).resolve_left he))

/-- The budget is structural. A final independent probe distinguishes both stops. -/
def refineLoop (d : Problem X F V A) : Nat → List F → List F
  | 0, s => s
  | n + 1, s =>
    match advance d s with
    | none => s
    | some f => refineLoop d n (f :: s)

theorem loop_spec (d : Problem X F V A) (n : Nat) (s : List F)
    (bound : room s d.catalog ≤ n) (inside : Within d s) (unique : s.Nodup) :
    Within d (refineLoop d n s) ∧ (refineLoop d n s).Nodup ∧
      (refineLoop d n s).length ≤ s.length + n ∧ advance d (refineLoop d n s) = none := by
  induction n generalizing s with
  | zero =>
    have stop : advance d s = none := by
      cases ha : advance d s with
      | none => rfl
      | some f =>
        have hstep := advance_some d s f ha
        have hdrop := (room_change s d.catalog f hstep.2.1).2 hstep.1
        omega
    exact ⟨inside, unique, Nat.le_refl _, stop⟩
  | succ n ih =>
    cases ha : advance d s with
    | none =>
      have he : refineLoop d n.succ s = s := by simp [refineLoop, ha]
      rw [he]
      exact ⟨inside, unique, by omega, ha⟩
    | some f =>
      have he : refineLoop d n.succ s = refineLoop d n (f :: s) := by
        simp [refineLoop, ha]
      rw [he]
      have hstep := advance_some d s f ha
      have hdrop := (room_change s d.catalog f hstep.2.1).2 hstep.1
      have nextBound : room (f :: s) d.catalog ≤ n := by omega
      have nextInside : Within d (f :: s) := by
        intro g hg
        rcases List.mem_cons.mp hg with e | h
        · subst g
          exact hstep.1
        · exact inside g h
      have nextUnique : (f :: s).Nodup := List.nodup_cons.mpr ⟨hstep.2.1, unique⟩
      obtain ⟨hin, hu, hlen, hs⟩ := ih (f :: s) nextBound nextInside nextUnique
      refine ⟨hin, hu, ?_, hs⟩
      rw [List.length_cons] at hlen
      omega

structure Outcome (X F : Type) where
  chosen : List F
  witness : Option (X × X)

def solve (d : Problem X F V A) : Outcome X F :=
  let s := refineLoop d d.catalog.length []
  ⟨s, probe d s⟩

theorem solve_spec (d : Problem X F V A) :
    Within d (solve d).chosen ∧ (solve d).chosen.Nodup ∧
      (solve d).chosen.length ≤ d.catalog.length ∧ advance d (solve d).chosen = none := by
  have bound : room [] d.catalog ≤ d.catalog.length := by simp [room_empty]
  have inside : Within d [] := by simp [Within]
  simpa [solve] using loop_spec d d.catalog.length [] bound inside (by simp)

theorem success_sound (d : Problem X F V A) (legal : X × X → Prop)
    (cover : Covers d legal) (ok : (solve d).witness = none) :
    Enough d legal (solve d).chosen := by
  have noGaps := (probe_none d (solve d).chosen).mp ok
  have inside := (solve_spec d).1
  intro p hp he
  by_cases ha : d.answer p.1 = d.answer p.2
  · exact ha
  · obtain ⟨q, hq, hd, transfer⟩ := cover p hp ha
    exact False.elim (noGaps q hq ⟨hd, fun f hf => transfer f (inside f hf) (he f hf)⟩)

theorem failure_detail (d : Problem X F V A) (p : X × X)
    (bad : (solve d).witness = some p) :
    p ∈ d.trials ∧ Conflict d (solve d).chosen p ∧ Conflict d d.catalog p := by
  have hp : probe d (solve d).chosen = some p := bad
  have hs := (solve_spec d).2.2.2
  have hsep : separator d p d.catalog = none := by
    simpa only [advance, hp] using hs
  have hc := probe_some d (solve d).chosen p hp
  exact ⟨hc.1, hc.2, hc.2.1, (separator_none d p d.catalog).mp hsep⟩

theorem failure_certificate (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (p : X × X) (bad : (solve d).witness = some p) :
    Certificate d legal p := by
  have hh := failure_detail d p bad
  exact ⟨valid p hh.1, hh.2.2⟩

theorem solve_dichotomy (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (cover : Covers d legal) :
    ((solve d).witness = none ∧ Enough d legal (solve d).chosen) ∨
    (∃ p, (solve d).witness = some p ∧ Certificate d legal p) := by
  cases h : (solve d).witness with
  | none => exact Or.inl ⟨rfl, success_sound d legal cover h⟩
  | some p => exact Or.inr ⟨p, rfl, failure_certificate d legal valid p h⟩

theorem success_iff_identifiable (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (cover : Covers d legal) :
    (solve d).witness = none ↔ Identifiable d legal := by
  constructor
  · intro h
    exact ⟨(solve d).chosen, (solve_spec d).1, success_sound d legal cover h⟩
  · intro hi
    cases h : (solve d).witness with
    | none => rfl
    | some p =>
      exact False.elim (certificate_blocks d legal p (failure_certificate d legal valid p h) hi)

theorem success_iff_catalog (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (cover : Covers d legal) :
    (solve d).witness = none ↔ Enough d legal d.catalog := by
  exact (success_iff_identifiable d legal valid cover).trans (identifiable_iff_catalog d legal)

theorem failure_iff_not_identifiable (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (cover : Covers d legal) :
    (∃ p, (solve d).witness = some p) ↔ ¬ Identifiable d legal := by
  constructor
  · rintro ⟨p, h⟩
    exact certificate_blocks d legal p (failure_certificate d legal valid p h)
  · intro h
    cases hw : (solve d).witness with
    | none =>
      exact False.elim (h ((success_iff_identifiable d legal valid cover).mp hw))
    | some p => exact ⟨p, rfl⟩

theorem failure_iff_certificate (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (cover : Covers d legal) :
    (∃ p, (solve d).witness = some p) ↔ ∃ p, Certificate d legal p := by
  constructor
  · rintro ⟨p, h⟩
    exact ⟨p, failure_certificate d legal valid p h⟩
  · rintro ⟨p, hc⟩
    exact (failure_iff_not_identifiable d legal valid cover).mpr
      (certificate_blocks d legal p hc)

theorem failure_iff_catalog_insufficient (d : Problem X F V A) (legal : X × X → Prop)
    (valid : ValidTrials d legal) (cover : Covers d legal) :
    (∃ p, (solve d).witness = some p) ↔ ¬ Enough d legal d.catalog := by
  exact (failure_iff_not_identifiable d legal valid cover).trans
    (not_congr (identifiable_iff_catalog d legal))

/-- Three feasible points of the four-point Boolean square. -/
abbrev Point := Bool × Bool

def p00 : Point := (false, false)
def p10 : Point := (true, false)
def p11 : Point := (true, true)

def feasible (x : Point) : Prop := x.2 = true → x.1 = true

def legalPair (p : Point × Point) : Prop := feasible p.1 ∧ feasible p.2

def demo (fs : List Bool) (qs : List (Point × Point)) : Problem Point Bool Bool Bool where
  catalog := fs
  trials := qs
  observe := fun f x => if f then x.1 else x.2
  answer := fun x => x.1

def broadFirst := demo [false, true] [(p00, p11), (p00, p10)]
def narrowFirst := demo [false, true] [(p00, p10), (p00, p11)]
def shortCatalog := demo [false] [(p00, p11), (p00, p10)]
def missingTrial := demo [false] [(p00, p11)]

theorem sparse_domain :
    legalPair (p00, p11) ∧ legalPair (p00, p10) ∧ ¬ feasible (false, true) := by
  simp [legalPair, feasible, p00, p10, p11]

theorem demo_valid :
    ValidTrials broadFirst legalPair ∧ ValidTrials narrowFirst legalPair ∧
    ValidTrials shortCatalog legalPair ∧ ValidTrials missingTrial legalPair := by
  simp [ValidTrials, broadFirst, narrowFirst, shortCatalog, missingTrial,
    demo, legalPair, feasible, p00, p10, p11]

/-- Every unequal-answer pair differs in the first bit. The second agrees in 00/10. -/
theorem demo_cover (fs : List Bool) (qs : List (Point × Point))
    (legal : Point × Point → Prop) (hm : (p00, p10) ∈ qs) :
    Covers (demo fs qs) legal := by
  intro p _ hd
  refine ⟨(p00, p10), hm, ?_, ?_⟩
  · change false ≠ true
    decide
  · intro f _ he
    cases f with
    | false => rfl
    | true => exact False.elim (hd he)

theorem demo_covered :
    Covers broadFirst legalPair ∧ Covers narrowFirst legalPair ∧
    Covers shortCatalog legalPair := by
  unfold broadFirst narrowFirst shortCatalog
  exact ⟨demo_cover _ _ _ (by simp), demo_cover _ _ _ (by simp),
    demo_cover _ _ _ (by simp)⟩

theorem order_changes_size :
    (solve broadFirst).chosen = [true, false] ∧ (solve broadFirst).witness = none ∧
    (solve narrowFirst).chosen = [true] ∧ (solve narrowFirst).witness = none := by
  decide

theorem redundant_success :
    (solve broadFirst).witness = none ∧
    ∃ t, Within broadFirst t ∧ Enough broadFirst legalPair t ∧
      (∀ f, f ∈ t → f ∈ (solve broadFirst).chosen) ∧
      t.length < (solve broadFirst).chosen.length := by
  refine ⟨order_changes_size.2.1, [true], ?_, ?_, ?_, ?_⟩
  · simp [Within, broadFirst, demo]
  · intro p _ he
    exact he true (by simp)
  · rw [order_changes_size.1]
    simp
  · rw [order_changes_size.1]
    decide

theorem exhausted_failure :
    (solve shortCatalog).chosen = [false] ∧
    (solve shortCatalog).witness = some (p00, p10) ∧
    Certificate shortCatalog legalPair (p00, p10) ∧
    ¬ Identifiable shortCatalog legalPair := by
  have bad : (solve shortCatalog).witness = some (p00, p10) := by decide
  have hc := failure_certificate shortCatalog legalPair demo_valid.2.2.1 (p00, p10) bad
  exact ⟨by decide, bad, hc, certificate_blocks shortCatalog legalPair (p00, p10) hc⟩

theorem omitted_pair_false_success :
    ValidTrials missingTrial legalPair ∧ (solve missingTrial).witness = none ∧
    Certificate missingTrial legalPair (p00, p10) ∧ ¬ Covers missingTrial legalPair := by
  have ok : (solve missingTrial).witness = none := by decide
  have hc : Certificate missingTrial legalPair (p00, p10) := by
    simp [Certificate, Conflict, Agree, legalPair, feasible, missingTrial, demo, p00, p10]
  refine ⟨demo_valid.2.2.2, ok, hc, ?_⟩
  intro cover
  exact certificate_blocks missingTrial legalPair (p00, p10) hc
    ⟨(solve missingTrial).chosen, (solve_spec missingTrial).1,
      success_sound missingTrial legalPair cover ok⟩

def diagonalPair (p : Point × Point) : Prop :=
  p.1.1 = p.1.2 ∧ p.2.1 = p.2.2

theorem illegal_pair_false_failure :
    Covers shortCatalog diagonalPair ∧ ¬ ValidTrials shortCatalog diagonalPair ∧
    (solve shortCatalog).witness = some (p00, p10) ∧ Identifiable shortCatalog diagonalPair := by
  refine ⟨demo_cover [false] [(p00, p11), (p00, p10)] diagonalPair (by simp),
    ?_, exhausted_failure.2.1, ?_⟩
  · intro hv
    have h := (hv (p00, p10) (by simp [shortCatalog, demo])).2
    change true = false at h
    contradiction
  · apply (identifiable_iff_catalog shortCatalog diagonalPair).mpr
    intro p hp he
    have hs : p.1.2 = p.2.2 := he false (by simp [shortCatalog, demo])
    exact hp.1.trans (hs.trans hp.2.symm)

theorem empty_boundaries :
    (solve (demo [] [])).witness = none ∧
    (solve (demo [] [(p00, p10)])).witness = some (p00, p10) ∧
    (solve (demo [false, false, true] [(p00, p11), (p00, p10)])).chosen =
      [true, false] := by
  decide

end Refine59

#print axioms Refine59.exact_trials
#print axioms Refine59.identifiable_iff_catalog
#print axioms Refine59.certificate_blocks
#print axioms Refine59.scan_some
#print axioms Refine59.scan_none
#print axioms Refine59.separator_none
#print axioms Refine59.separator_some
#print axioms Refine59.conflict_test_true
#print axioms Refine59.probe_some
#print axioms Refine59.probe_none
#print axioms Refine59.advance_some
#print axioms Refine59.room_empty
#print axioms Refine59.room_change
#print axioms Refine59.loop_spec
#print axioms Refine59.solve_spec
#print axioms Refine59.success_sound
#print axioms Refine59.failure_detail
#print axioms Refine59.failure_certificate
#print axioms Refine59.solve_dichotomy
#print axioms Refine59.success_iff_identifiable
#print axioms Refine59.success_iff_catalog
#print axioms Refine59.failure_iff_not_identifiable
#print axioms Refine59.failure_iff_certificate
#print axioms Refine59.failure_iff_catalog_insufficient
#print axioms Refine59.sparse_domain
#print axioms Refine59.demo_valid
#print axioms Refine59.demo_cover
#print axioms Refine59.demo_covered
#print axioms Refine59.order_changes_size
#print axioms Refine59.redundant_success
#print axioms Refine59.exhausted_failure
#print axioms Refine59.omitted_pair_false_success
#print axioms Refine59.illegal_pair_false_failure
#print axioms Refine59.empty_boundaries
