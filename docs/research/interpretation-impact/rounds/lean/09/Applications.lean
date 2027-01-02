namespace Amount
open CnLaw.Semantics.FoodSafetyTenfold
-- Conditional on the legal trigger. The function does not infer a seller's knowledge.
def payment (p : Nat) := max (10*p) minPunitiveFloorFen
theorem link (c : FoodSafetyCase) (p : Nat) (h : punitiveTriggered c = true)
    (b : c.basis = .tenfoldPrice) (amt : c.priceFen = some p) :
    increasedCompensationFen c = some (payment p) := by
  simp [increasedCompensationFen,rawPunitiveFen,h,b,amt,payment]
theorem equal (a b : Nat) :
    payment a = payment b ↔ a = b ∨ (a ≤ 10000 ∧ b ≤ 10000) := by
  unfold payment minPunitiveFloorFen
  omega
theorem envelope (l h : Nat) (valid : l ≤ h) :
    Bracket.certain payment (fun p => l ≤ p ∧ p ≤ h) (payment l) ↔
      l = h ∨ h ≤ 10000 := by
  constructor
  · intro c
    have e := (equal h l).mp (c.2 h ⟨valid,Nat.le_refl _⟩)
    omega
  · intro e
    refine ⟨⟨l,Nat.le_refl _,valid⟩,?_⟩
    intro p hp
    apply (equal p l).mpr
    omega
theorem noReuseOfBasis :
    payment 400 = payment 10000 ∧ payment 400 ≠ payment 10001 ∧
    payment (516*100) ≠ payment (4176*100) := by decide
open CnLaw.Semantics.FoodSplitQuantity
theorem cannotPool (f : Facts) (unequal : f.sameBuyerProducerFoodPrice = false) :
    inScope f = false := by simp [inScope,unequal]
theorem prices : 51600 * 40 ≠ 63600 * 30 := by decide
end Amount

namespace Terms
open CnLaw.Semantics.CriminalLaw
def contains (a : SentenceRange) (m : Nat) : Prop := a.lowerMonths ≤ m ∧ m ≤ a.upperMonths
def upperOf (n : Nat) := min n (art69CapMonths n)
theorem longest (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 180) :
    xs.foldr Nat.max 0 ≤ 180 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h x (by simp),ih (fun t ht => h t (by simp [ht]))⟩

theorem sufficientStatistic (xs : List Nat) (a : SentenceRange)
    (ok : art69FixedTermRange xs = some a) :
    a.lowerMonths ≤ 180 ∧ a.upperMonths = upperOf xs.sum := by
  unfold art69FixedTermRange at ok
  split at ok
  · rename_i h
    have all := h.2
    simp only [List.all_eq_true,ordinaryFixedTerm,decide_eq_true_eq] at all
    cases ok
    exact ⟨longest xs (fun x hx => (all x hx).2),rfl⟩
  · contradiction

theorem capTest (xs : List Nat) (a : SentenceRange)
    (ok : art69FixedTermRange xs = some a) : contains a 300 ↔ 420 ≤ xs.sum := by
  obtain ⟨lower,upper⟩ := sufficientStatistic _ _ ok
  unfold contains
  rw [upper]
  unfold upperOf art69CapMonths
  split <;> omega

theorem constantCap (l h : Nat) (valid : l ≤ h) :
    Bracket.certain upperOf (fun n => l ≤ n ∧ n ≤ h) (upperOf l) ↔
      l = h ∨ (240 ≤ l ∧ h < 420) ∨ 420 ≤ l := by
  constructor
  · intro c
    have e := c.2 h ⟨valid,Nat.le_refl _⟩
    unfold upperOf art69CapMonths at e
    split at e <;> split at e <;> omega
  · intro cond
    refine ⟨⟨l,Nat.le_refl _,valid⟩,?_⟩
    intro n hn
    unfold upperOf art69CapMonths
    split <;> split <;> omega

theorem totalNotEnough :
    [144,84].sum = [168,60].sum ∧
    art69FixedTermRange [144,84] = some ⟨144,228⟩ ∧
    art69FixedTermRange [168,60] = some ⟨168,228⟩ ∧
    contains ⟨144,228⟩ 150 ∧ ¬contains ⟨168,228⟩ 150 := by unfold contains; decide

-- Synthetic completions; no per-offence term in C4 was inferred from the judgment.
theorem sevenUnknown :
    art69FixedTermRange [60,60,60,60,60,60,59] = some ⟨60,240⟩ ∧
    art69FixedTermRange [60,60,60,60,60,60,60] = some ⟨60,300⟩ := by decide
end Terms

namespace Window
open CnLaw.Semantics.WorkInjuryFortyEightHours
-- Zero for the coordinate system is the recorded discovery, not a medical finding.
def eval (anchor death : Nat) : Bool :=
  deemedSuddenIllness .suddenIllness ⟨true,true,some (death-anchor)⟩
def diff (x : Nat) := eval x 2320 != eval x 3288
def band (l h x : Nat) : Prop := l ≤ x ∧ x ≤ h

theorem criterion (x : Nat) (ok : x ≤ 2320) :
    eval x 2320 = true ∧ (eval x 3288 = true ↔ 408 ≤ x) ∧
    (diff x = true ↔ x < 408) := by
  have yes : eval x 2320 = true := by
    simp [eval,deemedSuddenIllness,withinFortyEightHours,fortyEightHoursMinutes]; omega
  refine ⟨yes,?_,?_⟩
  · simp [eval,deemedSuddenIllness,withinFortyEightHours,fortyEightHoursMinutes]; omega
  · unfold diff
    rw [yes]
    simp [eval,deemedSuddenIllness,withinFortyEightHours,fortyEightHoursMinutes]
    omega

theorem exactBands (l h : Nat) (ok : l ≤ h) (clock : h ≤ 2320) :
    (Bracket.seen diff (band l h) true ↔ l < 408) ∧
    (Bracket.seen diff (band l h) false ↔ 408 ≤ h) := by
  constructor
  · constructor
    · rintro ⟨x,⟨a,b⟩,v⟩
      have k := (criterion _ (by omega : x ≤ 2320)).2.2.mp v
      omega
    · exact fun a => ⟨l,⟨Nat.le_refl _,ok⟩,(criterion l (by omega)).2.2.mpr a⟩
  · constructor
    · rintro ⟨x,⟨a,b⟩,v⟩
      have k := (criterion x (by omega)).2.2
      rw [v] at k
      have n : ¬ x < 408 := fun u => Bool.false_ne_true (k.mpr u)
      omega
    · intro a
      refine ⟨h,⟨ok,Nat.le_refl _⟩,?_⟩
      cases v : diff h with
      | false => rfl
      | true => have c := (criterion h clock).2.2.mp v; omega

theorem endsEnough (l h : Nat) (ok : l ≤ h) (clock : h ≤ 2320) :
    Bracket.sub (fun x => x = l ∨ x = h) (band l h) ∧
    Bracket.exact diff (fun x => x = l ∨ x = h) (band l h) := by
  constructor
  · rintro x (rfl|rfl) <;> unfold band <;> omega
  intro b v
  obtain ⟨x,hx,e⟩ := v
  unfold band at hx
  have a := (criterion x (by omega)).2.2
  cases b with
  | true =>
    have k := a.mp e
    exact ⟨l,.inl rfl,(criterion l (by omega)).2.2.mpr (by omega)⟩
  | false =>
    refine ⟨h,.inr rfl,?_⟩
    cases d : diff h with
    | false => rfl
    | true =>
      have k := (criterion h clock).2.2.mp d
      exact False.elim (Bool.false_ne_true (e.symm.trans (a.mpr (by omega))))

theorem differentAnchors :
    diff 407 = true ∧ diff 408 = false ∧
    eval 0 2320 = true ∧ eval 0 3288 = false := by decide
theorem commute (p : CommutePattern) (f : Bool) :
    recognizedCommuteAccident .commuteAccident ⟨p,true,true,true,f⟩ = f := by
  cases p <;> rfl
theorem reasonMissing :
    Bracket.seen (fun f => recognizedCommuteAccident .commuteAccident
      ⟨.homeDormitory,true,true,true,f⟩) (fun _ => True) true ∧
    Bracket.seen (fun f => recognizedCommuteAccident .commuteAccident
      ⟨.homeDormitory,true,true,true,f⟩) (fun _ => True) false :=
  ⟨⟨true,trivial,rfl⟩,⟨false,trivial,rfl⟩⟩
end Window

#print axioms Amount.link
#print axioms Amount.equal
#print axioms Amount.envelope
#print axioms Amount.noReuseOfBasis
#print axioms Amount.cannotPool
#print axioms Amount.prices
#print axioms Terms.longest
#print axioms Terms.sufficientStatistic
#print axioms Terms.capTest
#print axioms Terms.constantCap
#print axioms Terms.totalNotEnough
#print axioms Terms.sevenUnknown
#print axioms Window.criterion
#print axioms Window.exactBands
#print axioms Window.endsEnough
#print axioms Window.differentAnchors
#print axioms Window.commute
#print axioms Window.reasonMissing
