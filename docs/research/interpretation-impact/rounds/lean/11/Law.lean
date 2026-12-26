namespace Law
open CnLaw.Organization CnLaw.Semantics.WillPriority

-- Permuting a list of rivals does not change the result of the actual function.
theorem willPerm (active : FactStatus) (a b : List Rival) (h : a.Perm b) :
    priority active a = priority active b := by
  let rel := fun r : Rival => r.operative.and r.conflicts
  let pass := fun r : Rival =>
    (rel r).not.or (match r.order with
      | none => .undetermined
      | some o => FactStatus.ofBool (o == .gt))
  have orSwap (x y z : FactStatus) : x.or (y.or z) = y.or (x.or z) := by
    cases x <;> cases y <;> cases z <;> decide
  have andSwap (x y z : FactStatus) : x.and (y.and z) = y.and (x.and z) := by
    cases x <;> cases y <;> cases z <;> decide
  have eq :
      a.foldr (fun r rest => (rel r).or rest) .negated =
        b.foldr (fun r rest => (rel r).or rest) .negated ∧
      FactStatus.all (a.map pass) = FactStatus.all (b.map pass) := by
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | cons x _ ih => simp only [List.foldr_cons,List.map_cons,FactStatus.all,ih.1,ih.2]; exact ⟨trivial,trivial⟩
    | swap x y l => exact ⟨orSwap _ _ _,andSwap _ _ _⟩
    | trans _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩
  unfold priority
  dsimp only
  unfold pass at eq
  unfold rel at eq
  rw [eq.1,eq.2]

def win (ord : Option Ordering) :=
  (priority .established [⟨.established,.established,ord⟩]).strictlyLast

theorem oneRival (ord : Option Ordering) :
    win ord = .established ↔ ord = some .gt := by
  cases ord with
  | none => decide
  | some z => cases z <;> decide

theorem unknownOrder : win none = .undetermined ∧ win (some .eq) = .negated := by decide

-- Synthetic change: enforce one rival's notarial status as an overriding bar.
def barred (bar : Bool) (ord : Option Ordering) :=
  if bar then FactStatus.negated else win ord

theorem barDelta (bar : Bool) (ord : Option Ordering) :
    barred bar ord ≠ win ord ↔ bar = true ∧ (ord = some .gt ∨ ord = none) := by
  cases ord with
  | none => cases bar <;> decide
  | some v => cases v <;> cases bar <;> decide

open CnLaw.Semantics.CriminalRecidivism
def dropAge (p : Pair) (e : Execution) (k : Nat) :=
  p.prior.intentional && p.subsequent.intentional &&
    p.imposed != .belowFixed && p.warranted != .belowFixed &&
    (elapsedSinceStart e).any (· ≤ 5 * (k + 1))

theorem ageDelta (p : Pair) (e : Execution) (k : Nat) :
    dropAge p e k ≠ general p e k ↔
      dropAge p e k = true ∧ (p.prior.ageAtOffense < 18 ∨ p.subsequent.ageAtOffense < 18) := by
  have eq : general p e k =
      (decide (18 ≤ p.prior.ageAtOffense) && decide (18 ≤ p.subsequent.ageAtOffense) &&
       dropAge p e k) := by
    simp only [general,adultIntent,dropAge]
    ac_rfl
  rw [eq]
  cases dropAge p e k <;> simp <;> omega

theorem minorPrior (p : Pair) (e : Execution) (k : Nat)
    (h : p.prior.ageAtOffense < 18) : general p e k = false := by
  simp [general,adultIntent,Nat.not_le.mpr h]
theorem outsideSpecial (p : Pair) (e : Execution) (k : Nat) (h : p.prior.listed = none) :
    recidivist p e k = some (general p e k) := by simp [recidivist,special,h]
theorem unresolvedSpecial (p : Pair) (e : Execution) (k : Nat)
    (a : (elapsedSinceStart e).isSome = true) (b : p.prior.listed.isSome = true)
    (c : p.subsequent.listed.isSome = true) (d : adultIntent p = false) :
    recidivist p e k = none := by simp [recidivist,special,a,b,c,d]

open CnLaw.Semantics.LaborArbitrationLimitation
theorem wageInvariant (a b : Calendar) (debt day : Nat) (c d : Option Bool)
    (xs ys : List Event) (h : debt ≤ day) :
    assess a (.wagesWhileEmployed debt) day c xs = some .notLimitedWhileEmployed ∧
    assess a (.wagesWhileEmployed debt) day c xs =
      assess b (.wagesWhileEmployed debt) day d ys := by simp [assess,h]

theorem changedAnchor (a : Calendar) (debt term day : Nat) (c : Option Bool)
    (xs : List Event) (h : debt ≤ term) :
    assess a (.wagesAfterTermination debt term) day c xs =
    assess a (.ordinary term) day c xs := by simp [assess,h]

theorem ordinaryNeverFree (a : Calendar) (k day : Nat) (c : Option Bool) (xs : List Event) :
    assess a (.ordinary k) day c xs ≠ some .notLimitedWhileEmployed := by
  unfold assess timeLimited
  simp only [Option.bind_eq_bind]
  cases newWindow a k with
  | none => simp
  | some w =>
    cases h : xs.foldlM (advance a) w with
    | none => simp [h]
    | some z =>
      cases v : isLate a z day c with
      | none => simp [h,v]
      | some l => cases l <;> simp [h,v]

theorem claimDelta (a b : Calendar) (debt k day : Nat) (c d : Option Bool)
    (xs ys : List Event) (h : debt ≤ day) :
    assess a (.wagesWhileEmployed debt) day c xs ≠ assess b (.ordinary k) day d ys := by
  rw [(wageInvariant a b debt day c d xs ys h).1]
  exact Ne.symm (ordinaryNeverFree _ _ _ _ _)
end Law

#print axioms Law.willPerm
#print axioms Law.oneRival
#print axioms Law.unknownOrder
#print axioms Law.barDelta
#print axioms Law.ageDelta
#print axioms Law.minorPrior
#print axioms Law.outsideSpecial
#print axioms Law.unresolvedSpecial
#print axioms Law.wageInvariant
#print axioms Law.changedAnchor
#print axioms Law.ordinaryNeverFree
#print axioms Law.claimDelta
