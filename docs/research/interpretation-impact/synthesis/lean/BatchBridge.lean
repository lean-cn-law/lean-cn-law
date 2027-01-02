import Preplan

namespace S3Port
open S3Ask S3Batch S2Route RuleGauge.Contest

def batchFor (x : Input) (v : Status) (c q : List Nat) :=
  ∀ a b, agree v a c → agree v b c → agree a b q → run x a = run x b

def isActive (x : Input) : Bool :=
  !x.file.withdrawalWritten && !rejectGround x.file && decide (x.file.findings = some true) &&
    decide (x.matter = .procedure ∨ x.matter = .result) &&
    decide (x.stage = .named ∨ x.stage = .signed) && decide (x.impact ≠ .none)

theorem isActive_iff (x : Input) : isActive x = true ↔ active x := by
  simp [isActive,active,clearFor,and_assoc]

def advance (x : Input) (v : Status) (c : List Nat) :=
  if isActive x then extraPlan (fromAlt x.roster) v c else []

theorem translate (x : Input) (v : Status) (c q : List Nat)
    (pos : 0 < x.roster.threshold) (openPort : active x) :
    batchFor x v c q ↔ uniform (fromAlt x.roster) v c q := by
  obtain ⟨e,s,p,i⟩ := openPort
  unfold batchFor uniform run
  exact forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => complaint _ _ _ _ _ _ pos e s p i a b

theorem batch_minimum (x : Input) (v : Status) (c : List Nat) (pos : 0 < x.roster.threshold) :
    batchFor x v c (advance x v c) ∧
    ∀ q, batchFor x v c q → advance x v c ⊆ q ∧ (advance x v c).length ≤ q.length := by
  unfold advance
  split
  next on =>
    have h := (isActive_iff x).mp on
    have result := remaining_batch (fromAlt x.roster) v c (roster_unique _)
    exact ⟨(translate x v c _ pos h).mpr result.1,
      fun q ok => result.2 q ((translate x v c q pos h).mp ok)⟩
  next off =>
    have idle := mt (isActive_iff x).mpr off
    exact ⟨fun a b _ _ _ => inactive x idle a b,fun _ _ => ⟨List.nil_subset _,Nat.zero_le _⟩⟩

theorem cannot_drop (x : Input) (v : Status) (c q : List Nat) (pos : 0 < x.roster.threshold)
    (i : Nat) (req : i ∈ advance x v c) (skip : i ∉ q) : ¬ batchFor x v c q :=
  fun h => skip (((batch_minimum x v c pos).2 q h).1 req)

theorem local_below_batch (x : Input) (v : Status) (c : List Nat) (pos : 0 < x.roster.threshold) :
    budget x v c ≤ (advance x v c).length := by
  apply (minimum x v c pos).2
  intro u h
  have hc : agree v u c := fun _ hit => h _ (List.mem_append.mpr (.inl hit))
  have rest : agree v u (advance x v c) := fun _ hit => h _ (List.mem_append.mpr (.inr hit))
  exact ((batch_minimum x v c pos).1 v u (fun _ _ => rfl) hc rest).symm

-- The returned list is determined without reading an unqueried bit.
theorem visible (x : Input) (v u : Status) (c : List Nat) (eq : agree v u c) :
    advance x u c = advance x v c := by
  let p := fromAlt x.roster
  have same : ∀ i ∈ knownList p c, u i = v i :=
    fun i m => eq i (of_decide_eq_true (List.mem_filter.mp m).2)
  have credit_eq : credit p u c = credit p v c := by
    unfold credit
    rw [List.filter_congr same]
  have ticket_eq : ticket p u c = ticket p v c := by
    unfold ticket
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [same i hi]
  have res : residual p u c = residual p v c := by
    simp only [residual,credit_eq,ticket_eq]
  have out : extraPlan p u c = extraPlan p v c := by
    simp only [extraPlan,res,credit_eq,ticket_eq]
  unfold advance
  rw [out]

def bench : Input := ⟨{findings := some true},.result,.named,.possible,
  ⟨[1,2,3,4],3,1,[1,2],[]⟩,false⟩

theorem separation :
    let yes : Status := fun _ => true
    let no : Status := fun i => !(i == 2)
    advance bench yes [] = [1,2,3,4] ∧ budget bench yes [] = 3 ∧
    budget bench no [] = 1 ∧ advance bench no [] = [1,2,3,4] ∧
    advance bench yes [1,3,4] = [2] ∧ budget bench yes [1,3,4] = 1 ∧
    advance bench yes [1,2,3] = [] ∧ budget bench yes [1,2,3] = 0 ∧
    advance bench no [2] = [] ∧ budget bench no [2] = 0 := by decide

end S3Port
