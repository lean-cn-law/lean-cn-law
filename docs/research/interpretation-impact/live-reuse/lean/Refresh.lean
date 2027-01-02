import Boundary

namespace Live29
open Loop FiniteLoop
variable {N W V : Type}

def testRow (r : Rules N) (v : N → Bool) (i : N) : Bool :=
  (r i).any (fun ds => ds.all v)

theorem rowOK (r : Rules N) (v : N → Bool) (x : Region N)
    (inv : ∀ i, v i = true ↔ x i) (i : N) :
    testRow r v i = true ↔ step r x i := by
  simp [testRow,step,List.any_eq_true,List.all_eq_true,inv]

def recalc (r : Rules N) : Nat → N → Bool
  | 0 => fun _ => false
  | k+1 => testRow r (recalc r k)

theorem recalc_step (r : Rules N) (k : Nat) (i : N) :
    recalc r k i = true ↔ stage (step r) k i := by
  induction k generalizing i with
  | zero => simp [recalc,stage]
  | succ k ih => exact rowOK r _ _ ih i

theorem recalcOK (r : Rules N) (all : List N) (cover : ∀ i, i ∈ all) (i : N) :
    recalc r all.length i = true ↔ grounded r i :=
  (recalc_step r _ _).trans (atBound _ (grow r) all cover i)

def change (r : Rules N) (hot : N → Bool) (on : Bool) : Rules N :=
  fun i => if hot i then (if on then [[]] else []) else r i

def fenceAt (all : List N) (r : Rules N) (hot old : N → Bool) (i : N) :=
  if old i then recalc (change r hot false) all.length i
  else !recalc (change r hot true) all.length i

theorem change_eq (r : Rules N) (hot : N → Bool) (b : Bool) :
    change r hot b = force r (fun i => hot i = true) b := by
  funext i
  cases h : hot i <;> simp [change,force,h]

theorem fenceAt_iff (all : List N) (cover : ∀ i, i ∈ all) (r : Rules N)
    (hot old : N → Bool) (i : N) :
    fenceAt all r hot old i = true ↔
      Stable r (fun j => hot j = true) (fun j => old j = true) i := by
  rw [twoTests]
  cases h : old i <;> simp [fenceAt,h,change_eq,← Bool.not_eq_true,recalcOK _ all cover]

variable [DecidableEq N]

-- Check a cheap sufficient certificate instead of recomputing both extremal worlds.
def check (all dirty : List N) (r : Rules N) (old : N → Bool) (rank : N → Nat) :=
  all.all fun i => decide (i ∈ dirty) ||
    if old i then
      (r i).any fun ds => ds.all fun j =>
        decide (j ∉ dirty) && old j && decide (rank j < rank i)
    else
      (r i).all fun ds => ds.any fun j => decide (j ∉ dirty) && !old j

theorem checkOK {all dirty : List N} (cover : ∀ i, i ∈ all)
    {r : Rules N} {old : N → Bool} {rank : N → Nat}
    (ok : check all dirty r old rank = true) :
    Fence r (fun i => i ∈ dirty) (fun i => old i = true) rank := by
  intro i out
  have v := List.all_eq_true.mp ok i (cover i)
  cases h : old i <;>
    simp [out,h,List.any_eq_true,List.all_eq_true,and_assoc] at v ⊢ <;> exact v

-- Replace all flags inside the changed zone by bottom before iterating.
-- Outside values are fixed, including in the initial round.
def update (dirty : List N) (r : Rules N) (old : N → Bool) : Nat → N → Bool
  | 0 => fun i => if i ∈ dirty then false else old i
  | k+1 => fun i => if i ∈ dirty then testRow r (update dirty r old k) i else old i

theorem rounds (dirty : List N) (r : Rules N) (old : N → Bool) (k : Nat) (i : N) :
    update dirty r old k i = true ↔
      Restart.fill (fun j => j ∈ dirty) (fun j => old j = true)
        (stage (Restart.block (fun j => j ∈ dirty) (fun j => old j = true) (step r)) k) i := by
  induction k generalizing i with
  | zero =>
    by_cases h : i ∈ dirty <;> simp [update,Restart.fill,h,stage]
  | succ k ih =>
    by_cases h : i ∈ dirty
    · simp only [update,ite_eq_left h,Restart.fill,dite_eq_left h,stage,Restart.block]
      exact rowOK r _ _ ih i
    · simp [update,h,Restart.fill]

theorem deltaOK (dirty : List N) (r : Rules N) (old : N → Bool)
    (outside : ∀ i, i ∉ dirty → (old i = true ↔ grounded r i)) (i : N) :
    update dirty r old dirty.length i = true ↔ grounded r i := by
  have h := Restart.localBound (fun j => j ∈ dirty) (fun j => old j = true) (step r)
    (grow r) outside dirty.attach (fun x => List.mem_attach _ _) i
  rw [List.length_attach] at h
  exact (rounds dirty r old _ i).trans h

def decideFlags (all dirty : List N) (r : Rules N) (old : N → Bool)
    (rank : N → Nat) : N → Bool :=
  if check all dirty r old rank then update dirty r old dirty.length else recalc r all.length

theorem fullAgreement (all dirty : List N) (cover : ∀ i, i ∈ all) (r : Rules N)
    (old : N → Bool) (rank : N → Nat) (i : N) :
    decideFlags all dirty r old rank i = true ↔ grounded r i := by
  unfold decideFlags
  split
  next h =>
    exact deltaOK _ _ _ (fun j hj => byFence (checkOK cover h) j hj r (fun _ _ => rfl)) i
  next => exact recalcOK r all cover i

-- Semantic authorization is independent from recomputing the certificate bits.
-- Unknown domain/permission is modeled by withholding the corresponding premise.
def reopen (all dirty : List N) (r : Rules N) (old : N → Bool)
    (rank : N → Nat) (p : N → Bool) (i : N) :=
  !(p i && decideFlags all dirty r old rank i)

theorem closeLoop (all dirty : List N) (cover : ∀ i, i ∈ all)
    {r : Rules N} {t : Safe46.Ticket W N V} {D : Region W}
    (ok : Checked r t D) (live : Safe46.Live D) (old p : N → Bool)
    (rank : N → Nat) (v : ∀ i, p i = true → t.valid i) :
    Safe46.Correct t D (fun i => reopen all dirty r old rank p i = true) := by
  have eq : (fun i => reopen all dirty r old rank p i = true) =
      fun i => ¬ keep r (fun j => p j = true) i := by
    funext i
    apply propext
    have same := fullAgreement all dirty cover r old rank i
    unfold reopen keep
    change (!(p i && decideFlags all dirty r old rank i)) = true ↔ ¬ (p i = true ∧ grounded r i)
    rw [← same]
    cases p i <;> cases decideFlags all dirty r old rank i <;> decide
  rw [eq]
  exact release ok live _ v

end Live29
