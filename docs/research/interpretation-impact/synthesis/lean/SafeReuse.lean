namespace U2147
variable {X K Y I : Type}

def Factors (key : X → K) (work : X → Y) : Prop :=
  ∀ x y, key x = key y → work x = work y

-- Independent trusted recomputation. Never derive the expected bytes from the submission.
def Pass (expected submitted : Y) (checks : Y → Prop) : Prop :=
  submitted = expected ∧ checks expected

theorem reopen_iff (key : X → K) (work : X → Y) :
    (∀ x y, key x = key y → ∀ s checks,
      (Pass (work x) s checks ↔ Pass (work y) s checks)) ↔ Factors key work := by
  constructor
  · intro h x y e
    exact ((h x y e (work x) (fun _ => True)).mp ⟨rfl, trivial⟩).1
  · intro h x y e s checks
    rw [h x y e]

-- Only the analysis is shared. Each current payload still faces its own checks.
theorem share (key : X → K) (work : X → Y) (h : Factors key work)
    (base : X) (snap : I → X) (same : ∀ i, key base = key (snap i))
    (report : I → Y) (check : I → Y → Prop) :
    (∀ i, Pass (work base) (report i) (check i)) ↔
    (∀ i, Pass (work (snap i)) (report i) (check i)) := by
  apply forall_congr'
  intro i
  exact (reopen_iff key work).mpr h base (snap i) (same i) _ _

-- Zero independent queries cannot distinguish two possible trusted outputs.
theorem no_self_check (a b : Y) (diff : a ≠ b) :
    ¬ ∃ test : Y → Prop, ∀ e : Y, (e = a ∨ e = b) → ∀ s, (test s ↔ s = e) := by
  rintro ⟨test, ok⟩
  exact diff ((ok b (.inr rfl) a).mp ((ok a (.inl rfl) a).mpr rfl))

-- Every rejected carry is necessary under a fixed eligibility policy.
def Safe (allow : I → Prop) (old new : I → Y) (redo : I → Prop) :=
  ∀ i, ¬ redo i → allow i ∧ old i = new i

def Need (allow : I → Prop) (old new : I → Y) (i : I) :=
  ¬ (allow i ∧ old i = new i)

theorem least (allow : I → Prop) (old new : I → Y) (redo : I → Prop) :
    Safe allow old new redo ↔ ∀ i, Need allow old new i → redo i := by
  classical
  constructor
  · intro h i bad
    exact Classical.byContradiction fun skip => bad (h i skip)
  · intro h i skip
    exact Classical.byContradiction fun bad => skip (h i bad)

theorem incremental (old new : I → Y) (allow : I → Prop)
    (unchanged : I → Prop) (cert : ∀ i, unchanged i → old i = new i) :
    Safe allow old new (fun i => ¬ (allow i ∧ unchanged i)) := by
  classical
  intro i skip
  have p := Classical.byContradiction skip
  exact ⟨p.1, cert i p.2⟩

theorem lost_basis : ¬ Factors (fun p : Bool × Bool => p.1) (fun p => p.2) := by
  intro h
  have e : false = true := h (false, false) (false, true) rfl
  cases e

theorem withdrawn : ¬ Safe (fun _ : Unit => False) (fun _ => true)
    (fun _ => true) (fun _ => False) := by
  intro h
  exact (h () id).1

theorem reject_changed_bundle (a : Y) :
    Pass a a (fun _ => True) ∧ ¬ Pass a a (fun _ => False) :=
  ⟨⟨rfl, trivial⟩, fun h => h.2⟩

end U2147
#print axioms U2147.reopen_iff
#print axioms U2147.share
#print axioms U2147.no_self_check
#print axioms U2147.least
#print axioms U2147.incremental
#print axioms U2147.lost_basis
#print axioms U2147.withdrawn
#print axioms U2147.reject_changed_bundle
