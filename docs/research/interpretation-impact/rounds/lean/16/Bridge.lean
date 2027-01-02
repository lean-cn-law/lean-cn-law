namespace End16
open Text16 Bracket
variable {A X Y : Type}
theorem mustClose (f : X → Y) (lo hi : Nat → X → Prop)
    (mono : shrinking lo hi) (fuel : Nat → Nat)
    (advance : ∀ n, ¬ Bracket.exact f (lo n) (hi n) → fuel (n+1) < fuel n) :
    ∀ n, fuel 0 ≤ n → Bracket.exact f (lo n) (hi n) := by
  have cap (n : Nat) (bad : ¬ Bracket.exact f (lo n) (hi n)) : n + fuel n ≤ fuel 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      have u := mono n (n+1) (by omega)
      have prev : ¬ Bracket.exact f (lo n) (hi n) :=
        fun h => bad (Bracket.refine f h u.1 u.2)
      have t := ih prev
      have d := advance n prev
      omega
  intro n hn
  apply Classical.byContradiction
  intro bad
  have h := cap n bad
  have k := advance n bad
  omega

theorem atLimit (ds : List (Option Bool)) (ok : List Bool → Bool) (law : List Bool → Prop)
    (h : ∀ x, Fits ds x → (ok x = true ↔ law x))
    (s : List Bool → A → Prop) (b : List Bool → A → Bool) (rule : Y → Phrase A)
    (atoms : ∀ x, Fits ds x → law x → ∀ a, b x a = true ↔ s x a)
    (lo hi : Nat → Y → Prop)
    (bounds : ∀ n, between (lo n) (hi n) (fun y => (candidates ds ok).any (fun x => accept (b x) (rule y)) = true))
    (mono : shrinking lo hi) (fuel : Nat → Nat)
    (advance : ∀ n, ¬ Bracket.exact id (lo n) (hi n) → fuel (n+1) < fuel n)
    (n : Nat) (enough : fuel 0 ≤ n) (y : Y) :
    (lo n y ↔ ∃ x, Fits ds x ∧ law x ∧ means (s x) (rule y)) ∧
    (hi n y ↔ ∃ x, Fits ds x ∧ law x ∧ means (s x) (rule y)) := by
  let mid := fun y => (candidates ds ok).any (fun x => accept (b x) (rule y)) = true
  have lift (z : Y → Prop) : seen id z y ↔ z y := by simp [seen]
  have left : lo n y ↔ mid y := (lift _).symm.trans
    ((Limit16.finiteProgress id lo hi mid bounds mono fuel advance n enough y).trans (lift _))
  have tight := mustClose id lo hi mono fuel advance n enough
  have eq := executable ds ok law h s b rule atoms y
  have right : hi n y ↔ mid y :=
    ⟨fun a => left.mp ((lift _).mp (tight y ((lift _).mpr a))), fun a => (bounds n).2 y a⟩
  exact ⟨left.trans eq,right.trans eq⟩

-- A pilot that accepts every old output is insufficient for a new family.
theorem projectedCoverage (feasible : X → Prop) (given : X → Prop)
    (f : X → Y) (ok : sub given feasible) :
    (∀ y, seen f given y ↔ seen f feasible y) ↔
      ∀ x, feasible x → ∃ z, given z ∧ f z = f x := by
  constructor
  · exact fun h x hx => (h (f x)).mpr ⟨x,hx,rfl⟩
  · intro h y
    refine ⟨imageMono ok f y,?_⟩
    rintro ⟨x,hx,rfl⟩
    exact h x hx

theorem separatingCoverage (feasible given : X → Prop) (f : X → Y)
    (ok : sub given feasible)
    (sep : ∀ x z, feasible x → feasible z → f x = f z → x = z)
    (equal : ∀ y, seen f given y ↔ seen f feasible y) :
    ∀ x, feasible x → given x := by
  intro x hx
  obtain ⟨z,hz,eq⟩ := (projectedCoverage _ _ _ ok).mp equal x hx
  exact sep z x (ok z hz) hx eq ▸ hz
end End16

#print axioms End16.mustClose
#print axioms End16.atLimit
#print axioms End16.projectedCoverage
#print axioms End16.separatingCoverage
