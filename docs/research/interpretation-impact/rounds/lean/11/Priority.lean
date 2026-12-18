import Init
namespace Priority
variable {X Y Z : Type}
abbrev Block (X Y : Type) := X → Option Y

-- none means no applicable rule; some v can carry an explicit unresolved status.
def choose (a b : Option Y) : Option Y :=
  match a with
  | none => b
  | some v => some v

def run : List (Block X Y) → X → Option Y
  | [], _ => none
  | a::as, x => choose (a x) (run as x)

theorem append (a b : List (Block X Y)) (x : X) :
    run (a ++ b) x = choose (run a x) (run b x) := by
  induction a with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append,run,ih]
    cases f x <;> rfl

def view (p : Y → Z) (pre mid tail : List (Block X Y)) (x : X) :=
  (run (pre ++ (mid ++ tail)) x).map p

theorem edit (p : Y → Z) (pre a b tail : List (Block X Y)) (x : X) :
    view p pre a tail x = view p pre b tail x ↔
      (run pre x = none →
       (choose (run a x) (run tail x)).map p = (choose (run b x) (run tail x)).map p) := by
  unfold view
  rw [append,append,append,append]
  cases run pre x <;> simp [choose]

-- Exact conflict footprint of exchanging two ordered blocks.
theorem swap (p : Y → Z) (pre a b tail : List (Block X Y)) (x : X) :
    view p pre (a ++ b) tail x ≠ view p pre (b ++ a) tail x ↔
      run pre x = none ∧ ∃ u v, run a x = some u ∧ run b x = some v ∧ p u ≠ p v := by
  rw [Ne,edit,append,append]
  cases run pre x <;> cases run a x <;> cases run b x <;> simp [choose]

theorem safeSwap (p : Y → Z) (pre a b tail : List (Block X Y)) (r : X → Prop) :
    (∀ x, r x → view p pre (a ++ b) tail x = view p pre (b ++ a) tail x) ↔
    ¬ ∃ x, r x ∧ run pre x = none ∧
      ∃ u v, run a x = some u ∧ run b x = some v ∧ p u ≠ p v := by
  constructor
  · rintro ok ⟨x,h,w⟩
    exact (swap p pre a b tail x).mpr w (ok x h)
  · intro no x hx
    apply Classical.byContradiction
    intro diff
    exact no ⟨x,hx,(swap p pre a b tail x).mp diff⟩

-- Arbitrary reorderings. No new rule names or change to a rule body.
def hit (rs : List (Block X Y)) (x : X) (v : Y) :=
  ∃ f ∈ rs, f x = some v

theorem winner (rs : List (Block X Y)) (x : X) (v : Y)
    (h : run rs x = some v) : hit rs x v := by
  induction rs with
  | nil => cases h
  | cons f fs ih =>
    simp only [run] at h
    cases e : f x with
    | none =>
      rw [e] at h
      obtain ⟨g,m,hg⟩ := ih h
      exact ⟨g,List.mem_cons_of_mem _ m,hg⟩
    | some z =>
      rw [e] at h
      exact ⟨f,by simp,e.trans h⟩

theorem miss (rs : List (Block X Y)) (x : X) :
    run rs x = none ↔ ∀ f ∈ rs, f x = none := by
  induction rs with
  | nil => simp [run]
  | cons f fs ih =>
    cases h : f x <;> simp [run,choose,h,ih]

theorem front (f : Block X Y) (l r : List (Block X Y)) :
    (f::(l++r)).Perm (l++f::r) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons g gs ih => exact (List.Perm.swap _ _ _).trans (List.Perm.cons g ih)

theorem promote (rs : List (Block X Y)) (x : X) (v : Y) (h : hit rs x v) :
    ∃ qs : List (Block X Y), qs.Perm rs ∧ run qs x = some v := by
  obtain ⟨f,m,hf⟩ := h
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  rw [eq]
  exact ⟨f::(l++r),front f l r,by simp [run,hf,choose]⟩

theorem constPerm (rs : List (Block X Y)) (x : X) (p : Y → Z)
    (pre tail : List (Block X Y)) :
    (∀ qs : List (Block X Y), qs.Perm rs → view p pre qs tail x = view p pre rs tail x) ↔
    (run pre x = none → ∀ u v, hit rs x u → hit rs x v → p u = p v) := by
  constructor
  · intro all empty u v a b
    obtain ⟨us,eu,ru⟩ := promote rs x u a
    obtain ⟨vs,ev,rv⟩ := promote rs x v b
    have e := (all us eu).trans (all vs ev).symm
    have hh := (edit p pre us vs tail x).mp e empty
    simpa [choose,ru,rv] using hh
  · intro h qs perm
    apply (edit p pre qs rs tail x).mpr
    intro reach
    have m : run qs x = none ↔ run rs x = none := by
      rw [miss,miss]
      exact ⟨fun h f m => h f (perm.mem_iff.mpr m),fun h f m => h f (perm.mem_iff.mp m)⟩
    cases e : run qs x with
    | none => rw [m.mp e]
    | some u =>
      cases b : run rs x with
      | none => have contra := (m.mpr b).symm.trans e; contradiction
      | some v =>
        obtain ⟨f,hf,ef⟩ := winner qs x u e
        have k := h reach u v ⟨f,perm.mem_iff.mp hf,ef⟩ (winner rs x v b)
        simp [choose,k]

theorem transport (p : Y → Z) (q : Z → X) (u v : Option Y)
    (h : u.map p = v.map p) : u.map (q ∘ p) = v.map (q ∘ p) := by
  rw [← Option.map_map,← Option.map_map,h]

end Priority

#print axioms Priority.append
#print axioms Priority.edit
#print axioms Priority.swap
#print axioms Priority.safeSwap
#print axioms Priority.winner
#print axioms Priority.miss
#print axioms Priority.front
#print axioms Priority.promote
#print axioms Priority.constPerm
#print axioms Priority.transport
