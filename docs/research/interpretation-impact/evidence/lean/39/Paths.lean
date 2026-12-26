namespace Paths39
variable {X Y K : Type}
/-- X is the feasible domain, not its Cartesian completion. -/
inductive Linked (e : X → X → Prop) : X → X → Prop where
  | self (x) : Linked e x x
  | move {x y} : e x y → Linked e x y
  | back {x y} : Linked e x y → Linked e y x
  | join {x y z} : Linked e x y → Linked e y z → Linked e x z

theorem along {e : X → X → Prop} (f : X → Y) (ok : ∀ a b, e a b → f a = f b)
    {x y : X} (path : Linked e x y) : f x = f y := by
  induction path with
  | self => rfl
  | move p => exact ok _ _ p
  | back _ h => exact h.symm
  | join _ _ a b => exact a.trans b

/-- Completeness of edge comparisons, uniformly over output functions. -/
theorem criterion (e : X → X → Prop) (key : X → K) :
    (∀ f : X → Prop, (∀ a b, e a b → f a = f b) →
      ∀ a b, key a = key b → f a = f b) ↔
    ∀ a b, key a = key b → Linked e a b := by
  constructor
  · intro test a b eq
    have stable : ∀ x y, e x y → Linked e a x = Linked e a y :=
      fun x y h => propext ⟨fun p => .join p (.move h),fun p => .join p (.back (.move h))⟩
    exact (test _ stable a b eq) ▸ (Linked.self a : Linked e a a)
  · intro all f ok x y eq
    exact along f ok (all x y eq)

theorem exposes (e : X → X → Prop) (f : X → Y) (x y : X)
    (link : Linked e x y) (diff : f x ≠ f y) :
    ∃ a b, e a b ∧ f a ≠ f b := by
  apply Classical.byContradiction
  intro no
  exact diff (along f (fun a b edge => Classical.byContradiction fun ne =>
    no ⟨a,b,edge,ne⟩) link)

/-- Only (false,false) and (true,true) are feasible. -/
def one (a b : Bool) :=
  let x := (a,a)
  let y := (b,b)
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
theorem diagonal :
    (∀ a b, one a b → a = b) ∧ ¬ Linked one false true := by
  have stable : ∀ a b, one a b → a = b := by
    intro a b h
    exact h.elim And.left And.right
  exact ⟨stable,fun h => Bool.false_ne_true (along (fun x => x) stable h)⟩

/-- Direction here is from the source to the dependent. -/
inductive Reach (e : X → X → Prop) (x : X) : X → Prop where
  | start : Reach e x x
  | step {a b} : Reach e x a → e a b → Reach e x b

theorem append {e : X → X → Prop} {x y z : X} (u : Reach e x y)
    (v : Reach e y z) : Reach e x z := by
  induction v with
  | start => exact u
  | step _ edge ih => exact .step ih edge

theorem cut (e : X → X → Prop) (x y : X) :
    ¬ Reach e x y ↔ ∃ keep : X → Prop, keep x ∧ ¬keep y ∧
      ∀ a b, keep a → e a b → keep b := by
  constructor
  · intro no
    exact ⟨Reach e x,.start,no,fun _ _ h edge => .step h edge⟩
  · rintro ⟨k,yes,no,closed⟩ path
    apply no
    clear no
    induction path with
    | start => exact yes
    | step _ edge ih => exact closed _ _ ih edge

/-- Local condition relative to a designated set of roots, even for cyclic graphs. -/
theorem anchored (e g : X → X → Prop) (roots : X → Prop) :
    (∀ x y, roots x → Reach e x y → Reach g x y) ↔
    ∀ x a b, roots x → Reach e x a → e a b → Reach g x b := by
  constructor
  · exact fun h x a b hx u edge => h x b hx (.step u edge)
  · intro h x y hx path
    cases path with
    | start => exact .start
    | step u edge => exact h x _ _ hx u edge

theorem simulate (e g : X → X → Prop) :
    (∀ a b, e a b → Reach g a b) ↔ ∀ a b, Reach e a b → Reach g a b := by
  constructor
  · intro localEdge a b path
    induction path with
    | start => exact .start
    | step _ edge ih => exact append ih (localEdge _ _ edge)
  · exact fun h a b edge => h a b (.step .start edge)

theorem compose (e g : X → X → Prop) (u : X → Y) (v : Y → Y → Prop)
    (cover : ∀ a b, Reach e a b → Reach g a b)
    (step : ∀ a b, g a b → Reach v (u a) (u b)) :
    ∀ a b, Reach e a b → Reach v (u a) (u b) := by
  intro a b path
  have p := cover a b path
  clear path
  induction p with
  | start => exact .start
  | step _ edge ih => exact append ih (step _ _ edge)
end Paths39

#print axioms Paths39.along
#print axioms Paths39.criterion
#print axioms Paths39.exposes
#print axioms Paths39.diagonal
#print axioms Paths39.append
#print axioms Paths39.cut
#print axioms Paths39.anchored
#print axioms Paths39.simulate
#print axioms Paths39.compose
