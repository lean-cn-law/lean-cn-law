namespace Bounds
variable {X Y : Type}
-- inner and outer approximations of the same graph of legal answers
def possible (d : X → Prop) (g : X → Y → Prop) (y : Y) := ∃ x, d x ∧ g x y

theorem transfer {lo d hi : X → Prop} {a f b : X → Y → Prop}
    (inner : ∀ x, lo x → d x) (outer : ∀ x, d x → hi x)
    (under : ∀ x y, lo x → a x y → f x y)
    (over : ∀ x y, d x → f x y → b x y) (y : Y) :
    (possible lo a y → possible d f y) ∧ (possible d f y → possible hi b y) := by
  constructor
  · rintro ⟨x,l,h⟩
    exact ⟨x,inner x l,under x y l h⟩
  · rintro ⟨x,l,h⟩
    exact ⟨x,outer x l,over x y l h⟩

theorem exactSet {l t u : Y → Prop} (lo : ∀ y, l y → t y) (hi : ∀ y, t y → u y)
    (closed : ∀ y, u y → l y) : ∀ y, t y ↔ l y :=
  fun y => ⟨fun h => closed y (hi y h),lo y⟩

theorem nonempty {d : X → Prop} {g : X → Y → Prop} (total : ∀ x, d x → ∃ y, g x y) :
    (∃ x, d x) ↔ ∃ y, possible d g y := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,r⟩ := total x h
    exact ⟨y,x,h,r⟩
  · rintro ⟨_,x,h,_⟩
    exact ⟨x,h⟩

-- Cardinal search space need not be finite. Any finite decision tree
-- can be certified by reachable leaves and retained uncertain branches.
def lower : Rule.Expr Y → (Rule.Test → Option Bool) → List Y
  | .out ys, _ => ys
  | .combine a b, k => lower a k ++ lower b k
  | .prefer t a b, k => match k t with
    | some true => lower a k
    | some false => lower b k
    | none => []
def upper : Rule.Expr Y → (Rule.Test → Option Bool) → List Y
  | .out ys, _ => ys
  | .combine a b, k => upper a k ++ upper b k
  | .prefer t a b, k => match k t with
    | some true => upper a k
    | some false => upper b k
    | none => upper a k ++ upper b k

def valid (k : Rule.Test → Option Bool) (x : Nat) :=
  ∀ t b, k t = some b → t.run x = b
theorem sandwich (p : Rule.Expr Y) (k : Rule.Test → Option Bool) (x : Nat)
    (ok : valid k x) (y : Y) :
    (y ∈ lower p k → y ∈ p.run x) ∧ (y ∈ p.run x → y ∈ upper p k) := by
  induction p with
  | out => exact ⟨id,id⟩
  | combine a b ha hb =>
    simp only [Rule.Expr.run,lower,upper,List.mem_append]
    exact ⟨Or.imp ha.1 hb.1,Or.imp ha.2 hb.2⟩
  | prefer t a b ha hb =>
    cases h : k t with
    | none =>
      simp only [Rule.Expr.run,lower,upper,h,List.mem_append]
      split
      · exact ⟨by simp,fun m => Or.inl (ha.2 m)⟩
      · exact ⟨by simp,fun m => Or.inr (hb.2 m)⟩
    | some v =>
      have e := ok _ _ h
      cases v
      · simpa only [Rule.Expr.run,lower,upper,h,e,Bool.false_eq_true,ite_false] using hb
      · simpa only [Rule.Expr.run,lower,upper,h,e,ite_true] using ha

theorem exactAt (p : Rule.Expr Y) (x : Nat) :
    lower p (fun t => some (t.run x)) = p.run x ∧
    upper p (fun t => some (t.run x)) = p.run x := by
  induction p with
  | out => exact ⟨rfl,rfl⟩
  | combine a b ha hb => simp [lower,upper,Rule.Expr.run,ha,hb]
  | prefer t a b ha hb =>
    cases h : t.run x <;> simp [lower,upper,Rule.Expr.run,h,ha,hb]

-- Both branches separately possible; their conjunction is impossible.
def contradictory : Rule.Expr Bool :=
  .prefer (.ge 5) (.prefer (.neg (.ge 5)) (.out [true]) (.out [false])) (.out [false])
theorem phantom : true ∈ upper contradictory (fun _ => none) ∧
    ∀ x, true ∉ contradictory.run x := by
  refine ⟨by decide,?_⟩
  intro x
  by_cases h : 5 ≤ x <;> simp [contradictory,Rule.Expr.run,Rule.Test.run,h]
end Bounds

#print axioms Bounds.transfer
#print axioms Bounds.exactSet
#print axioms Bounds.nonempty
#print axioms Bounds.sandwich
#print axioms Bounds.exactAt
#print axioms Bounds.phantom
