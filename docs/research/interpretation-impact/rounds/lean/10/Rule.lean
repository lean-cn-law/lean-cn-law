namespace Rule
open Cells
variable {Y : Type}

-- External conditions are fixed within one slice. Different slices may have
-- entirely different feasible sets, and even different trees.
inductive Test where
  | ge (c : Nat)
  | fixed (b : Bool)
  | neg (p : Test)
  | and (p q : Test)
  | or (p q : Test)
def Test.run : Test → Nat → Bool
  | .ge c, x => decide (c ≤ x)
  | .fixed b, _ => b
  | .neg p, x => !(p.run x)
  | .and p q, x => p.run x && q.run x
  | .or p q, x => p.run x || q.run x
def Test.cuts : Test → List Nat
  | .ge c => [c]
  | .fixed _ => []
  | .neg p => p.cuts
  | .and p q | .or p q => p.cuts ++ q.cuts
def Test.eqAt (n : Nat) := Test.and (.ge n) (.neg (.ge (n+1)))
def Test.closed (l h : Nat) := Test.and (.ge l) (.neg (.ge (h+1)))

theorem eqAtExact (n x : Nat) : (Test.eqAt n).run x = true ↔ x = n := by
  simp [Test.eqAt,Test.run]; omega
theorem closedExact (l h x : Nat) : (Test.closed l h).run x = true ↔ l ≤ x ∧ x ≤ h := by
  simp [Test.closed,Test.run]; omega

theorem splitKey {a b : List Nat} {x y : Nat} (h : same (a++b) x y) :
    same a x y ∧ same b x y :=
  ⟨fun k hk => h k (List.mem_append_left _ hk),fun k hk => h k (List.mem_append_right _ hk)⟩

theorem testStable (t : Test) (x y : Nat) (eq : same t.cuts x y) : t.run x = t.run y := by
  induction t with
  | ge c => simp [Test.run,eq c (by simp [Test.cuts])]
  | fixed b => rfl
  | neg p ih => simp only [Test.run,ih eq]
  | and p q a b =>
    obtain ⟨l,r⟩ := splitKey (a := p.cuts) (b := q.cuts) eq
    simp only [Test.run,a l,b r]
  | or p q a b =>
    obtain ⟨l,r⟩ := splitKey (a := p.cuts) (b := q.cuts) eq
    simp only [Test.run,a l,b r]

-- prefer records priority. combine carries simultaneous alternatives without
-- deleting their distinct grounds. The output type can include evidence tags.
inductive Expr (Y : Type) where
  | out (ys : List Y)
  | prefer (t : Test) (yes no : Expr Y)
  | combine (a b : Expr Y)
def Expr.run : Expr Y → Nat → List Y
  | .out ys, _ => ys
  | .prefer t a b, x => if t.run x then a.run x else b.run x
  | .combine a b, x => a.run x ++ b.run x
def Expr.cuts : Expr Y → List Nat
  | .out _ => []
  | .prefer t a b => t.cuts ++ (a.cuts ++ b.cuts)
  | .combine a b => a.cuts ++ b.cuts

theorem stable (p : Expr Y) (x y : Nat) (eq : same p.cuts x y) : p.run x = p.run y := by
  induction p with
  | out _ => rfl
  | prefer t a b ha hb =>
    obtain ⟨guard,rest⟩ := splitKey (a := t.cuts) (b := a.cuts++b.cuts) eq
    obtain ⟨l,r⟩ := splitKey rest
    simp only [Expr.run,testStable _ _ _ guard,ha l,hb r]
  | combine a b ha hb =>
    obtain ⟨l,r⟩ := splitKey (a := a.cuts) (b := b.cuts) eq
    simp only [Expr.run,ha l,hb r]

-- One signature per nonempty cell, preserving entire lists, not just marginal bits.
theorem pairImage {Z : Type} (p : Expr Y) (q : Expr Z) (r : Nat → Prop)
    (pick : Nat → Option Nat) (ok : nextSpec r pick) (ys : List Y) (zs : List Z) :
    (∃ x, r x ∧ (p.run x,q.run x) = (ys,zs)) ↔
      ∃ x ∈ sample (p.cuts ++ q.cuts) pick, (p.run x,q.run x) = (ys,zs) := by
  apply image r _ _ (fun x => (p.run x,q.run x)) (cover r _ pick ok)
  intro x y _ _ sameKey
  have k := splitKey sameKey
  exact Prod.ext (stable p _ _ k.1) (stable q _ _ k.2)

theorem memberImage (p : Expr Y) (r : Nat → Prop)
    (pick : Nat → Option Nat) (ok : nextSpec r pick) (v : Y) :
    (∃ x, r x ∧ v ∈ p.run x) ↔ ∃ x ∈ sample p.cuts pick, v ∈ p.run x := by
  have h := cover r p.cuts pick ok
  constructor
  · rintro ⟨x,hx,w⟩
    obtain ⟨z,hz,key⟩ := h.2 x hx
    exact ⟨z,hz,by rw [← stable p _ _ key]; exact w⟩
  · rintro ⟨x,hx,w⟩
    exact ⟨x,h.1 _ hx,w⟩

-- Slices of a dependent relation R: no multiplication of marginal witnesses.
theorem slices {I : Type} (modes : List I) (r : I → Nat → Prop)
    (p : I → Expr Y) (pick : I → Nat → Option Nat) (ok : ∀ i ∈ modes, nextSpec (r i) (pick i))
    (v : I → Y → Prop) :
    (∃ i ∈ modes, ∃ x, r i x ∧ ∃ y ∈ (p i).run x, v i y) ↔
    (∃ i ∈ modes, ∃ x ∈ sample (p i).cuts (pick i), ∃ y ∈ (p i).run x, v i y) := by
  constructor
  · rintro ⟨i,hi,x,hx,y,hy,w⟩
    obtain ⟨z,hz,pz⟩ := (memberImage (p i) _ _ (ok i hi) y).mp ⟨x,hx,hy⟩
    exact ⟨i,hi,z,hz,y,pz,w⟩
  · rintro ⟨i,hi,x,hx,y,hy,w⟩
    obtain ⟨z,hz,pz⟩ := (memberImage (p i) _ _ (ok i hi) y).mpr ⟨x,hx,hy⟩
    exact ⟨i,hi,z,hz,y,pz,w⟩

-- Stress test: prohibition on [3,8], exception on [5,6], exception to
-- the exception at 6. Split 6 must survive despite equal endpoint values.
def nested : Expr Bool :=
  .prefer (.closed 3 8) (.prefer (.closed 5 6)
    (.prefer (.eqAt 6) (.out [false]) (.out [true])) (.out [false])) (.out [true])
theorem alternating :
    [2,3,5,6,8,9].map nested.run = [[true],[false],[true],[false],[false],[true]] := by decide
theorem hiddenHole :
    sample [3,9] (fun n => firstAt n (List.range 10)) = [0,3,9] ∧
    same [3,9] 3 5 ∧ nested.run 3 ≠ nested.run 5 := by
  refine ⟨by decide,?_,by decide⟩
  intro c hc
  simp at hc
  rcases hc with rfl|rfl <;> decide

-- A priority change can matter even when the set of thresholds is fixed.
def alt : Expr Bool :=
  .prefer (.closed 3 8) (.prefer (.closed 5 6) (.out [true])
    (.prefer (.eqAt 6) (.out [false]) (.out [false]))) (.out [true])
theorem sameCutsNotSameRule :
    (∀ k, k ∈ nested.cuts ↔ k ∈ alt.cuts) ∧ nested.run 6 ≠ alt.run 6 := by
  constructor
  · intro k
    simp [nested,alt,Expr.cuts,Test.cuts,Test.closed,Test.eqAt] <;> grind
  · decide
end Rule

#print axioms Rule.eqAtExact
#print axioms Rule.closedExact
#print axioms Rule.splitKey
#print axioms Rule.testStable
#print axioms Rule.stable
#print axioms Rule.pairImage
#print axioms Rule.memberImage
#print axioms Rule.slices
#print axioms Rule.alternating
#print axioms Rule.hiddenHole
#print axioms Rule.sameCutsNotSameRule
