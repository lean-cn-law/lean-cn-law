namespace Twin31
open Atom28 Compact30 Formula30
def left (v : Stream) (i : Nat) := v (2*i)
def right (v : Stream) (i : Nat) := v (2*i+1)
def pack (x y : Stream) (i : Nat) := if i % 2 = 0 then x (i/2) else y (i/2)
theorem recover (x y : Stream) : left (pack x y) = x ∧ right (pack x y) = y := by
  constructor
  · funext i
    unfold left pack
    rw [ite_eq_left (show 2*i%2=0 by omega),show 2*i/2=i by omega]
  · funext i
    unfold right pack
    rw [ite_eq_right (show ¬(2*i+1)%2=0 by omega),show (2*i+1)/2=i by omega]

def rename (g : Nat → Nat) : F → F
  | .atom a => .atom (g a)
  | .neg e => .neg (rename g e)
  | .conj e h => .conj (rename g e) (rename g h)
  | .alt e h => .alt (rename g e) (rename g h)
theorem transfer (v : Stream) (g : Nat → Nat) (e : F) :
    eval v (rename g e) = eval (v ∘ g) e := by
  induction e <;> simp_all [eval,rename,Function.comp_def]
def lhs := rename (fun i => 2*i)
def rhs := rename (fun i => 2*i+1)
def same (e : F) : F := .alt (.conj (lhs e) (rhs e)) (.conj (.neg (lhs e)) (.neg (rhs e)))
theorem equal (v : Stream) (e : F) :
    eval v (same e) = true ↔ eval (left v) e = eval (right v) e := by
  have a : eval v (lhs e) = eval (left v) e := transfer _ _ _
  have b : eval v (rhs e) = eval (right v) e := transfer _ _ _
  simp only [same,eval,a,b]
  cases eval (left v) e <;> cases eval (right v) e <;> decide

def pairRule (r obs : Nat → F) (i : Nat) : F :=
  .conj (.conj (lhs (r i)) (rhs (r i))) (same (obs i))
def defect (q : F) : F := .neg (same q)
def cond (r obs : Nat → F) (x y : Stream) (i : Nat) :=
  eval x (r i) = true ∧ eval y (r i) = true ∧ eval x (obs i) = eval y (obs i)
def separated (r obs : Nat → F) (q : F) :=
  ∀ x y, (∀ i, cond r obs x y i) → eval x q = eval y q
def finite (r obs : Nat → F) (q : F) (n : Nat) :=
  ∀ x y, (∀ i, i < n → cond r obs x y i) → eval x q = eval y q

theorem clause (v : Stream) (r obs : Nat → F) (i : Nat) :
    eval v (pairRule r obs i) = true ↔ cond r obs (left v) (right v) i := by
  have a : eval v (lhs (r i)) = eval (left v) (r i) := transfer _ _ _
  have b : eval v (rhs (r i)) = eval (right v) (r i) := transfer _ _ _
  simp only [pairRule,eval,Bool.and_eq_true,a,b,equal,cond,and_assoc]
theorem conflict (v : Stream) (q : F) :
    eval v (defect q) = true ↔ eval (left v) q ≠ eval (right v) q := by
  simp only [ne_eq,←equal v q,defect,eval]
  cases eval v (same q) <;> decide

theorem finiteTest (r obs : Nat → F) (q : F) (n : Nat) :
    finite r obs q n ↔ ¬∃ v, prior (pairRule r obs) (defect q) true n v := by
  constructor
  · rintro h ⟨v,p,a⟩
    exact (conflict _ _).mp p (h _ _ (fun i l => (clause _ _ _ _).mp (a i l)))
  · intro h x y a
    obtain ⟨l,u⟩ := recover x y
    apply Classical.byContradiction
    intro ne
    apply h
    refine ⟨pack x y,(conflict _ _).mpr ?_,fun i p => (clause _ _ _ _).mpr ?_⟩
    · rw [l,u]
      exact ne
    · rw [l,u]
      exact a i p

theorem finiteBasis (r obs : Nat → F) (q : F) :
    separated r obs q ↔ ∃ n, finite r obs q n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have stages : ∀ n, ∃ v, prior (pairRule r obs) (defect q) true n v := by
      intro n
      exact Classical.byContradiction (fun neg => no ⟨n,(finiteTest _ _ _ _).mpr neg⟩)
    obtain ⟨v,p,u⟩ := (Formula30.legal _ _ _).mp stages
    exact (conflict _ _).mp p (h _ _ (fun i => (clause _ _ _ _).mp (u i)))
  · rintro ⟨n,h⟩ x y a
    exact h x y (fun i _ => a i)

theorem later (r obs : Nat → F) (q : F) {m n} (mn : m ≤ n) (h : finite r obs q m) :
    finite r obs q n := fun x y g => h x y (fun i t => g i (Nat.lt_of_lt_of_le t mn))
end Twin31

#print axioms Twin31.recover
#print axioms Twin31.transfer
#print axioms Twin31.equal
#print axioms Twin31.clause
#print axioms Twin31.conflict
#print axioms Twin31.finiteTest
#print axioms Twin31.finiteBasis
#print axioms Twin31.later
