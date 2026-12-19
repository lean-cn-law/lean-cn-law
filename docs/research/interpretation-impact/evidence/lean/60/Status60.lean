import Scope60
import CnLaw.Kernel.Organization
namespace Status60
open CnLaw.Organization Scope60
abbrev F := FactStatus
variable {A : Type}
def admits (s : F) (v : Bool) : Prop := s = .undetermined ∨ s = FactStatus.ofBool v
def force (s : F) (v : Bool) := match s with
  | .established => true
  | .negated => false
  | .undetermined => v
def lit : Polarity → F → F
  | .pos,s => s
  | .neg,s => s.not
def check (s : A → F) : Nnf A → F
  | .lit p a => lit p (s a)
  | .conj l r => (check s l).and (check s r)
  | .disj l r => (check s l).or (check s r)

theorem conjunction (s t : F) (x y : Bool) (hx : admits s x) (hy : admits t y) :
    admits (s.and t) (x && y) := by
  cases s <;> cases t <;> cases x <;> cases y <;>
    simp_all [admits,FactStatus.ofBool,FactStatus.and]
theorem disjunction (s t : F) (x y : Bool) (hx : admits s x) (hy : admits t y) :
    admits (s.or t) (x || y) := by
  cases s <;> cases t <;> cases x <;> cases y <;>
    simp_all [admits,FactStatus.ofBool,FactStatus.or]
theorem atom (p : Polarity) (s : F) (x : Bool) (hx : admits s x) :
    admits (lit p s) (signed p x) := by
  cases p <;> cases s <;> cases x <;>
    simp_all [admits,FactStatus.ofBool,lit,signed,FactStatus.not]
theorem upper (t : Nnf A) (s : A → F) (v : A → Bool) (ok : ∀ a, admits (s a) (v a)) :
    admits (check s t) (run v t) := by
  induction t with
  | lit p a => exact atom p _ _ (ok a)
  | conj a b i j => exact conjunction _ _ _ _ i j
  | disj a b i j => exact disjunction _ _ _ _ i j
theorem safe (c : Cond A) (s : A → F) (v : A → Bool) (ok : ∀ a, admits (s a) (v a)) :
    admits (check s (compile .pos c)) (eval v c) := by
  have h := upper (compile .pos c) s v ok
  rw [compile_exact] at h
  exact h

-- A consistent polarity is needed only for unresolved variables.
def coherent (s : A → F) (side : A → Polarity) : Nnf A → Prop
  | .lit p a => s a = .undetermined → side a = p
  | .conj l r => coherent s side l ∧ coherent s side r
  | .disj l r => coherent s side l ∧ coherent s side r
def choose (s : A → F) (side : A → Polarity) (b : Bool) (a : A) :=
  force (s a) (signed (side a) b)
theorem respects (s : A → F) (side : A → Polarity) (b : Bool) (a : A) :
    admits (s a) (choose s side b a) := by
  unfold choose
  cases s a <;> simp [admits,force,FactStatus.ofBool]
theorem endpoint (s : A → F) (side : A → Polarity) (b : Bool) (t : Nnf A)
    (h : coherent s side t) : run (choose s side b) t = force (check s t) b := by
  induction t with
  | lit p a =>
    simp only [run,check,choose]
    simp only [coherent] at h
    cases e : s a with
    | undetermined => rw [h e]; cases p <;> cases b <;> rfl
    | established => cases p <;> rfl
    | negated => cases p <;> rfl
  | conj x y l r =>
    rw [run,check,l h.1,r h.2]
    cases check s x <;> cases check s y <;> cases b <;> rfl
  | disj x y l r =>
    rw [run,check,l h.1,r h.2]
    cases check s x <;> cases check s y <;> cases b <;> rfl

theorem exactBounds (s : A → F) (side : A → Polarity) (t : Nnf A)
    (real : (A → Bool) → Prop) (h : coherent s side t)
    (available : ∀ b, real (choose s side b)) (b : Bool) :
    admits (check s t) b ↔ ∃ v, real v ∧ (∀ i, admits (s i) (v i)) ∧ run v t = b := by
  constructor
  · intro y
    refine ⟨choose s side b,available b,respects s side b,?_⟩
    rw [endpoint s side b t h]
    rcases y with y|y
    · rw [y]; rfl
    · rw [y]; cases b <;> rfl
  · rintro ⟨v,_,k,rfl⟩
    exact upper t s v k

def unresolved : Unit → F := fun _ => .undetermined
def repeated : Nnf Unit := .conj (.lit .pos ()) (.lit .neg ())
theorem correlated :
    check unresolved repeated = .undetermined ∧ (∀ v : Unit → Bool, run v repeated = false) := by
  refine ⟨rfl,?_⟩
  intro v
  change (v () && !(v ())) = false
  cases v () <;> rfl
theorem unavailable :
    coherent unresolved (fun _ => .pos) (.lit .pos ()) ∧
    admits (check unresolved (.lit .pos ())) true ∧
    ¬∃ v : Unit → Bool, v () = false ∧ run v (.lit .pos ()) = true := by
  refine ⟨fun _ => rfl,Or.inl rfl,?_⟩
  rintro ⟨v,no,yes⟩
  exact Bool.false_ne_true (no.symm.trans yes)
end Status60

#print axioms Status60.conjunction
#print axioms Status60.disjunction
#print axioms Status60.atom
#print axioms Status60.upper
#print axioms Status60.safe
#print axioms Status60.respects
#print axioms Status60.endpoint
#print axioms Status60.exactBounds
#print axioms Status60.correlated
#print axioms Status60.unavailable
