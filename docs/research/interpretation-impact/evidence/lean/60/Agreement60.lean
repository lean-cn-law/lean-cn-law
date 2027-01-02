import Status60
import Basis60
namespace Agreement60
-- a,b are independent submissions, r is an explicitly supplied reference.
-- A value can be the complete set of permissible readings or an observation with reasons.
variable {A : Type}
section Metrics
variable [DecidableEq A]
structure Cell (A : Type) where
  a : A
  b : A
  r : A
def mismatch (x y : A) : Nat := if x = y then 0 else 1
def errA (c : Cell A) := mismatch c.a c.r
def errB (c : Cell A) := mismatch c.b c.r
def split (c : Cell A) := mismatch c.a c.b
def shared (c : Cell A) := if c.a = c.b then errA c else 0
def third (c : Cell A) :=
  if c.a ≠ c.b ∧ c.a ≠ c.r ∧ c.b ≠ c.r then 1 else 0
theorem decomposition (c : Cell A) :
    errA c + errB c = split c + 2 * shared c + third c := by
  by_cases x : c.a = c.b
  · simp [shared,errA,errB,split,third,x,mismatch]; split <;> omega
  by_cases y : c.a = c.r
  · have z : c.b ≠ c.r := fun e => x (y.trans e.symm)
    simp [shared,errA,errB,split,third,mismatch,y,z] at * <;> grind
  by_cases z : c.b = c.r
  · simp [shared,errA,errB,split,third,mismatch,y,z] at * <;> grind
  simp [shared,errA,errB,split,third,mismatch,x,y,z]
def total (f : Cell A → Nat) (xs : List (Cell A)) := (xs.map f).sum
theorem sample (xs : List (Cell A)) :
    total errA xs + total errB xs = total split xs + 2 * total shared xs + total third xs := by
  induction xs with
  | nil => simp [total]
  | cons c tail ih =>
    have e := decomposition c
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem lower (xs : List (Cell A)) : total split xs ≤ total errA xs + total errB xs := by
  rw [sample]; omega
theorem binary (c : Cell Bool) : third c = 0 := by
  rcases c with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide
theorem sameReports (n : Nat) :
    let a : Cell Bool := ⟨false,false,false⟩
    let b : Cell Bool := ⟨false,false,true⟩
    total split (List.replicate n a) = total split (List.replicate n b) ∧
    total errA (List.replicate n a) = 0 ∧ total errA (List.replicate n b) = n := by
  intro a b
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a1 : split a = 0 := rfl
    have b1 : split b = 0 := rfl
    have a2 : errA a = 0 := rfl
    have b2 : errA b = 1 := rfl
    simp only [total,List.replicate_succ,List.map_cons,List.sum_cons,a1,b1,a2,b2] at ih ⊢
    omega

end Metrics
-- A child may be coded only after a positive answer to the corresponding root question.
inductive Root where
  | yes | no | silent | sourceMissing | conflict | outside
  deriving DecidableEq, Repr
def route (r : Root) (x : A) : Except Root A :=
  match r with
  | .yes => .ok x
  | rest => .error rest
theorem parent (r : Root) (x y : A) :
    route r x = .ok y ↔ r = .yes ∧ x = y := by
  cases r <;> simp [route]
theorem defer (r : Root) (x : A) (no : r ≠ .yes) : route r x = .error r := by
  cases r <;> simp_all [route]
def mark : Root → CnLaw.Organization.FactStatus
  | .yes => .established
  | .no => .negated
  | _ => .undetermined
theorem openRoot (r : Root) :
    (∀ v, Status60.admits (mark r) v) ↔ r ≠ .yes ∧ r ≠ .no := by
  cases r <;> simp [Status60.admits,mark,CnLaw.Organization.FactStatus.ofBool] <;> decide
theorem forgotten (x : A) :
    mark .silent = mark .sourceMissing ∧ route .silent x ≠ route .sourceMissing x ∧
    route .silent x ≠ route .no x := by simp [mark,route]
theorem branch (x : A) :
    ¬ Residual60.Safe (fun _ => True) mark (fun r => route r x)
          (fun (_ : Unit) (_ : Root) => ()) [] := by
  intro h
  exact (forgotten x).2.1 (h .silent .sourceMissing trivial trivial rfl (by simp))
-- Permission and compulsion have the same possible positive outcome.
theorem modal :
    (true ∈ [true,false] ∧ true ∈ [true]) ∧ (false ∈ [true,false] ∧ false ∉ [true]) := by decide
end Agreement60

#print axioms Agreement60.decomposition
#print axioms Agreement60.sample
#print axioms Agreement60.lower
#print axioms Agreement60.binary
#print axioms Agreement60.sameReports
#print axioms Agreement60.parent
#print axioms Agreement60.defer
#print axioms Agreement60.openRoot
#print axioms Agreement60.forgotten
#print axioms Agreement60.branch
#print axioms Agreement60.modal
