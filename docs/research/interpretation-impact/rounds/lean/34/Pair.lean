namespace Pair34
open Scope34
variable {K W : Type}
structure T where
  old : Bool
  delta : Bool
deriving Repr, DecidableEq
def link (a b : Bool) : T := ⟨a,Bool.xor a b⟩
def neg (a : T) : T := ⟨!a.old,a.delta⟩
def mul (a b : T) : T :=
  ⟨a.old && b.old,
   Bool.xor (Bool.xor (a.delta && b.old) (a.old && b.delta)) (a.delta && b.delta)⟩
theorem negLaw (a b : Bool) : neg (link a b) = link (!a) (!b) := by
  cases a <;> cases b <;> rfl
theorem mulLaw (a b c d : Bool) :
    mul (link a b) (link c d) = link (a && c) (b && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem missingTerm (a b : T) :
    (mul a b).delta ≠ Bool.xor (a.delta && b.old) (a.old && b.delta) ↔
      a.delta = true ∧ b.delta = true := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  cases a <;> cases b <;> cases x <;> cases y <;> decide
def allT (g : W → T) (ws : List W) := ws.foldr (fun w t => mul (g w) t) (link true true)
theorem allLaw (g : W → T) (f h : W → Bool) (a : ∀ w, g w = link (f w) (h w)) (ws : List W) :
    allT g ws = link (ws.all f) (ws.all h) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change mul (g w) (allT g ws) = _
    rw [a,ih,mulLaw,List.all_cons,List.all_cons]

structure Table (W K : Type) where
  val : W → K → Bool
  edge : W → W → Bool
def eval (ws : List W) (m : Table W K) : F K → W → Bool
  | .atom a, x => m.val x a
  | .neg a, x => !(eval ws m a x)
  | .both a b, x => eval ws m a x && eval ws m b x
  | .except a b, x => eval ws m a x && !(eval ws m b x)
  | .box a, x => ws.all fun y => !(m.edge x y && !(eval ws m a y))
def structureAt (ws : List W) (m : Table W K) : Model W K :=
  ⟨fun x a => m.val x a = true,fun x y => y ∈ ws ∧ m.edge x y = true⟩
theorem evalLaw (ws : List W) (m : Table W K) (p : F K) (x : W) :
    eval ws m p x = true ↔ sat (structureAt ws m) x p := by
  induction p generalizing x with
  | atom a => exact Iff.rfl
  | neg a ih => simp [eval,sat,←ih]
  | both a b ih j => simp [eval,sat,ih,j]
  | except a b ih j => simp [eval,sat,ih,←j]
  | box a ih =>
    rw [eval,sat,List.all_eq_true]
    constructor
    · intro h y s
      obtain ⟨mem,e⟩ := s
      have t := h y mem
      apply (ih y).mp
      simpa [e] using t
    · intro h y mem
      cases e : m.edge x y with
      | false => rfl
      | true =>
        have t := (ih y).mpr (h y ⟨mem,e⟩)
        simp [t]
def run (ws : List W) (m n : Table W K) : F K → W → T
  | .atom a, x => link (m.val x a) (n.val x a)
  | .neg a, x => neg (run ws m n a x)
  | .both a b, x => mul (run ws m n a x) (run ws m n b x)
  | .except a b, x => mul (run ws m n a x) (neg (run ws m n b x))
  | .box a, x =>
    allT (fun y => neg (mul (link (m.edge x y) (n.edge x y)) (neg (run ws m n a y)))) ws
theorem runLaw (ws : List W) (m n : Table W K) (p : F K) (x : W) :
    run ws m n p x = link (eval ws m p x) (eval ws n p x) := by
  induction p generalizing x with
  | atom a => rfl
  | neg a ih => rw [run,ih,negLaw,eval,eval]
  | both a b ih j => rw [run,ih,j,mulLaw,eval,eval]
  | except a b ih j => rw [run,ih,j,negLaw,mulLaw,eval,eval]
  | box a ih =>
    rw [run,eval,eval]
    apply allLaw
    intro w
    rw [ih,negLaw,mulLaw,negLaw]
theorem changeExactly (ws : List W) (m n : Table W K) (p : F K) (x : W) :
    (run ws m n p x).delta = true ↔
      ¬(sat (structureAt ws m) x p ↔ sat (structureAt ws n) x p) := by
  rw [runLaw,←evalLaw,←evalLaw]
  cases eval ws m p x <;> cases eval ws n p x <;> decide

def affected (roots ws : List W) (m n : Table W K) (p : F K) :=
  roots.filter fun x => (run ws m n p x).delta
theorem least (roots ws : List W) (m n : Table W K) (p : F K) (check : W → Prop) :
    (∀ x ∈ roots, ¬check x →
       (sat (structureAt ws m) x p ↔ sat (structureAt ws n) x p)) ↔
    (∀ x ∈ affected roots ws m n p, check x) := by
  constructor
  · intro h x mem
    obtain ⟨r,d⟩ := List.mem_filter.mp mem
    exact Classical.byContradiction fun c => (changeExactly ws m n p x).mp d (h x r c)
  · intro h x r nc
    exact Classical.byContradiction fun d =>
      nc (h x (List.mem_filter.mpr ⟨r,(changeExactly ws m n p x).mpr d⟩))
end Pair34

#print axioms Pair34.negLaw
#print axioms Pair34.mulLaw
#print axioms Pair34.missingTerm
#print axioms Pair34.allLaw
#print axioms Pair34.evalLaw
#print axioms Pair34.runLaw
#print axioms Pair34.changeExactly
#print axioms Pair34.least
