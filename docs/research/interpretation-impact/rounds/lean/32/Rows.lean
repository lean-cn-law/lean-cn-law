namespace Rows32
open Inputs32 Forest32 Induce32 Compose32
inductive Side where
  | root
  | l (source direction : Bool)
  | r (source direction : Bool)
  deriving DecidableEq, Repr
inductive Phrase where
  | left (source high institution : Bool)
  | right (byRequest decrease : Bool)
  | invalid
  deriving DecidableEq, Repr

def left (t : Row) := Phrase.left t.current t.high t.institution
def right (t : Row) := Phrase.right t.byRequest t.decrease
def tree (src dir : Bool) (t : Row) : Tree Side Phrase :=
  .fork .root (.leaf (.l (src && t.current) (dir && t.high)) (left t))
    (.leaf (.r (src && t.current) (dir && t.high)) (right t))
def surface (t : Row) : Nat → Nat → Phrase
  | 0,1 => left t
  | 1,2 => right t
  | _,_ => .invalid
def test (src dir : Bool) (t : Row) :=
  (parse (compile (learn (examples.map (tree src dir))) (surface t)) 0 2).contains Side.root
def target (t : Row) :=
  t.institution == t.current && t.byRequest == t.current && t.decrease == t.high
theorem observed (t : Row) : t ∈ examples ↔ target t = true := by
  cases t with
  | mk v h a f d =>
    cases v <;> cases h <;> cases a <;> cases f <;> cases d <;> decide
def ofCode (m : Nat) : Row := ⟨m.testBit 4,m.testBit 3,m.testBit 2,m.testBit 1,m.testBit 0⟩
def scores (b c : Bool) := (List.range 32).filter (fun j => test b c (ofCode j))
#eval "joined:" ++ reprStr [scores false false,scores false true,scores true false,scores true true]

def basisEq (x y : Row) : Prop := x.institution = y.institution ∧ x.byRequest = y.byRequest
theorem sameActionNotSameRole :
    let a := ofCode 9
    let b := ofCode 31
    a ∈ examples ∧ b ∈ examples ∧ a.decrease = b.decrease ∧ ¬basisEq a b := by
  unfold basisEq
  decide
theorem factual (r : Row) (h : r ∈ examples) :
    r.institution = r.current ∧ r.byRequest = r.current ∧ r.decrease = r.high := by
  have v := (observed r).mp h
  simpa [target,and_assoc] using v
end Rows32

#print axioms Rows32.observed
#print axioms Rows32.sameActionNotSameRole
#print axioms Rows32.factual
