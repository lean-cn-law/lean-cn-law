import Grammar61
/-! Hand-reviewed, deliberately narrow licensing. Inputs are resolved Boolean
facts. No negative result on these questions implies the opposite wider conclusion. -/
namespace Business61
open Derive61 Kernel61
abbrev Model := Book Nat Nat

def base (l : List (Nat × Bool)) : Rule Nat Nat := ⟨l,0,fun _ => 0⟩
def needs (n : Nat) (l : List (Nat × Bool)) : Rule Nat Nat := ⟨l,1,fun _ => n⟩

/-- 0 acquisition trigger; 1 timely performance; 2 voucher performance, assessed
only for a return actually made. 12 records actual dispatch independently of timeliness. -/
def returnPair : Model :=
  [(0,base [(0,true)]),(1,needs 0 [(12,true),(1,true)]),(2,needs 0 [(12,true),(2,true)])]

/-- 3 a specific prohibition given art.7 scope and established absence of confirmation.
The mandatory placement of the mechanism is assessed separately. -/
def noConfirm : Model := [(3,base [(3,true),(4,false)])]

/-- 7 statutory confirmation limb on the ordinary paid path only. -/
def confirmedPayment : Model :=
  [(7,base [(9,true),(10,true)]),(7,base [(9,true),(11,true)])]

/-- 4 related auxiliary organisation (general identity reading, only that subclass).
5 actual direct action. 6 actual delegated action. -/
def relatedBidding : Model :=
  [(4,base [(5,true),(6,true)]),(5,needs 4 [(7,true)]),(6,needs 4 [(8,true)])]

def expected (x : Nat → Bool) : Nat → Bool
  | 0 => x 0
  | 1 => x 0 && x 12 && x 1
  | 2 => x 0 && x 12 && x 2
  | 3 => x 3 && !x 4
  | 4 => x 5 && x 6
  | 5 => x 5 && x 6 && x 7
  | 6 => x 5 && x 6 && x 8
  | 7 => x 9 && (x 10 || x 11)
  | _ => false

/-- Separate unknown facts from resolved negative and positive checks. -/
def possible (x : Option Bool) (z : Bool) : Prop := x = none ∨ x = some z
theorem unknown_both : possible none false ∧ possible none true :=
  ⟨.inl rfl,.inl rfl⟩
theorem resolved (x z : Bool) : possible (some x) z ↔ x = z := by simp [possible]

def ret (got timely kept dispatched : Bool) (i : Nat) : Bool :=
  match i with
  | 0 => got | 1 => timely | 2 => kept | 12 => dispatched | _ => false

theorem pair_exact (got timely kept shipped : Bool) :
    let x := ret got timely kept shipped
    (answer returnPair x 0,answer returnPair x 1,answer returnPair x 2) =
      (got,got && shipped && timely,got && shipped && kept) := by
  cases got <;> cases timely <;> cases kept <;> cases shipped <;> decide

def sale (a c : Bool) : Nat → Bool
  | 3 => a | 4 => c | _ => false

theorem confirm_exact (a c : Bool) : answer noConfirm (sale a c) 3 = (a && !c) := by
  cases a <;> cases c <;> decide

def bid (listed linked own agent paid court platform : Bool) : Nat → Bool
  | 5 => listed | 6 => linked | 7 => own | 8 => agent
  | 9 => paid | 10 => court | 11 => platform | _ => false

theorem qualified_limb (p c t : Bool) :
    answer confirmedPayment (bid false false false false p c t) 7 = (p && (c || t)) := by
  cases p <;> cases c <;> cases t <;> decide

theorem actions (l k a b : Bool) :
    let x := bid l k a b false false false
    (answer relatedBidding x 4,answer relatedBidding x 5,answer relatedBidding x 6) =
      (l && k,l && k && a,l && k && b) := by
  cases l <;> cases k <;> cases a <;> cases b <;> decide

/-- Vary one action at a time while the legal relation stays fixed. -/
def conduct (a b : Bool) :=
  let x := bid true true a b false false false
  (answer relatedBidding x 4,answer relatedBidding x 5,answer relatedBidding x 6)

theorem triple : conduct false false = (true,false,false) ∧
    conduct true false = (true,true,false) ∧ conduct false true = (true,false,true) := by decide

/-- Two readings can encode the same link at different layers. -/
theorem move_boundary (org link act : Bool) :
    expected (bid org link act false false false false) 5 =
    expected (bid (org && link) true act false false false false) 5 := by
  simp [expected,bid]
end Business61
