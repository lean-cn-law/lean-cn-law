import History53
import Targets53
namespace Revision53
open Inbox53 Disposition53 Targets53 History53

/-- Controlled edits to model inputs. No actual person or finding is revised.
true selects the intent flag, false the gross-negligence flag. -/
abbrev Event := Bool × Bool
def put (x : Flags) (p : Event) : Flags :=
  if p.1 then (p.2,x.2) else (x.1,p.2)
def events : List Event := [(true,true),(true,false),(false,true),(false,false)]
def flow (_ : Nat) (x : Flags) : List (Event × Flags) :=
  events.map fun p => (p,put x p)
def start : Flags := (true,false)
def before : Flags := (false,true)
def ask (q : Option Bool) (x : Flags) :=
  match q with
  | none => limited x
  | some i => reason i x
def decideFor (js : List Nat) (r : Batch Nat Event) (q : Option Bool) :=
  verdict flow r js [start] ask (fun i => ask i start) q

theorem sameNow :
    limited start = limited before ∧
    future put limited start [(true,false)] ≠ future put limited before [(true,false)] := by
  decide

theorem later {K : Type} (k : Flags → K) :
    (∀ x y, k x = k y → future put limited x = future put limited y) ↔ identifier k := by
  constructor
  · intro h x y e
    have a := congrFun (h x y e) [(true,false)]
    have b := congrFun (h x y e) [(false,false)]
    rcases x with ⟨i,j⟩
    rcases y with ⟨p,q⟩
    cases i <;> cases j <;> cases p <;> cases q <;> first | rfl | contradiction
  · intro h x y e
    rw [h x y e]

theorem restart {K : Type} (k : Flags → K)
    (now : ∀ x y, k x = k y → limited x = limited y)
    (update : ∀ x y, k x = k y → ∀ e, k (put x e) = k (put y e)) :
    identifier k :=
  (later k).mp (propagate put limited k now update)

def switched : Batch Nat Event := [(2,true,false),(1,false,true)]
def ordered : Batch Nat Event := [(1,false,true),(2,false,false),(3,true,false)]
def shuffled : Batch Nat Event := [(2,false,false),(3,true,false),(1,false,true)]
def after : Batch Nat Event := [(3,true,true)]
def delayed : Batch Nat Event := [(1,true,true)]

theorem controls :
    decideFor [1,2] switched none = .retained ∧
    decideFor [1,2] switched (some true) = .changed ∧
    decideFor [1,2] switched (some false) = .changed ∧
    decideFor [1,2] [(2,true,false)] none = .both ∧
    decideFor [1,2,3] after none = .retained ∧
    decideFor [1,2,3] after (some false) = .both ∧
    decideFor [1,2] ((2,true,true)::switched) none = .none ∧
    decideFor [1,1] delayed none = .none ∧
    decideFor [1,2] after none = .none := by decide

theorem arrival :
    decideFor [1,2,3] ordered none = .changed ∧
    decideFor [1,2,3] shuffled none = .changed ∧
    decideFor [1,2,3] (shuffled ++ ordered) none = .changed ∧
    limited (shuffled.foldl (fun x p => put x p.2) start) = limited start := by decide

theorem minimum (js : List Nat) (r : Batch Nat Event) (recheck : Option Bool → Prop) :
    safe flow r js [start] ask (fun i => ask i start) recheck ↔
      ∀ i, decideFor js r i ≠ .retained → recheck i :=
  least _ _ _ _ _ _ (false,false) _

/-- A silence timeout alone cannot decide the result for both scopes. -/
theorem beyond :
    decideFor [1] delayed none = .retained ∧ decideFor [1,2] delayed none = .both ∧
    ¬∃ f : Batch Nat Event → Flag, ∀ js, f delayed = decideFor js delayed none := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨f,h⟩
  have wrong := (h [1]).symm.trans (h [1,2])
  exact (by decide : decideFor [1] delayed none ≠ decideFor [1,2] delayed none) wrong
end Revision53

#print axioms Revision53.sameNow
#print axioms Revision53.later
#print axioms Revision53.restart
#print axioms Revision53.controls
#print axioms Revision53.arrival
#print axioms Revision53.minimum
#print axioms Revision53.beyond
