import Policy60
import RulePairPinned
namespace Lane60
open Policy60 Reading
-- Each motion has its own basis and its own link to evidence.
structure Record where
  submitted : Bool
  formOnly : Bool
  aligned : Bool
  meets : Bool
  deriving DecidableEq, Repr
structure File where
  online : Bool
  requested : Bool
  jointMotion : Bool
  n : Record
  e : Record
  deriving DecidableEq, Repr
def proof (a : Record) := a.aligned && a.meets
def only (a : Record) := a.submitted && a.formOnly
def nScope (x : File) := x.online && only x.n
def eScope (x : File) := x.online && x.requested && only x.e
def nProof (x : File) := proof x.n
def eProof (x : File) := x.requested && proof x.e
def joint (x : File) := x.jointMotion && nScope x && eScope x
-- "either" is an adversarial mutation; its presence is not a statement of legal authority.
def branch (j a b n e : Bool) (r : Reading) : Vector :=
  let exempt := gate (if j && a && b then r else lane) n e
  ((n,e),(a && !exempt.1,b && !exempt.2))
def result (x : File) := branch x.jointMotion (nScope x) (eScope x) (nProof x) (eProof x)
def split (x : File) (r : Reading) := (result x r).2
def on (x : File) := joint x = true ∧ nProof x ≠ eProof x

theorem dispatch (j a b n e : Bool) (r : Reading) :
    branch j a b n e r = if j && a && b then out true n e r else ((n,e),(a && !n,b && !e)) := by
  cases j <;> cases a <;> cases b <;> rfl
theorem pivotIff (x : File) (r s : Reading) :
    result x r ≠ result x s ↔ r ≠ s ∧ on x := by
  unfold result
  rw [dispatch,dispatch]
  cases h : joint x with
  | false =>
    unfold joint at h
    simp [on,joint,h]
  | true =>
    unfold joint at h
    rw [ite_eq_left h,ite_eq_left h,ne_eq,same]
    simp [on,joint,h]
theorem outside (x : File) (r : Reading) (h : joint x = false) :
    split x r = (nScope x && !nProof x,eScope x && !eProof x) := by
  unfold joint at h
  simp [split,result,dispatch,h]
theorem single (x : File) (h : x.jointMotion = false) (r s : Reading) :
    result x r = result x s := by simp [result,dispatch,h]
theorem noCross (x y : File) (r : Reading) (notBoth : joint x = false) (notBoth' : joint y = false)
    (env : x.online = y.online) (sameN : x.n = y.n) :
    nProof x = nProof y ∧ (split x r).1 = (split y r).1 := by
  rw [outside _ _ notBoth,outside _ _ notBoth']
  simp [nScope,nProof,sameN,env]
theorem offKey (z : Record) (h : z.aligned = false) : proof z = false := by simp [proof,h]

-- Reuse the pinned main-branch rule activation interface, including its no-effect lemma.
def specific (r : Reading) (first : Bool) : CnLaw.RulePair.Rule File Bool :=
  ⟨fun x => if first then nScope x else eScope x,
   fun x => let p := gate (if joint x then r else lane) (nProof x) (eProof x)
            if first then p.1 else p.2,first⟩
theorem active (x : File) (r : Reading) (first : Bool) :
    (specific r first).active x = (if first then (split x r).1 else (split x r).2) := by
  cases first <;> rfl
theorem blocked (x : File) (r : Reading) (first : Bool) (h : (specific r first).blocked x = true) :
    (if first then (split x r).1 else (split x r).2) = false :=
  (active x r first).symm.trans (CnLaw.RulePair.blocked_has_no_effect _ _ h)

def yes : Record := ⟨true,true,true,true⟩
def wrong : Record := ⟨true,true,false,true⟩
def demo : File := ⟨true,true,true,yes,wrong⟩
theorem oneRecord :
    split demo lane = (false,true) ∧ split demo both = (true,true) ∧
    split demo either = (false,false) ∧
    split { demo with n := { yes with formOnly := false } } both = (false,true) ∧
    nProof demo = true ∧ eProof demo = false := by decide
end Lane60

#print axioms Lane60.dispatch
#print axioms Lane60.pivotIff
#print axioms Lane60.outside
#print axioms Lane60.single
#print axioms Lane60.noCross
#print axioms Lane60.offKey
#print axioms Lane60.active
#print axioms Lane60.blocked
#print axioms Lane60.oneRecord
