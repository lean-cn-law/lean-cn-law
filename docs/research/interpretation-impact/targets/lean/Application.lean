import Models
import Std

namespace CheckX
open CnLaw.Semantics.CriminalLaw CnLaw.Semantics.LaborNoncompete

def encode (s : Option SentenceRange) := match s with
  | none => []
  | some t => [t.lowerMonths,t.upperMonths]

theorem lowerUpper (a b c : Nat) (asc : a ≤ b) (asc' : b ≤ c)
    (lo : 6 ≤ a) (hi : c ≤ 180) :
    encode (art69FixedTermRange [a,b,c]) =
      [c, min (a+b+c) (if 420 ≤ a+b+c then 300 else 240)] := by
  have ha := Nat.le_trans asc (Nat.le_trans asc' hi)
  have hb := Nat.le_trans asc' hi
  have lb := Nat.le_trans lo asc
  have lc := Nat.le_trans lb asc'
  have test : art69FixedTermRange [a,b,c] =
      some ⟨c, min (a+b+c) (art69CapMonths (a+b+c))⟩ := by
    unfold art69FixedTermRange
    split
    · simp [Nat.max_eq_right asc', Nat.max_eq_right (Nat.le_trans asc asc'),Nat.add_assoc]
    · rename_i h
      -- Private upstream validation helper unfolds through definitional equality.
      have f : [a,b,c].all (fun n => decide (6 ≤ n ∧ n ≤ 180)) = true := by
        simp [lo,ha,lb,hb,lc,hi]
      exact (h ⟨by change 2 ≤ 3; decide,f⟩).elim
  rw [test]
  unfold encode art69CapMonths
  by_cases k : 420 ≤ a+b+c
  · simp [k,Nat.not_lt.mpr k]
  · simp [k,Nat.lt_of_not_ge k]

def position : Support → List Nat
  | .nonEffect => [1,0]
  | .invalidityOfExcess => [0,1]
  | .noConclusion => [0,0]

def asBit (b : Bool) : Nat := if b then 1 else 0
def labor (m : Nat) (a b c d r s p : Bool) :=
  position (support ⟨m,⟨a,b⟩,⟨c,d⟩⟩ ⟨r,s⟩ p)

theorem laborFields (m : Nat) (a b c d r s p : Bool) :
    labor m a b c d r s p =
      [asBit (r && !(a || b || c || d)), asBit (s && p && (a || b || c || d))] := by
  let e := (a || b) || (c || d)
  have h : (a || b || c || d) = e := by simp [e,Bool.or_assoc]
  rw [h]
  change position (if e then (if s && p then Support.invalidityOfExcess else Support.noConclusion)
    else if r then Support.nonEffect else Support.noConclusion) = _
  cases e <;> cases r <;> cases s <;> cases p <;> decide

def ms := [6,59,60,119,120,121,179,180]
def bs := [false,true]

def output : IO Unit := do
  for a in ms do
    for b in ms do
      for c in ms do
        if a ≤ b && b ≤ c then
          let x := [a,b,c]
          IO.println s!"C|{x}|{encode (art69FixedTermRange x)}"
  for a in bs do
    for b in bs do
      for c in bs do
        for d in bs do
          for r in bs do
            for s in bs do
              for p in bs do
                if !(r && s) && (!p || a || b || c || d) then
                  let x := [a,b,c,d,r,s,p].map asBit
                  IO.println s!"L|{x}|{labor 12 a b c d r s p}"
end CheckX
def main : IO Unit := CheckX.output

#print axioms CheckX.lowerUpper
#print axioms CheckX.laborFields
