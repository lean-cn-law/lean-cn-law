namespace Certify17
open Ground17 Space17 Audit17
variable {A I : Type} [DecidableEq A] [DecidableEq I]
def rows (vs : List (Veto A)) := vs.map (fun v => (v.trigger,v.targets))
omit [DecidableEq A] in
theorem recover (vs : List (Veto A)) :
    (rows vs).map (fun p => Veto.mk p.1 p.2) = vs := by
  induction vs with
  | nil => rfl
  | cons v t ih => exact congrArg (List.cons v) ih
def release (tag : A → Option I) (keys : List I) (b : List (Rule A))
    (vs spec : List (Veto A)) (ref : List A) :=
  if extras b ref = [] ∧ missing b ref = [] ∧ rows vs = rows spec then
    some (generate tag keys vs b)
  else none

theorem certificate (tag : A → Option I) (keys : List I) (b : List (Rule A))
    (vs spec : List (Veto A)) (ref : List A) (out : List (List A))
    (ok : release tag keys b vs spec ref = some out) :
    ∀ xs, xs ∈ out ↔ Fits tag keys spec (fun a => a ∈ ref) (fun a => a ∈ ref) xs := by
  unfold release at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    have same : vs = spec := (recover vs).symm.trans
      ((congrArg (List.map (fun p : A × List A => Veto.mk p.1 p.2)) h.2.2).trans (recover spec))
    obtain rfl := same
    have eq := (perfect b ref).mp ⟨h.1,h.2.1⟩
    exact Origin17.independent tag keys vs b _ eq.1 eq.2
  · contradiction

open Anchor17 Ticket CnLaw.Semantics.PropertyOvercharge AdjustmentReading
-- The independent list specifies which technical options are to be represented.
def target := [reg,unified,left strict,left existingTerm,right strict,right existingTerm]
theorem qualification :
    release slot [false,true] table lock lock target = some panels ∧
    release slot [false,true] table lock.tail lock target = none ∧
    release slot [false,true] (table.filter (fun r => r.src ≤ 4)) lock lock target = none ∧
    release slot [false,true] (table.filter (fun r => r.src != 2)) lock lock target = none := by decide
-- Negative control: a coordinated mistake in both input and external reference evades this audit.
theorem sharedError :
    release slot [false,true] (table.filter (fun r => r.src ≤ 4)) lock lock
      [reg,unified,left strict,right strict] = some [[left strict,right strict]] ∧
    [left existingTerm,right existingTerm] ∈ panels := by decide
end Certify17

#print axioms Certify17.recover
#print axioms Certify17.certificate
#print axioms Certify17.qualification
#print axioms Certify17.sharedError
