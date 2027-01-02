namespace Emit
open CnLaw.Semantics.CriminalInchoate
def bit (a p : Nat) := (a / 2^p) % 2 == 1
def b (a : Nat) : Nat :=
  match Scope15.B.eval (fun f => bit a (match f with
    | .registered => 0 | .lives => 1 | .divorced => 2 | .hardship => 3 | .short => 4 | .high => 5)) with
  | .extortionReturnSupported => 0 | .returnSupported => 1
  | .discretionaryWhetherAndProportion => 2 | .generallyDenied => 3
  | .requiresDivorceCondition => 4 | .notBridePriceExcluded => 5
def n (a : Nat) : Nat :=
  match Scope15.N.eval 12 (fun f => bit a (match f with
    | .knewTrade => 0 | .sawTrade => 1 | .knewIP => 2 | .sawIP => 3
    | .request => 4 | .requestPart => 5 | .excess => 6)) with
  | .nonEffect => 1 | .invalidityOfExcess => 2 | .noConclusion => 0
def facts (i : Nat) : Scope15.F.Data :=
  ⟨if i%2 == 0 then .preparing else .executing,
  (match (i/2)%4 with | 0 => .external | 1 => .voluntaryAbandonment
                       | 2 => .voluntaryEffectivePrevention | _ => .unresolved),
  (match i/8 with | 0 => none | 1 => some false | _ => some true)⟩
def formCode (i : Nat) : Nat :=
  match Scope15.F.form (facts i) with
  | none => 0 | some .preparation => 1 | some .attempt => 2 | some .discontinuation => 3
def ruleCode (i : Nat) : Nat :=
  match Scope15.F.penalty (facts i) with
  | none => 0 | some (.mayCompare os) => os.length
  | some (.must .exempt) => 4 | some (.must .mitigated) => 5 | some (.must .lighter) => 6
#eval (List.range 64).map b
#eval (List.range 128).map n
#eval (List.range 24).map formCode
#eval (List.range 24).map ruleCode
end Emit
