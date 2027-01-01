import Lean
import CnLaw.Kernel.Syntax.Reference.Competition.Grouping

/-! A mathematical distinction between actual selected source condition
folds, never a legal/case applicability certificate. -/
namespace CnLawNormVerify.ReviewGroupingLogic
open Lean CnLaw CnLaw.Syntax.Static CnLaw.Syntax.NodeCompetition CnLaw.Organization

private def status (program : PreparedGroupingProgram) (results : List (Name × FactStatus))
    (i : Fin program.formulas.length) : FactStatus :=
  (results.lookup (program.formulas[i.val]'i.isLt).1).getD .undetermined

/-- The exact existing mathematical evaluator supplies the result equality.
The known-opposite proposition is proved for these hypothetical abstract
inputs. No observation, date, case actor or applicable law is asserted. -/
private structure Difference (program : PreparedGroupingProgram) where
  left : Fin program.formulas.length
  right : Fin program.formulas.length
  ordered : left.val < right.val
  inputs : List FactStatus
  results : List (Name × FactStatus)
  evaluated : program.evaluate inputs = .ok results
  opposed : KnownOpposite (status program results left) (status program results right)

private def findDifference (program : PreparedGroupingProgram)
    (left right : Fin program.formulas.length) (order : left.val < right.val) :
    List (List FactStatus) → Option (Difference program)
  | [] => none
  | inputs :: rest =>
    match evaluated : program.evaluate inputs with
    | .ok results =>
      if opposed : (status program results left = .established ∧ status program results right = .negated) ∨
          (status program results left = .negated ∧ status program results right = .established) then
        some ⟨left,right,order,inputs,results,evaluated,opposed⟩
      else findDifference program left right order rest
    | .error _ => none

/-- Try the actual group's own first operand against the remaining
operands, under common positive/negative hypothetical premises. This
constant number of source-derived vectors is linear in the input roster.
The evaluator, not this witness strategy, proves the difference. -/
private def structuralAssignments (program : PreparedGroupingProgram) (first last : Nat) :
    List (List FactStatus) := Id.run do
  let inside := fun anchor : Name × Nat => first ≤ anchor.2 && anchor.2 ≤ last
  let some chosen := program.anchors.find? inside | return []
  let make := fun common positive negative =>
    program.anchors.map fun anchor =>
      if !inside anchor then common
      else if anchor.1 == chosen.1 then negative else positive
  return [make .established .established .negated,make .established .negated .established,
    make .negated .established .negated,make .negated .negated .established]

-- Arbitrary mixed folds get only a bounded lazy fallback. No full domain
-- is allocated and exhaustion proves nothing.
private def indexedAssignment : Nat → Nat → List FactStatus
  | 0,_ => []
  | n+1,index =>
    (match index % 3 with
    | 0 => FactStatus.established
    | 1 => .negated
    | _ => .undetermined) :: indexedAssignment n (index / 3)

private def findBounded (program : PreparedGroupingProgram)
    (left right : Fin program.formulas.length) (order : left.val < right.val) :
    Nat → Nat → Option (Difference program)
  | 0,_ => none
  | fuel+1,index =>
    match findDifference program left right order [indexedAssignment program.anchors.length index] with
    | some proof => some proof
    | none => findBounded program left right order fuel (index+1)

private def statusCode : FactStatus → String
  | .established => "established"
  | .negated => "negated"
  | .undetermined => "undetermined"

private def output {program : PreparedGroupingProgram} (d : Difference program) : Json :=
  Json.mkObj [("leftIndex",toJson d.left.val),("rightIndex",toJson d.right.val),
    ("hypotheses",toJson ((program.anchors.zip d.inputs).map fun (anchor,value) =>
      Json.mkObj [("nodeId",toJson anchor.2),("status",toJson (statusCode value))])),
    ("leftStatus",toJson (statusCode (status program d.results d.left))),
    ("rightStatus",toJson (statusCode (status program d.results d.right)))]

/-- Registered source and exact governing operand geometry are already
checked by declaredGroupingPlans and mathematicalProgram. This does not
construct PreparedGroupingCase or reuse its legal Certificate type. -/
def project {db : Registry E} {key : ProvisionId} {s : Selected db key}
    (group : PreparedGroupingReadings s) (maximumFallback : Nat := 128) : Except Failure (Option Json) := do
  let program ← group.mathematicalProgram
  unless program.formulas.map Prod.fst == group.roster.keys do throw .wrongSource
  let some target := Cursor.at? s group.anchor | throw .wrongSource
  let samples := structuralAssignments program target.node.start target.id
  let mut pairs := #[]
  for left in List.finRange program.formulas.length do
    for right in List.finRange program.formulas.length do
      if h : left.val < right.val then
        let some proof := (findDifference program left right h samples).orElse
            (fun _ => findBounded program left right h maximumFallback 0) | return none
        pairs := pairs.push (output proof)
  return some (Json.mkObj [("governingNodeId",toJson group.governingScope),
    ("anchorIds",toJson (program.anchors.map Prod.snd)),("pairs",toJson pairs)])

end CnLawNormVerify.ReviewGroupingLogic
