import CnLaw.Kernel.Syntax.Source.Changes

/-! Synthetic characters and addresses. No statute is quoted. -/
namespace StaticSourceFixture

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static

local instance : RuleEffect Nat where extract := some

private def key : ProvisionId := ⟨"persistent"⟩
private def old : Edition.Reference := ⟨"instrument", "initial"⟩
private def later : Edition.Reference := ⟨"instrument", "later"⟩
private def printed (ref : Edition.Reference) : Site :=
  ⟨key, ⟨"fixture", "fixture-digest", 1, [1]⟩, .paragraph "1",
    LawSource.SourceText.inEdition ref 1 "1" "甲甲"⟩

private def token (key : Lean.Name) : Row Unit Nat :=
  { shape := .token "甲", grammar := (), names := [key], input := some key }

private def program (moved : Bool) : Program Unit Nat :=
  let a := token `a
  let b := token `b
  (if moved then [b,a] else [a,b]) ++
    [{ shape := .branch 2, grammar := (), names := [`root], group := some .all, value := some 7 }]

private def db : Archive Bool Unit Nat where
  reference e := some (if e then later else old)
  corpus id ref := if id == key && (ref == old || ref == later) then some (printed ref) else none
  record id e := do
    unless id == key do throw .absent
    let some tree := certify (program e) | throw .invalidTree
    return ⟨printed (if e then later else old), tree⟩

private def rejected (result : Except Failure α) (why : Failure) : Bool :=
  match result with
  | .error e => e == why
  | .ok _ => false

#guard rejected (select db key .conflictingVersions) .conflict
#guard rejected (select db key .incompleteEvidence) .missingEvidence
#guard rejected (select db key .outsideRecordedPeriods) .outside
#guard rejected (select db key (.unique true old)) .wrongSource
#guard rejected (select db key (.unique false ⟨"other", old.key⟩)) .wrongSource
#guard rejected (select db ⟨"different"⟩ (.unique true later)) .absent
#guard rejected (audit db key []) .missingEvidence
#guard (prepare [token `a, token `a]).isNone
#guard (prepare [token `a, token `b]).isNone
#guard (prepare [token `a, {shape := .branch 2, grammar := () : Row Unit Nat}]).isNone

private def check (edition : Bool) (ref : Edition.Reference) (first : Nat) : Bool := Id.run do
  let .ok s := select db key (.unique edition ref) | return false
  let .ok ev := read s `a .source | return false
  let .ok hit := query s `root | return false
  let .ok norm := rule hit | return false
  let foreign := { (printed ref) with position := ⟨"other", "fixture-digest", 1, [1]⟩ }
  return ev.first == first && ev.stop == first + 1 && ev.site == printed ref &&
    validate s (printed ref) (program edition) && !validate s foreign (program edition) &&
    !validate s (printed ref) (program (!edition)) &&
    rejected (query s `missing) .missingField &&
    norm.effect == 7 && norm.activeStatus (fun _ => .established) == .established &&
    norm.activeStatus (fun _ => .undetermined) == .undetermined &&
    norm.activeStatus (fun k => if k == `b then .negated else .established) == .negated

#guard check false old 0
#guard check true later 1

private def result (facts : Facts) : Option FactStatus := do
  let .ok s := select db key (.unique true later) | none
  let .ok hit := query s `root | none
  (evaluate hit facts).toOption

example (facts : Facts) : result facts = some ((facts `b).and (facts `a)) := by
  rfl

#print axioms CnLaw.Syntax.Static.Selected.corpus_exact
#print axioms CnLaw.Syntax.Static.validate_exact
#print axioms CnLaw.Syntax.Static.evidence_exact
#print axioms CnLaw.Syntax.Static.evaluate_of_plan
#print axioms CnLaw.Syntax.Static.rule_active

private def thousand : Bool := Id.run do
  let domain := Edition.EditionOrdinals.from (List.range 1001)
  let plan : List (TimedRow Unit Nat) := [
    ⟨token `a, none, [], false⟩,
    ⟨token `b, some ⟨500,1000⟩, [], false⟩,
    ⟨{ shape := .branch 2, grammar := (), names := [`root] }, none, [], false⟩]
  let .ok table := changes domain plan | return false
  let .ok t := table.treeAt 499 | return false
  let .ok u := table.treeAt 500 | return false
  let .ok v := table.treeAt 1000 | return false
  let .ok () := table.audit | return false
  return table.size == 2 && t.index.text == "甲" && u.index.text == "甲甲" &&
    v.rows == u.rows && t.index.named[`b]?.isNone && u.index.named[`b]? == some 1 &&
    rejected (table.treeAt 1001) .missingEvidence

#guard thousand

private def isolated : Bool := Id.run do
  let domain := Edition.EditionOrdinals.from [false, true]
  let .ok table := changes domain [⟨token `a, none, [(⟨1,1⟩,()),(⟨1,1⟩,())], false⟩] | return false
  let .ok t := table.treeAt false | return false
  return t.index.text == "甲" && rejected (table.treeAt true) .conflict &&
    rejected table.audit .conflict &&
    rejected (changes domain [⟨token `a, some ⟨1,0⟩, [], false⟩]) .invalidTree

#guard isolated

/-- The independent effect is a sibling, not an implicit fourth premise. -/
private def complex : Program Unit Nat :=
  [token `p, token `q, {shape := .branch 2, grammar := (), group := some .any},
   token `r, {token `block with use := .exception},
   {token `separate with use := .independent, value := some 11},
   {shape := .branch 4, grammar := (), group := some .all, names := [`governing], value := some 7}]

private def atPlan (rows : Program Unit Nat) (field : Lean.Name) (facts : Facts) :
    Option (Except ConditionError FactStatus) := do
  let site := { printed old with source := LawSource.SourceText.inEdition old 1 "1" "甲甲甲甲甲" }
  let archive : Archive Bool Unit Nat := {
    reference := fun _ => some old
    corpus := fun _ _ => some site
    record := fun _ _ => do
      let some tree := certify rows | throw .invalidTree
      return ⟨site, tree⟩ }
  let .ok s := select archive key (.unique false old) | none
  let .ok hit := query s field | none
  return evaluate hit facts

example (facts : Facts) : atPlan complex `governing facts =
    some (.ok ((((facts `p).or (facts `q)).and (facts `r)).and (facts `block).not)) := by
  rfl

example (facts : Facts) : atPlan complex `separate facts = some (.ok (facts `separate)) := by
  rfl

private def rejectsOutsideInput : Bool :=
  match atPlan (complex.set 0 { token `p with input := some `q }) `governing (fun _ => .established) with
  | some (.error .invalidScope) => true
  | _ => false

#guard rejectsOutsideInput

private def independentError := complex.set 5
  {token `separate with use := .independent, input := some `outside}

example (facts : Facts) : atPlan independentError `governing facts = atPlan complex `governing facts := by
  rfl

#guard match atPlan independentError `separate (fun _ => .established) with
  | some (.error (.unresolvedInput `outside)) => true
  | _ => false

private def crossScope := complex.set 6
  {shape := .branch 4, grammar := (), names := [`governing], input := some `separate}

#guard match atPlan crossScope `governing (fun _ => .established) with
  | some (.error .invalidScope) => true
  | _ => false

private def suppressedChild : Bool := Id.run do
  let plan : List (TimedRow Unit Nat) := [
    { row := token `a, requireLabel := true },
    { row := {shape := .branch 1, grammar := ()}, window := some ⟨1,1⟩ },
    { row := token `b }, { row := {shape := .branch 2, grammar := ()} }]
  let .ok [child, parent] := realize plan 0 | return false
  return child.names == [`b] && parent.shape == .branch 1 &&
    rejected (realize plan 1) .missingEvidence

#guard suppressedChild

end StaticSourceFixture
