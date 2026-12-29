import CnLaw.Kernel.Syntax.Source.Changes

/-! Synthetic characters and addresses. No statute is quoted. -/
namespace StaticSourceFixture

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static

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
#print axioms CnLaw.Syntax.Static.rule_of_plan

private def thousand : Bool := Id.run do
  let domain := Edition.EditionOrdinals.from (List.range 1001)
  let plan : List (TimedRow Unit Nat) := [
    ⟨token `a, none, []⟩,
    ⟨token `b, some ⟨500,1000⟩, []⟩,
    ⟨{ shape := .branch 2, grammar := (), names := [`root] }, none, []⟩]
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
  let .ok table := changes domain [⟨token `a, none, [(⟨1,1⟩,()),(⟨1,1⟩,())]⟩] | return false
  let .ok t := table.treeAt false | return false
  return t.index.text == "甲" && rejected (table.treeAt true) .conflict &&
    rejected table.audit .conflict &&
    rejected (changes domain [⟨token `a, some ⟨1,0⟩, []⟩]) .invalidTree

#guard isolated

end StaticSourceFixture
