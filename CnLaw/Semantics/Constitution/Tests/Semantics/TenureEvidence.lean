-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Grant
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»

namespace CnLaw.Semantics.Constitution.Tests.TenureEvidence
open CnLaw CnLaw.Objects CnLaw.Syntax.Static CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- Re-certify each altered analysis independently. The original source
-- validator and the comparison reader must both reject the changed role.
private def scopeAt (db : Registry Edition) (key : ProvisionId) (e : Edition)
    (leftName : Lean.Name) : Option Bool := do
  let s ← (db.atEdition key e).toOption
  let frame ← (query s `duration.comparison).toOption
  let left ← (query s leftName).toOption
  let subject ← left.cursor.parent?
  let external := (frame.cursor.role .nsubj).isNone
  let changes := [(subject.id,UD.DepRel.obj)] ++
    (if external then [UD.DepRel.conj,.ccomp,.advcl].map (fun rel => (frame.id,rel)) else [])
  for (index,role) in changes do
    let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == index then {row with grammar := {row.grammar with dependency := some role}} else row
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition key e).toOption
    let h ← (query chosen `duration.comparison).toOption
    guard h.cursor.measureComparison.toOption.isNone
  return true

private def comparisonAt (db : Registry Edition) (article : Article Edition Label Bindings)
    (expected : ObjectId) (leftName : Lean.Name) (e : Edition) : Bool := Id.run do
  let .ok s := db.atEdition (article.key `duration) e | return false
  let .ok h := query s `duration.comparison | return false
  let .ok rule := h.cursor.measureComparison | return false
  let .ok source := db.atEdition (CongressTerm.article60.key `termLength) e | return false
  let .ok origin := query source `termLength.tenure | return false
  let .ok left := query s leftName | return false
  let .ok right := query s `duration.legislativeTerm | return false
  let .ok refL := left.cursor.resolve `termLength.tenureTerm | return false
  let .ok refR := right.cursor.resolve `termLength.tenureTerm | return false
  let .ok years := query source `termLength.years | return false
  let altered := source.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == years.id then {row with grammar := {row.grammar with dependency := some .nmod}} else row
  let some index := prepare altered | return false
  let .ok other := db.atEdition (CongressTerm.article60.key `ordinary) e | return false
  let windows := articlePreparedWindows.windowIndex article.domain.editions
  let .ok from2004 := db.atEdition (article.key `duration) .amended2004 | return false
  return !from2004.active (windows.selectionAtLegalDay 20040313) &&
    from2004.active (windows.selectionAtLegalDay 20040314) &&
    !from2004.active (windows.selectionAtLegalDay 20180311) &&
    index.text == source.record.tree.index.text && altered != source.record.tree.rows &&
    !validate source source.record.site altered && !validate source other.record.site source.record.tree.rows &&
    rule.operation.test 5 5 && rule.operation.test 6 6 &&
    !rule.operation.test 5 6 && !rule.operation.test 6 5 &&
    rule.owner == expected && rule.referenceOwner == ⟨"cn-npc"⟩ &&
    rule.magnitude == 5 && rule.scale == .calendarYear && rule.operation == .eq &&
    decide (rule.source = source.record.site) && rule.origin == origin.id &&
    refL.targetKey == CongressTerm.article60.key `termLength && refL.targetKey == refR.targetKey &&
    refL.origin.id == refR.origin.id && refL.origin.id == rule.origin &&
    rule.evaluate expected 5 .calendarYear == some true &&
    rule.evaluate expected 6 .calendarYear == some false &&
    (rule.evaluate ⟨"other"⟩ 5 .calendarYear).isNone &&
    (rule.evaluate rule.owner 5 .calendarMonth).isNone

private def sourcePair (db : Registry Edition) (article : Article Edition Label Bindings) (requested supplied : Edition) : Bool := Id.run do
  let some req := articlePreparedWindows.referenceFor? requested | return false
  let some sup := articlePreparedWindows.referenceFor? supplied | return false
  let .ok a := select db (article.key `duration) (.unique requested req) | return false
  let .ok b := select db (CongressTerm.article60.key `termLength) (.unique supplied sup) | return false
  return (select db (CongressTerm.article60.key `termLength) (.unique requested sup)).toOption.isSome == (requested == supplied) &&
    !validate a b.record.site a.record.tree.rows &&
    !validate b a.record.site b.record.tree.rows

def check (articles : List (Article Edition Label Bindings)) (article : Article Edition Label Bindings)
    (expected : ObjectId) (leftName : Lean.Name) : Bool := Id.run do
  let .ok db := registryFor articles | return false
  if (registryFor (articles ++ [CongressTerm.article60])).toOption.isSome then return false
  return supportedEditions.all fun e =>
    comparisonAt db article expected leftName e &&
    scopeAt db (article.key `duration) e leftName == some true &&
    supportedEditions.all (sourcePair db article e)

def samples {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (limit : MemberBound s) (excluded : List ObjectId) : Bool := Id.run do
  for member in limit.members do
    let office := member.office
    let owner := member.owner.map (·.identity)
    let some need := limit.demandFor office owner "test.term" | return false
    let basis : Quantitative.Basis := ⟨office.key,"consecutive-terms"⟩
    let sample : Quantitative.QuantitySample := ⟨3,.count,basis,"test.term"⟩
    let facts := [(need,basis)]
    let test := limit.evaluateFor office owner "test.term"
    if !(decide (need.site = s.record.site) && need.occurrence == limit.frame.id && need.participant == office &&
      need.predicate == limit.predicate && need.modifier == limit.modifier && need.owner == member.owner &&
      (if owner.isSome then
        (limit.demand office "test.term").isNone && (limit.evaluate office "test.term" sample facts).isNone
      else limit.demand office "test.term" == some need && limit.evaluate office "test.term" sample facts == some .established) &&
      (limit.evaluateFor office (some (.object ⟨"test.wrong.owner"⟩)) "test.term" sample facts).isNone &&
      (if let some actual := need.owner then
        test sample [({need with owner := some {actual with occurrence := actual.occurrence + 1}},basis)] == some .undetermined
      else true) &&
      test sample facts == some .established && test {sample with amount := 2} facts == some .negated &&
      test {sample with amount := 0} facts == some .negated &&
      test sample [] == some .undetermined && test {sample with unit := .calendarYear} facts == some .undetermined &&
      test {sample with caseKey := "other.case"} facts == some .undetermined &&
      test {sample with basis := ⟨"other","nonconsecutive"⟩} facts == some .undetermined &&
      test sample [({need with participant := ⟨"other.office"⟩},basis)] == some .undetermined &&
      test sample [({need with predicate := ⟨"other.action"⟩},basis)] == some .undetermined &&
      test sample [({need with modifier := ⟨"nonconsecutive"⟩},basis)] == some .undetermined &&
      test sample [({need with caseKey := "other.case"},basis)] == some .undetermined &&
      test sample [(need,basis),(need,basis)] == some .undetermined &&
      (excluded.all fun outsider => (limit.evaluateFor outsider owner "test.term" sample facts).isNone &&
        (limit.evaluate outsider "test.term" sample facts).isNone) &&
      (limit.evaluateFor ⟨"other.office"⟩ owner "test.term" sample facts).isNone &&
      (limit.evaluate ⟨"other.office"⟩ "test.term" sample facts).isNone) then return false
  return true

end CnLaw.Semantics.Constitution.Tests.TenureEvidence
