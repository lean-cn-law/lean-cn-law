-- @audit-support
import CnLaw.Kernel.Syntax.Tree.Grant
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Temporal.Edition.Prepared.Application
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

/-- Check the independently supplied supreme identity and each actual category binding. -/
def establishmentBindings (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (owner : Lean.Name)
    (institution localKind militaryKind specialKind : ObjectId) : Option Bool := do
  let db ← (registryFor inputs).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article.key owner) e).toOption
    let h0 ← (query s0 (owner ++ `supreme)).toOption
    guard (h0.cursor.identity == some institution)
    guard ((query s0 (owner ++ `notDeclared)).toOption.isNone)
    let h1 ← (query s0 (owner ++ `localOrgan)).toOption
    let binding1 ← h1.cursor.binding
    guard (binding1.referent == some (.category ⟨"cn.classification.state-organ"⟩ localKind))
    let h2 ← (query s0 (owner ++ `military)).toOption
    let binding2 ← h2.cursor.binding
    guard (binding2.referent == some (.category ⟨"cn.classification.state-organ"⟩ militaryKind))
    let h3 ← (query s0 (owner ++ `special)).toOption
    let binding3 ← h3.cursor.binding
    guard (binding3.referent == some (.category ⟨"cn.classification.state-organ"⟩ specialKind))
  return true

/-- The two supreme institutions have independent office, category and physical-source
identities. Preserve the original comparison, same-office local exclusion,
quantity/edition/binding mutation and historical-number collision controls. -/
def supremeTenureControl (inputs : List (Article Edition Label Bindings))
    (article : Article Edition Label Bindings) (establishmentOwner tenure : Lean.Name)
    (office institution outsider : ObjectId) (localKey : ProvisionId)
    (localOfficeName localOrgName : Lean.Name) (crossKey : ProvisionId)
    (oldNumber currentNumber : Nat) : Option Bool := do
  let db ← (registryFor inputs).toOption
  let reference : ObjectId := ⟨"cn-npc"⟩
  let owner : Option ObjectRef := some (.object institution)
  for e in supportedEditions do
    let selected ← (db.atEdition (article.key tenure) e).toOption
    let equality ← (query selected (tenure ++ `equality)).toOption
    let frame ← equality.cursor.parent?
    let comparison ← frame.measureComparison.toOption
    let operands ← frame.comparisonOperands.toOption
    let endpoint ← (selected.syntaxEndpoint `tenureOffice true).toOption
    guard (endpoint.id == operands.leftOwner.id &&
      (selected.syntaxEndpoint `missingTenureOffice true).toOption.isNone)
    let congress ← (db.atEdition (CongressTerm.article60.key `termLength) e).toOption
    let origin ← (query congress `termLength.tenure).toOption
    guard (comparison.owner == office && comparison.referenceOwner == ⟨"cn-npc"⟩ &&
      comparison.magnitude == 5 && comparison.scale == .calendarYear &&
      comparison.operation == .eq && comparison.source == congress.record.site &&
      comparison.origin == origin.id &&
      comparison.ownerScope.map (·.identity) == owner && comparison.referenceScope.isNone &&
      comparison.comparisonSite == selected.record.site && comparison.comparisonOccurrence == frame.id &&
      comparison.evaluateFor office owner reference none 5 .calendarYear == some true &&
      comparison.evaluateFor office owner reference none 4 .calendarYear == some false &&
      comparison.evaluateFor office owner reference none 6 .calendarYear == some false &&
      (comparison.evaluateFor outsider owner reference none 5 .calendarYear).isNone &&
      (comparison.evaluateFor office owner ⟨"cn-npcsc"⟩ none 5 .calendarYear).isNone &&
      (comparison.evaluateFor office owner reference none 5 .count).isNone &&
      (comparison.evaluate office 5 .calendarYear).isNone)
    let exceed ← (query selected (tenure ++ `exceed)).toOption
    let bound ← (← exceed.cursor.parent?).memberBound.toOption
    guard (bound.participants == [office] && bound.members.all (fun member => member.owner.map (·.identity) == owner) &&
      bound.limit.amount == 2 && bound.limit.scale == .count &&
      bound.kind == .prohibition && !bound.op.test 2 2 && bound.op.test 3 2 &&
      samples bound [outsider,⟨"fixture.localOffice"⟩])
    let establishment ← (db.atEdition (article.key establishmentOwner) e).toOption
    let extent ← (query establishment (establishmentOwner ++ `openExtent)).toOption
    guard (extent.cursor.binding.bind (·.meaning) == some (.enumerationExtent .nonExhaustive))
    if e == .amended2018 then
      -- The actual local office has the SAME identity, not a made-up outsider.
      let localArticle ← (db.atEdition (localKey) e).toOption
      let localOffice ← (query localArticle localOfficeName).toOption
      let localOrg ← (query localArticle localOrgName).toOption
      let localRef ← localOrg.cursor.objectReference.toOption
      guard (localOffice.cursor.identity == some office && some localRef != owner &&
        (comparison.evaluateFor office (some localRef) reference none 5 .calendarYear).isNone &&
        (bound.demandFor office (some localRef) "same.case").isNone)
      -- The same printed number in another edition is an unrelated source.
      let historical ← (db.atEdition (article.key tenure) .amended2004).toOption
      let cross ← (db.atEdition (crossKey) .amended2018).toOption
      guard (historical.record.site.source.provision.article == .ordinary oldNumber &&
        cross.record.site.source.provision.article == .ordinary oldNumber &&
        selected.record.site.source.provision.article == .ordinary currentNumber &&
        historical.record.site != cross.record.site && selected.record.site != historical.record.site &&
        articlePreparedWindows.referenceInForceAt historical.ref 20040314 &&
        !articlePreparedWindows.referenceInForceAt historical.ref 20180311 &&
        articlePreparedWindows.referenceInForceAt selected.ref 20180311 &&
        historical.active ((articlePreparedWindows.windowIndex article.domain.editions).selectionAtLegalDay 20040314) &&
        !historical.active ((articlePreparedWindows.windowIndex article.domain.editions).selectionAtLegalDay 20180311) &&
        selected.active ((articlePreparedWindows.windowIndex article.domain.editions).selectionAtLegalDay 20180311))
      let historicalExceed ← (query historical (tenure ++ `exceed)).toOption
      let historicalBound ← (← historicalExceed.cursor.parent?).memberBound.toOption
      let oldKey ← historicalBound.demandFor office owner "same.case"
      let newKey ← bound.demandFor office owner "same.case"
      let basis : Quantitative.Basis := ⟨office.key,"consecutive-terms"⟩
      let sample : Quantitative.QuantitySample := ⟨3,.count,basis,"same.case"⟩
      guard (oldKey.site == historical.record.site && newKey.site == selected.record.site &&
        oldKey != newKey && newKey.site != cross.record.site &&
        bound.evaluateFor office owner "same.case" sample [(oldKey,basis)] == some .undetermined &&
        bound.evaluateFor office owner "same.case" sample [(newKey,basis)] == some .established &&
        (bound.evaluateFor office (some localRef) "same.case" sample [(newKey,basis)]).isNone)
  return true

end CnLaw.Semantics.Constitution.Tests.TenureEvidence
