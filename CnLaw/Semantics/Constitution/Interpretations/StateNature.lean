import CnLaw.Kernel.Syntax.Tree.Competition
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

namespace CnLaw.Semantics.Constitution.Interpretations
open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple

namespace SystemReadings
open CnLaw.Syntax.Static CnLaw.Syntax.NodeCompetition CnLaw.TemporalValidity

abbrev Query (t : Type) := ObjectClassificationQuery t ObjectId ObjectId ObjectId ObjectId
  (ContextualClassification ObjectId)

private def socialist : ObjectId := ⟨"cn.constitution.socialism"⟩
private def chinese : ObjectId := ⟨"cn.constitution.socialismWithChineseCharacteristics"⟩
private def regime : ObjectId := ⟨"cn.constitution.peoplesDemocraticDictatorship"⟩
private def owner : ObjectId := ⟨"cn-prc"⟩

/-- 一般读法只要求同一对象符合社会主义的归类依据。 -/
def generalReading : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretClassification (fun _ c => c.criterion) socialist

/-- 2018 年语境读法另核当时实际实行的制度及其两项归类。 -/
def datedReading (context : RequiredEditionContext) : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretDesignation context owner ⟨"cn.constitution.inUse"⟩
    (fun query actual => ∀ concept ∈ [socialist,chinese],
      query.classifiesAt (fun _ c => c.criterion) concept actual true)

/-- 回指第一款的读法还要求人民民主专政的独立归类依据。 -/
def qualifiedReading (window : RecordedWindow) : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretRefinement window socialist
    (fun _ c => c.criterion) (fun _ c => c.regimeCriterion regime)

def candidates (source : LawSource.SourceText) (t : Type) :
    Array (Candidate (Query t) t Bool) :=
  socialismReadings.candidates (some source) t

private def comparisonClock : EditionClock Bool :=
  { legalDay := fun t => if t then 20180311 else 20180310 }

private def comparisonWindows := articlePreparedWindows.windowIndex
  (articlePreparedWindows.recordedFrom .enacted1982)

def comparisonSourceValid (db : Registry Edition) :=
  db.sourceValidAt comparisonWindows comparisonClock

/-- 在同一组对象及两个示例日期上给出三个有区别的判断。 -/
def comparisons {db : Registry Edition} {key : ProvisionId} {selected : Selected db key}
    (origin : Cursor selected) (meaning nature : ConceptReading) (source : LawSource.SourceText)
    (meaningValid : comparisonSourceValid db meaning.source true = true)
    (natureValid : comparisonSourceValid db nature.source true = true) :
    Comparisons origin socialismReadings (some source) Bool := by
  let window := socialismReadings.window
  let context : RequiredEditionContext := ⟨source, RecordedWindow.fromDay
    (articlePreparedWindows.retainedWindow [.amended2018])⟩
  have active : ∀ now, window.inForceAt comparisonClock now := by intro now; cases now <;> rfl
  have dated : context.window.inForceAt comparisonClock true := by rfl
  let current : ObjectId := ⟨"synthetic-current"⟩
  let other : ObjectId := ⟨"synthetic-other"⟩
  let criteria (answer : Option Bool) (key : ObjectId) (r : ConceptReading) :
      ContextualClassification ObjectId r :=
    { criterion := ⟨r, fun object =>
        if key == socialist then object = current ∨ object = other else object = current⟩
      regimeCriterion := fun requested =>
        if requested == regime then
          answer.map (fun result => ⟨nature, fun object =>
            if object == other then some result else none⟩)
        else none }
  let query (answer : Option Bool) (now : Bool) :
      ObjectClassificationQuery Bool ObjectId ObjectId ObjectId ObjectId
        (ContextualClassification ObjectId) :=
    { instant := now, clock := comparisonClock
      object := other
      classification :=
        ⟨fun _ _ => [meaning], fun _ key r => [criteria answer key r], comparisonSourceValid db⟩
      observed := fun _ _ => True
      selectedAt := fun key _ => some ⟨meaning, criteria answer key meaning⟩
      facts := [⟨owner, ⟨"cn.constitution.inUse"⟩,
        current, ⟨id⟩, .recorded meaning.source⟩] }
  let classified (answer : Option Bool) (key object : ObjectId)
      (proof : (criteria answer key meaning).criterion.expected object) :
      (query answer true).classifiesAt (fun _ selected => selected.criterion)
        key object true :=
    (query answer true).classifiesAt_of_selected (fun _ selected => selected.criterion)
      key object true ⟨meaning, criteria answer key meaning⟩ trivial rfl
      (List.Mem.head _) meaningValid (List.Mem.head _) meaningValid ⟨fun _ => rfl, fun _ => proof⟩

  let general (answer : Option Bool) :
      (generalReading).judgesObjectAt (query answer true) true :=
    classified answer socialist other (Or.inr rfl)
  let atDate (answer : Option Bool) :
      (datedReading context).judgesObjectAt (query answer true) false :=
    ⟨dated, trivial, current, (by
        simp [query, Facts.uniqueVerifiedValueAt, Facts.verifiedAt,
          TemporalFactRelation.entriesAt, PropertyBasis.isApplicable, agreedValue?, meaningValid]),
      (by
        intro concept member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact classified answer socialist current (Or.inl rfl)
        · exact classified answer chinese current rfl),
      by simp [query, current, other]⟩
  let fromFirst (answer : Bool) :
      (qualifiedReading window).judgesObjectAt
        (query (some answer) true) answer := by
    refine ⟨?_, trivial, ⟨meaning, criteria (some answer) socialist meaning⟩, rfl,
      List.mem_filter.mpr ⟨List.Mem.head _, meaningValid⟩, List.Mem.head _,
      meaningValid, _, rfl, natureValid, true, answer, ?_, ?_, ?_⟩
    · exact active true
    · exact ⟨fun _ => rfl, fun _ => Or.inr rfl⟩
    · rfl
    · cases answer <;> rfl

  -- The pair witnesses below use the actual registered 2018 source.
  -- Historical claims must use the independently selected historical source.
  have noUnprovedRegime (answer : Bool) :
      ¬ (qualifiedReading window).judgesObjectAt (query none true) answer :=
    (query none true).refinement_unresolved_of_missing
      window socialist (fun _ c => c.criterion)
      (fun _ c => c.regimeCriterion regime)
      ⟨meaning, criteria none socialist meaning⟩ rfl rfl answer
  let certs : Array (Certificate (candidates source Bool)) :=
    #[Certificate.opposite
        ⟨0, by change 0 < 3; decide⟩ ⟨1, by change 1 < 3; decide⟩ (by intro h; cases h)
        (query none true) true true (active true) ⟨active true, dated⟩ (general none) (atDate none),
      Certificate.opposite
        ⟨0, by change 0 < 3; decide⟩ ⟨2, by change 2 < 3; decide⟩ (by intro h; cases h)
        (query (some false) true) true true (active true) (active true)
        (general (some false)) (fromFirst false),
      Certificate.opposite
        ⟨1, by change 1 < 3; decide⟩ ⟨2, by change 2 < 3; decide⟩ (by intro h; cases h)
        (query (some true) true) true false ⟨active true, dated⟩ (active true)
        (atDate (some true)) (fromFirst true)]
  have exactKeys := socialismReadings.candidates_keys_of_context source Bool (by decide)
  have declaredCount : socialismReadings.keys.length = 3 := by decide
  have exactCount : (socialismReadings.candidates (some source) Bool).size = 3 :=
    (socialismReadings.candidates_size_of_keys (some source) Bool exactKeys).trans declaredCount
  exact ⟨by decide, exactKeys, certs, by
    intro i j lt
    -- Transport only the natural-number bound, not the dependent Fin type.
    have hi : i.val < 3 := Eq.mp (congrArg (fun n : Nat => i.val < n) exactCount) i.isLt
    have hj : j.val < 3 := Eq.mp (congrArg (fun n : Nat => j.val < n) exactCount) j.isLt
    change i.val < j.val at lt
    have pairs : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨
        (i.val = 1 ∧ j.val = 2) := by omega
    -- Coverage is the existing generic Array.map of the actual certificates.
    -- The standard map size theorem preserves its precise length independently
    -- of the normalization of any certificate's evidence payload.
    have certifiedSize := coverage_certified_size
      (socialismReadings.candidates (some source) Bool) certs
    have certCount : certs.size = 3 := rfl
    have certifiedCount := certifiedSize.trans certCount
    -- Pick the actual index in the certified normalized-pair array.
    apply Array.mem_toList_iff.mpr
    apply Array.mem_iff_getElem.mpr
    rcases pairs with ⟨i0,j1⟩ | ⟨i0,j2⟩ | ⟨i1,j2⟩
    · have bound : 0 < (coverage (socialismReadings.candidates (some source) Bool) certs).certified.size := by
        rw [certifiedCount]; decide
      refine ⟨0, bound, ?_⟩
      rw [coverage_certified_getElem _ _ bound]
      change (0,1) = (i.val,j.val)
      rw [i0,j1]
    · have bound : 1 < (coverage (socialismReadings.candidates (some source) Bool) certs).certified.size := by
        rw [certifiedCount]; decide
      refine ⟨1, bound, ?_⟩
      rw [coverage_certified_getElem _ _ bound]
      change (0,2) = (i.val,j.val)
      rw [i0,j2]
    · have bound : 2 < (coverage (socialismReadings.candidates (some source) Bool) certs).certified.size := by
        rw [certifiedCount]; decide
      refine ⟨2, bound, ?_⟩
      rw [coverage_certified_getElem _ _ bound]
      change (1,2) = (i.val,j.val)
      rw [i1,j2]⟩


def checkedComparisons {db : Registry Edition} {key : ProvisionId} {selected : Selected db key}
    (origin : Cursor selected) (meaning nature : ConceptReading) (source : LawSource.SourceText) :
    Except Failure (Comparisons origin socialismReadings (some source) Bool) := do
  if hm : comparisonSourceValid db meaning.source true = true then
    if hn : comparisonSourceValid db nature.source true = true then
      return comparisons origin meaning nature source hm hn
    else throw .wrongSource
  else throw .wrongSource

private def commonWindow : ProvisionWindow :=
  articlePreparedWindows.retainedWindow (articlePreparedWindows.recordedFrom .enacted1982)

private def featureWindow : RecordedWindow :=
  RecordedWindow.fromDay (articlePreparedWindows.retainedWindow [.amended2018])

/-- The comparison witnesses use the registered 2018 context. No later
sentence is looked up while interpreting the earlier text. -/
def certifyAt2018 (db : Registry Edition) : Except Failure Unit := do
  let some ref := articlePreparedWindows.referenceFor? .amended2018 | throw .missingEvidence
  let atDate := CnLaw.Edition.WindowLookup.unique Edition.amended2018 ref
  let current ← select db (article1.key `fundamentalSystem) atDate
  let leadership ← select db (article1.key `partyLeadership) atDate
  let term ← query current `fundamentalSystem.socialismInterpretations
  let first ← term.cursor.resolve `stateNature.socialismTerm
  unless first.targetKey == article1.key `stateNature && first.origin.identity == some socialist do
    throw .wrongSource
  let regimeHit ← query first.target `stateNature.regime
  let feature ← query leadership `partyLeadership.featureSubject
  let reference ← query current `fundamentalSystem.owner
  let country ← reference.cursor.resolve `stateNature.prcTerm
  unless regimeHit.cursor.identity == some regime && feature.cursor.identity == some chinese &&
      country.targetKey == first.targetKey && country.origin.identity == some owner do
    throw .wrongSource
  let meaning : ConceptReading :=
    { source := current.record.site.source, methods := [.systematic],
      conclusion := "制度归类", scopeNote := "同一对象与时点" }
  let nature : ConceptReading :=
    { source := first.target.record.site.source, methods := [.literal],
      conclusion := "国家性质", scopeNote := "第一款的独立限定" }
  let context : RequiredEditionContext := ⟨leadership.record.site.source, featureWindow⟩
  let proof ← checkedComparisons term.cursor meaning nature context.source
  let contest ← proof.bind .amended2018
  let ban ← select db (article1.key `prohibitUndermine) atDate
  let inherited ← query ban `prohibitUndermine.systemReading
  let cited ← inherited.cursor.resolve `fundamentalSystem.socialistSystemTerm
  let anchor ← cited.origin.readingAnchor
  unless cited.targetKey == article1.key `fundamentalSystem && anchor.id == term.id &&
      cited.target.record.site == current.record.site do throw .wrongSource
  for request in [none, some `article1SocialismGeneral, some `article1SocialismAtDate,
      some `article1SocialismFromFirst] do
    let choice ← contest.choose request
    unless choice.key == request.getD `article1SocialismFromFirst do
      throw .conflict
  let .error .missingField := contest.choose (some `notDeclared) | throw .conflict

end SystemReadings
end CnLaw.Semantics.Constitution.Interpretations
