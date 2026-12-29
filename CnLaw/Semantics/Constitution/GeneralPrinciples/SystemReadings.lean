import CnLaw.Kernel.Syntax.Tree.Competition
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.Objects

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
    (fun query actual =>
      query.classifiesAt (fun _ c => c.criterion) socialist actual true ∧
      query.classifiesAt (fun _ c => c.criterion) chinese actual true)

/-- 回指第一款的读法还要求人民民主专政的独立归类依据。 -/
def qualifiedReading (window : ProvisionWindow) : DatedInterpretation Query :=
  ObjectClassificationQuery.interpretRefinement window socialist
    (fun _ c => c.criterion) (fun _ c => c.regimeCriterion regime)

def candidates (window : ProvisionWindow) (context : RequiredEditionContext) (t : Type) :
    Array (Candidate (Query t) t Bool) :=
  #[classificationCandidate `article1SocialismGeneral window generalReading,
    classificationCandidate `article1SocialismAtDate window (datedReading context),
    classificationCandidate `article1SocialismFromFirst window (qualifiedReading window)]

private def comparisonClock : EditionClock Bool :=
  { legalDay := fun t => if t then 20180311 else 20180310 }

/-- 在同一组对象及两个示例日期上给出三个有区别的判断。 -/
def comparisons (meaning nature : ConceptReading) (window : ProvisionWindow)
    (context : RequiredEditionContext) (active : ∀ now, window.inForceAt comparisonClock now)
    (dated : context.window.inForceAt comparisonClock true) :
    Comparisons socialismReadings (Query Bool) Bool Bool := by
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
        ⟨fun _ _ => [meaning], fun _ key r => [criteria answer key r], fun _ _ => true⟩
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
      (List.Mem.head _) rfl (List.Mem.head _) rfl ⟨fun _ => rfl, fun _ => proof⟩

  let general (answer : Option Bool) :
      (generalReading).judgesObjectAt (query answer true) true :=
    classified answer socialist other (Or.inr rfl)
  let atDate (answer : Option Bool) :
      (datedReading context).judgesObjectAt (query answer true) false :=
    ⟨dated, trivial, current, rfl,
      ⟨classified answer socialist current (Or.inl rfl), classified answer chinese current rfl⟩,
      by simp [query, current, other]⟩
  let fromFirst (answer now : Bool) :
      (qualifiedReading window).judgesObjectAt
        (query (some answer) now) answer := by
    refine ⟨?_, trivial, ⟨meaning, criteria (some answer) socialist meaning⟩, rfl,
      List.Mem.head _, List.Mem.head _, rfl, _, rfl, rfl, true, answer, ?_, ?_, ?_⟩
    · exact active now
    · exact ⟨fun _ => rfl, fun _ => Or.inr rfl⟩
    · rfl
    · cases answer <;> rfl

  -- 回指不依赖 2018 年语境；没有制度限定的证据时不判定。
  have earlierVersion : (qualifiedReading window).judgesObjectAt (query (some true) false) true :=
    fromFirst true false
  have noUnprovedRegime (answer : Bool) :
      ¬ (qualifiedReading window).judgesObjectAt (query none true) answer :=
    (query none true).refinement_unresolved_of_missing
      window socialist (fun _ c => c.criterion)
      (fun _ c => c.regimeCriterion regime)
      ⟨meaning, criteria none socialist meaning⟩ rfl rfl answer
  let certs : Array (Certificate (candidates window context Bool)) :=
    #[Certificate.opposite
        ⟨0, by change 0 < 3; decide⟩ ⟨1, by change 1 < 3; decide⟩ (by intro h; cases h)
        (query none true) true true (active true) ⟨active true, dated⟩ (general none) (atDate none),
      Certificate.opposite
        ⟨0, by change 0 < 3; decide⟩ ⟨2, by change 2 < 3; decide⟩ (by intro h; cases h)
        (query (some false) true) true true (active true) (active true)
        (general (some false)) (fromFirst false true),
      Certificate.opposite
        ⟨1, by change 1 < 3; decide⟩ ⟨2, by change 2 < 3; decide⟩ (by intro h; cases h)
        (query (some true) true) true false ⟨active true, dated⟩ (active true)
        (atDate (some true)) (fromFirst true true)]
  exact ⟨by decide, candidates window context Bool, by simp [candidates, classificationCandidate, socialismReadings], certs, by
    intro i j lt
    simp [coverage, certs, Certificate.opposite, min_def, max_def]
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    change i.val < j.val at lt
    omega⟩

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
  let proof := comparisons meaning nature commonWindow context
    (by intro now; cases now <;> rfl) (by rfl)
  let contest ← proof.bind term.cursor
  let ban ← select db (article1.key `prohibitUndermine) atDate
  let inherited ← query ban `prohibitUndermine.systemReading
  let cited ← inherited.cursor.resolve `fundamentalSystem.socialistSystemTerm
  let anchor ← cited.origin.readingAnchor
  unless cited.targetKey == article1.key `fundamentalSystem && anchor.id == term.id &&
      cited.target.record.site == current.record.site do throw .wrongSource
  let inheritedContest ← proof.bind anchor
  for request in [none, some `article1SocialismGeneral, some `article1SocialismAtDate,
      some `article1SocialismFromFirst] do
    let choice ← contest.choose request
    let reuse ← inheritedContest.choose request
    unless choice.key == request.getD `article1SocialismFromFirst && reuse.key == choice.key do
      throw .conflict
  let .error .missingField := inheritedContest.choose (some `notDeclared) | throw .conflict

end SystemReadings
end CnLaw.Semantics.Constitution.GeneralPrinciple
