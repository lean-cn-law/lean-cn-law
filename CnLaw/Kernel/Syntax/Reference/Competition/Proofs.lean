import CnLaw.Kernel.Syntax.Reference.Competition.Selected

/-! Logical comparison witnesses for the canonical static classification
programs. The hypothetical objects and observations exist only inside the
certificate's existential proposition; they are never admitted as case facts.
Actual source identities, active edition, terms and windows are checked before
these proof-bearing rows are built. -/
namespace CnLaw.Syntax.Static
open CnLaw.LegalModel CnLaw.Objects CnLaw.TemporalValidity NodeCompetition
variable {E T Time : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

/-- One independently varying input in the existing classification programs.
A program is not distinguished by its name, and two equal inputs are never
assigned contradictory facts. -/
private inductive LogicalVariation where
  | allTrue
  | base (concept : ObjectId)
  | refinement (concept requirement : ObjectId)
  | designation (subject property : ObjectId)
  deriving DecidableEq

private def queriedObject : ObjectId := ⟨"hypothetical:queried"⟩
private def otherObject : ObjectId := ⟨"hypothetical:other"⟩
private def LogicalVariation.baseAnswer (w : LogicalVariation) (concept object : ObjectId) : Bool :=
  object != queriedObject || w != .base concept
private def LogicalVariation.refinementAnswer (w : LogicalVariation) (concept requirement object : ObjectId) : Bool :=
  object != queriedObject || w != .refinement concept requirement
private def LogicalVariation.designated (w : LogicalVariation) (role : ObjectId × ObjectId) : ObjectId :=
  if w == .designation role.1 role.2 then queriedObject else otherObject

/-- This is not a Boolean replacement for a legal judgment. It selects a
linear family of hypothetical inputs, whose actual candidate predicates are
proved below. Duplicate symbolic roles share exactly one value. -/
private def Readings.logicalVariations (r : Readings) : List LogicalVariation :=
  (LogicalVariation.allTrue :: (r.alternatives.flatMap fun a => match a.program with
    | .classification c => [.base c.identity]
    | .refinement c q => [.base c.identity,.refinement c.identity q.identity]
    | .designation subject property concepts =>
      .designation subject.identity property :: concepts.map (fun c => .base c.identity))).eraseDups

private def Readings.designationRoles (r : Readings) : List (ObjectId × ObjectId) :=
  (r.alternatives.filterMap fun a => match a.program with
    | .designation subject property _ => some (subject.identity, property)
    | _ => none).eraseDups

/-- Every source is from the selected registry. The witness's `meaning` is
only a deliberately neutral carrier for a hypothetical criterion. -/
private structure LogicalEnvironment (T : Type) where
  clock : EditionClock T
  instant : T
  meaning : ConceptReading
  sourceValid : LawSource.SourceText → T → Bool
  active : sourceValid meaning.source instant = true
  refinements : List ((ObjectId × ObjectId) × LawSource.SourceText)

private def LogicalEnvironment.criteria (env : LogicalEnvironment T) (w : LogicalVariation)
    (key : ObjectId) (r : ConceptReading) : ContextualClassification ObjectId r :=
  { criterion := ⟨r, fun object => w.baseAnswer key object = true⟩
    regimeCriterion := fun requested => (env.refinements.lookup (key,requested)).map fun source =>
      ⟨{r with source := source}, fun object => some (w.refinementAnswer key requested object)⟩ }

private def LogicalEnvironment.query (env : LogicalEnvironment T) (w : LogicalVariation)
    (roles : List (ObjectId × ObjectId)) : ClassificationQuery T :=
  { instant := env.instant, clock := env.clock, object := queriedObject
    classification := ⟨fun _ _ => [env.meaning], fun _ key r => [env.criteria w key r], env.sourceValid⟩
    observed := fun _ _ => True
    selectedAt := fun key _ => some ⟨env.meaning,env.criteria w key env.meaning⟩
    facts := roles.map fun role => ⟨role.1,role.2,w.designated role,⟨fun _ => true⟩,.recorded env.meaning.source⟩ }

private theorem LogicalEnvironment.classified (env : LogicalEnvironment T) (w : LogicalVariation)
    (roles : List (ObjectId × ObjectId)) (concept object : ObjectId) :
    (env.query w roles).classifiesAt (fun _ c => c.criterion) concept object
      (w.baseAnswer concept object) :=
  (env.query w roles).classifiesAt_of_selected (fun _ c => c.criterion) concept object _
    ⟨env.meaning,env.criteria w concept env.meaning⟩ trivial rfl
    (List.Mem.head _) env.active (List.Mem.head _) env.active Iff.rfl

private theorem LogicalEnvironment.refined (env : LogicalEnvironment T) (w : LogicalVariation)
    (roles : List (ObjectId × ObjectId)) (window : RecordedWindow) (concept requirement : ObjectId)
    (source : LawSource.SourceText) (found : env.refinements.lookup (concept,requirement) = some source)
    (active : window.inForceAt env.clock env.instant) (supportActive : env.sourceValid source env.instant = true) :
    (ObjectClassificationQuery.interpretRefinement window concept (fun _ c => c.criterion)
      (fun _ c => c.regimeCriterion requirement)).judgesObjectAt (env.query w roles)
        (w.baseAnswer concept queriedObject && w.refinementAnswer concept requirement queriedObject) := by
  refine ⟨active,trivial,⟨env.meaning,env.criteria w concept env.meaning⟩,rfl,
    List.mem_filter.mpr ⟨List.Mem.head _,env.active⟩,List.Mem.head _,env.active,
    ⟨{env.meaning with source := source},fun object => some (w.refinementAnswer concept requirement object)⟩,
    ?_,supportActive,_,_,Iff.rfl,rfl,rfl⟩
  simp [LogicalEnvironment.criteria,found]

private structure LogicalAnswer (candidate : Candidate (ClassificationQuery T) T Bool)
    (q : ClassificationQuery T) (instant : T) where
  value : Bool
  applies : candidate.applies q instant
  known : candidate.known q instant value

/-- Only an actually proved canonical answer enters a case. The designation
case reads the existing unique verified property reader (no alternate fact
evaluator), and independently proves every required classification. -/
private def LogicalEnvironment.answer? (env : LogicalEnvironment T) (w : LogicalVariation)
    (r : Readings) (source : Option LawSource.SourceText) (a : ReadingAlternative)
    (candidate : Candidate (ClassificationQuery T) T Bool)
    (canonical : r.candidate? source T a = some candidate) :
    Option (LogicalAnswer candidate (env.query w r.designationRoles) env.instant) := by
  by_cases active : r.window.statusAt? env.clock env.instant = some .inForce
  · cases a with
    | mk name program =>
      cases program with
      | classification concept =>
        have eq : candidate = classificationCandidate name r.window
            (ObjectClassificationQuery.interpretClassification (fun _ c => c.criterion) concept.identity) := by
          apply Option.some.inj
          simpa [Readings.candidate?,ReadingAlternative.interpretation] using canonical.symm
        subst candidate
        exact some ⟨w.baseAnswer concept.identity queriedObject,active,
          env.classified w r.designationRoles concept.identity queriedObject⟩
      | refinement concept requirement =>
        have eq : candidate = classificationCandidate name r.window
            (ObjectClassificationQuery.interpretRefinement r.window concept.identity
              (fun _ c => c.criterion) (fun _ c => c.regimeCriterion requirement.identity)) := by
          apply Option.some.inj
          simpa [Readings.candidate?,ReadingAlternative.interpretation] using canonical.symm
        subst candidate
        exact do
          -- The lookup is retained as an equality, not inferred by identity spelling.
          match found : env.refinements.lookup (concept.identity,requirement.identity) with
          | none => none
          | some support =>
            if hs : env.sourceValid support env.instant = true then
              some ⟨_,active,env.refined w r.designationRoles r.window concept.identity
                requirement.identity support found active hs⟩
            else none
      | designation subject property concepts =>
        let context := r.context.bind fun spec => source.map fun law => (⟨law,spec.window⟩ : RequiredEditionContext)
        exact match found : context with
        | none => none
        | some ctx => by
          have eq : candidate = classificationCandidate name r.window
              (ObjectClassificationQuery.interpretDesignation ctx subject.identity property
                (fun q actual => ∀ concept ∈ concepts.map (·.identity),
                  q.classifiesAt (fun _ c => c.criterion) concept actual true)) := by
            apply Option.some.inj
            have h : ((ReadingAlternative.interpretation ⟨name,.designation subject property concepts⟩
                r.window context).map (classificationCandidate name r.window)) = some candidate := canonical
            rw [found] at h
            simpa [ReadingAlternative.interpretation] using h.symm
          subst candidate
          let q := env.query w r.designationRoles
          exact do
            if he : ctx.window.statusAt? env.clock env.instant = some .inForce then
              let actual := w.designated (subject.identity,property)
              if hv : Facts.uniqueVerifiedValueAt q.facts env.sourceValid subject.identity property env.instant = some actual then
                let ids := concepts.map (·.identity)
                if hq : ids.all (fun concept => w.baseAnswer concept actual) = true then
                  let answer := decide (queriedObject = actual)
                  some ⟨answer,⟨active,he⟩,⟨he,trivial,actual,hv,
                    (fun concept member => by
                      have yes := List.all_eq_true.mp hq concept member
                      change (env.query w r.designationRoles).classifiesAt (fun _ c => c.criterion) concept actual true
                      rw [← yes]
                      exact env.classified w r.designationRoles concept actual),
                    by simp [answer,LogicalEnvironment.query]⟩⟩
                else none
              else none
            else none
  · exact none

/-- A key can identify an index only AFTER proving it names that very canonical
candidate in the generated array. A producer cannot substitute a same-name
function or a mismatched selected source. -/
private theorem candidateAt_eq {candidates : Array (Candidate (ClassificationQuery T) T Bool)}
    {keys : List Lean.Name} (exactKeys : (candidates.map (·.key)).toList = keys)
    (nodup : keys.Nodup) (candidate : Candidate (ClassificationQuery T) T Bool)
    (member : candidate ∈ candidates) (present : candidate.key ∈ keys) :
    candidates[candidateIndexOfKeys candidates keys exactKeys candidate.key present] = candidate := by
  let i := candidateIndexOfKeys candidates keys exactKeys candidate.key present
  have found := candidateIndexOfKeys_eq candidates keys exactKeys candidate.key present
  have ik : candidates[i].key == candidate.key :=
    (Array.findFinIdx?_eq_some_iff.mp (show candidates.findFinIdx? (fun x => x.key == candidate.key) = some i from found)).1
  obtain ⟨j,hj,atJ⟩ := Array.mem_iff_getElem.mp member
  have hi' : i.val < keys.length := by
    rw [← exactKeys]; simp
  have hj' : j < keys.length := by
    rw [← exactKeys]; simpa using hj
  have atI : keys[i.val] = candidate.key := by
    have h : keys[i.val]? = some candidate.key := by
      rw [← exactKeys]
      simp [i.isLt]
      exact eq_of_beq ik
    simpa [List.getElem?_eq_getElem hi'] using h
  have atKeyJ : keys[j] = candidate.key := by
    have h : keys[j]? = some candidate.key := by
      rw [← exactKeys]
      simp [hj, atJ]
    simpa [List.getElem?_eq_getElem hj'] using h
  have equal := nodup.eq_of_getElem_eq hi' hj' (atI.trans atKeyJ.symm)
  have finEq : i = ⟨j,hj⟩ := Fin.ext equal
  change candidates[i] = candidate
  exact (congrArg (fun idx : Fin candidates.size => candidates[idx.val]'idx.isLt) finEq).trans atJ

private def LogicalEnvironment.caseFor (env : LogicalEnvironment T) (r : Readings)
    (source : Option LawSource.SourceText)
    (exactKeys : ((r.candidates source T).map (·.key)).toList = r.keys)
    (nodup : r.keys.Nodup) (w : LogicalVariation) : CertifiedCase (r.candidates source T) := by
  let q := env.query w r.designationRoles
  let judgments : List (CaseJudgment (candidates := r.candidates source T) q env.instant) :=
    r.alternatives.attach.filterMap fun item => do
      let a := item.val
      match hc : r.candidate? source T a with
      | none => none
      | some candidate =>
        let answer ← env.answer? w r source a candidate hc
        have member : candidate ∈ r.candidates source T := by
          have h : candidate ∈ (r.candidates source T).toList := by
            simp only [Readings.candidates,List.toList_toArray]
            exact List.mem_filterMap.mpr ⟨a,item.property,hc⟩
          simpa using h
        have present : candidate.key ∈ r.keys := by
          rw [← exactKeys]
          have h : candidate ∈ (r.candidates source T).toList := by simpa using member
          simpa using List.mem_map_of_mem (f := fun c => c.key) h
        let index := candidateIndexOfKeys (r.candidates source T) r.keys exactKeys candidate.key present
        have actual := candidateAt_eq exactKeys nodup candidate member present
        some ⟨index, answer.value,
          by rw [actual]; exact answer.applies,
          by rw [actual]; exact answer.known⟩
  exact ⟨q,env.instant,judgments⟩

/-- Source-checked comparison procedure. Missing comparisons stay explicitly
unresolved; agreement at all generated samples is not a proof of equivalence
outside the supported closed program fragment. -/
def Cursor.autoComparisons [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [BoundaryClock Time]
    (origin : Cursor s) (contextEdition : E) (windows : Edition.WindowIndex E Time)
    (observations : EditionClock T) (instant : T) : Except Failure (Competition origin T) := do
  let (anchor,roster) ← origin.readingDeclaration
  unless anchor.id == origin.id do throw .wrongSource
  let context ← roster.contextSource origin contextEdition
  let refinements ← roster.authenticatedRefinements origin contextEdition
  let some point := observations.boundaryAt? (BoundaryClock.basis (Time := Time)) instant | throw .missingEvidence
  unless point.legalDay == observations.legalDay instant &&
      windows.selectionAtObservation point == .unique s.edition s.ref do throw .wrongSource
  let sourceValid := db.sourceValidAt windows observations
  let meaning : ConceptReading := {source := s.record.site.source,methods := [],conclusion := "",scopeNote := ""}
  if hs : sourceValid meaning.source instant = true then
    let env : LogicalEnvironment T := ⟨observations,instant,meaning,sourceValid,hs,refinements⟩
    if hv : roster.valid = true then
      if exactKeys : ((roster.candidates context T).map (·.key)).toList = roster.keys then
        if hn : roster.keys.Nodup then
          let cases := roster.logicalVariations.map (env.caseFor roster context exactKeys hn)
          if complete : NodeCompetition.projectedCaseCoverage roster.keys.length
              (cases.map NodeCompetition.CertifiedCase.indexAnswers) = true then
            (Comparisons.fromCertifiedCases (origin := origin) hv exactKeys cases complete).bind contextEdition
          else throw .missingEvidence
        else throw .conflict
      else throw .missingEvidence
    else throw .conflict
  else throw .wrongSource

/-- Choose the earliest common recorded boundary, never enumerate editions.
Sub-day precision and the explicit legal basis are retained. A missing or
conflicting boundary cannot establish an overlap. -/
def Readings.comparisonPoint? (r : Readings) (basis : String) : Option (LegalBoundary basis) :=
  if h : r.window.basis = basis then
    let first : LegalBoundary basis := h ▸ r.window.value.begins
    let accepted (point : LegalBoundary basis) : Bool :=
      r.window.statusAtBoundary? (h.symm ▸ point) == some .inForce
    match r.context with
    | none => if accepted first then some first else none
    | some ctx =>
      if hc : ctx.window.basis = basis then
        let second : LegalBoundary basis := hc ▸ ctx.window.value.begins
        let point : LegalBoundary basis := if first.before second then second else first
        if accepted point && ctx.window.statusAtBoundary? (hc.symm ▸ point) == some .inForce then
          some point
        else none
      else none
  else none

private def observationClock (basis : String) : EditionClock (LegalBoundary basis) :=
  { legalDay := LegalBoundary.legalDay
    boundaryAt? := fun requested point => if h : basis = requested then some (h ▸ point) else none }

structure AutomaticCompetition (db : Registry E) (key : ProvisionId) (T : Type) where
  selected : Selected db key
  origin : Cursor selected
  contest : Competition origin T

/-- Closed roster discovery is only a hint for selecting the actual witness
boundary. The selected source row and canonical program are rechecked; a
caller cannot supply arbitrary same-key candidates. Variant declarations can
use `Cursor.autoComparisons` at an independently selected point instead. -/
def Article.autoCompetition [DecidableEq E] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [clock : BoundaryClock Time]
    (a : Article E Label Bindings) (db : Registry E) (owner field : Lean.Name)
    (windows : Edition.WindowIndex E Time) :
    Except Failure (AutomaticCompetition db (a.key owner) (LegalBoundary clock.basis)) := do
  let some roster := a.proofReadings? owner field | throw .missingField
  let some point := roster.comparisonPoint? clock.basis | throw .missingEvidence
  let .unique edition ref := windows.selectionAtObservation point | throw .missingEvidence
  let selected ← select db (a.key owner) (.unique edition ref)
  let hit ← query selected (owner ++ field)
  let (anchor,actual) ← hit.cursor.readingDeclaration
  unless anchor.id == hit.id && actual == roster do throw .wrongSource
  let contest ← anchor.autoComparisons edition windows (observationClock clock.basis) point
  return ⟨selected,anchor,contest⟩

end CnLaw.Syntax.Static
