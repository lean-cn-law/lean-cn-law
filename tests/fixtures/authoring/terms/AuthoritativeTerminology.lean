
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Interpretation.Authority.CitedSelection
import CnLaw.Kernel.Interpretation.ParentTransport

/-! Synthetic fixtures only. No legal instrument or authority is asserted. -/
namespace CnLaw.AuthoritativeTerminologyChecks
open CnLaw.Syntax CnLaw.Syntax.Terminology CnLaw.LawSource CnLaw.LegalModel
open CnLaw.InterpretiveAuthority

private def original : SourceText :=
  ⟨⟨.registered "fixture-law-a", "v1", .ordinary 1, "1"⟩, "X Y X"⟩

private def instrumentSource : SourceText :=
  ⟨⟨.registered "fixture-instrument", "v1", .ordinary 4, "1"⟩, "Instrument cites X"⟩

private def target : ExactInterpretiveTarget := ⟨original, 0, 1⟩

private def term : TermId := ⟨`fixtureTarget⟩
private def homograph : TermId := ⟨`sameTitleWrongLaw⟩

private def owner : Entry :=
  { term
    spelling := "X"
    source := original
    firstToken := 0
    tokenCount := 1
    declaresTerm := true
    models := [] }

-- A fixed declaration can move to another paragraph in the next edition.
-- Each citation must still match its own exact location, including the path.
private def firstPrint : Entry :=
  { owner with printedProjection := some `fixture.clause.termEntries
               recordedWindows := [("v1", none)] }

private def nextPrint : Entry :=
  { firstPrint with source := { original with provision :=
      { original.provision with edition := "v2", paragraph := "2" } }
                    recordedWindows := [("v2", none)] }

private def prints := [firstPrint, nextPrint]
#guard (Terminology.lookup prints "X").map (fun (row, _) =>
  row.recordedWindows.map Prod.fst) == [["v1", "v2"]]
#guard (resolveExactTerm? target prints).isSome
#guard (resolveExactTerm? ⟨nextPrint.source, 0, 1⟩ prints).isSome
#guard (resolveExactTerm? ⟨{ original with provision :=
  { original.provision with edition := "v2" } }, 0, 1⟩ prints).isNone
-- Manual duplicates, repeated editions, other owners and changed word positions
-- must still reach the duplicate-identity check.
#guard (Terminology.lookup [owner, owner] "X").length == 2
#guard [firstPrint, { nextPrint with printedProjection := some `other },
    { nextPrint with firstToken := 2 }, { nextPrint with source := instrumentSource }].all fun bad =>
  (Terminology.lookup [firstPrint, bad] "X").length == 2

private def otherLaw : Entry :=
  { owner with
    term := homograph
    source := { original with provision := { original.provision with law := .registered "fixture-law-b" } } }

private def authority : InterpretiveAuthorization :=
  { basis :=
      { kind := .legislativeInterpretation
        sourceTitle := "Same synthetic title"
        documentNumber := "fixture-007"
        effectiveDate := some 20200101
        endDate := some 20210101
        scopeNote := "Synthetic scope" }
    issuer := .organization ⟨"fixture-issuer"⟩
    matter := .statuteMeaning
    procedure :=
      { publishedAsOfficialGazette := true
        documentNumber := "fixture-007"
        documentNumberIssuer := some ⟨"fixture-issuer"⟩
        numberMatchesForm := true
        formIsRecognized := true }
    publication := ⟨20191201, 20200101, 20200101, none⟩
    issuerVerified := .established
    textVerified := .established
    factsVerified := .established }

private def competence : CompetencePolicy := fun issuer matter =>
  if issuer == .organization ⟨"fixture-issuer"⟩ && matter == .statuteMeaning then .established
  else .negated

private def mkCitation (target : ExactInterpretiveTarget) (auth : InterpretiveAuthorization)
    (checkedOn : Nat) : AuthoritativeTermCitation :=
  let support : CnLaw.Interpretation.InterpretiveSupport SourceText :=
    ⟨target.source, .relatedProvision, "Explicit target of synthetic instrument"⟩
  let reading : ConceptReading :=
    { source := instrumentSource
      methods := [.literal]
      conclusion := "Synthetic interpretation"
      scopeNote := "Synthetic scope"
      supporting := [support] }
  { instrument := ⟨reading, auth⟩
    target
    firstToken := 2
    tokenCount := 1
    sourceSpan := ⟨["Instrument ", "cites ", "X"], "X"⟩
    policy := competence
    checkedOn
    cited := ⟨support, by simp [reading], rfl, rfl⟩ }

@[terminology_projection] def originalEntries : List Entry := [owner, otherLaw]

-- No tag or TermId link is added here; the index finds this typed declaration.
def official : AuthoritativeTermCitation := mkCitation target authority 20200301
def pendingOfficial : AuthoritativeTermCitation :=
  mkCitation target {authority with issuerVerified := .undetermined} 20200301

def outOfBoundsOfficial : AuthoritativeTermCitation := { official with firstToken := 999999 }

#guard outOfBoundsOfficial.verified?.isNone
#guard ({official with firstToken := 1} : AuthoritativeTermCitation).verified?.isNone
#guard ({official with sourceSpan := ⟨["Another ", "instrument ", "X"], "X"⟩}
  : AuthoritativeTermCitation).verified?.isNone

def wrongTargetOfficial : AuthoritativeTermCitation :=
  mkCitation {target with source := {original with quotation := "wrong quotation"}} authority 20200301

private def exactCitations : List (Lean.Name × AuthoritativeTermCitation) :=
  matchingAuthorityCitations terminology_index term terminology_authority_citations

#guard exactCitations.length == 2
#guard exactCitations.any (fun (name, citation) => name == ``pendingOfficial && citation.verified?.isNone)
#guard !exactCitations.any (fun (name, _) => name == ``wrongTargetOfficial || name == ``outOfBoundsOfficial)


#guard ((projectAuthorityCitation? official `fixture [owner, otherLaw]).map (·.term)) == some term
#guard ((projectAuthorityCitation? official `fixture [owner, otherLaw]).map (·.source.provision)) == some instrumentSource.provision
#guard (projectAuthorityCitation? official `fixture [owner, otherLaw]).any (fun e =>
  !e.declaresTerm && e.models.isEmpty && e.firstToken == 2 &&
  e.officialInterpretation.any (fun src => src.2.checkedOn == 20200301))
#guard (projectAuthorityCitation? official `fixture [otherLaw]).isNone
#guard (projectAuthorityCitation? outOfBoundsOfficial `fixture [owner]).isNone
#guard (projectAuthorityCitation? official `fixture [{ owner with source := { original with quotation := "X Y Z" } }]).isNone
#guard (projectAuthorityCitation? official `fixture [{ owner with source :=
  { original with provision := { original.provision with edition := "v2" } } }]).isNone
#guard (projectAuthorityCitation? official `fixture [{ owner with source :=
  { original with provision := { original.provision with paragraph := "2" } } }]).isNone
#guard (projectAuthorityCitation? official `fixture [{ owner with firstToken := 2 }]).isNone
#guard (projectAuthorityCitation? official `fixture [owner, { owner with term := homograph }]).isNone
#guard (projectAuthorityCitation? (mkCitation {target with tokenCount := 0} authority 20200301) `fixture [owner]).isNone
#guard (projectAuthorityCitation? (mkCitation target {authority with textVerified := .undetermined} 20200301) `fixture [owner]).isNone
#guard (projectAuthorityCitation? (mkCitation target {authority with matter := .guidingPoint} 20200301) `fixture [owner]).isNone
#guard (projectAuthorityCitation? (mkCitation target authority 20191231) `fixture [owner]).isNone
#guard (projectAuthorityCitation? (mkCitation target authority 20210101) `fixture [owner]).isNone
#guard ((terminology_index).filter (fun e => e.term == term)).any
  (fun e => e.officialInterpretation.any (fun item => item.1 == ``official))
#guard (Terminology.candidates terminology_index term).isEmpty
#guard (Terminology.toJson terminology_index).compress.contains "officialInterpretations"
#guard (Terminology.describe terminology_index "X").contains "有权解释文书"

private def spanSmall : AuthoritativeTermCitation :=
  { official with firstToken := 1, sourceSpan := ⟨["Instrument cites ", "X"], "X"⟩ }
private def spanLarge : AuthoritativeTermCitation :=
  { official with firstToken := 1, sourceSpan := ⟨["Instrument ", "cites X"], "cites X"⟩ }
private def emitSpan (c : AuthoritativeTermCitation) : String :=
  (Terminology.toJson (attachAuthoritativeTermCitations [owner] [(`fixture, c)])).compress

-- Equal token coordinates need not mean equal slices under a different split.
#guard spanSmall.verified?.isSome && spanLarge.verified?.isSome
#guard emitSpan spanSmall != emitSpan spanLarge
#guard (spanSmall.verified?.map (·.excerpt.text)) == some "X"
#guard (spanLarge.verified?.map (·.excerpt.text)) == some "cites X"
#guard (emitSpan spanSmall).contains "\"sourceExcerpt\""
#guard (emitSpan spanSmall).contains "\"startCharacter\":17"
#guard (emitSpan spanLarge).contains "\"startCharacter\":11"

-- The same fragment occurs twice; Unicode offsets distinguish their locations.
private def repeated : AuthoritativeTermCitation :=
  { official with
    instrument := { official.instrument with reading :=
      { official.instrument.reading with source := { instrumentSource with quotation := "释X又X" } } }
    firstToken := 1
    sourceSpan := ⟨["释", "X", "又", "X"], "X"⟩ }
private def repeatedLater : AuthoritativeTermCitation := { repeated with firstToken := 3 }
#guard (emitSpan repeated).contains "\"startCharacter\":1"
#guard (emitSpan repeated).contains "\"endCharacter\":2"
#guard (emitSpan repeatedLater).contains "\"startCharacter\":3"
#guard (emitSpan repeatedLater).contains "\"endCharacter\":4"
#guard (emitSpan repeatedLater).contains "\"text\":\"X\""


-- Discovering an official instrument need not select any of its textual branches.
-- Ordinary non-authoritative alternatives remain explicitly selectable.
private def readings : NodeCompetition.Alternatives (String × Nat) :=
  NodeCompetition.Alternatives.named ("open", 1) ("alternative", 2)
#guard (readings.selected? none).isNone
#guard (readings.selected? (some `open)).map Prod.snd == some 1

private def covers (_ : InterpretiveAuthorization) (_ : Nat) (sameQuestion : Bool) : Prop :=
  sameQuestion = true

private def authorityBranches : List (Bool → Nat → Option Bool) :=
  [fun _ _ => some true, fun _ _ => some false]

private def readResult : DefaultSelection Bool
    (ApplicableSource competence covers day context (Bool → Nat → Option Bool))
    (Bool → Nat → Option Bool) → String
  | .localDecision _ => "local"
  | .fromSource .. => "official"
  | .unresolvedSourceText _ => "choose official branch"
  | .unresolvedSources .. => "choose official source"
  | .pendingAuthorityOrCoverage .. => "pending"

#guard readResult (selectDefault false [outOfBoundsOfficial.assessFor target [fun _ _ => some true]
  competence covers 20200301 true (.established rfl)]) == "local"
#guard readResult (selectDefault false [official.assessFor target authorityBranches competence covers
  20200301 true (.established rfl)]) == "choose official branch"
#guard readResult (selectDefault false [official.assessFor target [fun _ _ => some true] competence covers
  20200301 true (.established rfl)]) == "official"
#guard readResult (selectDefault false [official.assessFor target authorityBranches competence covers
  20191231 true (.established rfl)]) == "local"
#guard readResult (selectDefault false [official.assessFor target authorityBranches competence covers
  20200301 false (.excluded (by intro h; cases h))]) == "local"
#guard readResult (selectDefault false [official.assessFor {target with firstToken := 2} authorityBranches
  competence covers 20200301 true (.established rfl)]) == "local"
#guard readResult (selectDefault false [official.assessFor target authorityBranches competence covers
  20200301 true .unknown]) == "pending"

-- Explicitly selected readings of the same instrument can be compared at their
-- shared fact and date. A parent can preserve, mask or leave that difference unresolved.
open CnLaw.Interpretation.NodeObservation in
private def throughOfficialBranches (parent : Bool → Option Bool) : Comparison :=
  let before := authorityBranches[0]!
  let after := authorityBranches[1]!
  let witness : ApplicableDifferenceAt (fun _ _ => True) before after true 20200301 :=
    ⟨True.intro, ⟨true, false, rfl, rfl, by decide⟩⟩
  (witness.compareThrough (parentScope := fun _ _ => True) (fun _ _ answer => parent answer) True.intro).evidence.kind

#guard throughOfficialBranches some == .distinguished
#guard throughOfficialBranches (fun _ => some false) == .sameHere
#guard throughOfficialBranches (fun _ => none) == .unresolved

-- Use the exact typed catalogue rows directly; the pending record must not
-- vanish from selection just because it is absent from verified display JSON.
private def checkedFromCatalogue (day : Nat) :=
  let rows := matchingAuthorityCitations terminology_index term terminology_authority_citations
  selectDefault false (rows.map (fun (_, citation) => citation.assessFor target authorityBranches
    competence covers day true (.established rfl)))

#guard readResult (checkedFromCatalogue 20200301) == "pending"
#guard readResult (checkedFromCatalogue 20191231) == "local"


-- The same spelling occurs twice. Only one occurrence is cited.
private def firstUse : Entry :=
  { owner with
    declaresTerm := false
    recordedWindows := [("v1", some (CnLaw.TemporalValidity.RecordedWindow.fromDay ⟨.corpus "fixture-law-a", 20190101, none⟩))] }
private def lastUse := { firstUse with firstToken := 2 }
private def exported : ExportedModel Bool := ⟨term, false, [⟨"fixture-law-a", "v1"⟩]⟩
private def occurrenceQuery : QueryContext Bool Bool Nat Bool :=
  ⟨{ source := original, methods := [.literal], conclusion := "fixture", scopeNote := "test" },
    fun _ _ _ => true, fun _ _ _ _ => true, fun v _ _ => some v⟩
private def officialValue : Candidate Bool := ⟨term, `officialReading, fun _ => true⟩
private def answerAt (site : Entry) (day : Nat) (readings : List (Candidate Bool))
    (scope : CnLaw.InterpretiveAuthority.Coverage (covers authority day true)) :=
  exported.queryUseAt occurrenceQuery [firstUse,lastUse] site CnLaw.TemporalValidity.dateClock day true
    none (some { policy := competence, covers, sources := [⟨official, readings, scope⟩] })
#guard answerAt firstUse 20200301 [officialValue] (.established rfl) == some true
#guard answerAt lastUse 20200301 [officialValue] (.established rfl) == some false
#guard answerAt firstUse 20210101 [officialValue] (.established rfl) == some false
#guard answerAt firstUse 20200301 [officialValue] .unknown == none
#guard answerAt firstUse 20200301 [officialValue,exported.inherited] (.established rfl) == none
#guard answerAt firstUse 20200301 [{officialValue with term := homograph}] (.established rfl) == none

#guard { exported with editions := [⟨"other", "v1"⟩] }.queryUseAt occurrenceQuery [firstUse]
  firstUse CnLaw.TemporalValidity.dateClock 20200301 true == none
#guard { exported with editions := [⟨"fixture-law-a", "v2"⟩] }.queryUseAt occurrenceQuery [firstUse]
  firstUse CnLaw.TemporalValidity.dateClock 20200301 true == none
-- Authority determines which document applies. The two proposed readings
-- of that document are still selectable at the exact instrument source.
private def compareAt (day : Nat) (which : Option (SourceText × Lean.Name)) :=
  let contrary : Candidate Bool := ⟨term, `contrary, fun _ => false⟩
  let literal : Candidate Bool := ⟨term, `literal, fun r => r.source == instrumentSource⟩
  exported.queryUseAt occurrenceQuery [firstUse] firstUse CnLaw.TemporalValidity.dateClock day true
    none (some { policy := competence, covers, requested := which
                 defaultKey := fun _ => some `literal
                 sources := [⟨official, [literal, contrary], .established rfl⟩] })
#guard compareAt 20200301 none == some true
#guard compareAt 20200301 (some (instrumentSource, `contrary)) == some false
#guard compareAt 20200301 (some (original, `contrary)) == none
#guard compareAt 20200301 (some (instrumentSource, `unknown)) == none
#guard compareAt 20210101 (some (instrumentSource, `contrary)) == none
end CnLaw.AuthoritativeTerminologyChecks
