import CnLaw.Kernel.Source.LexicalIndex
import CnLaw.Kernel.Interpretation.Authority.CitedSelection
import Lean.Attributes

namespace CnLaw.Syntax

open CnLaw.LegalModel

namespace Terminology
open CnLaw.LawSource

/-- AI: Identity belongs to the declaration, not to the spelling of the word. -/
structure TermId where
  declaration : Lean.Name
  deriving DecidableEq, Repr

/-- AI: A candidate has an identity independently of each occurrence that uses it. -/
structure Candidate (Value : Type u) where
  term : TermId
  key : Lean.Name
  interpret : ConceptReading → Value

/-- AI: Bind a chosen reusable model to the current occurrence's legal reading. -/
def Candidate.bind (candidate : Candidate Value) (reading : ConceptReading) : LegalModel Value :=
  ⟨reading, candidate.interpret reading⟩

/-- AI: Bind selected models to the current source rather than importing a prior reading object. -/
def select (term : TermId) (reading : ConceptReading)
    (candidates : List (Candidate Value)) : Option (List (Lean.Name × LegalModel Value)) :=
  if candidates.any (fun candidate => candidate.term != term) ||
      (candidates.map (·.key)).eraseDups.length != candidates.length then none
  else some (candidates.map fun candidate => (candidate.key, candidate.bind reading))

/-- Project the selected reading. An edition-only lookup has no case
instant and cannot establish that the law was in force on a given day. -/
def readAt {Edition Value Answer : Type} (edition : Edition)
    (lookup : Edition → Option (LegalModel Value)) (observe : Value → Option Answer) :
    Option Answer := do
  let model ← lookup edition
  observe model.expected

/-- AI: Evaluate only the chosen models at an applicable occurrence. Never combine the results
or turn unresolved evidence into a negative answer. -/
def querySelectedAt (term : TermId) (reading : ConceptReading)
    (candidates : List (Candidate Value)) (valid : ConceptReading → Instant → Bool)
    (candidateApplies : Candidate Value → ConceptReading → Instant → Bool)
    (query : Value → Instant → Option Answer) (now : Instant) :
    Option (List (Lean.Name × Option Answer)) :=
  if valid reading now then
    (select term reading candidates).map fun selected =>
      (candidates.zip selected).map fun (candidate, key, model) =>
        (key, if candidateApplies candidate reading now then query model.expected now else none)
  else none

/-- AI: Witness a substantive difference with one shared fact situation and reading context.
Both outcomes must be known; an unevaluated or unknown result is not a counterexample. -/
structure DifferenceEvidence where
  Value : Type
  Facts : Type
  Instant : Type
  Answer : Type
  baseline : Candidate Value
  proposed : Candidate Value
  reading : ConceptReading
  facts : Facts
  instant : Instant
  applicable : ConceptReading → Instant → Facts → Bool
  query : Value → Instant → Facts → Option Answer
  before : Answer
  after : Answer
  sameTerm : baseline.term = proposed.term
  distinctModels : baseline.key ≠ proposed.key
  inScope : applicable reading instant facts = true
  beforeKnown : query (baseline.bind reading).expected instant facts = some before
  afterKnown : query (proposed.bind reading).expected instant facts = some after
  different : before ≠ after

/-- AI: Reuse the occurrence's evaluator and applicability conditions for every comparison. -/
structure QueryContext (Value Facts Instant Answer : Type) where
  reading : ConceptReading
  applies : ConceptReading → Instant → Facts → Bool
  candidateApplies : Candidate Value → ConceptReading → Instant → Facts → Bool
  evaluate : Value → Instant → Facts → Option Answer

/-- AI: Unknown is not an alternative known answer. -/
def knownDifference (left right : Option Answer) : Prop :=
  match left, right with
  | some a, some b => a ≠ b
  | _, _ => False

abbrev QueryContext.Distinguishes {Value Factual Instant Answer : Type}
    (context : QueryContext Value Factual Instant Answer)
    (prior proposed : Candidate Value) (atTime : Instant) (facts : Factual)
    : Prop :=
  prior.term = proposed.term ∧ prior.key ≠ proposed.key ∧
      (context.applies context.reading atTime facts &&
        context.candidateApplies prior context.reading atTime facts &&
        context.candidateApplies proposed context.reading atTime facts) = true ∧
      knownDifference
        (context.evaluate (prior.bind context.reading).expected atTime facts)
        (context.evaluate (proposed.bind context.reading).expected atTime facts)

/-- AI: The author supplies a single fact witness and a proof about the existing two models. -/
def QueryContext.distinguish {Value Factual Instant Answer : Type}
    (context : QueryContext Value Factual Instant Answer)
    (prior proposed : Candidate Value) (atTime : Instant) (facts : Factual)
    (evidence : context.Distinguishes prior proposed atTime facts) :
    DifferenceEvidence :=
  match first : context.evaluate (prior.bind context.reading).expected atTime facts,
      second : context.evaluate (proposed.bind context.reading).expected atTime facts with
  | some a, some b =>
    ⟨Value, Factual, Instant, Answer, prior, proposed, context.reading, facts, atTime,
      (fun reading instant facts => context.applies reading instant facts &&
        context.candidateApplies prior reading instant facts &&
        context.candidateApplies proposed reading instant facts),
      context.evaluate, a, b, evidence.1, evidence.2.1,
      evidence.2.2.1, first, second, by simpa [first, second, knownDifference] using evidence.2.2.2⟩
  | none, _ => False.elim (by simpa [first, knownDifference] using evidence.2.2.2)
  | _, none => False.elim (by
      have broken := evidence.2.2.2
      simp [first, second, knownDifference] at broken)

/-- AI: Only the provenance of a type-checked counterexample enters author discovery. -/
structure DifferenceLink where
  private mk ::
  baseline : Lean.Name
  proposed : Lean.Name
  term : TermId
  source : SourceText

def DifferenceEvidence.link (proof : DifferenceEvidence) : DifferenceLink :=
  ⟨proof.baseline.key, proof.proposed.key, proof.proposed.term, proof.reading.source⟩

/-- AI: What a compatible claim contributes at a node. These roles are not
alternative readings of the same judgment. -/
inductive ParallelRole where
  | classification | relation | admissibility | inference
  deriving DecidableEq, Repr

def ParallelRole.label : ParallelRole → String
  | .classification => "类别判断"
  | .relation => "关系类型"
  | .admissibility => "适用条件"
  | .inference => "推出规则"

def ParallelRole.key : ParallelRole → String
  | .classification => "classification"
  | .relation => "relation"
  | .admissibility => "admissibility"
  | .inference => "inference"

/-- AI: The catalogue projects an authored claim; competition still comes only
from typed certificates for alternatives to the same judgment. -/
structure Offer where
  declaration : Lean.Name
  proposal : String
  comparedWith : List Lean.Name := []
  distinction : String := ""
  evidence : List DifferenceLink := []
  proofNode : Option Lean.Name := none
  requiredContext : Option CnLaw.LegalModel.RequiredEditionContext := none
  parallelRole : Option ParallelRole := none
  sourceNodes : List Lean.Name := []

def Offer.simple (declaration : Lean.Name) (proposal : String) : Offer :=
  { declaration, proposal }

/-- AI: A sourced, compatible claim and the actual declarations of its supporting
child nodes. It incurs no comparison or counterexample obligation. -/
def Offer.parallel (declaration : Lean.Name) (role : ParallelRole)
    (sourceNodes : List Lean.Name) (proposal : String) : Offer :=
  { declaration, proposal, parallelRole := some role, sourceNodes }


/-- AI: Register counterexamples with the model, deriving the comparison list from the proofs. -/
def Offer.withDifferences (proposal distinction : String) (first : DifferenceEvidence)
    (further : List DifferenceEvidence := []) : Offer :=
  let proofs := first :: further
  { declaration := first.proposed.key, proposal, comparedWith := proofs.map (·.baseline.key),
    distinction, evidence := proofs.map DifferenceEvidence.link }

/-- A genuine contiguous component contributing to a discovery-only spelling.
Offsets count the original sentence's tokens, not virtual leaves. -/
structure SourceSegment where
  firstToken : Nat
  tokenCount : Nat
  text : String
  deriving DecidableEq

/-- AI: One discovery record, retaining precise origin independently of its later uses. -/
structure Entry where
  term : TermId
  spelling : String
  source : SourceText
  firstToken : Nat
  tokenCount : Nat
  declaresTerm : Bool
  models : List Offer
  recordedWindows : List (String × Option CnLaw.TemporalValidity.RecordedWindow) := []
  organizationDefinition : Option Lean.Name := none
  lexicalDefinition : Option CnLaw.Lexical.Definition := none
  interpretationSources : List TermId := []
  organizationKey : Option String := none
  officialInterpretation : Option (Lean.Name × InterpretiveAuthority.VerifiedInterpretiveCitation) := none
  /-- Nonempty only for a spelling derived from existing source components. The legacy
  contiguous span is then empty and must not be used as an exact term citation. -/
  sourceSegments : List SourceSegment := []
  /-- One fixed defining tree projected at multiple printed locations. Leave
  all exact edition occurrences in the index for citation resolution. -/
  printedProjection : Option Lean.Name := none
  /-- Locations from the checked views of one fixed layout, without duplicating offers. -/
  fixedSources : Option (List SourceText) := none
  /-- Only a checked edition-varying tree can move the token within the quotation. -/
  varyingTree : Bool := false

/-- Match an exact cited span to a unique defining term, never to a use or homograph. -/
def resolveExactTerm? (citation : InterpretiveAuthority.ExactInterpretiveTarget)
    (index : List Entry) : Option Entry :=
  match index.filter (fun row => row.declaresTerm && row.sourceSegments.isEmpty &&
      citation.matches row.source row.firstToken row.tokenCount) with
  | [entry] => some entry
  | _ => none

/-- Selection needs exact pending as well as confirmed instruments. Retain the
typed source-side citation and witness, without filtering on authority or date. -/
def matchingAuthorityCitations (index : List Entry) (term : TermId)
    (citations : List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation)) :
    List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation) :=
  citations.filter fun (_, citation) =>
    citation.originMatches && (resolveExactTerm? citation.target index).any (fun entry => entry.term == term)

/-- Index the verified instrument at its own source, separately from textual readings. -/
def projectAuthorityCitation? (citation : InterpretiveAuthority.AuthoritativeTermCitation)
    (declaration : Lean.Name) (index : List Entry) : Option Entry := do
  let verified ← citation.verified?
  let owner ← resolveExactTerm? citation.target index
  pure
    { term := owner.term
      spelling := owner.spelling
      source := citation.instrument.reading.source
      firstToken := citation.firstToken
      tokenCount := citation.tokenCount
      declaresTerm := false
      models := []
      officialInterpretation := some (declaration, verified) }

def attachAuthoritativeTermCitations (index : List Entry)
    (citations : List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation)) : List Entry :=
  index ++ citations.filterMap fun (declaration, citation) => projectAuthorityCitation? citation declaration index

/-- AI: Discovery does not filter on adoption; source validity belongs to each use. -/
def candidates (index : List Entry) (term : TermId) : List (Offer × Entry) :=
  index.flatMap fun entry =>
    if entry.term == term then entry.models.map (·, entry) else []

/-- AI: Consolidate automatic occurrences by shared identity, never by spelling.
Manual duplicate declarations remain visible to the existing index validator. -/
private def declarations (index : List Entry) : List Entry := Id.run do
  let mut named : Std.HashSet Lean.Name := {}
  let mut distinct : Array Entry := #[]
  let mut printed : Std.HashMap (Lean.Name × Lean.Name) Nat := {}
  for entry in index do
    if !entry.declaresTerm then continue
    if let some origin := entry.printedProjection then
      let key := (origin, entry.term.declaration)
      if let some pos := printed[key]? then
        if let some first := distinct[pos]? then
          let p := entry.source.provision
          let q := first.source.provision
          let sameSpan := entry.source.quotation == first.source.quotation &&
            entry.firstToken == first.firstToken && entry.tokenCount == first.tokenCount &&
            entry.sourceSegments == first.sourceSegments
          if p.law == q.law && entry.spelling == first.spelling &&
              entry.varyingTree == first.varyingTree && (entry.varyingTree || sameSpan) &&
              entry.recordedWindows.map Prod.fst == [p.edition] &&
              !first.recordedWindows.any (·.1 == p.edition) then
            distinct := distinct.setIfInBounds pos
              { first with recordedWindows := first.recordedWindows ++ entry.recordedWindows }
            continue
      else
        printed := printed.insert key distinct.size
    else if entry.organizationDefinition.isSome ||
        entry.lexicalDefinition.any (fun lexical => lexical.declaration == entry.term.declaration) then
      if named.contains entry.term.declaration then continue
      named := named.insert entry.term.declaration
    distinct := distinct.push entry
  return distinct.toList

/-- AI: Exact spellings locate distinct owning terms; shared text does not merge legal identities. -/
def lookup (index : List Entry) (spelling : String) : List (Entry × List (Offer × Entry)) :=
  ((declarations index).filter (·.spelling == spelling)).map fun entry =>
    (entry, candidates index entry.term)

/-- Official source documents are not offers for textual interpretations. -/
def officialInterpretations (index : List Entry) (term : TermId) :
    List (Entry × Lean.Name × InterpretiveAuthority.VerifiedInterpretiveCitation) :=
  index.filterMap fun origin =>
    if origin.term == term then
      origin.officialInterpretation.map fun (declaration, verified) => (origin, declaration, verified)
    else none

def formatLocation (source : SourceText) : String :=
  source.provision.referenceKey

/-- AI: An author sees the number of candidates, qualified names and their exact law-source position. -/
def describe (index : List Entry) (spelling : String) : String :=
  match lookup index spelling with
  | [] => s!"未登记术语：{spelling}"
  | meanings => String.intercalate "\n\n" <| meanings.map fun (entry, offers) =>
    let heading := match entry.organizationDefinition with
      | some definition => s!"{entry.spelling} · 共享定义：{definition} · 出现位置：{formatLocation entry.source}"
      | none => s!"{entry.spelling} · {entry.term.declaration} · {formatLocation entry.source}"
    let heading := if entry.sourceSegments.isEmpty then heading else heading ++ " · 结构推导，非独立原文引文"
    let listing := offers.map fun (offer, origin) =>
      s!"  {offer.declaration} · {formatLocation origin.source} · {offer.proposal}"
    let official := (officialInterpretations index entry.term).map fun (origin, declaration, citation) =>
      s!"  有权解释文书 · {declaration} · {formatLocation origin.source} · 「{citation.excerpt.text}」 · 核验于 {citation.checkedOn}"
    String.intercalate "\n" (s!"{heading} · {offers.length} 个候选" :: listing ++ official)

private def sourceSegmentsJson (segments : List SourceSegment) : List (String × Lean.Json) :=
  if segments.isEmpty then [] else [
    ("derived", Lean.toJson true),
    ("sourceSegments", .arr (segments.map fun segment => Lean.Json.mkObj [
      ("firstToken", Lean.toJson segment.firstToken), ("tokenCount", Lean.toJson segment.tokenCount),
      ("text", Lean.toJson segment.text)]).toArray)]

private def boundaryJson {basis : String} (point : CnLaw.TemporalValidity.LegalBoundary basis) : Lean.Json :=
  match point with
  | .date day => Lean.toJson day
  | .timed day tick precision => Lean.Json.mkObj [
      ("day", Lean.toJson day), ("tick", Lean.toJson tick),
      ("precision", Lean.toJson (match precision with
        | .hour => "hour" | .minute => "minute" | .second => "second"
        | .fractionalSecond => "fractionalSecond"))]

private def recordedWindowJson (window : CnLaw.TemporalValidity.RecordedWindow) : Lean.Json :=
  Lean.Json.mkObj ([("from", boundaryJson window.value.begins),
    ("until", match window.value.ending with
      | none => .null
      | some (stop, _) => boundaryJson stop)] ++
    if window.basis == "legal day" && window.value.begins.position.isNone &&
        !(window.value.ending.any (fun (stop, _) => stop.position.isSome)) then []
    else [("timeBasis", Lean.toJson window.basis)])

private def windowJson (item : String × Option CnLaw.TemporalValidity.RecordedWindow) : Lean.Json :=
  Lean.Json.mkObj [("edition", Lean.toJson item.1),
    ("window", item.2.map recordedWindowJson |>.getD .null)]

/-- AI: The editor-side index is data, not a Lean import required by any formalized article. -/
def toJson (index : List Entry)
    (verified : Lean.Name → List (Lean.Name × Lean.Name) := fun _ => []) : Lean.Json :=
  let locationsJson (entry : Entry) :=
    entry.fixedSources.toList.map fun sources =>
      ("printedSources", Lean.toJson (sources.map formatLocation))
  let offerJson (offer : Offer) (origin : Entry) :=
    let partners := (offer.proofNode.toList.flatMap verified).filterMap fun (baseline, proposed) =>
      if proposed == offer.declaration then some baseline else none
    let proofs := offer.evidence ++ partners.map fun baseline =>
      DifferenceLink.mk baseline offer.declaration origin.term origin.source
    Lean.Json.mkObj ([
    ("model", toString offer.declaration |> Lean.toJson),
    ("proposal", Lean.toJson offer.proposal),
    ("comparedWith", Lean.toJson ((offer.comparedWith ++ partners).eraseDups.map toString)),
    ("distinction", Lean.toJson offer.distinction),
    ("differenceProofs", .arr (proofs.map fun proof => Lean.Json.mkObj [
      ("baseline", Lean.toJson (toString proof.baseline)),
      ("proposed", Lean.toJson (toString proof.proposed)),
      ("term", Lean.toJson (toString proof.term.declaration)),
      ("source", Lean.toJson (formatLocation proof.source))]).toArray),
    ("source", Lean.toJson (formatLocation origin.source)),
    ("recordedWindows", .arr (origin.recordedWindows.map windowJson).toArray),
    ("quotation", Lean.toJson origin.source.quotation),
    ("firstToken", Lean.toJson origin.firstToken), ("tokenCount", Lean.toJson origin.tokenCount)] ++
    locationsJson origin ++
    (offer.proofNode.toList.map fun node => ("node", Lean.toJson (toString node))) ++
    (offer.parallelRole.toList.flatMap fun role =>
      [("parallelRole", Lean.toJson role.key),
       ("sourceNodes", Lean.toJson (offer.sourceNodes.map toString))]) ++
    (offer.requiredContext.toList.flatMap fun context =>
      [("requiredWindow", recordedWindowJson context.window),
       ("requiredContextSource", Lean.Json.mkObj
         [("location", Lean.toJson (formatLocation context.source)),
          ("quotation", Lean.toJson context.source.quotation)])]))
  let occurrenceJson (occurrence : Entry) := Lean.Json.mkObj ([
      ("termId", Lean.toJson (toString occurrence.term.declaration)),
      ("declaresTerm", Lean.toJson occurrence.declaresTerm),
      ("source", Lean.toJson (formatLocation occurrence.source)),
      ("quotation", Lean.toJson occurrence.source.quotation),
      ("firstToken", Lean.toJson occurrence.firstToken), ("tokenCount", Lean.toJson occurrence.tokenCount),
      ("recordedWindows", .arr (occurrence.recordedWindows.map windowJson).toArray)] ++
      locationsJson occurrence ++ sourceSegmentsJson occurrence.sourceSegments)
  let officialJson (entry : Entry) (declaration : Lean.Name)
      (origin : InterpretiveAuthority.VerifiedInterpretiveCitation) := Lean.Json.mkObj [
    ("declaration", Lean.toJson (toString declaration)),
    ("source", Lean.toJson (formatLocation entry.source)),
    ("quotation", Lean.toJson entry.source.quotation),
    ("firstToken", Lean.toJson entry.firstToken), ("tokenCount", Lean.toJson entry.tokenCount),
    ("sourceExcerpt", Lean.Json.mkObj [
      ("text", Lean.toJson origin.excerpt.text),
      ("startCharacter", Lean.toJson origin.excerpt.startCharacter),
      ("endCharacter", Lean.toJson origin.excerpt.endCharacter)]),
    ("kind", Lean.toJson (reprStr origin.basis.kind)), ("sourceTitle", Lean.toJson origin.basis.sourceTitle),
    ("documentNumber", Lean.toJson origin.basis.documentNumber),
    ("effectiveOn", Lean.toJson origin.effectiveOn), ("checkedOn", Lean.toJson origin.checkedOn),
    ("endDate", Lean.toJson origin.basis.endDate), ("scopeNote", Lean.toJson origin.basis.scopeNote)]
  -- Build the buckets once. Preserve authored order even when a lexical
  -- definition and a term declaration point to the same occurrence.
  let (terms, lexemes) := Id.run do
    let mut terms : Std.HashMap Lean.Name (Array (Nat × Entry)) := {}
    let mut lexemes : Std.HashMap Lean.Name (Array (Nat × Entry)) := {}
    for (origin, ordinal) in index.zipIdx do
      let key := origin.term.declaration
      terms := terms.insert key ((terms.getD key #[]).push (ordinal, origin))
      if let some lexical := origin.lexicalDefinition then
        let key := lexical.declaration
        lexemes := lexemes.insert key ((lexemes.getD key #[]).push (ordinal, origin))
    return (terms, lexemes)
  Lean.Json.arr <| ((declarations index).map fun entry =>
    let sameTerm := (terms.getD entry.term.declaration #[]).toList
    let official := sameTerm.filterMap fun (_, origin) =>
      origin.officialInterpretation.map fun (declaration, verified) =>
        officialJson origin declaration verified
    let sameLexeme := entry.lexicalDefinition.toList.flatMap fun lexical =>
      (lexemes.getD lexical.declaration #[]).toList.filter
        (fun (_, occurrence) => occurrence.term != entry.term)
    let occurrences := (sameTerm ++ sameLexeme).filterMap fun (ordinal, occurrence) =>
      if occurrence.officialInterpretation.isSome then none else some (ordinal, occurrence)
    let occurrences := (if sameLexeme.isEmpty then occurrences
      else occurrences.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
    let offers := sameTerm.flatMap fun (_, origin) => origin.models.map (·, origin)
    Lean.Json.mkObj ([
    ("id", Lean.toJson (toString entry.term.declaration)), ("term", Lean.toJson entry.spelling),
    ("source", Lean.toJson (formatLocation entry.source)),
    ("recordedWindows", .arr (entry.recordedWindows.map windowJson).toArray),
    ("quotation", Lean.toJson entry.source.quotation),
    ("firstToken", Lean.toJson entry.firstToken), ("tokenCount", Lean.toJson entry.tokenCount),
    ("models", .arr (offers.map fun (offer, origin) => offerJson offer origin).toArray)
  ] ++ sourceSegmentsJson entry.sourceSegments ++
    locationsJson entry ++
    (entry.printedProjection.toList.map fun projection =>
      let origins := sameTerm.filterMap fun (_, origin) =>
        if origin.declaresTerm && origin.printedProjection == some projection then some origin else none
      if entry.varyingTree then ("printedDefinitions", .arr (origins.map occurrenceJson).toArray)
      else ("printedSources", Lean.toJson (origins.map fun origin => formatLocation origin.source))) ++
    (entry.organizationDefinition.toList.map fun definition => ("definition", Lean.toJson (toString definition))) ++
    (entry.organizationKey.toList.map fun key => ("organizationKey", Lean.toJson key)) ++
    (entry.lexicalDefinition.toList.map fun lexical => ("lexical", lexical.toJson)) ++
    (if entry.interpretationSources.isEmpty then [] else
      [("interpretationSources", Lean.toJson (entry.interpretationSources.map fun t => toString t.declaration))]) ++
    (if official.isEmpty then [] else [("officialInterpretations", .arr official.toArray)]) ++
    (if entry.organizationDefinition.isSome || entry.lexicalDefinition.isSome || occurrences.length > 1
      then [("occurrences", .arr (occurrences.map occurrenceJson).toArray)] else []))).toArray

initialize indexTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `terminology_projection "Index a clause's declared terms and candidate models"

end Terminology

end CnLaw.Syntax
