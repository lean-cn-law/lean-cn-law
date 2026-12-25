import Linglib.Semantics.ClauseLinking
import Linglib.Syntax.Tree.Basic
import Linglib.Syntax.Projection.Tree
import Linglib.Syntax.Tree.Cat
import Linglib.Data.UD.DepRel
import CnLaw.Kernel.Quantitative.VotingThreshold
import CnLaw.Syntax.Temporal
import CnLaw.Syntax.Sentence
import CnLaw.Kernel.LegalModel.EditionBindings
import CnLaw.Kernel.LegalModel.TemporalQuery
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.InterpretiveAuthority.CitedSelection

/-! AI: A clause layout consumes its ordered review components; it never reparses or copies the quotation. -/
namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- AI: A node's model and presentation are produced by the same typed projection. -/
structure GeneratedNodeModel where
  Value : Type
  model : LegalModel Value

structure LeafProjection where
  anchor : Anchor
  review : ReviewTypeBinding
  generate : ReadingTree → (Instant : Type) → Option GeneratedNodeModel

inductive Layout where
  | token (slot : Option Lean.Name := none)
  | anchored (expected : Anchor)
  | projected (projection : LeafProjection)
  | span (count : Nat)
  | native (category : PhraseStructure.Cat) (kind : Option PhraseStructure.Tree.PhraseKind)
      (layout : Layout) (review : Option PhraseReview := none) (dependency : Option UD.DepRel := none)
  | phrase (kind : PhraseKind) (children : List Layout) (review : Option PhraseReview := none)
  deriving Inhabited

mutual
  def Layout.fill (layout : Layout) (tokens : List String) : Option (List Tree × List String) :=
    match layout, tokens with
    | .token slot, text :: rest => some ([.word text slot], rest)
    | .token _, [] => none
    | .anchored expected, text :: rest => some ([.word text (some expected.slot)], rest)
    | .anchored _, [] => none
    | .projected projection, text :: rest => some ([.word text (some projection.anchor.slot)], rest)
    | .projected _, [] => none
    | .native category kind layout note dependency, xs => do
      let ([RoseTree.node label children], tail) ← layout.fill xs | none
      let label : PhraseStructure.Tree.Label ReviewCategory String := match label with
        | .terminal c word => .terminal { c with linguistic := some category, dependency, review := note.orElse fun _ => c.review } word
        | .phrase c old => .phrase { c with linguistic := some category, dependency } (kind.getD old)
        | .trace n c => .trace n { c with linguistic := some category }
        | .bind n c => .bind n { c with linguistic := some category }
      return ([RoseTree.node label children], tail)
    | .span count, xs =>
      if count ≤ xs.length then some ((xs.take count).map (fun text => .word text), xs.drop count)
      else none
    | .phrase kind children note, xs => do
      let (trees, tail) ← Layout.fillList children xs
      let first :: rest := trees | none
      return ([.phrase kind first rest note], tail)
  def Layout.fillList (layouts : List Layout) (tokens : List String) :
      Option (List Tree × List String) :=
    match layouts with
    | [] => some ([], tokens)
    | first :: rest => do
      let (left, tail) ← first.fill tokens
      let (right, remaining) ← Layout.fillList rest tail
      return (left ++ right, remaining)
end

mutual
  def Layout.requiredAnchors : Layout → List Anchor
    | .anchored expected => [expected]
    | .projected projection => [projection.anchor]
    | .native _ _ layout _ _ => layout.requiredAnchors
    | .phrase _ children _ => Layout.requiredAnchorsList children
    | _ => []
  def Layout.requiredAnchorsList : List Layout → List Anchor
    | [] => []
    | first :: rest => first.requiredAnchors ++ Layout.requiredAnchorsList rest
end

def Layout.tree? (layout : Layout) (tokens : List String) : Option Tree := do
  let ([tree], []) ← layout.fill tokens | none
  if layout.requiredAnchors.all (fun expected =>
      tree.anchors.filter (fun anchor => anchor.slot == expected.slot) == [expected]) then
    some tree else none

mutual
  def Layout.indexedProjections (layout : Layout) (n : Nat) : Nat × List (Nat × LeafProjection) :=
    match layout with
    | .projected projection => (n + 1, [(n, projection)])
    | .token _ | .anchored _ => (n + 1, [])
    | .native _ _ layout _ _ => layout.indexedProjections n
    | .span count => (n + count, [])
    | .phrase _ children _ => Layout.indexedProjectionsList children n
  def Layout.indexedProjectionsList (layouts : List Layout) (n : Nat) :
      Nat × List (Nat × LeafProjection) :=
    match layouts with
    | [] => (n, [])
    | first :: rest =>
      let (k, left) := first.indexedProjections n
      let (stop, right) := Layout.indexedProjectionsList rest k
      (stop, left ++ right)
end

private def mapReviewValues (build : Nat → Component → Component)
    (n : Nat) : List (SourceComponent Component) → List (SourceComponent Component)
  | [] => []
  | x :: xs => { x with value := build n x.value } :: mapReviewValues build (n + 1) xs

private theorem mapReviewValues_keepsText (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).map SourceComponent.text =
      components.map SourceComponent.text := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

private theorem mapReviewValues_keepsNonempty (build : Nat → Component → Component)
    (n : Nat) (components : List (SourceComponent Component)) :
    (mapReviewValues build n components).all (fun c => !c.text.isEmpty) =
      components.all (fun c => !c.text.isEmpty) := by
  induction components generalizing n with
  | nil => rfl
  | cons x xs ih => simp [mapReviewValues, ih]

/-- AI: Install the model's generated review value at the same leaf position. Authors
supply the original review text but do not restate the leaf's semantic projection. -/
def Layout.bindReview (layout : Layout) (put : ReviewTypeBinding → Component → Component)
    (mapping : OrderedSourceMapping base Component) : OrderedSourceMapping base Component :=
  let nodes := (layout.indexedProjections 0).2
  let build := fun index component =>
    match nodes.find? (fun row => row.1 == index) with
    | some (_, projection) => put projection.review component
    | none => component
  ⟨mapReviewValues build 0 mapping.components,
    (mapReviewValues_keepsNonempty build 0 mapping.components).trans mapping.nonempty,
    congrArg String.join (mapReviewValues_keepsText build 0 mapping.components) |>.trans mapping.exactQuotation⟩

/-- AI: A reference keeps its typed value without making the containing article heterogeneous
at the type of its top-level query. -/
structure ArticleFieldUse where
  Value : Type
  reference : ClauseFieldUse Value
  slot : Lean.Name
  readingId : String
  readingLabel : String

/-- AI: A reference has an explicit anchor and belongs to one reading, not every model
sharing the same spelling. The identifier is the existing interpretation candidate's ID. -/
def ArticleFieldUse.of {Value : Type} (slot : Lean.Name)
    (reading : LegalModel (CnLaw.Interpretation.Candidate Case))
    (reference : ClauseFieldUse Value) : ArticleFieldUse :=
  ⟨Value, reference, slot, reading.expected.id, reading.reading.conclusion⟩

/-- AI: A typed subreading retained from a named candidate, not a synthetic parser interpretation. -/
structure ArticleSubreading where
  id : String
  Value : Type
  model : LegalModel Value

def ArticleSubreading.ofCandidate (model : LegalModel (CnLaw.Interpretation.Candidate Case)) :
    ArticleSubreading := ⟨model.expected.id, _, model⟩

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
  recordedWindows : List (String × Option CnLaw.TemporalValidity.ProvisionWindow) := []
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

/-- AI: Entry dates come from the editions actually retained by the authored sentence.
Missing or invalid edition evidence remains unknown. The window is textual validity,
not proof that a competing reading is legally applicable. -/
def Entry.withRetainedWindows [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (evidence : List (CnLaw.Edition.WindowEvidence Edition)) (retained : List Edition)
    (entry : Entry) : Entry :=
  { entry with recordedWindows := retained.map fun edition =>
      match family.reference? edition with
      | none => ("", none)
      | some ref => (ref.key, (family.windowFor? evidence ref).filter (·.validInterval)) }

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

private def formatLocation (source : SourceText) : String :=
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

private def windowJson (item : String × Option CnLaw.TemporalValidity.ProvisionWindow) : Lean.Json :=
  Lean.Json.mkObj [("edition", Lean.toJson item.1),
    ("window", match item.2 with
      | none => .null
      | some window => Lean.Json.mkObj [
        ("from", Lean.toJson window.begins),
        ("until", Lean.toJson (window.ending.map Prod.fst))])]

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
      [("requiredWindow", Lean.Json.mkObj [("from", Lean.toJson context.window.begins),
        ("until", Lean.toJson (context.window.ending.map Prod.fst))]),
       ("requiredContextSource", Lean.Json.mkObj
         [("location", Lean.toJson (formatLocation context.source)),
          ("quotation", Lean.toJson context.source.quotation)])]))
  let occurrenceJson (occurrence : Entry) := Lean.Json.mkObj ([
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

/-- AI: The semantic domain is registered with the type, not restated at each source node.
This is distinct from both the phrase's syntactic role and the shape of the projected model. -/
inductive ReviewForm where
  | set | qualifier | relation | propertyCategory
  deriving DecidableEq

def ReviewForm.labels : ReviewForm → String × String
  | .set => ("集合", "Set")
  | .qualifier => ("限定条件", "Qualifier")
  | .relation => ("关系", "Relation")
  | .propertyCategory => ("属性类别", "Property category")

class ReviewDomain (Object : Type) where
  key : String
  label : String
  labelEn : String
  form : Option ReviewForm := none

/-- AI: Bind the noun's actual object and derive its display domain. -/
def classifiedComponent [domain : ReviewDomain Object] (text explanation : String)
    (object : Object) (model : Object → Component)
    (facets : List ReviewScopeFacet := []) (ai : List CnLaw.Interpretation.ReviewAuthoredField := []) :
    SourceComponent Component :=
  ⟨text, domain.key, explanation, model object, facets, ai⟩

/-- AI: Review policies and terminology belong to a node's category metadata.
Neither is a constituent, and adding either must not shift Linglib positions. -/
structure ClauseCategory (Component : Type u) where
  linguistic : Option PhraseStructure.Cat := none
  dependency : Option UD.DepRel := none
  kind : Option PhraseKind := none
  conditionGrouping : Option ConditionGrouping := none
  conditionInput : Option Lean.Name := none
  /-- A generated edge, not a copy of the subject's condition or its value. -/
  conditionSubject : Option Lean.Name := none
  /-- The selected predicate's typed key, independent of the displayed review. -/
  conditionObject : Option CnLaw.Objects.ObjectId := none
  /-- The actual ObjectId model owned by this named source node.
  A bound value is not an assertion of reference, membership, or a condition.
  Each query derives its role from the realized syntax tree. -/
  objectBinding : Option (Lean.Name × CnLaw.Objects.ObjectId) := none
  /-- The typed referent of this argument's own bound node. The role and
  its governing clause are resolved from the realized tree, not copied
  onto a predicate's evidence binding. -/
  objectReferent : Option CnLaw.Objects.ObjectRef := none
  note : Option PhraseReview := none
  link : Option (Clause.Linking × Option Nat × Option Nat) := none
  tokenLayout : Layout := .token
  anchor : Option Anchor := none
  fields : List Lean.Name := []
  references : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => []
  terms : List (Terminology.TermId × Bool × List Terminology.Offer) := []
  termParts : List (Terminology.TermId × List String) := []
  interpretationSources : List Terminology.TermId := []
  ownedOrganization : Option (String × Lean.Name) := none
  lexicalTerm : Option CnLaw.Lexical.Definition := none
  reviews : List ((CnLaw.LawSource.SourceText → SourceComponent Component →
    Option (SourceComponent Component)) × (CnLaw.LawSource.SourceText → List ArticleSubreading)) := []

/-- AI: A category label that can be used directly in Linglib's `ltree%`. -/
def ClauseCategory.coordination : ClauseCategory Component :=
  { kind := some .coordination }

def ClauseCategory.sentence : ClauseCategory Component := { kind := some .sentence }
def ClauseCategory.predicate : ClauseCategory Component := { kind := some .predicate }
def ClauseCategory.modifier : ClauseCategory Component := { kind := some .modifier }
def ClauseCategory.nominal : ClauseCategory Component := { kind := some .nominal }

/-- AI: Forward Linglib's clause and lexical categories; law-specific metadata
does not define a parallel set of parts of speech. -/
def ClauseCategory.S : ClauseCategory Component :=
  { linguistic := some .S, kind := some .sentence }

def ClauseCategory.N : ClauseCategory Component :=
  { linguistic := some .N, kind := some .nominal }

def ClauseCategory.V : ClauseCategory Component :=
  { linguistic := some .V, kind := some .predicate }


/-- AI: The authored tree is a Linglib constituency tree. Its yield is the
single ordered sequence of typed statute tokens. -/
abbrev ClauseTree (Component : Type u) :=
  PhraseStructure.Tree (ClauseCategory Component) (SourceComponent Component)

/-- Source coordinates of a declared syntax alternative, derived from
the actual tree rather than re-entered as words by the author. -/
structure SyntaxCandidateOrigin where
  key : Lean.Name
  host : Nat × Nat
  modifiers : List (List (Nat × Nat))
  fromTargets : List (Nat × Nat)
  target : Nat × Nat
  deriving BEq

/-- A query entry for a named source payload, not another sentence field.
Its model and attachment evidence are derived from the realized source. -/
structure SourceQuery (Component : Type u) (Value : Type) where
  tree : ClauseTree Component
  reading : ConceptReading
  name : Lean.Name
  value : Value
  syntaxOrigins : Option (List SyntaxCandidateOrigin) := none

def SourceQuery.model (query : SourceQuery Component Value) : LegalModel Value :=
  ⟨query.reading, query.value⟩

def SourceQuery.field (query : SourceQuery Component Value) : ClauseField Value Value :=
  ⟨query.name, id⟩


namespace ClauseTree

def word (component : SourceComponent Component) : ClauseTree Component :=
  PhraseStructure.Tree.terminal {} component

/-- AI: A literal carries its original Linglib part of speech, independently
of its legal interpretation. Plain punctuation only records the text boundary. -/
def writtenToken (pos : UD.UPOS) (text : String) : ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.terminal { linguistic := some (.lex pos) }
    ⟨text, if pos == .PUNCT then "punctuation" else "", "", .term text, [], []⟩

/-- AI: Native phrases carry only the Linglib category and attachment. -/
def nativePhrase (pos : UD.UPOS) (attachment : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) : ClauseTree Component :=
  let category : ClauseCategory Component := { linguistic := some (.lex pos) }
  match attachment with
  | .adjunction => PhraseStructure.Tree.adjoin category children
  | .projection => PhraseStructure.Tree.node category children

/-- An attached clause preserves Linglib's clausal category rather than
treating the author syntax tag S as a lexical part of speech. -/
def nativeClause (attachment : PhraseStructure.Tree.PhraseKind)
    (children : List (ClauseTree Component)) : ClauseTree Component :=
  match attachment with
  | .adjunction =>
    PhraseStructure.Tree.adjoin { ClauseCategory.S with kind := some .modifier } children
  | .projection => PhraseStructure.Tree.node ClauseCategory.S children

def named (anchor : Anchor) (component : SourceComponent Component)
    (fields : List Lean.Name := []) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := .anchored anchor, anchor := some anchor, fields } component

def citing (anchor : Anchor) (component : SourceComponent Component)
    (resolve : CnLaw.LawSource.SourceText → List ArticleFieldUse) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := .anchored anchor, references := resolve } component

def projected (projection : Layout) (component : SourceComponent Component) : ClauseTree Component :=
  PhraseStructure.Tree.terminal { tokenLayout := projection } component

def phrase (kind : PhraseKind) (description : String) (children : List (ClauseTree Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : ClauseTree Component :=
  PhraseStructure.Tree.node { kind := some kind, note := some { description, model, examples, scope } } children

def linked (relation : Clause.Linking) (kind : PhraseKind) (description : String)
    (children : List (ClauseTree Component)) (supporting focal : Option Nat) : ClauseTree Component :=
  PhraseStructure.Tree.node
    { kind := some kind, note := some { description },
      link := some (relation, supporting, focal) } children

private def annotate (update : ClauseCategory Component → ClauseCategory Component) :
    ClauseTree Component → ClauseTree Component
  | RoseTree.node (.terminal c w) children => RoseTree.node (.terminal (update c) w) children
  | RoseTree.node (.phrase c k) children => RoseTree.node (.phrase (update c) k) children
  | RoseTree.node (.trace n c) children => RoseTree.node (.trace n (update c)) children
  | RoseTree.node (.bind n c) children => RoseTree.node (.bind n (update c)) children

/-- An input anchor is local to its source node. The query must resolve it
to evidence; the marker itself does not assert that evidence. -/
def withConditionInput (tree : ClauseTree Component) (name : Lean.Name)
    (conditionObject : Option CnLaw.Objects.ObjectId := none) : ClauseTree Component :=
  annotate (fun c => { c with conditionInput := some name, conditionObject }) tree

def withObjectBinding (tree : ClauseTree Component)
    (bound : Option (Lean.Name × CnLaw.Objects.ObjectId)) : ClauseTree Component :=
  annotate (fun c => { c with objectBinding := bound }) tree

def withObjectReferent (tree : ClauseTree Component) (referent : Option CnLaw.Objects.ObjectRef) :
    ClauseTree Component :=
  annotate (fun c => { c with objectReferent := referent }) tree

def withConditionSubject (tree : ClauseTree Component) (key : Lean.Name) : ClauseTree Component :=
  annotate (fun c => { c with conditionSubject := some key }) tree

def withConditionGrouping (tree : ClauseTree Component) (group : ConditionGrouping) :
    ClauseTree Component :=
  annotate (fun c => { c with conditionGrouping := some group }) tree

/-- Attach a Linglib clause relation to the existing node without rebuilding its
children or changing its original text, grammatical category, or review.
If supplied, the endpoints are zero-based positions among its immediate children. -/
def withClauseLink (tree : ClauseTree Component) (relation : Clause.Linking)
    (supporting focal : Option Nat := none) : ClauseTree Component :=
  annotate (fun c => { c with link := some (relation, supporting, focal) }) tree

/-- Canonical declaration identities on this precise source occurrence.
Adding an identity does not add a field to the public sentence model. -/
def withModelNames (tree : ClauseTree Component) (names : List Lean.Name) : ClauseTree Component :=
  annotate (fun cat => { cat with fields := (names ++ cat.fields).eraseDups }) tree

/-- Native clausal modifiers depend on a nominal or a non-core predicate role. -/
private def isClausalModifier (relation : UD.DepRel) : Bool :=
  match relation.kind with
  | .cell .nominalDependent .clause | .cell .nonCore .clause => true
  | _ => false

private def nativeClauseRole (tree : ClauseTree Component) (modifier : Bool) : PhraseKind :=
  if modifier then .modifier else
    match tree.value with
    | .phrase _ .adjunction => .modifier
    | _ => .sentence

/-- A native dependency belongs to the dependent node, not its category.
For a coordinated clause the external modifying role belongs to the group
and its direct members. The compiled review role is derived here once; the
native category and every child's own dependency remain unchanged. -/
def withDependency (tree : ClauseTree Component) (relation : UD.DepRel) : ClauseTree Component :=
  let tree := annotate (fun c => { c with dependency := some relation }) tree
  if tree.value.cat.linguistic != some .S then tree else
    let modifier := isClausalModifier relation
    let coordinated := tree.children.any (·.value.cat.dependency == some .conj)
    let role := if coordinated && modifier then .coordination else nativeClauseRole tree modifier
    let authored := annotate (fun c => { c with kind := some role }) tree
    if !coordinated then authored else
      RoseTree.node authored.value (authored.children.map fun child =>
        if child.value.cat.linguistic == some .S &&
            (child.value.cat.dependency.isNone || child.value.cat.dependency == some .conj) then
          annotate (fun c => { c with kind := some (nativeClauseRole child modifier) }) child
        else child)

/-- AI: Keep a typed leaf's review and source evidence, while adding the
native Linglib token category. The spelling is passed once from the header. -/
def writtenTokenUsing (pos : UD.UPOS) (text : String)
    (render : String → ClauseTree Component) : ClauseTree Component :=
  annotate (fun c => { c with linguistic := some (.lex pos) }) (render text)

/-- AI: Attach review prose to an existing constituent without changing its tree. -/
def withReview (node : ClauseTree Component) (description : String)
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : ClauseTree Component :=
  annotate (fun c => { c with note := some { description, model, examples, scope } }) node

def describe (node : ClauseTree Component) (description : String) : ClauseTree Component :=
  node.withReview description

/-- AI: Publish compatible claims next to their phrase. Reuse the same offers
for terminology export and review; no case or proof pair is synthesized. -/
def withParallelInterpretations (node : ClauseTree Component)
    (offers : List Terminology.Offer) : ClauseTree Component :=
  let scopes := offers.filterMap fun offer =>
    offer.parallelRole.map fun role => ("文义解释 · " ++ role.label, offer.proposal)
  annotate (fun category =>
    let note := category.note.map (fun note => { note with scope := note.scope ++ scopes })
    { category with note }) node

def terminology (node : ClauseTree Component) (term : Terminology.TermId)
    (declaresTerm : Bool) (models : List Terminology.Offer) : ClauseTree Component :=
  withParallelInterpretations (annotate (fun c => { c with terms := (term, declaresTerm, models) :: c.terms }) node) models

/-- Attach an explicit term export assembled from selected direct constituents.
The selectors record only the source pieces; they do not create word leaves. -/
def withTermParts (node : ClauseTree Component) (term : Terminology.TermId)
    (parts : List String) : ClauseTree Component :=
  annotate (fun c => { c with termParts := (term, parts) :: c.termParts }) node

/-- Cite interpretation ownership without adding an occurrence of another term,
duplicating its offers, or selecting a reading at this node. -/
def inheritInterpretations (node : ClauseTree Component)
    (sources : List Terminology.TermId) : ClauseTree Component :=
  annotate (fun category => { category with interpretationSources := sources }) node

/-- An exported proper name supplies the organization value at the same node.
It contributes metadata to that term, not a second organization term. -/
def indexOwnedOrganization (node : ClauseTree Component)
    (id : CnLaw.Objects.ObjectId) (definition : Lean.Name) : ClauseTree Component :=
  annotate (fun category => { category with ownedOrganization := some (id.key, definition) }) node

/-- AI: The typed object picks the lexical entry. Its three names are not inferred
by splitting text, and a matched word says nothing about adoption of a reading. -/
def indexLexical (node : ClauseTree Component) [CnLaw.Lexical.Identity Object] (object : Object) :
    ClauseTree Component :=
  match CnLaw.Lexical.Identity.definition object, node with
  | some entry, RoseTree.node (.terminal category token) children =>
    if token.text == entry.chinese then
      RoseTree.node (.terminal { category with lexicalTerm := some entry } token) children
    else node
  | _, _ => node

def editionReview (node : ClauseTree Component)
    (choose : CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component))
    (retained : CnLaw.LawSource.SourceText → List ArticleSubreading := fun _ => []) : ClauseTree Component :=
  annotate (fun c => { c with reviews := c.reviews ++ [(choose, retained)] }) node

end ClauseTree

/-- AI: An edition can select a checked child, an explicitly absent child, or no unique
registered alternative. An unresolved child must never be treated as absent. -/
abbrev RetainedNode (Edition : Type) (Component : Type u) :=
  Edition → Option (Option (ClauseTree Component))

structure RetainedNode.Branch (Edition : Type) (Component : Type u) where
  first : Edition
  through : Option Edition
  node : Option (ClauseTree Component)

def RetainedNode.fixed (node : ClauseTree Component) : RetainedNode Edition Component :=
  fun _ => some (some node)

/-- Resolve the edition type from the existing instrument's family. -/
def RetainedNode.fixedFor (_ : CnLaw.Edition.Family Edition)
    (node : ClauseTree Component) : RetainedNode Edition Component :=
  RetainedNode.fixed node

/-- AI: Use the same registered range semantics as an article or sentence. The
explicit end may not leap over a gap of unverified edition windows. -/
def RetainedNode.byEdition [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (branches : List (RetainedNode.Branch Edition Component)) : RetainedNode Edition Component :=
  let family := defaults.family
  let ranges : List (Option (List Edition) × Option (ClauseTree Component)) :=
    branches.map fun branch =>
      let editions := match branch.through with
        | none => some (family.recordedFrom defaults.windows branch.first)
        | some last => do
          let interval ← family.between? branch.first last
          let _ ← family.retainedWindow? defaults.windows interval
          some interval
      (editions, branch.node)
  fun edition =>
    if ranges.any (fun (editions, _) => (editions.getD []).isEmpty) then none
    else match ranges.filter (fun (editions, _) => (editions.getD []).contains edition) with
      | [(_, child)] => some child
      | _ => none

/-- A node interval is relative to its sentence. Only a verified edition
outside the interval is absent. Unknown or reversed bounds fail selection. -/
def RetainedNode.within [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (editions : List Edition) (first last : Option Edition)
    (node : RetainedNode Edition Component)
    (_window : (defaults.family.retainedWindow? defaults.windows editions).isSome = true := by decide) :
    RetainedNode Edition Component :=
  let start := (first.map editions.idxOf).getD 0
  let stop := (last.map editions.idxOf).getD (editions.length - 1)
  fun edition =>
    let index := editions.idxOf edition
    if stop >= editions.length || start > stop || index >= editions.length then none
    else if start <= index && index <= stop then node edition else some none

def RetainedNode.during [DecidableEq Edition] (defaults : CnLaw.Edition.ArticleDefaults Edition)
    (editions : List Edition) (first last : Option Edition) (node : ClauseTree Component)
    (window : (defaults.family.retainedWindow? defaults.windows editions).isSome = true := by decide) :
    RetainedNode Edition Component :=
  within defaults editions first last (fixed node) window

/-- AI: Assemble the children only after edition selection. A missing or
ambiguous child fails assembly; only an explicitly absent child is omitted.
The caller's native constructor preserves the parent's category and annotations. -/
def RetainedNode.assemble (children : List (RetainedNode Edition Component))
    (build : List (ClauseTree Component) → ClauseTree Component) :
    RetainedNode Edition Component :=
  fun edition => do
    let selected ← children.mapM (fun child => child edition)
    pure (some (build (selected.filterMap id)))

def RetainedNode.phrase (kind : PhraseKind) (description : String)
    (children : List (RetainedNode Edition Component))
    (model : Option Lean.Name := none) (examples : List (String × Lean.Name) := [])
    (scope : List (String × String) := []) : RetainedNode Edition Component :=
  assemble children fun selected => .phrase kind description selected model examples scope

/-- AI: A typed phrase composes meaning and review syntax from the same operands.
The semantic projection does not reparse the words or use their display labels. -/
structure ComposedPhrase (Component : Type u) (Value : Type v) where
  syntaxTree : ClauseTree Component
  value : Value

def ComposedPhrase.word (value : Value)
    (render : Value → SourceComponent Component) : ComposedPhrase Component Value :=
  ⟨.word (render value), value⟩

def ComposedPhrase.binary (kind : PhraseKind) (description : String)
    (left : ComposedPhrase Component Left) (right : ComposedPhrase Component Right)
    (compose : Left → Right → Value) : ComposedPhrase Component Value :=
  ⟨.phrase kind description [left.syntaxTree, right.syntaxTree],
    compose left.value right.value⟩

/-- AI: The alternatives have equal syntactic status; the connective remains in source order. -/
def ComposedPhrase.alternatives (description : String)
    (left : ComposedPhrase Component Left) (connective : ClauseTree Component)
    (right : ComposedPhrase Component Right) (join : Left → Right → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .disjunction .coordination description [left.syntaxTree, connective, right.syntaxTree]
      none none,
    join left.value right.value⟩

/-- AI: Keep the condition and consequence in one tree. Indices are positions
among the immediate children, including authored markers and punctuation. -/
def ComposedPhrase.conditional (description : String)
    (leading : List (ClauseTree Component)) (condition : ComposedPhrase Component Condition)
    (separator : List (ClauseTree Component)) (consequence : ComposedPhrase Component Consequence)
    (trailing : List (ClauseTree Component)) (assemble : Condition → Consequence → Value) :
    ComposedPhrase Component Value :=
  ⟨.linked .conditional .sentence description
      (leading ++ [condition.syntaxTree] ++ separator ++ [consequence.syntaxTree] ++ trailing)
      (some leading.length) (some (leading.length + 1 + separator.length)),
    assemble condition.value consequence.value⟩

/-- AI: A display role is derived from the native tree, not stored as a
second syntax field. Older non-native labels remain readable. -/
def ClauseTree.reviewPhraseKind
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (hasConjunct : Bool) : Option PhraseKind :=
  label.cat.kind.orElse fun _ =>
    match label with
    | .phrase { linguistic := some (.lex pos), .. } attachment =>
      if hasConjunct then some .coordination else
        match attachment with
        | .adjunction => some .modifier
        | .projection =>
          match pos with
          | .NOUN | .PROPN => some .nominal
          | .VERB | .AUX | .ADJ => some .predicate
          | _ => none
    | _ => none

/-- An endpoint is local to this sentence. Count matching nodes rather than
spellings or aliases, so two labels on one node do not create ambiguity. -/
private def hasSyntaxReference
    (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
    (name : Lean.Name) : Bool :=
  let c := label.cat
  (c.note.any fun note => note.syntaxRef == some name) ||
  (c.terms.any fun entry =>
    match entry.1.declaration with | .str _ suffix => Lean.Name.mkSimple suffix == name | _ => false) ||
  (match c.tokenLayout with | .projected p => p.anchor.slot == name | _ => false)

private def ClauseTree.syntaxReferenceMatches (node : ClauseTree Component) (name : Lean.Name) :
    List (ClauseTree Component) :=
  node.subtrees.filter fun part => hasSyntaxReference part.value name

/-- Source-coordinate identity is independent of names and unary wrappers. -/
private abbrev CandidateSpan := Nat × Nat

private def spanOverlap (a b : CandidateSpan) : Bool :=
  a.1 < b.2 && b.1 < a.2

/-- Pair native occurrence addresses with the half-open interval in the
printed token sequence. Structural leaves such as traces consume no tokens. -/
private def sourceOccurrences (node : ClauseTree Component) :
    List (GornAddress × CandidateSpan ×
      PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :=
  let walk := node.fold fun label children => fun (path : GornAddress) (start : Nat) =>
    let (finish, entries) := children.zipIdx.foldl (fun (cursor, entries) (child, i) =>
      let (next, found) := child (path * ⟨[i]⟩) cursor
      (next, entries ++ found)) (start + (if label.terminal?.isSome then 1 else 0), [])
    (finish, (path, (start, finish), label) :: entries)
  (walk ⟨[]⟩ 0).2

private def candidateLocations (node : ClauseTree Component) :
    List (CandidateSpan × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) :=
  (sourceOccurrences node).map Prod.snd

/-- Source gaps between a direct conjunct and its preceding sibling.
The native relation provides the scope; punctuation is not a legal operator. -/
private def candidateCoordinationGaps (node : ClauseTree Component) :
    List (CandidateSpan × String) :=
  let isMarker := fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component)) =>
    label.terminal?.isSome &&
      match label.cat.linguistic with
      | some (.lex .PUNCT) | some (.lex .CCONJ) => true
      | _ => false
  let walk : Nat → Nat × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component) ×
      List (CandidateSpan × String) := node.fold fun label children => fun start =>
    let (finish, direct, nested) := children.foldl
      (fun (cursor, direct, nested) child =>
        let (last, childLabel, gaps) := child cursor
        (last, direct ++ [((cursor, last), childLabel)], nested ++ gaps))
      (start + (if label.terminal?.isSome then 1 else 0),
        ([] : List (CandidateSpan × PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))),
        ([] : List (CandidateSpan × String)))
    let gaps : List (CandidateSpan × String) := direct.zipIdx.filterMap fun ((_, right), index) =>
      if right.cat.dependency != some .conj then none else
        let previous := (direct.take index).reverse
        let markers := previous.takeWhile (isMarker ∘ Prod.snd)
        match markers.getLast?, markers.head? with
        | some first, some last =>
          if markers.length >= previous.length then none else
            let text := String.join (markers.reverse.filterMap fun (_, marker) =>
              marker.terminal?.map (fun word => word.2.text))
            some ((first.1.1, last.1.2), text)
        | _, _ => none
    (finish, label, nested ++ gaps)
  (walk 0).2.2

/-- Check this attachment delta against the same edition's tree, not against
the displayed names. The delta retains the original word leaves. It does not
prove that either analysis is preferable or has a different legal effect. -/
def ClauseTree.syntaxReferenceProblems (node : ClauseTree Component) : List String := Id.run do
  let located := candidateLocations node
  let active := located.flatMap fun (span, part) =>
    part.cat.note.toList.flatMap fun note =>
      note.syntaxCandidates.map fun candidate => (span, candidate)
  if active.isEmpty then return []
  let resolve := fun name =>
    match located.filter (fun (_, part) => hasSyntaxReference part name) with
    | [(span, _)] => some span
    | _ => none
  let refs := (active.flatMap fun (_, candidate) =>
    candidate.modifiers.flatten ++ candidate.fromTargets ++ [candidate.target]).eraseDups
  let unavailable := refs.filterMap fun name => match (node.syntaxReferenceMatches name).length with
    | 0 => some s!"missing syntax candidate reference `{name}`"
    | 1 => none
    | n => some s!"ambiguous syntax candidate reference `{name}` ({n} matching nodes)"
  if !unavailable.isEmpty then return unavailable
  let keys := active.filterMap (fun (_, candidate) => candidate.key)
  if keys.length != active.length then return ["syntax candidate needs a key"]
  if keys.eraseDups.length != keys.length then return ["duplicate syntax candidate key"]
  return active.flatMap fun (host, candidate) =>
    let groups := if candidate.modifiers.isEmpty then [[host]]
      else candidate.modifiers.map (·.filterMap resolve)
    let pieces := groups.flatten
    let sourceTargets := candidate.fromTargets.filterMap resolve
    let target := resolve candidate.target |>.getD (0, 0)
    let empty := fun span : CandidateSpan => span.1 == span.2
    let paired := (groups.zip sourceTargets).any fun (parts, current) =>
      parts.any (fun part => spanOverlap part current)
    let hasDuplicates := (pieces.zipIdx).any fun (left, i) =>
      (pieces.drop (i + 1)).any (spanOverlap left)
    let continuous := groups.all fun group =>
      (group.zip (group.drop 1)).all fun (left, right) => left.2 == right.1
    (if sourceTargets.length != groups.length then ["syntax candidate needs one current target per modifier group"] else []) ++
    (if candidate.reason.trimAscii.isEmpty then ["syntax candidate needs a stated reason"] else []) ++
    (if groups.any (·.isEmpty) || (pieces ++ sourceTargets ++ [target]).any empty then
      ["syntax candidate has an empty source span"] else []) ++
    (if hasDuplicates || !continuous then ["syntax candidate modifier pieces must be disjoint and contiguous within each group"] else []) ++
    (if paired || pieces.any (fun span => spanOverlap span target) then
      ["syntax candidate attaches a source span to an overlapping target"] else []) ++
    (if !sourceTargets.isEmpty && sourceTargets.all (· == target) then
      ["syntax candidate changes no attachment"] else [])

/-- Inference never falls back to the default after an explicit failed choice. -/
inductive SyntaxSelectionError where
  | invalidCandidateTree | unknownCandidate | noRuleForCandidate
  deriving DecidableEq, Repr

/-- Evidence distinguishes the chosen model on the same input, or proves that
the selected observation is unchanged. The latter does not fabricate a counterexample. -/
inductive SyntaxModelEvidence {Model Input Output : Type} (observe : Model → Input → Output) (defaultModel alternative : Model) where
  | equivalent (proof : ∀ input, observe alternative input = observe defaultModel input)
  | different (input : Input) (proof : observe alternative input ≠ observe defaultModel input)

structure SyntaxModelAlternative {Model Input Output : Type} (defaultModel : Model) (observe : Model → Input → Output) where
  key : Lean.Name
  model : Model
  evidence : SyntaxModelEvidence observe defaultModel model

/-- Enumerate the checked syntax alternatives of this edition. Existence here
does not claim that a typed rule has been supplied. -/
def ClauseTree.checkedSyntaxCandidates (tree : ClauseTree Component) :
    Except SyntaxSelectionError (List LocalSyntaxCandidate) := do
  unless tree.syntaxReferenceProblems.isEmpty do throw .invalidCandidateTree
  return tree.subtrees.flatMap fun part =>
    part.value.cat.note.toList.flatMap (·.syntaxCandidates)

/-- The resolved paths and printed spans of the same candidate, computed
from the actual source references. Paths are never reused across trees. -/
structure ResolvedSyntaxAttachment where
  origin : SyntaxCandidateOrigin
  host : GornAddress
  modifiers : List (List GornAddress)
  fromTargets : List GornAddress
  target : GornAddress

def ClauseTree.resolvedSyntaxAttachments? (tree : ClauseTree Component) :
    Option (List ResolvedSyntaxAttachment) := do
  let .ok _ := tree.checkedSyntaxCandidates | none
  let occurrences := sourceOccurrences tree
  let resolve (ref : Lean.Name) : Option (GornAddress × CandidateSpan) :=
    match occurrences.filter (fun (_, _, label) => hasSyntaxReference label ref) with
    | [(path, span, _)] => some (path, span)
    | _ => none
  (occurrences.flatMap fun (path, span, label) =>
    (label.cat.note.toList.flatMap (·.syntaxCandidates)).map ((path, span), ·)).mapM fun (host, candidate) => do
      let key ← candidate.key
      let modifiers ← if candidate.modifiers.isEmpty then some [[host]]
        else candidate.modifiers.mapM (·.mapM resolve)
      let fromTargets ← candidate.fromTargets.mapM resolve
      let target ← resolve candidate.target
      return ⟨⟨key, host.2, modifiers.map (·.map Prod.snd), fromTargets.map Prod.snd, target.2⟩,
        host.1, modifiers.map (·.map Prod.fst), fromTargets.map Prod.fst, target.1⟩

/-- Capture the original endpoints using the same checked candidate
locations. A later supplied realization cannot silently move a reference
to a different span of otherwise identical text. -/
def ClauseTree.syntaxOrigins? (tree : ClauseTree Component) : Option (List SyntaxCandidateOrigin) :=
  (tree.resolvedSyntaxAttachments?).map (·.map ResolvedSyntaxAttachment.origin)

/-- Use the actual declaration and its source-derived attachment evidence.
No author-supplied parallel list of candidate endpoints is needed. -/
def SourceQuery.forNode (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) : SourceQuery Component Value :=
  ⟨tree, reading, name, value, tree.syntaxOrigins?⟩

@[simp] theorem SourceQuery.forNode_value (tree : ClauseTree Component) (reading : ConceptReading)
    (name : Lean.Name) (value : Value) : (SourceQuery.forNode tree reading name value).value = value := rfl

/-- An edition query exposes the actual selected typed model and reading. -/
def SourceQuery.forModel (tree : ClauseTree Component) (name : Lean.Name)
    (model : LegalModel Value) : SourceQuery Component (LegalModel Value) :=
  SourceQuery.forNode tree model.reading name model

/-- Verify the ordered, source-present endpoints used by a rule for a candidate.
Reject duplicate occurrences of an expected quotation: spelling is only an
assertion about an already resolved node, never a way to choose between nodes.
Unary wrappers around one occurrence do not create a second source span. -/
def ClauseTree.matchesSyntaxAttachment (tree : ClauseTree Component) (key : Lean.Name)
    (modifiers : List (List String)) (current : List String) (target : String) : Bool := Id.run do
  let .ok alternatives := tree.checkedSyntaxCandidates | return false
  let [candidate] := alternatives.filter (·.key == some key) | return false
  let locations := candidateLocations tree
  let tokens := (PhraseStructure.Tree.yield tree).map SourceComponent.text
  let spelling := fun (span : CandidateSpan) =>
    String.join ((tokens.drop span.1).take (span.2 - span.1))
  let matchesEndpoint := fun (ref : Lean.Name) (expected : String) =>
    match locations.filter (fun (_, label) => hasSyntaxReference label ref) with
    | [(span, _)] => spelling span == expected &&
        ((locations.map Prod.fst).filter (fun other => spelling other == expected)).eraseDups == [span]
    | _ => false
  let matchesList := fun (refs : List Lean.Name) (expected : List String) =>
    refs.length == expected.length && (refs.zip expected).all (fun (ref, text) => matchesEndpoint ref text)
  return candidate.modifiers.length == modifiers.length &&
    (candidate.modifiers.zip modifiers).all (fun (refs, texts) => matchesList refs texts) &&
    matchesList candidate.fromTargets current && matchesEndpoint candidate.target target

/-- Verify the structural candidate on this tree before looking up its typed
model. A syntax-only candidate is visible but explicitly unavailable to reasoning.
The caller supplies the tree for the selected edition. -/
def ClauseTree.selectSyntaxModel {Component : Type u} {Model Input Output : Type} (tree : ClauseTree Component) (key : Option Lean.Name)
    (defaultModel : Model) {observe : Model → Input → Output}
    (alternatives : List (SyntaxModelAlternative defaultModel observe)) :
    Except SyntaxSelectionError Model := do
  let some name := key | return defaultModel
  let candidates ← tree.checkedSyntaxCandidates
  unless candidates.any (fun candidate => candidate.key == some name) do throw .unknownCandidate
  match alternatives.filter (·.key == name) with
  | [alternative] => return alternative.model
  | [] => throw .noRuleForCandidate
  | _ => throw .invalidCandidateTree

private def validateSyntaxReferences (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    Lean.Elab.Command.CommandElabM Unit := do
  let problems := tree.syntaxReferenceProblems
  unless problems.isEmpty do
    throwError "{key}: {String.intercalate "; " problems}"

def ClauseTree.layout (node : ClauseTree Component) : Layout :=
  let resolve := fun (name : Lean.Name) =>
    match node.syntaxReferenceMatches name with
    | [part] => some (String.join (PhraseStructure.Tree.yield part |>.map SourceComponent.text))
    | _ => none
  (node.fold fun (label : PhraseStructure.Tree.Label (ClauseCategory Component) (SourceComponent Component))
      (children : List (Layout × Bool × List (SourceComponent Component))) =>
    let tokens := label.terminal?.toList.map (·.2) ++ children.flatMap (·.2.2)
    let alternatives := (label.cat.note.toList.flatMap (·.syntaxCandidates)).filterMap fun candidate => do
      let modifiers ← if candidate.modifiers.isEmpty then
        some [String.join (tokens.map SourceComponent.text)]
        else candidate.modifiers.mapM fun refs => (refs.mapM resolve).map String.join
      let target ← resolve candidate.target
      let evidence ← if candidate.modifiers.length < 2 then some "" else do
        let locations := candidateLocations node
        let resolveSpan := fun name =>
          match locations.filter (fun (_, label) => hasSyntaxReference label name) with
          | [(span, _)] => some span
          | _ => none
        let spans ← candidate.modifiers.mapM (·.mapM resolveSpan)
        let gaps := candidateCoordinationGaps node
        pure (String.join ((spans.zip (spans.drop 1)).zipIdx.flatMap
          fun ((left, right), index) =>
            match left.getLast?, right.head? with
            | some a, some b => gaps.filterMap fun (gap, text) =>
                if a.2 == gap.1 && b.1 == gap.2 then
                  some s!"第{index + 1}、{index + 2}项之间有「{text}」，"
                else none
            | _, _ => []))
      let subjects := String.join (modifiers.map fun text => s!"「{text}」")
      let action := if modifiers.length == 1 then "也可直接修饰" else "并列修饰"
      pure ("句法候选（非默认）", s!"{subjects}{action}「{target}」。{evidence}{candidate.reason}")
    let note := if alternatives.isEmpty then label.cat.note else
      let note := label.cat.note.getD { description := "" }
      some { note with scope := note.scope ++ alternatives }
    let layout := match ClauseTree.reviewPhraseKind label (children.any (·.2.1)) with
      | some kind => .phrase kind (children.map Prod.fst) note
      | none => label.cat.tokenLayout
    let layout := match label, label.cat.linguistic with
      | .phrase _ kind, some category => Layout.native category (some kind) layout (dependency := label.cat.dependency)
      | .terminal _ _, some category => Layout.native category none layout note label.cat.dependency
      | _, _ => layout
    (layout, label.cat.dependency == some .conj, tokens)).1

/-- Bind the already-typed value to the selected tree. Only a missing
occurrence gives explicit absence; ambiguity or a role mismatch is an error. -/
def ClauseTree.boundValueAt (node : ClauseTree Component)
    (anchor : Anchor) (value : Value) : Option (Option Value) :=
  match node.layout.requiredAnchors.filter (fun found => found.slot == anchor.slot) with
  | [] => some none
  | [found] => if found == anchor then some (some value) else none
  | _ => none

/-- An edition-selected action marker must be on its actual source word.
Missing slots remain absent, while a moved or duplicated slot fails closed. -/
def ClauseTree.boundWordValueAt (node : ClauseTree Component)
    (anchor : Anchor) (spelling : String) (value : Value) : Option (Option Value) := do
  match ← node.boundValueAt anchor value with
  | none => return none
  | some bound =>
    let [(_, word)] := (PhraseStructure.Tree.terminals node).filter (fun (category, _) =>
      category.tokenLayout.requiredAnchors.any (fun candidate => candidate.slot == anchor.slot))
      | none
    guard (word.text == spelling)
    return some bound

/-- A first conjunct may enter or leave the phrase between printings.
Only direct, selected siblings can turn a lexical phrase into a coordination. -/
def Anchor.inSelection (a : Anchor) (hasConjunct : Bool) : Anchor :=
  if hasConjunct && a.role != .sentence then { a with role := .coordination } else a

/-- Specialize both copies of the lexical anchor after edition filtering.
The role kept by the reader is independent of this assembled occurrence. -/
def ClauseTree.selectConjuncts (tree : ClauseTree Component) : ClauseTree Component :=
  if !tree.children.any (·.value.cat.dependency == some .conj) then tree else
    RoseTree.node tree.value (tree.children.map fun child =>
      match child.value with
      | .terminal cat word =>
        match cat.anchor, cat.tokenLayout with
        | some a, .anchored b =>
          if a == b then
            let selected := a.inSelection true
            RoseTree.node (.terminal { cat with anchor := some selected, tokenLayout := .anchored selected } word) child.children
          else child
        | _, _ => child
      | _ => child)

/-- Actual lexical occurrences indexed once for a retained sentence evaluation.
Keep every duplicate and the independently computed direct-parent roles. -/
def ClauseTree.localAnchorIndex (tree : ClauseTree Component) :
    List (Anchor × Option PhraseKind × Option PhraseKind × Bool) :=
  tree.subtrees.flatMap fun parent =>
    let coordinated := parent.children.any (·.value.cat.dependency == some .conj)
    let role := ClauseTree.reviewPhraseKind parent.value coordinated
    let base := ClauseTree.reviewPhraseKind parent.value false
    parent.children.filterMap fun child =>
      child.value.cat.anchor.map fun actual => (actual, role, base, coordinated)

/-- Match the authored role against the indexed selected occurrence. Missing,
ambiguous and misattached slots retain their different outcomes. -/
def ClauseTree.localIndexedValueAt
    (index : List (Anchor × Option PhraseKind × Option PhraseKind × Bool))
    (anchor : Anchor) (value : Value) : Option (Option Value) := do
  match index.filter (fun hit => hit.1.slot == anchor.slot) with
  | [] => return none
  | [(actual, some role, base, coordinated)] =>
    let selected := anchor.inSelection coordinated
    guard (actual == selected && role == selected.role)
    guard (anchor.role == .coordination || base == some anchor.role)
    return some value
  | _ => none

/-- Read only a direct lexical child of its actual parent. -/
def ClauseTree.localValueAt (tree : ClauseTree Component) (anchor : Anchor) (value : Value) :
    Option (Option Value) :=
  ClauseTree.localIndexedValueAt tree.localAnchorIndex anchor value

/-- An edition-selected node, retaining the spelling, typed binding, and
whether the author attached the phrase as a modifier. -/
structure SelectedNode (Value : Type u) where
  spelling : String := ""
  binding : Option Value := none
  isModifier : Bool := false
  adjunctDistribution : AdjunctDistribution := .unresolved
  sourceAddress : Option (Nat × CnLaw.LawSource.ArticlePosition) := none
  isPunctuation : Bool := false
  isCoordinator : Bool := false

/-- A typed numbered phrase can determine the enclosing sentence model.
The evaluator receives only edition-selected values and their actual anchors. -/
class NumberedSentence (Context Operand : Type) (Value : outParam Type) where
  conclusion : String
  scopeNote : String
  evaluate : Context → List (String × RoseTree (SelectedNode Operand)) → Option Value

/-- Preserve the actual item order and phrase boundaries for a typed collection.
Readers identify words in the selected tree before this projection; punctuation
and scopes come from that same tree. -/
def ClauseTree.numberedSelection (tree : ClauseTree Component)
    (members : List (Anchor × Value)) :
    Option (List (String × RoseTree (SelectedNode Value))) := do
  let Reader := List (Anchor × Value) → RoseTree (SelectedNode Value) × List (Anchor × Value)
  let project := tree.fold (β := Reader) fun label children remaining =>
      let (payload, remaining) := match label, remaining with
        | .terminal cat word, _ =>
          let token : SelectedNode Value :=
            { spelling := word.text
              isPunctuation := cat.linguistic == some (.lex .PUNCT)
              isCoordinator := cat.linguistic == some (.lex .CCONJ) }
          match remaining with
          | (anchor, value) :: rest =>
            if cat.anchor.any (fun actual => Anchor.slot actual == Anchor.slot anchor) then
              ({ token with binding := some value }, rest)
            else (token, remaining)
          | [] => (token, [])
        | .phrase category kind, _ =>
          ({ isModifier := kind == .adjunction
             adjunctDistribution := (category.note.map (·.adjunctDistribution)).getD .unresolved
             sourceAddress := category.note.bind (·.sourceAddress) }, remaining)
        | _, _ => ({}, remaining)
      let (projected, rest) := children.foldl (fun (seen, pending) (visit : Reader) =>
        let (child, pending) := visit pending
        (child :: seen, pending)) ([], remaining)
      (RoseTree.node payload projected.reverse, rest)
  let (selected, []) := project members | none
  let item (node : RoseTree (SelectedNode Value)) := do
    let (article, .sentence paragraph sentence path) ← node.value.sourceAddress | none
    let number ← path.getLast?
    guard (node.subtrees.any (·.value.binding.isSome))
    -- Leading punctuation is retained for display. Only the source address
    -- identifies the item, including in an archive with no printed label.
    let label := (node.children.head?.filter (·.value.isPunctuation)).map (·.value.spelling)
    return ((article, paragraph, sentence, path.dropLast), number, label.getD "", node)
  let candidate := selected.subtrees.filterMap fun parent => do
    guard (parent.children.length > 1)
    let items ← parent.children.mapM item
    let (owner, _, _, _) ← items.head?
    guard (items.all (fun (address, _, _, _) => address == owner))
    guard (items.map (fun (_, number, _, _) => number) == List.range' 1 items.length)
    guard ((parent.subtrees.filter (·.value.binding.isSome)).length == members.length)
    return items.map (fun (_, _, label, node) => (label, node))
  let [items] := candidate | none
  return items

/-- Render a boundary note only on a direct, final punctuation leaf of
    the selected sentence. Neither the spelling nor punctuation inside a
    subordinate phrase determines where a sentence ends. -/
def ClauseTree.components (node : ClauseTree Component) : List (SourceComponent Component) :=
  let words := PhraseStructure.Tree.yield node
  if node.value.cat.linguistic != some .S then words else
  match node.children.getLast? with
  | some (.node (.terminal cat _) []) =>
    if cat.linguistic != some (.lex .PUNCT) || cat.dependency.isSome then words else
    words.modify (words.length - 1) fun word =>
      if !word.explanation.isEmpty || !word.scopeFacets.isEmpty then word else
      { word with explanation := "标点位于本句末尾。"
                  scopeFacets := [⟨"句法范围", "只标记本句边界；法律适用范围见整句节点。"⟩] }
  | _ => words

def ClauseTree.references (source : CnLaw.LawSource.SourceText) (node : ClauseTree Component) :
    List ArticleFieldUse :=
  node.fold fun label children => label.cat.references source ++ children.flatten

private def ClauseTree.standaloneSeparator (node : ClauseTree Component) : Bool :=
  node.value.terminal?.isSome && match node.value.cat.linguistic with
  | some (.lex .CCONJ) | some (.lex .SCONJ) | some (.lex .PUNCT) => true
  | _ => false

/-- A shared-head modifier exposes its directly coordinated members, never
arbitrary descendants. A final particle closes the modifier, not a term part. -/
private def ClauseTree.sharedHeadModifierMembers (node : ClauseTree Component) :
    List (Nat × ClauseTree Component) := Id.run do
  if !(match node.value with | .phrase _ .adjunction => true | _ => false) then
    return []
  let mut members : List (Nat × ClauseTree Component) := []
  let mut position : Nat := 0
  for rawChild in node.children do
    let child : ClauseTree Component := rawChild
    let cat := child.value.cat
    let isParticle := child.value.terminal?.isSome && cat.linguistic == some (.lex .PART)
    if !child.standaloneSeparator && !isParticle then
      members := members ++ [(position, child)]
    position := position + child.components.length
  match members with
  | (_, head) :: next :: rest =>
    if head.value.cat.dependency.isNone &&
        (next :: rest).all (fun (_, child) => child.value.cat.dependency == some .conj) then
      return members
    else return []
  | _ => return []

/-- A segmented export reuses ordinary constituents. A bare conjunction or
punctuation mark separates parts, but is not one of the term's constituents.
A whole constituent may still include internal punctuation or conjunctions. -/
private def termParts (first : Nat) (children : List (ClauseTree Component))
    (selectors : List String) : Except String (List Terminology.SourceSegment) := do
  if selectors.length < 2 then throw "need at least two parts"
  let mut offset := first
  let mut segments : List (Terminology.SourceSegment × Bool) := []
  for child in children do
    let tokens := child.components
    segments := (⟨offset, tokens.length, String.join (tokens.map (·.text))⟩,
      child.standaloneSeparator) :: segments
    for (start, member) in child.sharedHeadModifierMembers do
      let components := member.components
      segments := (⟨offset + start, components.length, String.join (components.map (·.text))⟩,
        false) :: segments
    offset := offset + tokens.length
  let parts ← selectors.mapM fun text => do
    let [(segment, separator)] := segments.filter (fun (segment, _) =>
      segment.text == text && !text.isEmpty && segment.tokenCount > 0)
      | throw s!"part `{text}` must identify one direct constituent or explicit shared-head member"
    if separator then throw s!"part `{text}` is a standalone separator"
    pure segment
  if !(decide (parts.Pairwise (fun a b => a.firstToken + a.tokenCount ≤ b.firstToken))) then
    throw "parts must be distinct and in source order"
  pure parts

def ClauseTree.termPartProblems (node : ClauseTree Component) : List String :=
  node.subtrees.flatMap fun part =>
    part.value.cat.termParts.filterMap fun (term, selectors) =>
      match termParts 0 part.children selectors with
      | .ok _ => none
      | .error problem => some s!"{term.declaration}: {problem}"

private def validateTermParts (tree : ClauseTree ReviewTypeBinding) :
    Lean.Elab.Command.CommandElabM Unit := do
  let problems := tree.termPartProblems
  unless problems.isEmpty do
    throwError "{String.intercalate "; " problems}"

/-- AI: Check reference endpoints and segmented exports after selecting each retained tree, but
before layout can hide an unresolvable candidate. Source coverage independently
rejects missing or ambiguous edition branches. -/
private def validateRetainedSyntaxReferences {Edition : Type} [DecidableEq Edition]
    (key : Lean.Name) (family : CnLaw.Edition.Family Edition) (editions : List Edition)
    (syntaxAt : RetainedNode Edition ReviewTypeBinding) : Lean.Elab.Command.CommandElabM Unit := do
  let issues := editions.flatMap fun edition =>
    match family.reference? edition, (syntaxAt edition).join with
    | some ref, some tree =>
        (tree.syntaxReferenceProblems ++ tree.termPartProblems).map fun problem => s!"{ref.key}: {problem}"
    | _, _ => []
  unless issues.isEmpty do
    throwError "{key}: {String.intercalate "; " issues}"

private def segmentedEntries (source : CnLaw.LawSource.SourceText) (first : Nat)
    (children : List (ClauseTree Component))
    (exports : List (Terminology.TermId × List String)) : List Terminology.Entry :=
  exports.filterMap fun (term, selectors) => do
    let parts ← (termParts first children selectors).toOption
    let start ← parts.head?
    return { term := term
             spelling := String.join (parts.map (·.text))
             source := source
             firstToken := start.firstToken
             tokenCount := 0
             declaresTerm := true
             models := []
             sourceSegments := parts }

mutual
  /-- AI: Retain nested term order while taking positions and text from the actual tree. -/
  def ClauseTree.termEntries (source : CnLaw.LawSource.SourceText) (first : Nat) :
      ClauseTree Component → Nat × List Terminology.Entry
    | node@(RoseTree.node label children) =>
      let (last, inner) := if label.terminal?.isSome then (first + 1, [])
        else ClauseTree.termEntriesList source first children
      let spelling := String.join (node.components.map SourceComponent.text)
      let termFirst := (label.cat.note.bind (·.termStartsAt)).map (fun name =>
        inner.filterMap fun entry =>
          if !entry.sourceSegments.isEmpty then none else
          match entry.term.declaration with
          | .str _ suffix => if Lean.Name.mkSimple suffix == name then some entry.firstToken else none
          | _ => none)
      let termSpan := match termFirst with
        | none => some (first, spelling)
        | some [start] => some (start, String.join
            ((node.components.drop (start - first)).map SourceComponent.text))
        | _ => none
      let entries := termSpan.toList.flatMap fun (start, text) =>
        label.cat.terms.map fun (term, declares, models) =>
          ⟨term, text, source, start, last - start, declares, models, [],
            label.cat.ownedOrganization.map Prod.snd, label.cat.lexicalTerm,
            label.cat.interpretationSources, label.cat.ownedOrganization.map Prod.fst, none, [], none, none, false⟩
      let lexical := if !entries.isEmpty then [] else label.cat.lexicalTerm.toList.map fun entry =>
        ⟨⟨entry.declaration⟩, spelling, source, first, last - first, true, [], [], none, some entry, [], none, none, [], none, none, false⟩
      let derived := if label.terminal?.isSome then [] else
        segmentedEntries source first children label.cat.termParts
      (last, lexical ++ entries ++ derived ++ inner)
  def ClauseTree.termEntriesList (source : CnLaw.LawSource.SourceText) (first : Nat) :
      List (ClauseTree Component) → Nat × List Terminology.Entry
    | [] => (first, [])
    | node :: rest =>
      let (next, entries) := node.termEntries source first
      let (last, tail) := ClauseTree.termEntriesList source next rest
      (last, entries ++ tail)
end

/-- AI: Edition-specific presentation is placed at the node that supplies it.
A policy can change its bindings and review prose, never the source text. -/
abbrev EditionReviewPolicy (Component : Type u) :=
  CnLaw.LawSource.SourceText → SourceComponent Component → Option (SourceComponent Component)

private structure IndexedEditionReview (Component : Type u) where
  first : Nat
  last : Nat
  present : EditionReviewPolicy Component
  retained : CnLaw.LawSource.SourceText → List ArticleSubreading

mutual
  private def ClauseTree.indexedEditionReviews {Component : Type u} (first : Nat) :
      ClauseTree Component → Nat × List (IndexedEditionReview Component)
    | RoseTree.node label children =>
      let (last, inner) := if label.terminal?.isSome then (first + 1, [])
        else ClauseTree.indexedEditionReviewsList first children
      (last, inner ++ label.cat.reviews.map fun (policy, retained) =>
        ⟨first, last, policy, retained⟩)
  private def ClauseTree.indexedEditionReviewsList {Component : Type u} (first : Nat) :
      List (ClauseTree Component) → Nat × List (IndexedEditionReview Component)
    | [] => (first, [])
    | node :: rest =>
      let (next, head) := node.indexedEditionReviews first
      let (last, tail) := ClauseTree.indexedEditionReviewsList next rest
      (last, head ++ tail)
end

/-- AI: The same word-level edition policy supplies its separately auditable readings.
The ordered source layout provides the coordinate, not the displayed text. -/
def ClauseTree.editionSubreadings (tree : ClauseTree Component)
    (source : CnLaw.LawSource.SourceText) : List (Nat × ArticleSubreading) :=
  (tree.indexedEditionReviews 0).2.flatMap fun range =>
    if range.first + 1 = range.last then (range.retained source).map (range.first, ·) else []

def ClauseTree.adaptReview {Component : Type u} (tree : ClauseTree Component) (components : List (SourceComponent Component))
    (source : CnLaw.LawSource.SourceText) : List (SourceComponent Component) :=
  let policies := (tree.indexedEditionReviews 0).2
  if policies.isEmpty then components else
    components.zipIdx.filterMap fun (component, index) => do
      let selected ← policies.foldl
        (fun current policy =>
          if policy.first ≤ index && index < policy.last then current.bind (policy.present source) else current)
        (some component)
      return { selected with text := component.text }

/-- AI: Only source-backed candidates may be reattached to a retained version.
The typed pair is attached here, not copied into the word's review value. -/
def ClauseTree.retainedCandidates {Component : Type u} {Case : Type}
    (node : ClauseTree Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  let choices := fun source =>
    if context source then
      candidateAtRetainedSource? inForce source first |>.bind fun a =>
        (candidateAtRetainedSource? inForce source second).map fun b => (a, b)
    else none
  .editionReview node
    (fun source component =>
      if context source then
        match choices source with
        | some _ => some component
        | none => none
      else some (withoutContext component))
    (fun source => match choices source with
      | some (a, b) => [.ofCandidate a, .ofCandidate b]
      | none => [])

/-- AI: Bind a reference to the particular retained reading that uses it,
without making the author reconstruct the candidate or its citation object. -/
def ClauseTree.retainedCitingCandidates {Component : Type u} {Case Value : Type}
    (anchor : Anchor) (word : SourceComponent Component)
    (inForce : CnLaw.LawSource.SourceText → Case → Prop)
    (resolve : CnLaw.LawSource.SourceText → Option (ClauseFieldUse Value))
    (first second : LegalModel (CnLaw.Interpretation.Candidate Case))
    (context : CnLaw.LawSource.SourceText → Bool := fun _ => true)
    (withoutContext : SourceComponent Component → SourceComponent Component := id) :
    ClauseTree Component :=
  ClauseTree.retainedCandidates
    (.citing anchor word (fun source =>
      match resolve source with
      | none => []
      | some reference =>
        let candidates := if context source then [first, second] else [first]
        candidates.filterMap fun candidate =>
          (candidateAtRetainedSource? inForce source candidate).map fun reading =>
            ArticleFieldUse.of anchor.slot reading reference))
    inForce first second context withoutContext

/-- Bind one typed projection to its exact occurrence, independently of
whether the sentence returns it as part of its public result. -/
structure AnchoredClauseField (Model Value : Type) where
  private mk ::
  field : ClauseField Model Value
  origin : CnLaw.LawSource.SourceText
  targets : List (LegalModel Model)
  span : Option (Nat × Nat)
  quotation : String
  firstToken : Option Nat
  tokenCount : Nat
  inherited : Terminology.Candidate Value
  admitsSource : CnLaw.LawSource.SourceText → Bool
  windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow

/-- Resolve a declaration on exactly one occurrence of the selected tree.
Paths are local to this realization. Never reuse one on another edition. -/
private def ClauseTree.locatedField? (tree : ClauseTree Component) (key : Lean.Name) :=
  match (sourceOccurrences tree).filter (fun (_, _, label) => label.cat.fields.contains key) with
  | [row] => some row
  | _ => none

def ClauseTree.fieldOccurrence? (tree : ClauseTree Component) (key : Lean.Name) :
    Option (GornAddress × ClauseTree Component) := do
  let (path, _, _) ← tree.locatedField? key
  return (path, ← tree.subtreeAt path)

/-- AI: Only the node that declares this field can supply its anchor. -/
def ClauseTree.bindField (tree : ClauseTree Component) (anchor : Option Anchor)
    (field : ClauseField Model Value) (base : LegalModel Model)
    (targets : List (LegalModel Model))
    (identity : Terminology.TermId := ⟨field.name⟩)
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow :=
      fun _ => none)
    (admitsSource : CnLaw.LawSource.SourceText → Bool := fun target =>
      target.provision.article == base.reading.source.provision.article &&
      target.provision.paragraph == base.reading.source.provision.paragraph) : AnchoredClauseField Model Value :=
  let texts := tree.components.map SourceComponent.text
  let location : Option (CandidateSpan × CandidateSpan) := do
    let some (_, range, label) := tree.locatedField? field.name | none
    let (first, stop) := range
    guard (first < stop)
    let start := (String.join (texts.take first)).length
    let finish := (String.join (texts.take stop)).length
    guard (start < finish)
    match anchor with
    | some a =>
      guard (label.cat.anchor == some a)
      let actual ← tree.layout.tree? texts
      guard (actual.uniqueSlotSpan? a.slot == some (start, finish))
    | none => guard label.terminal?.isNone
    return (range, (start, finish))
  ⟨field, base.reading.source, targets, location.map Prod.snd, String.join texts,
    location.map (·.1.1), (location.map (fun x => x.1.2 - x.1.1)).getD 0,
    ⟨identity, identity.declaration, fun _ => field.select base.expected⟩, admitsSource, windowFor⟩

/-- AI: The citing author supplies no target geometry, field or history separately. -/
def AnchoredClauseField.resolve? (binding : AnchoredClauseField Model Value)
    (citing : CnLaw.LawSource.SourceText) (policy : FieldVersionPolicy := .sameEdition) :
    Option (ClauseFieldUse Value) := do
  let some _ := binding.span | none
  let result ← binding.field.resolve? citing policy binding.targets
  let origin := binding.origin.provision
  let target := result.target.provision
  if binding.quotation == binding.origin.quotation &&
      binding.quotation == result.target.quotation &&
      target.law == origin.law && binding.admitsSource result.target then some result else none

/-- AI: Lower to existing publication/Norm interfaces without refilling any token.
Use kernel reduction for text equality: elaborator reduction can hit the default
recursion limit on long UTF-8 quotations even when the bytes match. -/
def ClauseTree.review (tree : ClauseTree Component)
    (put : ReviewTypeBinding → Component → Component)
    (base : LegalModel Value)
    (nonempty : tree.components.all (fun leaf => !leaf.text.isEmpty) = true := by decide)
    (exactText : String.join (tree.components.map SourceComponent.text) = base.quotation := by decide +kernel)
    (_validTree : (tree.layout.tree? (tree.components.map SourceComponent.text)).isSome = true := by decide) :
    OrderedSourceMapping base Component :=
  tree.layout.bindReview put ⟨tree.components, nonempty, exactText⟩

/-- AI: This is a single typed model, its edition-specific review components and a checked tree. -/
structure ArticleSentence where
  key : Lean.Name
  Value : Type
  model : LegalModel Value
  reviewTokens : List String
  subreadings : List (Nat × ArticleSubreading)
  tree : ReadingTree
  generatedSyntaxModels : (Instant : Type) → List (Nat × GeneratedNodeModel)
  fieldUses : List ArticleFieldUse

/-- Check all typed inheritance requested by this realized layout, independently
of the list of successfully generated models. -/
def ArticleSentence.projectedModelProblems (sentence : ArticleSentence)
    (required : List (Nat × Anchor)) : List String :=
  let tokens := (PhraseStructure.Tree.terminals sentence.tree.tree).zipIdx
  let models := sentence.generatedSyntaxModels Unit
  required.filterMap fun (index, anchor) =>
    let locator := s!"{sentence.key} [{sentence.tree.reading.source.provision.edition}], token {index}, slot {anchor.slot}"
    match tokens.filter (fun ((category, _), _) => category.slot == some anchor.slot) with
    | [((_, word), actual)] =>
      if actual != index || sentence.reviewTokens[index]? != some word then
        some s!"{locator}: inherited model is attached to the wrong source occurrence"
      else
        match models.filter (fun (i, _) => i == index) with
        | [(_, model)] =>
          if model.model.reading.source.provision == sentence.tree.reading.source.provision then
            none
          else some s!"{locator}: inherited model has a different legal source or edition"
        | _ => some s!"{locator}: expected one inherited model"
    | _ => some s!"{locator}: expected one source occurrence"

/-- AI: Get origin token coordinates from the compiled instrument sentence;
an unrelated quotation or moved span fails `InterpretiveSourceSpan.matches`. -/
def ArticleSentence.interpretiveSourceSpan (sentence : ArticleSentence) (excerpt : String) :
    InterpretiveAuthority.InterpretiveSourceSpan :=
  ⟨sentence.reviewTokens, excerpt⟩

abbrev Article (Edition : Type) := Edition → List ArticleSentence

/-- Local endpoints share an event name, never a Lean import of the peer article. -/
inductive BranchChange where
  | retained | revised | split | merged | inserted | removed
  deriving DecidableEq

structure BranchMark where
  group : Lean.Name
  change : BranchChange
  path : List Nat
  deriving DecidableEq

/-- AI: Public provenance for a typed reference; the semantic value remains in its model. -/
structure FieldUseSource where
  citing : CnLaw.LawSource.SourceText
  target : CnLaw.LawSource.SourceText
  field : Lean.Name
  policy : FieldVersionPolicy
  citingSpan : Option (Nat × Nat)
  readingId : String
  readingLabel : String

structure SentenceProjection where
  /-- Navigation in one source projection. After omissions or splits, the same
  position may designate a different quotation. Never reuse a saved review on
  this locator alone: compare the edition, quotation, and reviewed evidence. -/
  key : Lean.Name
  source : CnLaw.LawSource.SourceText
  tree : Tree
  fieldUses : List FieldUseSource
  legacyDeclarationKey : Lean.Name
  /-- Only the first printed edition explicitly marked inserted_from. -/
  inserted : Bool := false
  branches : List (CnLaw.Edition.Reference × BranchMark) := []

/-- AI: Compiled syntax rows for a review export; no separate authored source. -/
structure ArticleProjection where
  sentences : List SentenceProjection

/-- Review identity follows source, not Lean bindings. The sentence ordinal is
among the realized sentences of this exact provision and edition, not all articles. -/
private def sourceSentenceKeys (sentences : List ArticleSentence) :
    List (Lean.Name × ArticleSentence) :=
  (sentences.foldl (fun (seen, result) sentence =>
    let p := sentence.tree.reading.source.provision
    let ordinal := ((seen.lookup p).getD 0) + 1
    let key := Lean.Name.num (.str `source p.referenceKey) ordinal
    ((p, ordinal) :: seen, (key, sentence) :: result)) ([], [])).2.reverse

def Article.projectForReview (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    (insertions : List (Lean.Name × Option CnLaw.Edition.Reference) := [])
    (branches : List (Lean.Name × List (Edition × Edition × List BranchMark)) := []) [DecidableEq Edition] :
    ArticleProjection :=
  ⟨family.registered.flatMap fun (edition, registered) => (sourceSentenceKeys (article edition)).map fun (key, sentence) =>
    ⟨key, sentence.tree.reading.source, sentence.tree.tree, sentence.fieldUses.map (fun use =>
      ⟨use.reference.citing, use.reference.target, use.reference.field, use.reference.policy,
       sentence.tree.tree.uniqueSlotSpan? use.slot, use.readingId, use.readingLabel⟩), sentence.key,
       insertions.contains (sentence.key, some registered.reference),
       (branches.flatMap fun (name, marks) => if name == sentence.key then
         marks.flatMap (fun (e, peer, ms) => if e == edition then
           (family.reference? peer).toList.flatMap fun ref => ms.map (ref, ·)
         else []) else [])⟩⟩

/-- AI: A reverse edge starts from the exact typed reference. A matching
term, spelling, or candidate proposal alone does not produce an edge. -/
def ArticleProjection.referencesTo (projection : ArticleProjection)
    (target : CnLaw.LawSource.SourceText) (field : Lean.Name) : List FieldUseSource :=
  projection.sentences.flatMap fun sentence =>
    sentence.fieldUses.filter fun use => use.target == target && use.field == field

/-- AI: Keep typed candidates separate from the first-order geometry export.
    The source and word index make the association edition-specific. -/
structure SentenceReadingProjection where
  key : Lean.Name
  source : CnLaw.LawSource.SourceText
  subreadings : List (Nat × ArticleSubreading)
  legacyDeclarationKey : Lean.Name

def Article.projectReadings (article : Article Edition) (family : CnLaw.Edition.Family Edition) :
    List SentenceReadingProjection :=
  family.registered.flatMap fun (edition, _) =>
    (sourceSentenceKeys (article edition)).filterMap fun (key, sentence) =>
      if sentence.subreadings.isEmpty then none
      else some ⟨key, sentence.tree.reading.source, sentence.subreadings, sentence.key⟩

def ArticleSentence.checkProjectedModels (editions : List Edition)
    (layoutAt : Edition → Option Layout) (viewAt : Edition → Option ArticleSentence) :
    List String :=
  editions.flatMap fun edition =>
    match layoutAt edition, viewAt edition with
    | none, none => []
    | some layout, some view =>
      view.projectedModelProblems ((layout.indexedProjections 0).2.map (fun (n, p) => (n, p.anchor)))
    | _, _ => ["inherited model: inconsistent realized layout and sentence"]

initialize articleModelCoverageTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `article_projected_model_coverage "Check every requested projected model at its source occurrence"

initialize articleProjectionTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `article_review_projection "Compile a sentence's review syntax and typed references"

/-- AI: Reuse the compiled geometry of the authored words. The equality keeps a
caller from substituting a different layout or an unchecked tree. -/
structure PreparedReviewLayout (layout : Layout) (tokens : List String) where
  tree : Option Tree
  checked : tree = layout.tree? tokens

def Layout.prepareForReview (layout : Layout) (tokens : List String) :
    PreparedReviewLayout layout tokens :=
  ⟨layout.tree? tokens, rfl⟩

/-- AI: The declared source of a review applies to present explanatory fields,
never to the statutory quotation or the compiled value. -/
private def generatedReadingFields (reading : ConceptReading) : ConceptReading :=
  { reading with aiFields :=
    (if reading.conclusion.trimAscii.isEmpty then [] else [.conclusion]) ++
    (if reading.scopeNote.trimAscii.isEmpty then [] else [.scopeNote]) ++
    (if reading.methods.isEmpty then [] else [.methods]) ++
    (if reading.scopeEffect.isNone then [] else [.scopeEffect]) ++
    (if reading.assumptions.isEmpty then [] else [.assumptions]) ++
    (if reading.externalFacts.isEmpty then [] else [.externalFacts]) }

private def generatedComponentFields (component : SourceComponent Component) :
    SourceComponent Component :=
  { component with aiFields :=
    (if component.explanation.trimAscii.isEmpty then [] else [.conclusion]) ++
    (if component.scopeFacets.isEmpty then [] else [.scopeFacets]) }

/-- AI: Expose the checker view and the typed query from the same checked
model. An edition-specific value need not be extracted from an existential. -/
structure RetainedSentenceBinding (Value : Type) where
  view : ArticleSentence
  model : LegalModel Value
  sameModel : HEq view.model model

/-- AI: Select using the same Versioned model and the same adapter as the generated frontend bindings. -/
def ArticleSentence.atEdition? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) {base : LegalModel Value} (versions : Versioned Edition Value)
    (mapping : OrderedSourceMapping base Component) (layout : Layout)
    (adapt : List (SourceComponent Component) → CnLaw.LawSource.SourceText → List (SourceComponent Component))
    (edition : Edition)
    (interpretations : Component → List ArticleSubreading := fun _ => [])
    (fieldUses : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => [])
    (nodeReadings : CnLaw.LawSource.SourceText → List (Nat × ArticleSubreading) := fun _ => [])
    (prepared : Option (PreparedReviewLayout layout (mapping.components.map SourceComponent.text)) := none)
    (generatedReview : Bool := false) : Option (RetainedSentenceBinding Value) :=
  match versions.ruleAt? edition with
  | none => none
  | some sourced =>
    let model := if generatedReview then
      { sourced with reading := generatedReadingFields sourced.reading }
      else sourced
    let components := adapt mapping.components model.reading.source
    let tokens := components.map SourceComponent.text
    let tree? := match prepared with
      | some checked =>
        if tokens == mapping.components.map SourceComponent.text then checked.tree
        else layout.tree? tokens
      | none => layout.tree? tokens
    match tree? with
    | none => none
    | some tree =>
      match ReadingTree.bind? tree model.reading with
      | none => none
      | some bound =>
        let selected := nodeReadings model.reading.source ++
          (components.zipIdx.flatMap fun (component, i) =>
            (interpretations component.value).map fun sub => (i, sub))
        let selected := if generatedReview then selected.map fun (i, sub) =>
          (i, { sub with model := { sub.model with reading := generatedReadingFields sub.model.reading } })
          else selected
        let projections := (layout.indexedProjections 0).2
        let generated := fun Instant => projections.filterMap fun (i, node) =>
          (node.generate bound Instant).map (fun value => (i, value))
        some ⟨⟨key, Value, model, tokens, selected, bound, generated,
          fieldUses model.reading.source⟩, model, HEq.rfl⟩

/-- AI: Verify the independently sourced edition and quotation before evaluating
the typed model on the selected tree. The same tree supplies review and references. -/
private def ArticleSentence.retainedTreeBinding? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (syntaxAt : RetainedNode Edition Component)
    (readingAt : Edition → Option ConceptReading)
    (evaluate : Edition → ClauseTree Component → Option Value)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option (RetainedSentenceBinding Value) :=
  match readingAt edition, (syntaxAt edition).join with
  | some reading, some authored =>
    if !Versioned.namedProjectionMatches family reading edition then none else
      let layout := authored.layout
      let source := reading.source
      let leaves := authored.adaptReview authored.components source
      let tokens := leaves.map SourceComponent.text
      match (layout.tree? tokens).bind (fun tree => ReadingTree.bind? tree reading) with
      | none => none
      | some bound =>
        match evaluate edition authored with
        | none => none
        | some value =>
          let projections := (layout.indexedProjections 0).2
          let selected := authored.editionSubreadings source ++
            (leaves.zipIdx.flatMap fun (component, i) =>
              (interpretations component.value).map (i, ·))
          let generated := fun Instant => projections.filterMap fun (i, node) =>
            (node.generate bound Instant).map fun value => (i, value)
          let model : LegalModel Value := ⟨reading, value⟩
          some ⟨⟨key, Value, model, tokens, selected, bound, generated, authored.references source⟩,
            model, HEq.rfl⟩
  | _, _ => none

def ArticleSentence.atRetainedTreeWith? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (syntaxAt : RetainedNode Edition Component)
    (readingAt : Edition → Option ConceptReading)
    (evaluate : Edition → ClauseTree Component → Option Value)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option ArticleSentence :=
  (retainedTreeBinding? key family syntaxAt readingAt evaluate edition interpretations).map (·.view)

/-- AI: Existing histories use the same checked path with already-bound values. -/
def ArticleSentence.atRetainedTree? {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) (versions : Versioned Edition Value) (syntaxAt : RetainedNode Edition Component)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option ArticleSentence :=
  atRetainedTreeWith? key versions.family syntaxAt
    (fun e => (versions.ruleAt? e).map (·.reading))
    (fun e _ => versions.expectedAt? e) edition interpretations

/-- AI: At publication, reject any retained edition with missing, ambiguous or
misaligned syntax. Source text and legal readings come from the typed history. -/
def ArticleSentence.checkedRetainedTree {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (versions : Versioned Edition Value) (syntaxAt : RetainedNode Edition Component)
    (_covered : versions.supported.all (fun edition =>
      family.reference? edition == versions.family.reference? edition &&
      (atRetainedTree? key versions syntaxAt edition).isSome) = true := by decide) :
    Edition → Option ArticleSentence :=
  atRetainedTree? key versions syntaxAt

/-- Independent source evidence and the typed evaluation of the *selected*
syntax. Edition selection must happen before either is used by a query. -/
structure RetainedSource (Edition : Type) (Component : Type u) (Value : Type) where
  readingAt : Edition → Option ConceptReading
  evaluate : Edition → ClauseTree Component → Option Value

/-- A semantic rule supplies its reasoning and typed value. Its source is
bound by the article tree, independently of how the rule is evaluated. -/
structure RetainedInterpretation (Edition : Type) (Component : Type u) (Value : Type) where
  conclusion : String
  scopeNote : String
  evaluate : Edition → ClauseTree Component → Option Value
  methods : List CnLaw.Interpretation.Method := [.literal]

/-- Construct an authored source from its declared address and the selected
syntax. The independent edition text is checked by the corpus verifier. -/
def RetainedSource.fromDeclaredTree {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (addressAt : Edition → Option (CnLaw.ArticleId × String))
    (syntaxAt : RetainedNode Edition Component)
    (interpretation : RetainedInterpretation Edition Component Value) :
    RetainedSource Edition Component Value :=
  ⟨fun edition =>
    match (syntaxAt edition).join with
    | none => none
    | some tree => do
      let reference ← family.reference? edition
      let (article, paragraph) ← addressAt edition
      let quotation := String.join ((ClauseTree.components tree).map SourceComponent.text)
      return {
        source := CnLaw.LawSource.SourceText.inEdition reference article paragraph quotation
        methods := interpretation.methods
        conclusion := interpretation.conclusion
        scopeNote := interpretation.scopeNote },
   interpretation.evaluate⟩

/-- An edition belongs to a declared source only when exactly one address applies. -/
def RetainedSource.addressInWindows {Edition Address : Type} [DecidableEq Edition]
    (windows : List (List Edition × Address)) (edition : Edition) : Option Address :=
  match windows.filterMap (fun (editions, paragraph) =>
    if editions.contains edition then some paragraph else none) with
  | [paragraph] => some paragraph
  | _ => none

/-- Infer the edition type for the first reading from the law's registered family. -/
def RetainedSource.baseParagraph {Edition : Type} (_ : CnLaw.Edition.Family Edition)
    (paragraphAt : Edition → Option String) (edition : Edition) : String :=
  (paragraphAt edition).getD ""

/-- A model query uses the selected node and authored reading. It does not
construct a review projection or compare the text with an archive. -/
private def RetainedSource.declaredSelection? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (family : CnLaw.Edition.Family Edition) (editions : List Edition)
    (source : RetainedSource Edition Component Value) (syntaxAt : RetainedNode Edition Component)
    (edition : Edition) : Option (ClauseTree Component × LegalModel Value) :=
  match (syntaxAt edition).join, source.readingAt edition with
  | some tree, some reading =>
    if editions.contains edition && Versioned.namedProjectionMatches family reading edition then
      match source.evaluate edition tree with
      | some value => some (tree, ⟨reading, value⟩)
      | none => none
    else none
  | _, _ => none

def RetainedSource.declaredModelAt? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (family : CnLaw.Edition.Family Edition) (editions : List Edition)
    (source : RetainedSource Edition Component Value) (syntaxAt : RetainedNode Edition Component)
    (edition : Edition) : Option (LegalModel Value) :=
  (source.declaredSelection? family editions syntaxAt edition).map Prod.snd

/-- Both model access and generated queries consume the same edition
selection, including its actual typed tree and printed source. -/
def RetainedSource.declaredQueryAt? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (name : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) (edition : Edition) :
    Option (SourceQuery Component (LegalModel Value)) := do
  let (tree, model) ← source.declaredSelection? family editions syntaxAt edition
  return SourceQuery.forModel tree name model


def ArticleSentence.declaredViewBinding? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) (edition : Edition) :
    Option (RetainedSentenceBinding Value) :=
  if editions.contains edition then
    retainedTreeBinding? key family syntaxAt source.readingAt source.evaluate edition
  else none


/-- AI: Explicit edition links for one retained article, not a search for
matching text across the statute. Each target must resolve in the archive. -/
structure RetainedArchive where
  index : CnLaw.LawSource.PrintedSentenceIndex
  renumberings : List (CnLaw.ArticleId × String × CnLaw.ArticleId) := []

instance : Coe CnLaw.LawSource.PrintedSentenceIndex RetainedArchive :=
  ⟨fun index => ⟨index, []⟩⟩

/-- Keep the original number unless exactly one link says it changed.
A link cannot redirect the base edition, even to identical words. -/
private def retainedNumber? (base : CnLaw.LawSource.Provision)
    (edition : String) (links : List (CnLaw.ArticleId × String × CnLaw.ArticleId)) :
    Option CnLaw.ArticleId :=
  match links.filter (fun row => row.1 == base.article && row.2.1 == edition) with
  | [] => some base.article
  | [(_, _, target)] => if edition == base.edition then none else some target
  | _ => none

/-- Retain the checked model at the exact edition-specific printed address.
The locator alone cannot establish continuity across article numbers. -/
def RetainedSource.atPrintedAddress [DecidableEq Edition] {Value : Type} {Component : Type u}
    (family : CnLaw.Edition.Family Edition) (base : LegalModel Value)
    (locate : CnLaw.Edition.Reference → CnLaw.ArticleId → String →
      Option CnLaw.LawSource.SourceText)
    (links : List (CnLaw.ArticleId × String × CnLaw.ArticleId) := []) :
    RetainedSource Edition Component Value :=
  ⟨fun edition => do
      let ref ← family.reference? edition
      let number ← retainedNumber? base.provision ref.key links
      let source ← locate ref number base.quotation
      guard (source.provision.law == .registered ref.instrument &&
        source.provision.law == base.provision.law &&
        source.provision.edition == ref.key &&
        source.provision.article == number &&
        !source.provision.paragraph.isEmpty &&
        (ref.key != base.provision.edition || source.provision.paragraph == base.provision.paragraph) &&
        source.quotation == base.quotation)
      return { base.reading with source := source },
   fun _ _ => some base.expected⟩

/-- AI: The selected edition tree supplies exact wording; the independent
archive supplies its printed address. No reuse by normalized text, ambiguous
locations, or a guessed previous paragraph. Evaluation still uses the checked
tree, not a model copied from the source index. -/
def RetainedSource.fromPrintedTree {Edition Value : Type} {Component : Type u} [DecidableEq Edition]
    (family : CnLaw.Edition.Family Edition) (archive : CnLaw.LawSource.PrintedSentenceIndex)
    (article : CnLaw.ArticleId) (syntaxAt : RetainedNode Edition Component)
    (conclusion scopeNote : String) (evaluate : Edition → ClauseTree Component → Option Value) :
    RetainedSource Edition Component Value :=
  ⟨fun edition =>
    match (syntaxAt edition).join with
    | none => none
    | some tree => do
      let reference ← family.reference? edition
      let quotation := String.join ((ClauseTree.components tree).map SourceComponent.text)
      let source ← archive.find? reference article quotation
      return { source := source, methods := [.literal], conclusion := conclusion, scopeNote := scopeNote },
   evaluate⟩

def RetainedNode.printedArticle? {Edition : Type} [DecidableEq Edition]
    (family : CnLaw.Edition.Family Edition) (archive : CnLaw.LawSource.PrintedSentenceIndex)
    (editions : List Edition) (syntaxAt : RetainedNode Edition ReviewTypeBinding) :
    Option CnLaw.ArticleId := do
  let articles ← editions.mapM fun edition => do
    let reference ← family.reference? edition
    let some tree := (syntaxAt edition).join | none
    let text := String.join (tree.components.map SourceComponent.text)
    let [(article, _)] := archive.rows.filter (fun (_, sentences) =>
      sentences.any fun (quote, places) =>
        quote == text && places.any (fun (dates, _) => dates.contains reference.key)) | none
    let _ ← archive.find? reference article text
    pure article
  let [article] := articles.eraseDups | none
  return article

/-- AI: Bind explicit terms in a versioned tree to a shared right endpoint.
Only absent left slots can be omitted; every relation word and reference must
be present, and the references must point to the same typed endpoint.
When supplied, each relation must also bind its own source-level role; the
ordered role projections witness the selected endpoint and predicate. A
reader that substitutes either field invalidates the entire binding. -/
def RetainedInterpretation.binaryRelations {Edition Left Right Relation : Type}
    [DecidableEq Left] [DecidableEq Right] [DecidableEq Relation]
    (conclusion scopeNote : String)
    (lefts : List (ClauseTree ReviewTypeBinding → Option (Option Left)))
    (right : ClauseTree ReviewTypeBinding → Option (Option Right))
    (verbs : List (ClauseTree ReviewTypeBinding → Option (Option Relation)))
    (references : List (ClauseTree ReviewTypeBinding → Option (Option Right)))
    (universal : Option (ClauseTree ReviewTypeBinding → Option (Option ScopeQuantifier)) := none)
    (roles : List (ClauseTree ReviewTypeBinding →
      Option (Option (Right → Relation → CnLaw.Objects.PropertyAttribution Right Relation))) := []) :
    RetainedInterpretation Edition ReviewTypeBinding
      (List (CnLaw.Objects.ObjectRelation Bool (Left ⊕ Right) Relation)) where
  conclusion := conclusion
  scopeNote := scopeNote
  methods := [.literal, .systematic]
  evaluate := fun _ tree => do
      let [subject, predicate, _] := tree.children | none
      guard (subject.value.cat.linguistic == some (.lex .NOUN) &&
        predicate.value.cat.linguistic == some (.lex .VERB))
      let members := subject.children.filter fun node => node.value.cat.linguistic != some (.lex .PUNCT)
      guard (members.all fun node => node.children.isEmpty && node.value.cat.linguistic == some (.lex .NOUN))
      let clauses := predicate.children.filter fun node => node.value.cat.linguistic == some (.lex .VERB)
      let first :: rest := clauses | none
      guard (first.value.cat.dependency != some .conj &&
        rest.all fun clause => clause.value.cat.dependency == some .conj)
      guard (clauses.length == verbs.length && rest.length == references.length)
      if let some marker := universal then
        let head :: _ := predicate.children | none
        guard (head.value.cat.linguistic == some (.lex .ADV))
        let quantifier ← (marker head).join
        guard (quantifier == .universal)
      -- A subject reader appearing in any predicate is a misplaced or
      -- duplicate member, even if that reader is optional in this edition.
      guard ((← lefts.mapM (· predicate)).all Option.isNone)
      let selected ← members.mapM fun member => do
        let [value] := (← lefts.mapM (· member)).filterMap id | none
        return value
      guard (!selected.isEmpty && selected.eraseDups.length == selected.length)
      let endpoint ← (right first).join
      let modes ← (verbs.zip clauses).mapM fun (reader, clause) => (reader clause).join
      let refers ← (references.zip rest).mapM fun (reader, clause) => (reader clause).join
      guard (!modes.isEmpty && refers.all (· == endpoint))
      let pairs ← if roles.isEmpty then
        some (modes.map fun mode => (endpoint, mode))
      else do
        guard (roles.length == modes.length)
        let functions ← (roles.zip clauses).mapM fun (bind, clause) => (bind clause).join
        (functions.zip modes).mapM fun (role, mode) => do
          let linked := role endpoint mode
          guard (linked.subject == endpoint && linked.property == mode)
          return (linked.subject, linked.property)
      return selected.flatMap fun subject => pairs.map fun (right, relation) =>
        ⟨fun isLeft => if isLeft then .inl subject else .inr right, relation⟩

/-- Check that every claimed retained edition supplies an exact tree and its
typed model. The checked sub-tree, not a source span count, is the witness. -/
def ArticleSentence.retainedCoverage {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) : Bool :=
  !editions.isEmpty && editions.all (fun edition =>
    (atRetainedTreeWith? key family syntaxAt source.readingAt source.evaluate edition).isSome)

/-- AI: An authored retained window may not silently shrink to the supplied
history. Only a checked source quotation and typed value produce an edition view. -/
def ArticleSentence.checkedRetainedSourceFor {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component)
    (_covered : retainedCoverage key family editions source syntaxAt = true := by decide) :
    Edition → Option (RetainedSentenceBinding Value) :=
  fun edition => if editions.contains edition then
    retainedTreeBinding? key family syntaxAt source.readingAt source.evaluate edition
  else none

/-- AI: A named edition already covered by the authoring check has a total
typed model accessor. A projection need not redo proof reduction at each use. -/
def ArticleSentence.checkedRetainedModelAt {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) (source : RetainedSource Edition Component Value)
    (syntaxAt : RetainedNode Edition Component) (edition : CnLaw.Edition.Selection editions)
    (covered : retainedCoverage key family editions source syntaxAt = true := by decide) : LegalModel Value :=
  let selected := checkedRetainedSourceFor key family editions source syntaxAt covered edition.val
  have ready : selected.isSome = true := by
    unfold retainedCoverage at covered
    have present := List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).2 edition.val edition.property
    simpa [selected, checkedRetainedSourceFor, edition.property, atRetainedTreeWith?] using present
  (selected.get ready).model

/-- AI: Occurrences must follow the verified, selected tree: the same stable
term can move, and a later insertion must not appear in an earlier edition.
This is an edition-specific view, not a second global term declaration. -/
def ArticleSentence.retainedTermEntries [DecidableEq Edition]
    (family : CnLaw.Edition.Family Edition)
    (windows : List (CnLaw.Edition.WindowEvidence Edition))
    (syntaxAt : RetainedNode Edition ReviewTypeBinding)
    (verified : Edition → Option ArticleSentence) (edition : Edition) : List Terminology.Entry :=
  match verified edition, (syntaxAt edition).join with
  | some sentence, some node =>
    (node.termEntries sentence.tree.reading.source 0).2.map
      (Terminology.Entry.withRetainedWindows family windows [edition])
  | _, _ => []

/-- AI: Resolve the retained edition before constructing its sentence views. Only the
source-window operation uses day precision; the authored reading filter receives the full instant. -/
def Article.atInstant [DecidableEq Edition] (article : Article Edition)
    (family : CnLaw.Edition.Family Edition) (evidence : List (CnLaw.Edition.WindowEvidence Edition))
    (editions : List Edition) (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) (instant : Instant) : List ArticleSentence :=
  let day := clock.legalDay instant
  let validReference := fun ref =>
    match family.windowFor? evidence ref with
    | none => false
    | some window => window.validInterval && decide (window.statusAt day = .inForce)
  let active := editions.filterMap fun edition => do
    let ref ← family.reference? edition
    if validReference ref then some (edition, ref) else none
  match active with
  | [(edition, current)] => (article edition).filterMap fun clause =>
      let applies := fun reading =>
        let sourceActive := match reading.source.provision.law with
          | .registered instrument =>
            let ref : CnLaw.Edition.Reference := ⟨instrument, reading.source.provision.edition⟩
            ref == current || validReference ref
          | _ => false
        sourceActive && readingAt reading instant
      if applies clause.model.reading then
        some { clause with subreadings := clause.subreadings.filter (fun sub => applies sub.2.model.reading) }
      else none
  | _ => []

end CnLaw.Syntax

namespace CnLaw.Syntax
open Lean

open Elab Term in
elab "term_declaration_id%" : term => do
  let some name ← getDeclName? | throwError "terminology identity requires a named declaration"
  return mkApp (mkConst ``Terminology.TermId.mk) (toExpr name)

/-- Use Lean's existing per-module tags plus this module's local registrations.
Keep discovery order independent of import order and exclude invisible declarations. -/
private def taggedDeclarations (env : Environment) (tag : TagAttribute) : List Name := Id.run do
  let mut names := tag.ext.getState env |>.toList
  for i in [:env.header.moduleNames.size] do
    for name in tag.ext.getModuleEntries env i do
      names := name :: names
  return (names.filter fun name => env.constants.contains name).mergeSort Name.quickLt

open Elab Term in
private def declaredAuthorityCitations : TermElabM (Array (TSyntax `term)) := do
  let env ← getEnv
  let citations := (env.constants.fold (init := []) fun names name info =>
    match info with
    | .defnInfo info => if info.type.isConstOf ``CnLaw.InterpretiveAuthority.AuthoritativeTermCitation then name :: names else names
    | _ => names).mergeSort Name.quickLt
  citations.toArray.mapM fun name => `(($(quote name), $(mkIdent name)))

open Elab Term in
/-- Compile-time discovery of exact typed citations, including pending instruments.
This query does not by itself establish authority or priority. -/
elab "terminology_authority_citations" : term => do
  let citations ← declaredAuthorityCitations
  elabTerm (← `(([$citations,*] : List (Lean.Name × InterpretiveAuthority.AuthoritativeTermCitation)))) none

open Elab Term in
/-- Aggregate only when the catalogue is queried; contributing articles never import it. -/
elab "terminology_index" : term => do
  let env ← getEnv
  let names := taggedDeclarations env Terminology.indexTag
  let refs := names.toArray.map mkIdent
  let citations ← declaredAuthorityCitations
  elabTerm (← `(Terminology.attachAuthoritativeTermCitations (List.flatten [$refs,*]) [$citations,*]))
    (some (mkApp (mkConst ``List [.zero]) (mkConst ``Terminology.Entry)))

/-- AI: A candidate can be attached to a generated node even if that node does not export terminology. -/
initialize formalizedNodePayloadTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `formalized_node_payload "Identify typed payloads generated from authored phrase and word nodes"

/-- A legacy author function consumes the source tree itself. This is
query wiring, not an independently bound legal model. Keep it discoverable
for migration rather than generate another untyped source-query layer. -/
initialize manualSourceQueryTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `manual_source_query "Identify author-owned source tree query wiring"

/-- Visit elaborated value dependencies up to the requested declarations.
Only local transparent definitions in the producer's module may be followed.
Imported payloads can be targets without opening their implementation. -/
def resolvedValueInputs (body : Expr) (producer : Name) (target : Name → Bool) :
    MetaM NameSet := do
  let env ← getEnv
  let owner := env.getModuleIdxFor? producer
  let mut pending := (← Meta.zetaReduce body).getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if target name then
      found := found.insert name
    else if env.getModuleIdxFor? name == owner then
      if let some (.defnInfo info) := env.find? name then
        pending := (← Meta.zetaReduce info.value).getUsedConstants.toList ++ pending
  return found

open Elab Term in
/-- AI: Accept an actual generated node payload, not an author-supplied string or an arbitrary model. -/
elab "formalized_node_id% " node:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo node
  unless formalizedNodePayloadTag.hasTag (← getEnv) name do
    throwErrorAt node "expected a generated formalized syntax node"
  return toExpr name

namespace NodeCompetition
open CnLaw.Interpretation.NodeObservation

structure Candidate (Facts Instant Answer : Type) where
  key : Lean.Name
  applies : Facts → Instant → Prop
  known : Facts → Instant → Answer → Prop

  knownUnique : ∀ facts instant a b, known facts instant a → known facts instant b → a = b

/-- The node owns its observation, including both applicability and answers.
A certificate need not (and cannot) independently supply a candidate array. -/
structure CanonicalObservation (Model : Type u) where
  Facts : Type
  Instant : Type
  Answer : Type
  observe : Model → Candidate Facts Instant Answer

/-- AI: The syntax node owns its alternatives. This roster does not depend on a
proof report or on whether any of its interpretations are exported as terminology. -/
structure Alternatives (Model : Type u) where
  key : Model → Lean.Name
  first : Model
  second : Model
  remaining : Array Model := #[]
  nonDefault : List Lean.Name := []
  observation : Option (CanonicalObservation Model) := none

def Alternatives.keys (alternatives : Alternatives Model) : Array Lean.Name :=
  (#[alternatives.first, alternatives.second] ++ alternatives.remaining).map alternatives.key

def Alternatives.withObservation (alternatives : Alternatives Model)
    (observe : Model → Candidate Facts Instant Answer) : Alternatives Model :=
  { alternatives with observation := some ⟨Facts, Instant, Answer, observe⟩ }

abbrev Alternatives.observer (alternatives : Alternatives Model) : CanonicalObservation Model :=
  alternatives.observation.getD
    ⟨Unit, Unit, Unit, fun _ => ⟨.anonymous, fun _ _ => False, fun _ _ _ => False,
       fun _ _ _ _ impossible _ => impossible.elim⟩⟩

abbrev Alternatives.observedCandidates (alternatives : Alternatives Model) :
    Array (Candidate alternatives.observer.Facts alternatives.observer.Instant alternatives.observer.Answer) :=
  let candidate := fun model =>
    { alternatives.observer.observe model with key := alternatives.key model }
  alternatives.remaining.toList.foldl (fun acc model => acc.push (candidate model))
    #[candidate alternatives.first, candidate alternatives.second]

/-- AI: Resolve a real declared interpretation. An absent or ambiguous key is
not an instruction to fall back to the first interpretation. -/
def Alternatives.find? (alternatives : Alternatives Model) (key : Lean.Name) : Option Model :=
  match ((#[alternatives.first, alternatives.second] ++ alternatives.remaining).filter
    (fun model => alternatives.key model == key)).toList with
  | [model] => some model
  | _ => none

/-- Resolve one locally requested reading, or the unique unmarked reading.
Unmarked competitors never silently fall back to declaration order. -/
def Alternatives.selected? (alternatives : Alternatives Model) (requested : Option Lean.Name) :
    Option Model :=
  match requested with
  | some key => alternatives.find? key
  | none => match (alternatives.keys.filter fun key => !alternatives.nonDefault.contains key).toList with
    | [key] => alternatives.find? key
    | _ => none

/-- AI: An author supplies each interpretation key and model once; the node
derives its comparison catalogue without a key extractor or an empty tail. -/
def Alternatives.named (first second : String × Model)
    (remaining : Array (String × Model) := #[]) : Alternatives (String × Model) :=
  { key := Lean.Name.mkSimple ∘ Prod.fst, first, second, remaining }

def Alternatives.ofTerminology (first second : Terminology.Candidate Model)
    (remaining : Array (Terminology.Candidate Model) := #[]) : Alternatives (Terminology.Candidate Model) :=
  { key := Terminology.Candidate.key, first, second, remaining }

/-- AI: Export the two existing meanings without naming them again or copying their proofs. -/
def Alternatives.binaryOffers (alternatives : Alternatives Model)
    (node : Lean.Name) (first second distinction : String)
    (context : Model → Option CnLaw.LegalModel.RequiredEditionContext) : List Terminology.Offer :=
  [{ declaration := alternatives.key alternatives.first, proposal := first, proofNode := some node
     requiredContext := context alternatives.first },
   { declaration := alternatives.key alternatives.second, proposal := second, distinction,
     proofNode := some node, requiredContext := context alternatives.second }]

/-- Display metadata follows the actual comparison input, not the original spelling. -/
class WordReviewDomain (Model : Type u) where
  category : String := ""
  requiredContext : CnLaw.LegalModel.ConceptReading → Model → Option CnLaw.LegalModel.RequiredEditionContext := fun _ _ => none

instance (priority := low) : WordReviewDomain Model := {}

open CnLaw.LegalModel in
instance : WordReviewDomain (Terminology.Candidate
    (DatedInterpretation (fun t => ObjectClassificationQuery t ConceptType Identity Subject Property Criterion))) :=
  ⟨"classificationCriterion", fun reading candidate => (candidate.interpret reading).requiredContext⟩

open CnLaw.LegalModel in
/-- The same proof-owned model supplies the word's review link. -/
def wordReview (_ : Alternatives Model) [domain : WordReviewDomain Model]
    (component : SourceComponent ReviewTypeBinding) (model : Lean.Name) :
    ClauseTree ReviewTypeBinding :=
  let category := if component.category.isEmpty then domain.category else component.category
  (ClauseTree.word { component with category }).withReview
    s!"本句对「{component.text}」的竞争解释。" (some model)

/-- AI: A comparison description lives with the pair it describes.
The Lean declaration and candidate keys are derived, not authored twice. -/
structure BinaryReview where
  firstProposal : String
  secondProposal : String
  distinction : String
  furtherProposals : List String := []
  furtherDistinctions : List String := []

def BinaryReview.offers (review : BinaryReview) (alternatives : Alternatives Model)
    (node : Lean.Name) (reading : CnLaw.LegalModel.ConceptReading) [domain : WordReviewDomain Model] : List Terminology.Offer :=
  let context := domain.requiredContext reading
  (alternatives.binaryOffers node review.firstProposal review.secondProposal
    review.distinction context) ++
    (alternatives.remaining.toList.zip review.furtherProposals).zipIdx.map fun ((model, proposal), index) =>
      { declaration := alternatives.key model, proposal, proofNode := some node
        distinction := review.furtherDistinctions[index]?.getD "", requiredContext := context model }

/-- AI: At runtime only the pair of candidate indices is needed. The complete witness
remains a checked proposition, so abstract observations need not be executable. -/
structure Certificate {Facts Instant Answer : Type}
    (candidates : Array (Candidate Facts Instant Answer)) where
  left : Fin candidates.size
  right : Fin candidates.size
  distinct : left ≠ right
  evidence : ∃ facts instant before after,
    (candidates[left]).applies facts instant ∧ (candidates[right]).applies facts instant ∧
    (candidates[left]).known facts instant before ∧ (candidates[right]).known facts instant after ∧
    before ≠ after

/-- Build a comparison when the two known Boolean answers are opposite.
Both readings still need applicability and a proved answer on the same query. -/
def Certificate.opposite {candidates : Array (Candidate Facts Instant Bool)}
    (left right : Fin candidates.size) (distinct : left ≠ right)
    (facts : Facts) (instant : Instant) (before : Bool)
    (leftApplies : candidates[left].applies facts instant)
    (rightApplies : candidates[right].applies facts instant)
    (leftKnown : candidates[left].known facts instant before)
    (rightKnown : candidates[right].known facts instant (!before)) :
    Certificate candidates :=
  ⟨left, right, distinct, facts, instant, before, !before,
    leftApplies, rightApplies, leftKnown, rightKnown, by cases before <;> decide⟩

structure Coverage where
  private mk ::
  candidates : Array Lean.Name
  certified : Array (Nat × Nat)

/-- AI: This inventory comes from typed certificates; it does not inspect terminology exports. -/
def coverage (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) : Coverage :=
  ⟨candidates.map (·.key), certificates.map fun cert =>
    (min cert.left.val cert.right.val, max cert.left.val cert.right.val)⟩

/-- AI: Enumerate each unordered pair once, including non-adjacent interpretations. -/
def missingPairs (record : Coverage) : Array (Lean.Name × Lean.Name) := Id.run do
  let certified : Std.HashSet (Nat × Nat) := record.certified.foldl (fun s pair => s.insert pair) {}
  let mut missing := #[]
  for left in [:record.candidates.size] do
    for right in [left + 1:record.candidates.size] do
      unless certified.contains (left, right) do
        if let (some a, some b) := (record.candidates[left]?, record.candidates[right]?) then
          missing := missing.push (a, b)
  return missing

/-- AI: The pair direction is the direction of the checked certificate,
not the normalized order used to count obligations. -/
structure ProofSource where
  left : Lean.Name
  right : Lean.Name
  fragment : Option String

/-- AI: Compiled, heterogeneous node report, without duplicate evaluator declarations. -/
structure Report where
  private mk ::
  node : Lean.Name
  pairs : Coverage
  sources : Array ProofSource

private def ofNode (node : Lean.Name) (candidates : Array (Candidate Facts Instant Answer))
    (certificates : Array (Certificate candidates)) (fragments : Array (Option String)) : Report :=
  let sources := certificates.mapIdx fun index cert =>
    ⟨candidates[cert.left].key, candidates[cert.right].key, (fragments[index]?).join⟩
  ⟨node, coverage candidates certificates, sources⟩

def Report.proofSourcesJson (report : Report) : List Lean.Json :=
  report.sources.toList.map fun source => Lean.Json.mkObj [
    ("node", Lean.toJson report.node.toString),
    ("left", Lean.toJson source.left.toString), ("right", Lean.toJson source.right.toString),
    ("fragment", Lean.toJson source.fragment)]

def Report.problems (report : Report) : Array String := Id.run do
  let mut seen : Std.HashSet Lean.Name := {}
  let mut errors := #[]
  for key in report.pairs.candidates do
    if seen.contains key then
      errors := errors.push s!"{report.node}: duplicate interpretation {key}"
    seen := seen.insert key
  for (left, right) in missingPairs report.pairs do
    errors := errors.push s!"{report.node}: missing checked counterexample between {left} and {right}"
  return errors

/-- AI: Compare compiled reports with alternatives independently found on authored
syntax nodes. A missing whole report is a failure, not an empty list of obligations. -/
def inventoryProblems (expected : List (Lean.Name × Array Lean.Name))
    (reports : List Report) : Array String := Id.run do
  let expectedByNode : Std.HashMap Lean.Name (Array Lean.Name) :=
    expected.foldl (fun result (node, keys) => result.insert node keys) {}
  let mut seen : Std.HashSet Lean.Name := {}
  let mut errors : Array String := #[]
  for report in reports do
    if seen.contains report.node then
      errors := errors.push s!"Duplicate syntax node: {report.node}"
    seen := seen.insert report.node
    match expectedByNode[report.node]? with
    | none => errors := errors.push s!"{report.node}: proof report has no declared alternatives"
    | some keys =>
      if keys != report.pairs.candidates then
        errors := errors.push s!"{report.node}: proof candidates differ from declared alternatives"
    errors := errors ++ report.problems
  for (node, _) in expected do
    unless seen.contains node do
      errors := errors.push s!"{node}: declared alternatives have no checked proof report"
  return errors

initialize reportTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `node_competition_report "Collect type-checked coverage at actual formalized syntax nodes"

end NodeCompetition

/-- A reusable value and the registered editions of its defining occurrence. -/
structure Terminology.ExportedModel (Value : Type u) where
  term : Terminology.TermId
  value : Value
  editions : List CnLaw.Edition.Reference

def Terminology.editionRefs [DecidableEq Edition] (family : CnLaw.Edition.Family Edition)
    (editions : List Edition) : List CnLaw.Edition.Reference :=
  editions.filterMap family.reference?

def Terminology.ExportedModel.covers (model : ExportedModel Value)
    (editions : List CnLaw.Edition.Reference) : Bool :=
  !editions.isEmpty && editions.all model.editions.contains

def Terminology.ExportedModel.reuse (model : ExportedModel Value)
    (editions : List CnLaw.Edition.Reference) (_available : model.covers editions = true) : Value :=
  model.value

namespace Terminology

/-- The unmarked interpretation keeps the actual export. A use does not
create a new term identity or copy its source tree. -/
def ExportedModel.inherited (origin : ExportedModel Value) : Candidate Value :=
  ⟨origin.term, origin.term.declaration, fun _ => origin.value⟩

/-- An explicit choice addresses one occurrence. Its witness uses the same
observation and default as the query. It does not establish applicability now. -/
structure LocalReading {Value Facts Instant Answer : Type}
    (origin : ExportedModel Value) (context : QueryContext Value Facts Instant Answer) where
  site : Entry
  candidate : Candidate Value
  distinct : ∃ instant facts, context.Distinguishes origin.inherited candidate instant facts

private def Entry.activeUse (entry : Entry) (reading : CnLaw.LegalModel.ConceptReading)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (now : Instant) : Bool :=
  !entry.declaresTerm && entry.tokenCount > 0 &&
  (entry.fixedSources.getD [entry.source]).contains reading.source &&
  match entry.recordedWindows.filter (·.1 == reading.source.provision.edition) with
  | [(_, some window)] => window.validInterval && window.statusAtInstant clock now == .inForce
  | _ => false

open CnLaw.InterpretiveAuthority

/-- Typed readings of cited instruments for one question. Coverage is
evidence for the actual facts and instant, never an index flag. -/
structure CitedReadings {Facts Instant : Type} (Value : Type) (now : Instant) (facts : Facts) where
  policy : CompetencePolicy
  covers : InterpretiveAuthorization → Instant → Facts → Prop
  sources : List ((citation : AuthoritativeTermCitation) ×
    (List (Candidate Value) × Coverage (covers citation.instrument.expected now facts)))
  defaultKey : CnLaw.LawSource.SourceText → Option Lean.Name := fun _ => none
  requested : Option (CnLaw.LawSource.SourceText × Lean.Name) := none

/-- Once an exact occurrence has been located, named nodes and exported
terms use the same defaults, comparisons and authoritative interpretations. -/
private def Candidate.queryAt {Value Facts Instant Answer : Type}
    (origin : Candidate Value) (target : ExactInterpretiveTarget)
    (context : QueryContext Value Facts Instant Answer)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (now : Instant) (facts : Facts)
    (requested : Option (Candidate Value))
    (authorities : Option (CitedReadings Value now facts)) : Option Answer := do
  guard (context.applies context.reading now facts)
  let (selected, reading) ← match requested, authorities with
    | some comparison, _ => pure (comparison, context.reading)
    | none, none => pure (origin, context.reading)
    | none, some inventory => do
      let assessments := inventory.sources.map fun item =>
        item.1.assessForAt target (item.2.1.map fun c => (c, item.1.instrument.reading))
          inventory.policy clock now inventory.covers facts item.2.2
      let choose := fun (models : List (Candidate Value × CnLaw.LegalModel.ConceptReading)) => do
        let (_, basis) :: _ := models | none
        let key ← match inventory.requested with
          | some (source, key) => do
            guard (source == basis.source)
            pure key
          | none => inventory.defaultKey basis.source <|>
              (match models with | [(c, _)] => some c.key | _ => none)
        selectForComparison key (models.map fun row => (row.1.key, row))
      match selectDefault origin assessments with
      | .localDecision candidate => do
        guard inventory.requested.isNone
        pure (candidate, context.reading)
      | .fromSource source _ | .unresolvedSourceText source => choose source.source.readings
      | _ => none
  let [(_, answer)] ← querySelectedAt origin.term reading [selected]
    (fun _ _ => true) (fun candidate basis instant => context.candidateApplies candidate basis instant facts)
    (fun value instant => context.evaluate value instant facts) now | none
  answer

/-- Query a use at its own printed location. Other occurrences retain the
default. Reject stale, foreign or ambiguous requests before evaluating them. -/
def ExportedModel.queryUseAt {Value Facts Instant Answer : Type}
    (origin : ExportedModel Value) (context : QueryContext Value Facts Instant Answer)
    (entries : List Entry) (site : Option Entry)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (now : Instant) (facts : Facts)
    (choice : Option (LocalReading origin context) := none)
    (authorities : Option (CitedReadings Value now facts) := none) : Option Answer := do
  -- A same-law citation must be covered by this edition of the export.
  -- Cross-law applicability needs its own source evidence.
  let location := context.reading.source.provision
  let .registered instrument := location.law | none
  guard (origin.editions.contains ⟨instrument, location.edition⟩)
  let valid := fun (e : Entry) =>
    e.term == origin.term && e.activeUse context.reading clock now
  -- Infer the location only after restricting by term, legal source and date.
  -- A choice is never a substitute for an ambiguous query target.
  let active := entries.filter valid
  let site ← match site, active with
    | some e, _ => some e
    | none, [e] => some e
    | none, _ => none
  let unique := fun (e : Entry) =>
    valid e && match active.filter (fun row => row.firstToken == e.firstToken &&
        row.tokenCount == e.tokenCount) with
      | [row] => row.spelling == e.spelling
      | _ => false
  guard (unique site)
  let requested ← match choice with
    | none => pure none
    | some localReading => do
      guard (unique localReading.site)
      pure (if localReading.site.firstToken == site.firstToken &&
          localReading.site.tokenCount == site.tokenCount then some localReading.candidate else none)
  origin.inherited.queryAt ⟨context.reading.source, site.firstToken, site.tokenCount⟩
    context clock now facts requested authorities


end Terminology

/-- Read a cited node without registering an artificial term use.
The comparison is specific to this binding and the caller's question. -/
def AnchoredClauseField.queryUseAt {Model Value Facts Instant Answer : Type}
    (binding : AnchoredClauseField Model Value)
    (context : Terminology.QueryContext Value Facts Instant Answer)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (now : Instant) (facts : Facts)
    (choice : Option { c : Terminology.Candidate Value //
      ∃ instant sample, context.Distinguishes binding.inherited c instant sample } := none)
    (authorities : Option (Terminology.CitedReadings Value now facts) := none) : Option Answer := do
  let use ← binding.resolve? context.reading.source
  guard (CnLaw.LegalModel.sourceInForce binding.windowFor (clock.legalDay now) use.target)
  let first ← binding.firstToken
  let origin := { binding.inherited with interpret := fun _ => use.value }
  origin.queryAt ⟨use.target, first, binding.tokenCount⟩ context clock now facts (choice.map Subtype.val) authorities

/-- A whole sentence can be the target of an interpretation too. Its
identity and full token interval come from the retained binding. Use the
lightweight edition lookup for ordinary projections without a dated choice. -/
def RetainedSentenceBinding.inherited (binding : RetainedSentenceBinding Value) :
    Terminology.Candidate Value :=
  ⟨⟨binding.view.key⟩, binding.view.key, fun _ => binding.model.expected⟩

/-- Project the rule from the retained tree, before supplying case facts.
Roles are the existing typed projections of this sentence. The history holds
the rule itself, never the result of evaluating it on one sample. -/
def RetainedSentenceBinding.asRelation (binding : RetainedSentenceBinding Value)
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (Operand : Type) :
    CnLaw.Objects.TemporalObjectRelation Instant (CnLaw.LegalModel.ClauseField Value Operand) Operand
      (CnLaw.LawSource.Provision × Lean.Name) Lean.Name Value CnLaw.LawSource.SourceText :=
  let reading := binding.model.reading
  let key := binding.view.key
  let id := (reading.source.provision, key)
  let period : CnLaw.LegalModel.PropertyPeriod Instant :=
    ⟨fun t => CnLaw.LegalModel.sourceInForce windowFor (clock.legalDay t) reading.source⟩
  ⟨fun field => field.select binding.model.expected,
    ⟨id, [reading], [⟨id, key, binding.model.expected, period, .interpreted reading⟩]⟩⟩

def RetainedSentenceBinding.queryUseAt {Value Facts Instant Answer : Type}
    (binding : RetainedSentenceBinding Value)
    (context : Terminology.QueryContext Value Facts Instant Answer)
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.ProvisionWindow)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (now : Instant) (facts : Facts)
    (choice : Option { c : Terminology.Candidate Value //
      ∃ instant sample, ({ context with reading := binding.model.reading } : Terminology.QueryContext Value Facts Instant Answer).Distinguishes binding.inherited c instant sample } := none)
    (authorities : Option (Terminology.CitedReadings Value now facts) := none) : Option Answer := do
  let source := binding.model.reading.source
  guard (context.reading.source == source)
  let rule := binding.asRelation windowFor clock Value
  let [active] := rule.history.attributesAt (fun r t => context.applies r t facts)
    binding.view.key now | none
  let count := binding.view.reviewTokens.length
  guard (count > 0)
  let origin := { binding.inherited with interpret := fun _ => active.value }
  origin.queryAt ⟨source, 0, count⟩
    { context with reading := binding.model.reading } clock now facts
    (choice.map Subtype.val) authorities

def NodeCompetition.Alternatives.accepts (alternatives : Alternatives Model)
    (allowed : List Lean.Name) (preferred : Option Lean.Name) : Bool :=
  !allowed.isEmpty && allowed.eraseDups.length == allowed.length &&
    allowed.all (fun key => (alternatives.find? key).isSome) &&
    preferred.all allowed.contains

/-- Explicit scope preserves the source default if it is still in range.
A choice outside that scope stays unresolved. -/
def NodeCompetition.Alternatives.selectWithin (alternatives : Alternatives Model)
    (allowed : List Lean.Name) (preferred requested : Option Lean.Name)
    (_valid : alternatives.accepts allowed preferred = true) : Option Model :=
  match requested.orElse (fun _ => preferred) with
  | some key => if allowed.contains key then alternatives.find? key else none
  | none =>
    match allowed with
    | [key] => alternatives.find? key
    | _ =>
      (alternatives.selected? none).bind fun model =>
        if allowed.contains (alternatives.key model) then some model else none

/-- AI: A proof report attaches only to a node generated by the formalization syntax. -/
macro "node_competition% " node:ident " using " certificates:term : term => do
  -- Retain the exact inline witness or proof-combinator call for review.
  -- Coverage still comes exclusively from the typed certificates.
  let fragments := match certificates with
    | `(#[$rows,*]) => rows.getElems.map fun row =>
      match row with
      | `(⟨$_left, $_right, $_distinct, $evidence⟩) => evidence.raw.reprint
      | _ => row.reprint
    | _ => #[]
  `(by
    have registered : (NodeCompetition.Alternatives.observation $node).isSome = true := by decide
    exact NodeCompetition.ofNode (formalized_node_id% $node)
      (NodeCompetition.Alternatives.observedCandidates $node) $certificates $(quote fragments))

open Elab Term in
/-- AI: A consumer that imports CnLaw can collect reports across the compiled environment. -/
elab "node_competition_reports" : term => do
  let env ← getEnv
  let names := taggedDeclarations env NodeCompetition.reportTag
  let refs := names.toArray.map mkIdent
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``NodeCompetition.Report)))

open Elab Term in
/-- AI: Discover alternatives from the generated node declarations independently of the report tags. -/
elab "node_competition_inventory" : term => do
  let env ← getEnv
  let names := (taggedDeclarations env formalizedNodePayloadTag).filter fun name =>
    (env.constants.find? name).any fun info => info.type.getAppFn.isConstOf ``NodeCompetition.Alternatives
  let pairType ← elabType (← `(Lean.Name × Array Lean.Name))
  let entries ← names.mapM fun name => do
    let keys ← elabTerm (← `(NodeCompetition.Alternatives.keys $(mkIdent name))) none
    Meta.mkAppM ``Prod.mk #[toExpr name, keys]
  Meta.mkListLit pairType entries

/-- AI: Use the already checked node certificates, keyed by their generated node IDs. -/
def terminologyJson (index : List Terminology.Entry) (reports : List NodeCompetition.Report) :
    Lean.Json :=
  let proofs := Id.run do
    let mut proofs : Std.HashMap Lean.Name (Array (Lean.Name × Lean.Name)) := {}
    for report in reports do
      let checked := report.pairs.certified.toList.filterMap fun (left, right) => do
        let baseline ← report.pairs.candidates[left]?
        let proposed ← report.pairs.candidates[right]?
        pure (baseline, proposed)
      proofs := proofs.insert report.node (proofs.getD report.node #[] ++ checked.toArray)
    return proofs
  Terminology.toJson index fun node => (proofs.getD node #[]).toList

open Elab Term in
/-- AI: Discover lexical definitions from their owning modules, even before a clause uses them. -/
elab "lexical_catalogue" : term => do
  let env ← getEnv
  let names := taggedDeclarations env CnLaw.Lexical.catalogueTag
  let refs := names.toArray.map mkIdent
  elabTerm (← `(List.flatten [$refs,*])) (some (mkApp (mkConst ``List [.zero])
    (mkConst ``CnLaw.Lexical.Definition)))

open Elab Term in
/-- AI: Discover compiled projections without importing referring articles into
the articles that define their terminology. -/
elab "article_review_projections" : term => do
  let env ← getEnv
  let names := taggedDeclarations env articleProjectionTag
  let refs := names.toArray.map mkIdent
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``ArticleProjection)))

open Elab Term in
/-- Enumerate all typed model-coverage entries emitted by formalized_article. -/
elab "article_projected_model_checks" : term => do
  let env ← getEnv
  let names := taggedDeclarations env articleModelCoverageTag
  let refs := names.toArray.map mkIdent
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero])
    (mkApp (mkConst ``List [.zero]) (mkConst ``String))))

private def FieldUseSource.toIndexJson (use : FieldUseSource) : Lean.Json :=
  let anchor (source : CnLaw.LawSource.SourceText) :=
    Lean.Json.mkObj [
      ("location", Lean.toJson (Terminology.formatLocation source)),
      ("edition", Lean.toJson source.provision.edition),
      ("quotation", Lean.toJson source.quotation)]
  Lean.Json.mkObj [
    ("citing", anchor use.citing), ("target", anchor use.target),
    ("field", Lean.toJson use.field.toString), ("readingId", Lean.toJson use.readingId),
    ("readingLabel", Lean.toJson use.readingLabel), ("citingSpan", Lean.toJson use.citingSpan),
    ("versionPolicy", Lean.toJson (match use.policy with
      | .sameEdition => "same-edition"
      | .fixed _ => "fixed"))]

def terminologySearchJson (index : List Terminology.Entry) (reports : List NodeCompetition.Report)
    (definitions : List CnLaw.Lexical.Definition)
    (projections : List ArticleProjection := []) : Lean.Json :=
  let uses := projections.flatMap fun projection =>
    projection.sentences.flatMap fun sentence => sentence.fieldUses
  Lean.Json.mkObj [("entries", terminologyJson index reports),
    ("lexicalDefinitions", .arr (definitions.map CnLaw.Lexical.Definition.toJson).toArray),
    ("fieldReferences", .arr (uses.map FieldUseSource.toIndexJson).toArray),
    ("nodeCompetitionProofs", .arr (reports.flatMap NodeCompetition.Report.proofSourcesJson).toArray)]

/-- AI: Run from a scratch module importing the full library, never from a contributing article. -/
macro "#lookup_terminology " word:str : command =>
  `(#eval Terminology.describe terminology_index $word)
syntax (name := articleExportTerm) "export_term " ident (&" models " term:max)? " => " term : term
syntax (name := articleExportTermParts) "export_term " ident "[" str,+ "]" " => " term : term
syntax (name := articleRegisterTermModels)
  "register_term_models " term:max &" models " term:max " => " term : term
syntax "use_term " term:max " => " term : term
macro_rules
  | `(use_term $termId:term => $node:term) => `(ClauseTree.terminology $node $termId false [])

private partial def registersTermModels (tree : Syntax) : Bool :=
  tree.isOfKind `CnLaw.Syntax.articleRegisterTermModels ||
    (match tree with | .node _ _ args => args.any registersTermModels | _ => false)

macro_rules
  | `(register_term_models $termId:term models $catalogue:term => $node:term) =>
    `(ClauseTree.terminology $node $termId false $catalogue)

/-- AI: A relocated definition can retain its published root-qualified declaration
name. Ordinary surface identifiers still belong to their own sentence. -/
private def termExportName (sentence authored : Name) : Name :=
  if (`_root_).isPrefixOf authored then authored else sentence ++ authored

private partial def bindTermExports (mapping : Name) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if let `(export_term $name:ident [$parts:str,*] => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let declaration := mkIdentFrom name (termExportName mapping name.getId)
    let entry ← `(@[legal_auxiliary "AI: stable identity of this explicit term export"]
      def $declaration : Terminology.TermId := term_declaration_id%)
    let (lowered, nested) ← bindTermExports mapping body.raw
    let lowered : TSyntax `term := ⟨lowered⟩
    let rendered ← `(ClauseTree.withTermParts $lowered $declaration [$parts,*])
    return (rendered.raw, #[entry] ++ nested)
  if tree.isOfKind `CnLaw.Syntax.articleExportTerm then
    let `(export_term $name:ident $[models $written:term]? => $body:term) := (⟨tree⟩ : TSyntax `term)
      | Macro.throwErrorAt tree "invalid terminology export"
    let catalogue ← match written with
      | some offers => pure offers
      | none => `([])
    let declaration := mkIdentFrom name (termExportName mapping name.getId)
    let entry ← `(@[legal_auxiliary "AI: stable identity of this exported syntax term"]
      def $declaration : Terminology.TermId := term_declaration_id%)
    let (lowered, nested) ← bindTermExports mapping body.raw
    let lowered : TSyntax `term := ⟨lowered⟩
    let rendered ← `(ClauseTree.terminology $lowered $declaration true $catalogue)
    return (rendered.raw, #[entry] ++ nested)
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut commands := #[]
    for child in args do
      let (lowered, nested) ← bindTermExports mapping child
      children := children.push lowered
      commands := commands ++ nested
    return (.node info kind children, commands)
  | other => return (other, #[])

declare_syntax_cat articleSentenceSpec
/-- AI: A sentence may name the reading it declares for reuse by its own nodes
and by a later sentence. A named reading also exposes its retained variants for
the exact family and editions bound by this sentence. -/
private def bindNamedSource (name : TSyntax `ident) (evidence : TSyntax `term)
    (family : TSyntax `ident) (editions : TSyntax `term)
    (articleWindows : Option ((TSyntax `ident) × (TSyntax `term)))
    (commands : Array (TSyntax `command)) :
    MacroM (TSyntax `term × Array (TSyntax `command)) := do
  let declaration ← `(private def $name : CnLaw.LegalModel.ConceptReading := $evidence)
  let retained := mkIdentFrom name (name.getId.str "retained")
  let history ← `(@[legal_auxiliary "AI: apply the sentence's declared retention to its source reading"]
    private def $retained : List CnLaw.LegalModel.ConceptReading :=
      CnLaw.LegalModel.Versioned.readingsForRetainedSource $family $editions $name)
  let commands := (commands.push declaration).push history
  let commands ← match articleWindows with
    | none => pure commands
    | some (registeredFamily, windows) =>
      let context := mkIdentFrom name (name.getId.str "editionContext")
      let context ← `(@[legal_auxiliary "AI: cite this named reading with its exact registered edition window"]
        private def $context
            (witnessed : (CnLaw.LegalModel.editionWindowFor? $registeredFamily $windows
              ($name).source.provision).isSome = true := by decide) :
            CnLaw.LegalModel.RequiredEditionContext :=
          ⟨($name).source, (CnLaw.LegalModel.editionWindowFor? $registeredFamily $windows
            ($name).source.provision).get witnessed⟩)
      let retainedWindow := mkIdentFrom name (name.getId.str "retainedWindow")
      let retainedWindow ← `(@[legal_auxiliary "AI: the window of the editions actually retained by this reading"]
        private def $retainedWindow
            (witnessed : (CnLaw.Edition.Family.retainedWindow? $family $windows $editions).isSome = true := by decide) :
            CnLaw.TemporalValidity.ProvisionWindow :=
          (CnLaw.Edition.Family.retainedWindow? $family $windows $editions).get witnessed)
      pure ((commands.push context).push retainedWindow)
  return (⟨name.raw⟩, commands)

private partial def findGeneratedModelField (stx : Syntax) : Option Syntax :=
  if stx.isOfKind `Lean.Parser.Command.structSimpleBinder then some stx
  else stx.getArgs.findSome? findGeneratedModelField

private partial def replaceGeneratedModelFields (fields : Array Syntax) : Syntax → Syntax
  | .node info kind args =>
    if args.size == 1 && args[0]!.isOfKind `Lean.Parser.Command.structSimpleBinder then
      .node info kind fields
    else .node info kind (args.map (replaceGeneratedModelFields fields))
  | other => other

/-- AI: Infer a time-dependent field's type from its already typed node. -/
abbrev composedFieldAt {Field : Type → Type} (_ : (Instant : Type) → Field Instant)
    (instant : Type) : Type := Field instant
declare_syntax_cat generatedModelOutput
-- No parser produces this marker. It carries an output decision between lowering passes.
private def generatedOutput : Option (TSyntax `generatedModelOutput) :=
  some ⟨Syntax.node .none `CnLaw.Syntax.generatedModelOutput #[]⟩

syntax (name := articleUseModel) "use_term " ident " as " (generatedModelOutput)? ident
  (&" only " "[" term:max,+ "]" (&" default " term:max)?)? " => " term : term

private def exportedValueName (termName : Name) : Name := termName.str "exportedModel"

private def modelExportName (termName : TSyntax `ident) : TSyntax `ident :=
  mkIdentFrom termName (exportedValueName termName.getId)

private def reuseEditionEvidence (scope : Option (TSyntax `term)) (site : Syntax) :
    MacroM (TSyntax `term) := do
  let some editions := scope |
    Macro.throwErrorAt site "typed use_term requires registered editions"
  return editions

-- The containing tree marks lexical bindings during lowering.
private def articleModelIntro := Lean.Parser.nonReservedSymbol "model" (includeIdent := true)

syntax (name := articleNodeModel)
  atomic(articleModelIntro (generatedModelOutput)? ident (":" term)? " := ") term:max
  (" at_slot " term:max)? ("," term:max)? " => " term : term

/-- Parentheses from earlier author files are accepted as ordinary Lean grouping. -/
private def articleModelTerm? (s : Syntax) : Option (TSyntax `term) :=
  if s.isOfKind `CnLaw.Syntax.articleNodeModel then some ⟨s⟩
  else if let `(($body:term)) := (⟨s⟩ : TSyntax `term) then
    if body.raw.isOfKind `CnLaw.Syntax.articleNodeModel then some body else none
  else none

/-- Follow the explicit interpretation offers and renderer of a model
chain. A term reference or export on a word can interpret its whole tree. -/
private partial def rendersModelTree (term : TSyntax `term) : Bool :=
  match term with
  | `(ClauseTree.word $_:term)
  | `(ClauseTree.projected $_:term $_:term)
  | `(NodeProjection.word $_:term $_:term) => true
  | `(($body:term)) => rendersModelTree body
  | `(model $[$_:generatedModelOutput]? $_:ident $[: $_:term]? := $_:term
        $[at_slot $_:term]? $[, $offer:term]? => $body:term) =>
    offer.isSome || rendersModelTree body
  | _ => false

-- Macro-only wrapper marking a model whose renderer belongs to a word.
-- Its child retains the same model syntax used by the author.
private def markWordModel (model : TSyntax `term) : TSyntax `term :=
  ⟨Syntax.node .none `loweredWordModel #[model.raw]⟩

private def wordModel? (s : Syntax) : Option (TSyntax `term) :=
  if s.isOfKind `loweredWordModel then some ⟨s[0]⟩ else none

private def checkPhraseModel (tree : TSyntax `term) : MacroM Unit := do
  let `(model $[$role:generatedModelOutput]? $_:ident $[: $ty:term]? := $_:term
      $[at_slot $anchor:term]? $[, $offer:term]? => $_:term) := tree |
    Macro.throwErrorAt tree "invalid node model"
  if let some anchor := anchor then
    Macro.throwErrorAt anchor "at_slot belongs to a word model"
  if role.isSome && offer.isSome then
    Macro.throwErrorAt tree "a phrase root field cannot declare an interpretation offer"

private def nodeValueType (ty : Option (TSyntax `term)) (value : TSyntax `term) :
    MacroM (TSyntax `term) := do
  if let some ty := ty then
    unless ty.raw.isOfKind ``Lean.Parser.Term.hole do return ty
  `(type_of% $value)

private def lowerNodeModel (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let `(model $[$role:generatedModelOutput]? $name:ident $[: $ty:term]? := $value:term
      $[at_slot $anchor:term]? $[, $offer:term]? => $body:term) := tree |
    Macro.throwErrorAt tree "invalid node model"
  if offer.isSome || rendersModelTree body then
    checkPhraseModel tree
    return tree
  let ty ← nodeValueType ty value
  return markWordModel (← `(model $[$role:generatedModelOutput]? $name:ident : $ty := $value
    $[at_slot $anchor]? => $body))

private structure OwnedOrganizationWord where
  id : TSyntax `ident
  key : TSyntax `str
  spelling : TSyntax `str
  /-- A present interpretation list makes this a category, never a concrete OrgId. -/
  categoryReadings : Option (TSyntax `term) := none

-- Internal lowering marker; only a lexical leaf with its own export creates it.
syntax "owned_organization_word% " str " in " term : term

/-- AI: Typed data and model role from the authored node; only words can carry a citation slot. -/
private structure NamedModelWord where
  name : TSyntax `ident
  bound : TSyntax `ident
  type : TSyntax `term
  value : TSyntax `term
  output : Bool
  anchor : Option (TSyntax `term)
  field : Option (TSyntax `ident)
  organization : Option OwnedOrganizationWord := none
  exportedTerm : Option (TSyntax `ident) := none

/-- AI: Follow only direct value aliases back to a registered shared definition.
Do not infer names from a type, a free-text category or a computed expression. -/
private partial def mentionsBinding (name : Name) (stx : Syntax) : Bool :=
  stx.getId == name || stx.getArgs.any (mentionsBinding name)

private partial def isExportedModelWord (s : Syntax) : Bool :=
  (wordModel? s).isSome ||
    (match (⟨s⟩ : TSyntax `term) with
    | `(owned_organization_word% $_:str in $inner:term) | `(($inner:term)) => isExportedModelWord inner.raw
    | _ => false)

private def hasWordReviewValue (fields : TSyntaxArray ``Lean.Parser.Term.structInstField) : Bool :=
  fields.any fun field =>
    let head := field.raw[0][0]
    if head.isIdent then head.getId.eraseMacroScopes.getRoot == `value
    else head.isNatLit? == some 4  -- SourceComponent.value is the fourth field.

/-- A word alias with review fields uses the unique exported value. A phrase
continuation or an explicit choice of readings belongs to bindModelPhrases. -/
private def namedTermWord? (tree : Syntax) (scope : Option (TSyntax `term)) :
    MacroM (Option Syntax) := do
  unless tree.isOfKind `CnLaw.Syntax.articleUseModel do return none
  let `(use_term $termName:ident as $[$role:generatedModelOutput]? $name:ident => $render:term) :=
    (⟨tree⟩ : TSyntax `term) | return none
  let `({ $fields:structInstField,* }) := render | return none
  if hasWordReviewValue fields.getElems then
    Macro.throwErrorAt render "use_term supplies the node value"
  let editions ← reuseEditionEvidence scope tree
  let value ← `(Terminology.ExportedModel.reuse $(modelExportName termName) $editions (by decide))
  let model ← lowerNodeModel (← `(model $[$role:generatedModelOutput]? $name:ident := $value => $render))
  return some (← `(use_term $termName => $model)).raw

/-- A single unannotated model on this very phrase may be reused. Do not
    search the descendants, choose among named projections or infer a reading. -/
private def directPhraseExport? (body : TSyntax `term) : Option (TSyntax `ident) := do
  -- A header model on the exported phrase is the explicit semantic operand.
  -- Its local review and child models do not replace that binding.
  if let `(model $[$_role:generatedModelOutput]? $name:ident $[: $_:term]? := $_:term => $result:term) := body then
    guard (articleModelTerm? result.raw).isNone
    return name
  let `(($formalize:term) $_:term) := body | none
  let `(fun $node:ident => $localBody:term) := formalize | none
  let `(model $[$_role:generatedModelOutput]? $name:ident $[: $_:term]? := $_:term => $result:term) := localBody | none
  guard (result.raw.isIdent && node.getId == result.raw.getId)
  return name

/-- AI: Collect and lower named words in source order. No traversal per model field. -/
private partial def lowerNamedModelWords (required : NameSet) (projections : Name → Bool × Bool) (mapping : Name) (tree : Syntax)
    (words : Array NamedModelWord) (ownedSpelling : Option (TSyntax `str) := none)
    (scope : Option (TSyntax `term) := none) :
    MacroM (Syntax × Array NamedModelWord) := do
  if let some model := articleModelTerm? tree then
    checkPhraseModel model
    if model.raw != tree then
      return ← lowerNamedModelWords required projections mapping model.raw words ownedSpelling scope
  if tree.isOfKind `reusedWordReview then
    let termName : TSyntax `ident := ⟨tree[0]⟩
    let spelling : TSyntax `str := ⟨tree[1]⟩
    let review : TSyntax `term := ⟨tree[2]⟩
    let `({ $fields:structInstField,* }) := review |
      Macro.throwErrorAt review "expected named review fields"
    if hasWordReviewValue fields.getElems then
      Macro.throwErrorAt review "use_term supplies the node value"
    let editions ← reuseEditionEvidence scope termName
    let value ← `(Terminology.ExportedModel.reuse $(modelExportName termName) $editions (by decide))
    let node ← `(use_term $termName => ClauseTree.word
      ({ text := $spelling, category := "", value := .term $value, $fields,* } :
        CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
    return (node.raw, words)
  if let some lowered ← namedTermWord? tree scope then
    return ← lowerNamedModelWords required projections mapping lowered words ownedSpelling scope
  -- A reused term already has a defining source. A projection selects
  -- its local value without creating another citation of the definition.
  if let `(use_term $id:term => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let reuseReads := fun key =>
      let (here, elsewhere) := projections key
      (here || elsewhere, false)
    let (node, words) ← lowerNamedModelWords required reuseReads mapping body.raw words ownedSpelling scope
    let node : TSyntax `term := ⟨node⟩
    return ((← `(use_term $id => $node)).raw, words)
  if let `(owned_organization_word% $text:str in $body:term) := (⟨tree⟩ : TSyntax `term) then
    return ← lowerNamedModelWords required projections mapping body.raw words (some text) scope
  if let `(export_term $name:ident => $body:term) := (⟨tree⟩ : TSyntax `term) then
    if isExportedModelWord body.raw then
      let (node, words) ← lowerNamedModelWords required projections mapping body.raw words ownedSpelling scope
      let some word := words.back? | Macro.throwErrorAt tree "exported model has no typed word"
      let node : TSyntax `term := ⟨node⟩
      let result ← `(export_term $name => $node)
      return (result.raw, words.pop.push { word with exportedTerm := some name })
    -- A phrase consumed by the sentence may already be scheduled as a
    -- named input. Keep its original export on that binding, never a child.
    if let some direct := directPhraseExport? body then
      let (node, lowered) ← lowerNamedModelWords required projections mapping body.raw words ownedSpelling scope
      let node : TSyntax `term := ⟨node⟩
      let result ← `(export_term $name => $node)
      let linked := lowered.mapIdx fun i w =>
        if i >= words.size && w.name.getId == direct.getId then { w with exportedTerm := some name } else w
      return (result.raw, linked)
  if ownedSpelling.isSome then
    if let `(($body:term)) := (⟨tree⟩ : TSyntax `term) then
      return ← lowerNamedModelWords required projections mapping body.raw words ownedSpelling scope
  if let `(model $[$role:generatedModelOutput]? $name:ident $[: $ty:term]? := $value:term => $body:term) :=
      (⟨tree⟩ : TSyntax `term) then
    if role.isSome || required.contains name.getId then
      let ty ← nodeValueType ty value
      let bound := mkIdentFrom name (mapping ++ name.getId)
      return ← lowerNamedModelWords required projections mapping body.raw
        (words.push ⟨name, bound, ty, value, role.isSome, none, none, none, none⟩) ownedSpelling scope
  if let some model := wordModel? tree then
    let `(model $[$role:generatedModelOutput]? $name:ident : $ty:term := $value:term
          $[at_slot $anchor:term]? => $render:term) := model |
      Macro.throwErrorAt model "invalid named model word"
    let bound := mkIdentFrom name (mapping ++ name.getId)
    -- A local projection needs a typed field. Only another sentence needs
    -- the additional source anchor and edition-checked reference.
    let (readHere, readElsewhere) := projections ((mapping.str "model").str "expected" ++ name.getId)
    let (_, cited) := projections bound.getId
    -- A node reference needs an occurrence, not necessarily a constructor
    -- field. Preserve typed aggregate consumers of the sentence's own Shape.
    let (aggregate, _) := projections ((mapping.str "model").str "Shape")
    let role ← if role.isNone && (readHere || readElsewhere || (cited && aggregate)) then do
      pure generatedOutput
    else pure role
    let field := if readElsewhere || cited then
      if role.isSome then some (mkIdentFrom name ((mapping.str "model").str "Shape" ++ name.getId))
      else some bound
    else none
    -- AI: The node header already carries the original text and native lexical
    -- category. A typed value can supply just its review fields.
    let render ← match render with
      | `({ $fields:structInstField,* }) =>
        let spelling := mkIdentFrom name `spelling
        let fields ← if hasWordReviewValue fields.getElems then pure fields.getElems else do
          let direct ← `(Lean.Parser.Term.structInstField| value := .term $name)
          pure (fields.getElems.push direct)
        `(({ text := $spelling, category := "", $fields:structInstField,* } :
          CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
      | _ => pure render
    let anchor ← match anchor, field with
      | none, some _ => do
        let key := quote name.getId
        pure (some (← `((⟨$key, .nominal⟩ : Anchor))))
      | _, _ => pure anchor
    let lowered ← match anchor, field with
      | some loc, some field => `(ClauseTree.named $loc (let $name := $bound; $render) [``$field])
      | some loc, none => `(ClauseTree.named $loc (let $name := $bound; $render))
      | none, _ => `(ClauseTree.word (let $name := $bound; $render))
    let organization : Option OwnedOrganizationWord := do
      let spelling ← ownedSpelling
      guard ty.raw.isIdent
      match ty.raw.getId.getString! with
      | "ObjectId" =>
        let `((CnLaw.Organization.named ⟨$key:str⟩)) := value | none
        pure { id := mkIdentFrom name (bound.getId.str "organizationId"), key, spelling }
      | "OrganizationCategory" =>
        let `(⟨⟨$key:str⟩, $readings:term⟩) := value | none
        pure ⟨mkIdentFrom name (bound.getId.str "organizationTypeId"), key, spelling, some readings⟩
      | _ => none
    let (lowered, value) ← match organization with
      | some org =>
        if let some readings := org.categoryReadings then
          pure (lowered, ← `(CnLaw.LegalModel.TemporalConcept.mk $(org.id) $readings))
        else pure (← `(ClauseTree.indexOwnedOrganization $lowered $(org.id) ``$bound),
          ← `($(org.id)))
      | none => pure (← `(ClauseTree.indexLexical $lowered $bound),
          value)
    -- Every named leaf already has one real typed payload and one source
    -- occurrence. Use that same binding in every query, not a group copy or
    -- a condition-dependent second identity.
    let lowered ← `(ClauseTree.withObjectBinding (ClauseTree.withModelNames $lowered [``$bound])
      (let value := $bound
       by first | exact some (``$bound, value) | exact none))
    return (lowered.raw, words.push ⟨name, bound, ty, value, role.isSome, anchor, field, organization, none⟩)
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut collected := words
    for child in args do
      let (lowered, more) ← lowerNamedModelWords required projections mapping child collected none scope
      children := children.push lowered
      collected := more
    return (.node info kind children, collected)
  | other => return (other, words)

/-- AI: The optional offer belongs to this model's own declaration. Its name
is supplied by the compiler, not written again in the terminology list. -/
private def lowerPhraseModel (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax) :
    MacroM (TSyntax `term × TSyntax `command × Option (TSyntax `term)) := do
  let `(model $name:ident $[: $ty:term]? := $value:term $[, $annotation:term]? => $body:term) :=
    (⟨tree⟩ : TSyntax `term) | Macro.throwErrorAt tree "invalid typed phrase"
  let bound := mkIdentFrom name (mapping ++ name.getId)
  let declaration ← match ty with
    | some explicit => `(@[formalized_node_payload, legal_auxiliary "AI: type-checked payload of a syntax phrase"]
        def $bound : $explicit := $value)
    | none => `(@[formalized_node_payload, legal_auxiliary "AI: type-checked payload of a syntax phrase"]
        def $bound := $value)
  -- AI: Open only the typed node names used by this model, within this one
  -- generated declaration. The canonical declaration names do not change.
  let localNames := (inputs.filter fun input =>
    mentionsBinding input.name.getId value.raw ||
      (ty.any fun t => mentionsBinding input.name.getId t.raw)).map (·.name)
  let declaration ← if localNames.isEmpty then pure declaration else
    let origin := mkIdentFrom name mapping
    `(open $origin ($localNames*) in $declaration:command)
  let offer ← annotation.mapM fun (note : TSyntax `term) => do
    let `({ $fields:structInstField,* }) := note |
      Macro.throwErrorAt note "expected named interpretation fields"
    if mentionsBinding `firstProposal note.raw then
      let reading := mkIdentFrom name (mapping.str "reading")
      `(CnLaw.Syntax.NodeCompetition.BinaryReview.offers $note $bound
        (formalized_node_id% $bound) $reading)
    else
      `(([{ declaration := ``$bound, $fields,* }] : List CnLaw.Syntax.Terminology.Offer))
  return (body, declaration, offer)

/-- A proof belongs to its own interpretation node. Expand its source into a
checked report after the article has introduced the cited sentence bindings. -/
private partial def bindOwnedCompetition (localName bound : TSyntax `ident) (stx : Syntax) :
    MacroM Syntax := do
  if let `(node_competition% $node:ident using $proofs:term) :=
      (⟨stx⟩ : TSyntax `term) then
    unless node.getId == localName.getId do
      Macro.throwErrorAt node "the comparison must prove the alternatives of this syntax node"
    return (← `(node_competition% $bound using $proofs)).raw
  match stx with
  | .node info kind children =>
      return .node info kind (← children.mapM (bindOwnedCompetition localName bound))
  | _ => return stx

private partial def collectAuthoredCompetitions (mapping : Name) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if let `(model $name:ident $[: $ty:term]? := $value:term ,
      { $fields:structInstField,* } => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let mut review := #[]
    let mut proposedProof : Option (TSyntax `term) := none
    for field in fields.getElems do
      if let `({ $key:ident := $payload:term }) := (← `({ $field:structInstField })) then
        if key.getId == `competition then
          if proposedProof.isSome then Macro.throwErrorAt key "duplicate competition proof"
          proposedProof := some payload
          continue
      review := review.push field
    let (body, nested) ← collectAuthoredCompetitions mapping body.raw
    let body : TSyntax `term := ⟨body⟩
    let bound := mkIdentFrom name (mapping ++ name.getId)
    let body ← if proposedProof.isSome then
        if let `(ClauseTree.word $component:term) := body then
          `(NodeCompetition.wordReview $bound $component (formalized_node_id% $bound))
        else pure body
      else pure body
    let tree ← if review.isEmpty then
      `(model $name:ident $[: $ty:term]? := $value:term => $body:term)
    else
      let note ← `({ $review:structInstField,* })
      `(model $name:ident $[: $ty:term]? := $value:term , $note:term => $body:term)
    let some proof := proposedProof | return (tree.raw, nested)
    let declaration := mkIdentFrom name (bound.getId.appendAfter "Competition")
    let proof : TSyntax `term := ⟨← bindOwnedCompetition name bound proof.raw⟩
    let report ← `(@[node_competition_report, legal_auxiliary "AI: proof authored at its syntax node"]
      def $declaration : NodeCompetition.Report := $proof)
    let owned ← `(example : ($declaration).node = formalized_node_id% $bound := rfl)
    return (tree.raw, #[report, owned] ++ nested)
  match tree with
  | .node info kind children =>
    let mut result := #[]
    let mut reports := #[]
    for child in children do
      let (lowered, next) ← collectAuthoredCompetitions mapping child
      result := result.push lowered
      reports := reports ++ next
    return (.node info kind result, reports)
  | _ => return (tree, #[])

/-- AI: Collect adjacent interpretation declarations at their own node only.
Do not pull a child's interpretation into the enclosing term's index. -/
private partial def phraseModelChain (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax) :
    MacroM (Syntax × Array (TSyntax `command) × Array (TSyntax `term)) := do
  if !tree.isOfKind `CnLaw.Syntax.articleNodeModel then
    return (tree, #[], #[])
  let (body, declaration, offer) ← lowerPhraseModel mapping inputs tree
  let (body, nested, offers) ← phraseModelChain mapping inputs body.raw
  return (body, #[declaration] ++ nested, offer.toArray ++ offers)

private partial def exportedAlternatives (body : TSyntax `term) : List (TSyntax `ident) :=
  if let `(($formalize:term) $_:term) := body then
    if let `(fun $_:ident => $inner:term) := formalize then
      exportedAlternatives inner
    else []
  else if let `(model $name:ident $[: $_:term]? := $_:term $[, $note:term]? => $rest:term) := body then
    let current := if note.any (fun note => mentionsBinding `firstProposal note.raw) then [name] else []
    current ++ exportedAlternatives rest
  else []

/-- Follow an explicit interpretation inheritance edge within this exported subtree.
A child may supply the roster only if it registers models for the inherited term. -/
private partial def inheritedAlternatives (source : Name) (tree : Syntax) :
    List (TSyntax `ident) :=
  if let `(use_term $id:ident => $body:term) := (⟨tree⟩ : TSyntax `term) then
    if id.getId == source then exportedAlternatives body else []
  else if tree.isOfKind `CnLaw.Syntax.articleExportTerm then []
  else tree.getArgs.toList.flatMap (inheritedAlternatives source)

private def alternativesAtExport (body : TSyntax `term) : List (TSyntax `ident) := Id.run do
  if let `(($formalize:term) $node:term) := body then
    if let `(fun $parameter:ident => $callee:ident [$source:ident]) := formalize then
      if callee.getId == parameter.getId.str "inheritInterpretations" then
        return inheritedAlternatives source.getId node.raw
  return exportedAlternatives body

/-- Check the resolved declaration, not just the presence of a dotted name.
    A local binder with the same spelling does not establish an edge. -/
private def verifyModelRead (target source : Ident) (message : String) : MacroM (TSyntax `command) := do
  let diagnostic := Syntax.mkStrLit message
  `(run_cmd do
    let info ← Lean.getConstInfo ``$target
    let some body := info.value? | throwError $diagnostic:str
    let reads ← Lean.Elab.Command.liftTermElabM <| resolvedValueInputs body info.name (· == ``$source)
    unless reads.contains ``$source do throwError $diagnostic:str)

/-- Two models on a phrase can denote one result when the first is its
    subject or a local name for an input to its only evaluator. Verify the
    elaborated dependency before publishing the result. -/
private def dependentPhrase? (isFunction : Name → Bool) (body : TSyntax `term) :
    Option (Ident × Ident × Bool) := do
  let `(($formalize:term) $_:term) := body | none
  let `(fun $node:ident => $localBody:term) := formalize | none
  let `(model $subject:ident $[: $_:term]? := $source:term => $inner:term) := localBody | none
  let `(model $attr:ident : $ty:term := $value:term => $last:term) := inner | none
  guard (last.raw.isIdent && node.getId == last.raw.getId)
  guard (mentionsBinding subject.getId value.raw)
  let attribution := mentionsBinding `PropertyAttribution ty.raw
  guard (attribution || (source.raw.isIdent && !source.raw.getId.getPrefix.isAnonymous &&
    isFunction attr.getId))
  return (subject, attr, attribution)

private partial def bindModelPhrases (functions : NameSet) (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax)
    (scope : Option (TSyntax `term) := none) :
    MacroM (Syntax × Array (TSyntax `command)) := do
  if let `(use_term $termName:ident as $name:ident
      $[only [$keys:term,*] $[default $preferred:term]?]? => $body:term) :=
      (⟨tree⟩ : TSyntax `term) then
    let editions ← reuseEditionEvidence scope tree
    let inherited ← `(Terminology.ExportedModel.reuse $(modelExportName termName) $editions (by decide))
    let roster ← `(($inherited).1)
    let reading ← `(($inherited).2)
    let selector ← match keys with
      | none => `(NodeCompetition.Alternatives.selected? $roster)
      | some keys =>
        let allowed ← `(([$keys,*] : List Lean.Name))
        let preferred ← match preferred.join with
          | none => `(none)
          | some key => `(some $key)
        `(fun requested =>
          NodeCompetition.Alternatives.selectWithin $roster $allowed $preferred requested (by decide))
    let rendered ← `(use_term $termName =>
      model $name:ident := (fun (requested : Option Lean.Name) => ($selector requested).map (fun candidate =>
        Terminology.Candidate.interpret candidate $reading)) => $body)
    return ← bindModelPhrases functions mapping inputs rendered.raw scope
  if let `(export_term $name:ident $[models $written:term]? => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let originalBody := body
    let roster := match written, alternativesAtExport body with
      | none, [roster] => some roster
      | _, _ => none
    let (body, declarations, offers) ← do
      -- An export on a phrase header owns the local form attached to that phrase.
      -- Do not descend into its child nodes when collecting its offers.
      if let `(($formalize:term) $node:term) := body then
        if let `(fun $parameter:ident => $localBody:term) := formalize then
          let (localBody, declarations, offers) ← phraseModelChain mapping inputs localBody.raw
          let localBody : TSyntax `term := ⟨localBody⟩
          let body ← `((fun $parameter:ident => $localBody:term) $node)
          pure (body.raw, declarations, offers)
        else phraseModelChain mapping inputs body.raw
      else phraseModelChain mapping inputs body.raw
    let (body, nested) ← bindModelPhrases functions mapping inputs body scope
    let body : TSyntax `term := ⟨body⟩
    let catalogue ← match written with
      | none => `([])
      | some list => pure list
    let catalogue ← offers.foldlM (fun current offer => `(($current ++ $offer))) catalogue
    let result ← `(export_term $name models $catalogue => $body)
    let declarations := declarations ++ nested
    -- If lowering already scheduled the header model, its typed export is
    -- attached to that declaration. Do not reinterpret the remaining local
    -- review as a second default export of the same term.
    let alreadyBound := inputs.any fun input =>
      input.exportedTerm.any (fun term => term.getId == name.getId)
    let single := if written.isNone && offers.isEmpty then directPhraseExport? originalBody else none
    let dependent := if written.isNone && offers.isEmpty && roster.isNone then
      dependentPhrase? (fun n => functions.contains (mapping ++ n)) originalBody else none
    let selected : Option (TSyntax `ident) :=
      if alreadyBound then none else roster <|> single <|> dependent.map (·.2.1)
    let declarations ← match selected, scope with
      | some selected, some editions =>
        let exportedModel := modelExportName (mkIdentFrom name (termExportName mapping name.getId))
        let bound := mkIdentFrom selected (mapping ++ selected.getId)
        let declarations ← match dependent with
          | none => pure declarations
          | some (subject, _, false) => do
            let identity := mkIdentFrom subject (mapping ++ subject.getId)
            let check ← verifyModelRead bound identity
              "the exported evaluator must use the input from its own phrase"
            pure (declarations.push check)
          | some (subject, _, true) => do
            let identity := mkIdentFrom subject (mapping ++ subject.getId)
            let check ← `(run_cmd do
              let attr ← Lean.getConstInfo ``$bound
              let some value := attr.value? | throwError "missing phrase attribution"
              let result ← Lean.Elab.Command.liftTermElabM do Lean.Meta.whnf value
              unless result.isAppOfArity ``CnLaw.Objects.PropertyAttribution.mk 4 &&
                  result.getAppArgs[2]!.isConstOf ``$identity do
                throwError "the attribution must describe the identity of its own phrase")
            pure (declarations.push check)
        let payload ← if roster.isSome then do
          let reading := mkIdentFrom name (mapping.str "reading")
          `(($bound, $reading))
        else `($bound)
        let declaration : TSyntax `command ← `(@[legal_auxiliary "AI: typed reusable model of this phrase"]
          def $exportedModel := (⟨⟨(term_declaration_id% : Terminology.TermId).declaration.getPrefix⟩, $payload, $editions⟩ : Terminology.ExportedModel _))
        pure (declarations.push declaration)
      | _, _ => pure declarations
    return (result.raw, declarations)
  if let `(use_term $termId:term => $body:term) := (⟨tree⟩ : TSyntax `term) then
    let (body, declarations, offers) ← phraseModelChain mapping inputs body.raw
    let (body, nested) ← bindModelPhrases functions mapping inputs body scope
    let body : TSyntax `term := ⟨body⟩
    let rendered ← if offers.isEmpty then `(use_term $termId => $body) else
      let initial ← `([])
      let catalogue ← offers.foldlM (fun current offer => `(($current ++ $offer))) initial
      `(register_term_models $termId models $catalogue => $body)
    return (rendered.raw, declarations ++ nested)
  if tree.isOfKind `CnLaw.Syntax.articleNodeModel then
    let (body, declaration, offer) ← lowerPhraseModel mapping inputs tree
    if offer.isSome then
      Macro.throwErrorAt tree "place the interpretation inside the term export or reference of its own syntax node"
    let (body, nested) ← bindModelPhrases functions mapping inputs body.raw scope
    return (body, #[declaration] ++ nested)
  -- Preserve the caller's helper name and resolve local projection references
  -- in this sentence's namespace, like its other generated model names.
  let localRef := fun (ident : TSyntax `ident) =>
    if ident.getId.isAtomic then mkIdentFrom ident (mapping ++ ident.getId) else ident
  if let `(NodeProjection.localWord $node:ident $review:term) := (⟨tree⟩ : TSyntax `term) then
    let head : TSyntax `term := ⟨tree[0]⟩
    return ((← `($head $(localRef node) $review)).raw, #[])
  if let `(NodeProjection.refWord $node:ident $slot:term $review:term) := (⟨tree⟩ : TSyntax `term) then
    let head : TSyntax `term := ⟨tree[0]⟩
    return ((← `($head $(localRef node) $slot $review)).raw, #[])
  match tree with
  | .node info kind args =>
    let mut children := #[]
    let mut commands := #[]
    for child in args do
      let (lowered, nested) ← bindModelPhrases functions mapping inputs child scope
      children := children.push lowered
      commands := commands ++ nested
    return (.node info kind children, commands)
  | other => return (other, #[])

declare_syntax_cat articleEditionScope
syntax " inserted_from " term:max (&" through " term:max)? : articleEditionScope
syntax " retained_from " term:max (&" through " term:max)? : articleEditionScope
declare_syntax_cat articleIndentedLine
syntax (name := articleOpaqueLine) "|" "(" term ")" : articleIndentedLine
declare_syntax_cat articleNodeWindow (behavior := symbol)
syntax (name := articleNodeWindowRetainedFrom)
  &" retained_from " term:max (&" through " term:max)? : articleNodeWindow
syntax (name := articleNodeWindowThrough) &" through " term:max : articleNodeWindow
syntax (name := articleWindowedLeaf) "|" ident str ("." ident)?
  articleNodeWindow (" => " term)? : articleIndentedLine
syntax (name := articleCollectedTerm) "|" ident str (articleNodeWindow)? " use_term " ident
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenLeaf) "|" ident str ("." ident)? : articleIndentedLine
syntax (name := articleNamedLeaf) "|" ident str ("." ident)? (articleNodeWindow)?
  &"as " ident : articleIndentedLine

syntax (name := articleWrittenReviewedLeaf) "|" ident str ("." ident)?
  (&" export_term " ident)? " => " term : articleIndentedLine
-- A lexical node may point to one local relation.
-- Only distinct, reused source anchors need an explicit slot.
syntax (name := articleWrittenLinkedLeaf) "|" ident str "[" ident "]"
  (&" at_slot " ident)? colGt "," term:max : articleIndentedLine
-- An empty reference is an explicit request for the direct parent's relation.
-- It is never inferred from the POS or spelling of the leaf.
syntax (name := articleParentRelationLeaf) "|" ident str "[" "]"
  (articleNodeWindow)? (&" at_slot " ident)? (colGt "," term:max)? : articleIndentedLine
-- [-n] starts from the same parent as [] and climbs n more tree edges.
syntax (name := articleAncestorRelationLeaf) "|" ident str "[" "-" num "]"
  (colGt "," term:max)? : articleIndentedLine
syntax (name := articleWrittenFieldsLeaf) "|" ident str ("." ident)?
  colGt "," term:max : articleIndentedLine
syntax "|" ident "⟨" term "⟩" : articleIndentedLine
declare_syntax_cat articleSourceWindow
syntax &" retained_from " term:max (&" through " term:max)? : articleSourceWindow

declare_syntax_cat articleSourceParagraph
syntax str : articleSourceParagraph
syntax (name := articleSourceParagraphWindows) atomic(
  str articleSourceWindow
  (ppLine colGt &" source " (num)? str articleSourceWindow)+) : articleSourceParagraph

-- Contextual keywords here leave ordinary Lean identifiers available.
declare_syntax_cat articlePhraseExport (behavior := both)
syntax (name := articlePhraseSource) &"source " num articleSourceParagraph : articlePhraseExport
syntax &"condition" (ppSpace ident)? : articlePhraseExport
syntax &"as " ident (" : " term:max)? : articlePhraseExport
syntax articleModelIntro ident (" : " term:max)? " := " term:max : articlePhraseExport
syntax articleModelIntro ident : articlePhraseExport
syntax &"export_term " ident ("[" str,+ "]")? : articlePhraseExport
syntax (name := articleIndentedPhrase) withPosition(
  "|" ident ("." ident)* (articleNodeWindow)?
  articlePhraseExport* ("(" ident " := " term ")")?
  colGt many1Indent(ppLine colEq articleIndentedLine)
  (colGt "," term:max)?) : articleIndentedLine

-- A review belongs to the node, not to its last child. Accept it next to
-- the header and lower it to the same canonical source-node representation.
declare_syntax_cat articleHeadingReview
syntax "," term:max : articleHeadingReview
syntax (name := articleHeadingReviewedPhrase) withPosition(
  "|" ident ("." ident)* (articleNodeWindow)?
  articlePhraseExport* ("(" ident " := " term ")")?
  colGt articleHeadingReview colGt many1Indent(ppLine colEq articleIndentedLine)) : articleIndentedLine

/-- Normalize author review placement before any structure, model,
condition or style analysis. The review's original source span is kept. -/
partial def normalizeArticleReviewOrder (s : Syntax) : Syntax :=
  match s with
  | .node info kind args =>
    let args := args.map normalizeArticleReviewOrder
    if kind == `CnLaw.Syntax.articleHeadingReviewedPhrase then
      .node info `CnLaw.Syntax.articleIndentedPhrase
        (args.extract 0 6 ++ #[args[7]!, mkNullNode args[6]!.getArgs])
    else .node info kind args
  | _ => s

private def nodeWindowBounds (window : TSyntax `articleNodeWindow) :
    MacroM (Option (TSyntax `term) × Option (TSyntax `term)) :=
  match window with
  | `(articleNodeWindow| retained_from $first:term $[through $last:term]?) =>
    pure (some first, last)
  | `(articleNodeWindow| through $last:term) => pure (none, some last)
  | _ => Macro.throwErrorAt window "expected a node edition window"

private def lowerNativePhrase (tag : TSyntax `ident) (attachment : Option (TSyntax `ident))
    (children : Array (TSyntax `labelledTree)) : MacroM (TSyntax `term) := do
  if tag.getId == `S && attachment.isSome then
    let attachment := mkIdentFrom attachment.get! (`PhraseStructure.Tree.PhraseKind ++ attachment.get!.getId)
    let children ← children.mapM fun child => `(ltree% $child)
    `(ClauseTree.nativeClause $attachment [$children,*])
  else if attachment.isSome || [`NOUN, `VERB, `ADJ, `PROPN].contains tag.getId then
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let attachment := attachment.getD (mkIdentFrom tag `projection)
    let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
    let children ← children.mapM fun child => `(ltree% $child)
    `(ClauseTree.nativePhrase $pos $attachment [$children,*])
  else `(ltree% [$tag $children*])

private def lowerDependency (tree : TSyntax `term)
    (relation : Option (TSyntax `ident)) : MacroM (TSyntax `term) :=
  match relation with
  | none => pure tree
  | some rel =>
    let native := mkIdentFrom rel (`UD.DepRel ++ rel.getId)
    `(ClauseTree.withDependency $tree $native)

private def lowerPhraseTags (tag : TSyntax `ident) (marks : Array (TSyntax `ident))
    (children : Array (TSyntax `labelledTree)) : MacroM (TSyntax `term) := do
  let (kinds, relations) := marks.partition fun mark => [`adjunction, `projection].contains mark.getId
  if kinds.size > 1 || relations.size > 1 then
    Macro.throwErrorAt tag "expected at most one attachment and one dependency"
  lowerDependency (← lowerNativePhrase tag kinds[0]? children) relations[0]?

private def positionTerm (spelling : TSyntax `str) : MacroM (TSyntax `term) := do
  match CnLaw.LawSource.ArticlePosition.parse? spelling.getString with
  | some .article => `(CnLaw.LawSource.ArticlePosition.article)
  | some (.paragraph label) => `(CnLaw.LawSource.ArticlePosition.paragraph $(quote label))
  | some (.sentence label ordinal nodes) =>
    `(CnLaw.LawSource.ArticlePosition.sentence $(quote label) $(quote ordinal) $(quote nodes))
  | none => Macro.throwErrorAt spelling "invalid structural source address"

private def ClauseTree.withAuthoredSource (tree : ClauseTree Component) (article : Nat)
    (address : CnLaw.LawSource.ArticlePosition) : ClauseTree Component :=
  ClauseTree.annotate (fun c =>
    let note := c.note.getD { description := "" }
    { c with note := some { note with sourceAddress := some (article, address) } }) tree

private def RetainedNode.withAuthoredSource (node : RetainedNode Edition Component) (article : Nat)
    (addressAt : Edition → Option CnLaw.LawSource.ArticlePosition) : RetainedNode Edition Component :=
  fun edition => do
    match ← node edition with
    | none => return none
    | some tree =>
      match addressAt edition with
      | none => none
      | some address => some (some (tree.withAuthoredSource article address))

private def phraseSource? (spec : TSyntax `articlePhraseExport) :
    Option (TSyntax `num × TSyntax `articleSourceParagraph) :=
  match spec with
  | `(articlePhraseExport| source $article:num $address:articleSourceParagraph) =>
    some (article, address)
  | _ => none

private def withPhraseNote (tree : ClauseTree Component) (note : PhraseReview) :
    ClauseTree Component :=
  ClauseTree.annotate (fun c => { c with note := some note }) tree

private def splitPhraseFields (annotation : TSyntax `term) :
    MacroM (Option (Array (TSyntax ``Lean.Parser.Term.structInstField) × Option (TSyntax `term))) := do
    let `({ $fields:structInstField,* }) := annotation | return none
    let mut regular := #[]
    let mut localBody : Option (TSyntax `term) := none
    for field in fields.getElems do
      if let `({ $key:ident := $body:term }) := (← `({ $field:structInstField })) then
        if key.getId == `formalization then
          if localBody.isSome then Macro.throwErrorAt field "duplicate node formalization"
          localBody := some body
          continue
      regular := regular.push field
    return some (regular, localBody)

private def attachPhraseReview (tree : TSyntax `term)
    (review : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match review with
  | none => pure tree
  | some annotation => do
    let some (regular, localBody) ← splitPhraseFields annotation |
      return ← `(withPhraseNote $tree ($annotation : PhraseReview))
    match localBody with
    | none => `(withPhraseNote $tree ($annotation : PhraseReview))
    | some body =>
      let node ← if regular.isEmpty then pure tree else
        `(withPhraseNote $tree ({ $regular:structInstField,* } : PhraseReview))
      `(($body) $node)

/-- AI: The review fields of a word or an explicitly projected word do not
repeat the quotation already bound by the enclosing tree line. -/
private partial def supplyWordReviewText (text : TSyntax `str) (tree : Syntax) : MacroM Syntax := do
  let tree ← match articleModelTerm? tree with
    | some model => pure (← lowerNodeModel model).raw
    | none => pure tree
  if let some model := wordModel? tree then
    let children ← model.raw.getArgs.mapM (supplyWordReviewText text)
    return (markWordModel ⟨model.raw.setArgs children⟩).raw
  let fill (review : TSyntax `term) : MacroM (TSyntax `term) := do
    let `({ $fields:structInstField,* }) := review | return review
    `(({ text := $text, category := "", $fields,* } :
      CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
  let fillProjection (review : TSyntax `term) : MacroM (TSyntax `term) := do
    let `({ $fields:structInstField,* }) := review | return review
    `(({ text := $text, category := "", value := .fromSyntax, $fields,* } :
      CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
  match (⟨tree⟩ : TSyntax `term) with
  | `(use_term $name:ident => { $fields:structInstField,* }) =>
    let review ← `({ $fields:structInstField,* })
    return Syntax.node .none `reusedWordReview #[name.raw, text.raw, review.raw]
  | `(model $name:ident $[: $ty:term]? := $value:term , $offer:term =>
      { $fields:structInstField,* }) =>
    let review ← `({ $fields:structInstField,* })
    let word ← `(ClauseTree.word $(← fill review))
    return (← `(model $name:ident $[: $ty:term]? := $value:term , $offer:term => $word:term)).raw
  | `(NodeProjection.word $node:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $node $(← fillProjection review))).raw
  | `(NodeProjection.refWord $node:ident $slot:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $node $slot $(← fillProjection review))).raw
  | `(NodeProjection.fixedModifierWord $sentence:term $slot:term $select:term $review:term) =>
    let head : TSyntax `term := ⟨tree[0]⟩
    return (← `($head $sentence $slot $select $(← fillProjection review))).raw
  | `(ClauseTree.projected $layout:term $review:term) =>
    return (← `(ClauseTree.projected $layout $(← fill review))).raw
  | `(ClauseTree.word $review:term) =>
    return (← `(ClauseTree.word $(← fill review))).raw
  | _ =>
    match tree with
    | .node info kind children =>
      return .node info kind (← children.mapM (supplyWordReviewText text))
    | other => pure other

/-- AI: Read only explicit terminal spellings, not strings appearing in a
review, model, or proof. The mapping still verifies the compiled yield. -/
private partial def writtenQuotation (stx : Syntax) : String :=
  if stx.isOfKind `CnLaw.Syntax.articleCollectedTerm ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleNamedLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleWrittenLinkedLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleParentRelationLeaf ||
      stx.isOfKind `CnLaw.Syntax.articleAncestorRelationLeaf then
    stx[2].isStrLit?.getD ""
  else String.join (stx.getArgs.toList.map writtenQuotation)

private inductive IndentedParentRelation where
  | projected (name : TSyntax `ident) (modifier pairedMarkers : Bool)
  | grammatical (quotation : Option String)

/-- Only named relations on immediate child phrases are coordination members.
Review wrappers, ordinary terminals and nested descendants do not supply a
member. The typed projection checks the actual model values during elaboration. -/
private def directPhraseRelation (line : TSyntax `articleIndentedLine) : Option (TSyntax `ident) :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $_exports:articlePhraseExport*
      ($_name:ident := $_model:term) $_children:articleIndentedLine* $[, $_note:term]?) =>
    some _name
  | _ => none

private def directConjunct (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? $_window:articleNodeWindow
      $[=> $_review:term]?) => dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]?) => dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? , $_note:term) =>
    dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $dep:ident]? $[export_term $_id:ident]? => $_val:term) =>
    dep.any (·.getId == `conj)
  | `(articleIndentedLine| | $_tag:ident $[. $marks:ident]* $[$_window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_model:term)]? $_children:articleIndentedLine* $[, $_note:term]?) =>
    marks.any (·.getId == `conj)
  | _ => false

private def hasGrammarRelation (marks : Array (TSyntax `ident))
    (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  marks.any (·.getId == `adjunction) || children.any directConjunct

private partial def containsVersionedNode (stx : Syntax) : Bool :=
  stx.isOfKind `CnLaw.Syntax.articleNodeWindowRetainedFrom ||
    stx.isOfKind `CnLaw.Syntax.articleNodeWindowThrough ||
    stx.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows ||
    stx.getArgs.any containsVersionedNode

/-- Only the path to this word determines whether the sentence's full edition
scope is valid. A window on a sibling does not shorten it. Unknown or opaque
branches cannot certify a stable export. -/
private partial def stableWordExport (key : Name) (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]? export_term $id:ident => $_render:term) => id.getId == key
  | `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_relation:term)]? $children:articleIndentedLine* $[, $_review:term]?) =>
    window.isNone && children.any (stableWordExport key)
  | _ => false

/-- Reuse the unique typed concrete reference only for a direct projection of
this very identity. A category, a different name or an arbitrary computation
cannot supply it. No lookup by spelling, article or declaration order. -/
private partial def directReference (source : Name) (v : TSyntax `term) : Bool :=
  match v with
  | `(($inner:term)) => directReference source inner
  | `(.organization $arg:ident) | `(.object $arg:ident) => arg.getId == source
  | _ => false

private def exportedWordDeclaration (words : Array NamedModelWord) (mapping : Name) (word : NamedModelWord)
    (exported : TSyntax `ident) (scope : TSyntax `term) : MacroM (TSyntax `command) := do
  let id := modelExportName (mkIdentFrom exported (termExportName mapping exported.getId))
  let mut payload : TSyntax `term := word.bound
  -- Export follows the typed identity edge even when the reference is
  -- an internal prerequisite, independent of sentence field selection.
  if word.organization.any (·.categoryReadings.isNone) then
    let refs ← words.filterM fun w => do
      unless w.type.raw.isIdent && directReference word.bound.getId w.value do return false
      let [(`CnLaw.Objects.ObjectRef, [])] ← Macro.resolveGlobalName w.type.raw.getId | return false
      return true
    if let #[ref] := refs then
      payload ← `(($(ref.value) : CnLaw.Objects.ObjectRef))
  `(@[legal_auxiliary "AI: typed model of the exported word"]
    def $id := (⟨⟨(term_declaration_id% : Terminology.TermId).declaration.getPrefix⟩, $payload, $scope⟩ : Terminology.ExportedModel _))

-- A changed descendant does not make its direct parent optional. Require a
-- stable printed child so a phrase made entirely of optional words cannot
-- supply a shared relation in editions where it has no text.
private partial def hasStablePrinting (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_relation:term)]? $children:articleIndentedLine* $[, $_review:term]?) =>
    window.isNone && children.any hasStablePrinting
  | _ => !containsVersionedNode line.raw

/-- A single group has one head. Only the final separator may be a
coordinator. No surface token determines grouping or legal meaning.
An unmarked collection additionally needs uniform, fixed lexical members. -/
private def simpleCoordination (children : Array (TSyntax `articleIndentedLine))
    (unmarked : Option Name := none) : Bool :=
  children.size >= 3 && children.size % 2 == 1 &&
    children.toList.zipIdx.all fun (child, index) =>
      let pos := child.raw[1].getId
      if index % 2 == 0 then
        match unmarked with
        | some tag => pos == tag && child.raw.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf &&
            child.raw[3].getArgs.isEmpty
        | none => ![`CCONJ, `PUNCT].contains pos && directConjunct child == (index != 0) &&
            hasStablePrinting child
      else
        pos == (if index + 2 == children.size then `CCONJ else `PUNCT) &&
          !containsVersionedNode child.raw &&
          (unmarked.isNone || ((child.raw.isOfKind `CnLaw.Syntax.articleWrittenLeaf ||
            child.raw.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
            child.raw.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf) && child.raw[3].getArgs.isEmpty))

private def flatCollection (line : Syntax) : Bool := Id.run do
  unless line.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return false
  let `(articleIndentedLine| | $tag:ident $[. $_marks:ident]* $specs:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) :=
    (⟨line⟩ : TSyntax `articleIndentedLine) | return false
  let #[collection] := specs.filter (fun x => x.raw[0].getAtomVal != "condition") | return false
  let `(articlePhraseExport| as $_:ident) := collection | return false
  return [`NOUN, `VERB].contains tag.getId && !containsVersionedNode line &&
    (simpleCoordination children (some tag.getId) ||
      (tag.getId == `NOUN && simpleCoordination children (some `PROPN)))

private def inferCollectedDependencies (line : Syntax) : Syntax := Id.run do
  unless flatCollection line do return line
  -- Preserve the original tokens, term exports, evidence and source locations.
  let parts := line[6].getArgs.mapIdx fun i child =>
    if i == 0 || i % 2 == 1 then child else
      child.setArg 3 (mkNullNode #[mkAtomFrom child ".", mkIdentFrom child `conj])
  return line.setArg 6 (line[6].setArgs parts)

/-- Only structural words marked by the direct phrase's attachment
can omit a grammatical link. A named projection is a different
choice. A version-specific conjunct alone cannot license a stable link. -/
def directGrammarMarker (owner : Syntax) (pos : Name) : Bool :=
  match (⟨owner⟩ : TSyntax `articleIndentedLine) with
  | `(articleIndentedLine| | $_:ident $[. $marks:ident]* $[$_:articleNodeWindow]? $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) =>
    if pos == `CCONJ then simpleCoordination children
    else [`PART, `ADP, `DET, `AUX].contains pos && marks.any (·.getId == `adjunction)
  | _ => false

/-- The final coordinator joins the two direct neighbours. An earlier
optional member does not change either endpoint. A dated coordinator
may also accompany a final member with exactly the same window. -/
def finalCoordinator (children : Array (TSyntax `articleIndentedLine)) (index : Nat)
    (window : Option (TSyntax `articleNodeWindow) := none) : Bool := Id.run do
  unless index > 0 && index + 2 <= children.size &&
      (children.extract (index + 2) children.size).all (fun c =>
        c.raw[1].getId == `PUNCT && hasStablePrinting c) &&
      children[index]!.raw[1].getId == `CCONJ &&
      (children.filter (·.raw[1].getId == `CCONJ)).size == 1 do return false
  let right := children[index + 1]!
  unless directConjunct right do return false
  let i := if children[index - 1]!.raw[1].getId == `PUNCT then 2 else 1
  if index < i then return false
  let left := children[index - i]!
  unless left.raw[1].getId != `PUNCT && hasStablePrinting left do return false
  if hasStablePrinting right then return true
  let some window := window | return false
  let `(articleIndentedLine| | $_:ident $_:str . $_:ident $w:articleNodeWindow $[=> $_:term]?) := right
    | return false
  return w.raw == window.raw

/-- Only a separator between stable siblings, immediately before a direct
conjunct, inherits a grammatical scope. Do not inspect its spelling or
infer the legal interpretation of coordination. -/
private def directSeparator (parent : Option IndentedParentRelation)
    (children : Array (TSyntax `articleIndentedLine)) (index : Nat) : Bool := Id.run do
  if let some (.grammatical _) := parent then
    if finalCoordinator children index then return true
  if index == 0 || children[index]?.map (·.raw[1].getId) != some `PUNCT then return false
  let some left := children[index - 1]? | return false
  let some right := children[index + 1]? | return false
  unless directConjunct right && hasStablePrinting left && hasStablePrinting right do return false
  match parent with
  | some (.grammatical _) => return ![`PUNCT, `CCONJ].contains left.raw[1].getId
  | _ => return false

/-- Compile an inherited marker to the same typed projection as an explicitly
named reference, preserving its existing anchor and its own source token. -/
private def inheritParentRelation (parent : Option IndentedParentRelation)
    (line : TSyntax `articleIndentedLine) (owner : Syntax := .missing)
    (separator : Bool := false) : MacroM (TSyntax `articleIndentedLine) := do
  -- A reviewed particle inherits a named adjunct. An adposition can
  -- share its projection only with an explicitly linked verb.
  let projectedMarker := fun (pos : Name) => match parent with
    | some (.projected _ modifier paired) =>
      modifier && (pos == `PART || (paired && pos == `ADP))
    | _ => false
  -- Reuse the explicit parent expansion, including its source and facets.
  let line ← match line with
    | `(articleIndentedLine| | $tag:ident $text:str) => do
      if separator || directGrammarMarker owner tag.getId then
        `(articleIndentedLine| | $tag $text [])
      else pure line
    | `(articleIndentedLine| | $tag:ident $text:str , $review:term) => do
      let `({ $fields:structInstField,* }) := review | pure line
      if hasWordReviewValue fields.getElems then pure line
      else if separator || directGrammarMarker owner tag.getId || projectedMarker tag.getId then
        `(articleIndentedLine| | $tag $text [] , $review)
      else if tag.getId == `CCONJ then
        Macro.throwErrorAt tag "expected a direct conjunct for the coordinator"
      else pure line
    | _ => pure line
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str [] $[at_slot $slot:ident]? $[, $note:term]?) =>
    match parent with
    | some (.projected name _ pairedMarkers) =>
      let slot := if pairedMarkers && slot.isNone && [`ADP, `VERB].contains tag.getId then
          let suffix := if tag.getId == `ADP then "Intro" else "Link"
          let stem := (name.getId.getString!.dropSuffix "Ref").toString
          some (mkIdentFrom tag (Name.mkSimple (stem ++ suffix)))
        else slot
      let review ← match note with
        | some review => pure review
        | none => `({ explanation := "" })
      `(articleIndentedLine| | $tag $text [$name] $[at_slot $slot]? , $review)
    | some (.grammatical quotation) =>
      if slot.isSome then Macro.throwErrorAt line "a grammatical relation has no model anchor"
      if [`NOUN, `PROPN, `VERB, `ADJ, `NUM].contains tag.getId then
        Macro.throwErrorAt line "a material token cannot inherit a grammar-only relation as its model"
      let explanation := Syntax.mkStrLit (match quotation with
        | some owner => "标记直接上层「" ++ owner ++ "」的句法关系。"
        | none => "标记直接上层的句法关系。")
      let review ← match note with
        | none => `({ explanation := $explanation })
        | some review => pure review
      let `({ $fields:structInstField,* }) := review |
        Macro.throwErrorAt review "expected named review fields"
      let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
      let marker := mkIdentFrom tag `marker
      let withOwner ← match quotation with
        | some owner =>
          let owner := Syntax.mkStrLit owner
          `({ $marker with scopeFacets := ⟨"所属句法层级", $owner⟩ :: ($marker).scopeFacets })
        | none => pure (⟨marker.raw⟩ : TSyntax `term)
      let binding ← if separator then `(CnLaw.LegalModel.ReviewTypeBinding.term UD.DepRel.conj)
        else `(CnLaw.LegalModel.ReviewTypeBinding.fromSyntax)
      let node ← `(ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
        let $marker : CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding :=
          { text := spelling, category := "", value := $binding, $fields,* }
        ClauseTree.word $withOwner))
      `(articleIndentedLine| | ($node))
    | none => Macro.throwErrorAt line "an inherited relation requires one relation on the direct parent"
  | _ => pure line

private def modelWordName? (s : TSyntax `term) : Option (TSyntax `ident) := do
  let model ← wordModel? s.raw
  match model with
  | `(model $[$_:generatedModelOutput]? $id:ident : $_:term := $_:term
      $[at_slot $_:term]? => $_:term) => some id
  | _ => none

private partial def conditionWordName? (s : TSyntax `term) : Option (TSyntax `ident) :=
  match s with
  | `(use_term $_:ident as $id:ident => $_:term) => some id
  | `(use_term $_:term => $body:term) => conditionWordName? body
  | `(($body:term)) => conditionWordName? body
  | `(model $[$_:generatedModelOutput]? $id:ident $[: $_:term]? := $_:term
        $[at_slot $_:term]? $[, $offer:term]? => $body:term) =>
    if offer.isSome || rendersModelTree body then none else some id
  | _ => modelWordName? s

private partial def selectedWordIds (s : Syntax) : Array (TSyntax `ident) :=
  if let some id := modelWordName? ⟨s⟩ then #[id]
  else
    let model := match (⟨s⟩ : TSyntax `articleIndentedLine) with
      | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
          $[export_term $_export:ident]? => $render:term) => conditionWordName? render
      | `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
          $_window:articleNodeWindow => $render:term) => conditionWordName? render
      | _ => none
    match model with
    | some id => #[id]
    | none => s.getArgs.flatMap selectedWordIds

private def selectedWords (s : Syntax) : Array Name :=
  (selectedWordIds s).map (·.getId)

private def coordinationSeparator (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $tag:ident $_text:str)
  | `(articleIndentedLine| | $tag:ident $_text:str . $_relation:ident)
  | `(articleIndentedLine| | $tag:ident $_text:str $_window:articleNodeWindow)
  | `(articleIndentedLine| | $tag:ident $_text:str => $_binding:term)
  | `(articleIndentedLine| | $tag:ident $_text:str , $_annotation:term)
  | `(articleIndentedLine| | $tag:ident $_text:str [] $[, $_note:term]?) =>
    [`PUNCT, `CCONJ].contains tag.getId
  | _ => false

private def localWord (kind : Name) (node : TSyntax `articleIndentedLine)
    (relation : Option Name := none) : Bool :=
  match node with
  | `(articleIndentedLine| | $pos:ident $_text:str $[. $dep:ident]? $[export_term $_id:ident]? => $_val:term) =>
    pos.getId == kind && (dep.map (·.getId)) == relation && (selectedWordIds node.raw).size == 1
  | _ => false

private def localPair? (category : Name) (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `articleIndentedLine × TSyntax `articleIndentedLine) := do
  let `(articleIndentedLine| | $pos:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $_model:term)]? $children:articleIndentedLine* $[, $_note:term]?) := line | none
  if marks.any (·.getId != `conj) || window.isSome || name.isSome then failure
  for spec in exports do
    unless (match spec with | `(articlePhraseExport| export_term $_:ident) => true | _ => false) do failure
  if pos.getId != category || children.any directConjunct then failure
  let #[first, second] := children | none
  return (first, second)

/-- A second verb requires explicit control. A noun in the same position
is the object unless a different dependency was supplied. -/
private def localComplement? (line : TSyntax `articleIndentedLine) : Option UD.DepRel := do
  let (head, dependent) ← localPair? `VERB line
  guard (localWord `VERB head)
  if localWord `NOUN dependent || localWord `NOUN dependent (some `obj) then return .obj
  guard (localWord `VERB dependent (some `xcomp))
  return .xcomp

/-- A modifier precedes its noun, an object follows its verb. -/
private def localMemberShape (category : Name) (line : TSyntax `articleIndentedLine) : Bool :=
  if localWord category line || localWord category line (some `conj) then true
  else if category == `VERB then localComplement? line == some .obj
  else Id.run do
    let some (adj, head) := localPair? category line | return false
    if !localWord `NOUN head || (selectedWordIds adj.raw).size != 1 then return false
    if localWord `NOUN adj (some `compound) || localWord `VERB adj (some `acl) then return true
    match adj with
    | `(articleIndentedLine| | $tag:ident $_:str => $_:term) => return tag.getId == `ADJ
    | `(articleIndentedLine| | $tag:ident . $mark:ident $_:articleIndentedLine* $[, $_:term]?) =>
      return tag.getId == `ADJ && mark.getId == `adjunction
    | _ => return false

/-- A nested object has one overt nominal head. Keep the typed content of
its own adjuncts together. Two unmarked nouns cannot choose each other's role. -/
private partial def nominalFields? (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × Array (TSyntax `ident)) := do
  if localWord `NOUN line || localWord `NOUN line (some `conj) then
    let #[key] := selectedWordIds line.raw | none
    return (key, #[])
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $_model:term)]? $children:articleIndentedLine* $[, $_note:term]?) := line | none
  guard (tag.getId == `NOUN && marks.all (·.getId == `conj) && window.isNone &&
    exports.all (fun e => match e with
      | `(articlePhraseExport| export_term $_:ident [$_parts:str,*]) => true
      | `(articlePhraseExport| export_term $_:ident) => true
      | _ => false) && name.isNone && !children.any directConjunct)
  let mut head := none
  let mut fields := #[]
  for child in children do
    let modifier := match child with
      | `(articleIndentedLine| | $_:ident . $mark:ident $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) =>
        mark.getId == `adjunction
      | _ => localWord `ADJ child || localWord `NOUN child (some `compound) ||
        localWord `VERB child (some `acl)
    if modifier then
      let keys := selectedWordIds child.raw
      guard (!keys.isEmpty)
      fields := fields ++ keys
    else
      guard head.isNone
      let (key, inner) ← nominalFields? child
      head := some key
      fields := fields ++ inner
  return (← head, fields)

/-- Preserve named subgroups and verb–object boundaries in nonuniform
coordinations. A nested coordination contributes its members, never its
entire list as the head of one additional member. -/
private def structuredMembers? (mapping : Name) (parts : Array (TSyntax `articleIndentedLine)) :
    MacroM (Option (Array (Array Ident × TSyntax `term))) := do
  let ref := fun (k : TSyntax `ident) => if mapping.isAnonymous then k else mkIdentFrom k (mapping ++ k.getId)
  let mut rows : Array (Array Ident × TSyntax `term) := #[]
  let verbs := parts.all (fun part => (localPair? `VERB part).isSome)
  for part in parts do
    if let `(articleIndentedLine| | $tag:ident . $mark:ident as $_:ident $children:articleIndentedLine* $[, $_:term]?) := part then
      unless tag.getId == `NOUN && mark.getId == `conj do return none
      for child in children do
        if coordinationSeparator child then continue
        let some (key, #[]) := nominalFields? child | return none
        let obj := ref key
        rows := rows.push (#[key], ← `(($obj, [])))
    else
      let (act, object) ← if verbs then do
        let some (verb, object) := localPair? `VERB part | return none
        unless localWord `VERB verb do return none
        let #[key] := selectedWordIds verb.raw | return none
        pure (some key, object)
      else pure (none, part)
      let some (key, fields) := nominalFields? object | return none
      let obj := ref key
      let args := fields.map ref
      if let some verb := act then
        let action := ref verb
        rows := rows.push (#[verb, key] ++ fields, ← `(($action, $obj, [$args,*])))
      else rows := rows.push (#[key] ++ fields, ← `(($obj, [$args,*])))
  return some rows

/-- Only a single projection returned by the phrase itself can stand for
the whole constituent. Do not pick from its nested models by type or order. -/
private def memberRoot? (note : TSyntax `term) (requireReuse : Bool) : MacroM (Option (TSyntax `ident)) := do
  let some (_, some body) ← splitPhraseFields note | return none
  let `(fun $node:ident => $inner:term) := body | return none
  let inner ← match inner with
    | `(use_term $_:term => $rest:term) => pure rest
    | _ => if requireReuse then return none else pure inner
  let `(model $[$_role:generatedModelOutput]? $id:ident $[: $_:term]? := $_:term => $out:ident) := inner | return none
  return if out.getId == node.getId then some id else none

/-- Evidence belongs to the marked subtree. The evaluator may refer to its
readers through a local name, a function or an imported declaration. -/
private def phraseModels (line : Syntax) : Array Ident :=
  line[4].getArgs.filterMap fun spec =>
    match (⟨spec⟩ : TSyntax `articlePhraseExport) with
    | `(articlePhraseExport| model $id:ident $[: $_:term]? := $_:term) => some id
    | _ => none

private def memberBindings (line : TSyntax `articleIndentedLine) :
    MacroM (Array (TSyntax `ident)) := do
  if let `(articleIndentedLine| | $_:ident $[. $_:ident]* $[$_:articleNodeWindow]?
      $exports:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) := line then
    let models := phraseModels line.raw
    if let #[id] := models then return #[id]
    unless models.isEmpty do Macro.throwErrorAt line "ambiguous coordinated phrase model"
  if let `(articleIndentedLine| | $_:ident $[. $_:ident]* $_:articlePhraseExport* $_:articleIndentedLine* , $note:term) := line then
    if let some id ← memberRoot? note true then return #[id]
    -- A coordinated predicate may supply its own entire, typed effect.
    if line.raw[1].getId == `VERB then
      if let some id ← memberRoot? note false then return #[id]
  if let some (head, object) := localPair? `VERB line then
    if localWord `VERB head then
      if let `(articleIndentedLine| | $pos:ident $[. $deps:ident]* $_:articlePhraseExport* $_:articleIndentedLine* $[, $note:term]?) := object then
        if pos.getId == `NOUN && (deps.isEmpty || deps.map (·.getId) == #[`obj]) then
          let localModels := phraseModels object.raw
          if let #[id] := localModels then return (selectedWordIds head.raw).push id
          unless localModels.isEmpty do Macro.throwErrorAt object "ambiguous object model"
          if let some review := note then
            if let some id ← memberRoot? review false then return (selectedWordIds head.raw).push id
  return selectedWordIds line.raw

/-- A coordination of clauses with overt subjects retains each subject and
its own predicate members. A coordinated predicate is already a typed list
at that constituent; an uncoordinated lexical predicate is a singleton.
Do not flatten the subject into the predicate list or choose an actor by
lexical spelling. -/
private def clauseCoordinationMembers? (mapping : Name)
    (parts : Array (TSyntax `articleIndentedLine)) :
    MacroM (Option (Array (Array Ident × TSyntax `term))) := do
  if parts.size < 2 || !parts.all (fun line => line.raw[1].getId == `S) then return none
  let ref := fun (key : Ident) =>
    if mapping.isAnonymous then key else mkIdentFrom key (mapping ++ key.getId)
  let mut rows := #[]
  for clause in parts do
    let `(articleIndentedLine| | S $[. $marks:ident]* $[$window:articleNodeWindow]?
        $exports:articlePhraseExport* $children:articleIndentedLine* $[, $_note:term]?) := clause |
      return none
    unless window.isNone && exports.isEmpty && marks.all (·.getId == `conj) do return none
    let children := children.filter (fun child => !coordinationSeparator child)
    let subjects := children.filter (fun child =>
      localWord `NOUN child (some `nsubj) || localWord `PROPN child (some `nsubj))
    if subjects.isEmpty then return none
    let #[subject] := subjects | Macro.throwErrorAt clause "expected one subject of a coordinated clause"
    let predicates := children.filter (fun child => child.raw[1].getId == `VERB)
    let #[predicate] := predicates | Macro.throwErrorAt clause "expected one predicate of a coordinated clause"
    unless children.size == 2 do Macro.throwErrorAt clause "unresolved argument of coordinated clause"
    let #[subjectKey] := selectedWordIds subject.raw |
      Macro.throwErrorAt subject "expected one bound subject"
    let subjectValue := ref subjectKey
    let (predicateKeys, values) ← if localWord `VERB predicate then do
      let #[key] := selectedWordIds predicate.raw |
        Macro.throwErrorAt predicate "expected one bound predicate"
      let value := ref key
      pure (#[key], ← `([$value]))
    else do
      let `(articleIndentedLine| | VERB as $id:ident $members:articleIndentedLine* $[, $_note:term]?) :=
        predicate | Macro.throwErrorAt predicate "expected a named coordinated predicate"
      let direct := members.filter (fun member => !coordinationSeparator member)
      unless direct.size > 1 && !directConjunct direct[0]! &&
          (direct.extract 1).all directConjunct do
        Macro.throwErrorAt predicate "expected a predicate coordination"
      pure (#[id], (⟨(ref id).raw⟩ : TSyntax `term))
    rows := rows.push (#[subjectKey] ++ predicateKeys, ← `(($subjectValue, $values)))
  unless (parts.toList.map directConjunct) == false :: List.replicate (parts.size - 1) true do
    Macro.throwErrorAt parts[0]! "expected one initial clause followed by .conj clauses"
  return some rows

/-- In a fixed coordination each direct member contributes its own typed words,
in printing order. Preserve the member boundary even when a member is itself
a phrase. Never infer a head from a spelling or silently drop a bare member. -/
private def rawCoordinationModels (mapping : Name) (id : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine))
    (resolve : TSyntax `articleIndentedLine → MacroM (Array Ident) := memberBindings) :
    MacroM (Array (Array Ident × TSyntax `term)) := do
  let mut members : Array (Array Ident × TSyntax `term) := #[]
  let parts := children.filter (fun line => !coordinationSeparator line)
  if let some clauses ← clauseCoordinationMembers? mapping parts then return clauses
  let bindings ← parts.mapM resolve
  let mixed := bindings.any (·.size == 1) && bindings.any (·.size == 2)
  let nominal := mixed && parts.all (localMemberShape `NOUN)
  let verbal := mixed && parts.all (localMemberShape `VERB)
  -- If controlled and nominal complements occur together, retain the
  -- actual relation of each member for the caller's legal interpretation.
  let relations := parts.map localComplement?
  let controlled := relations.contains (some .xcomp)
  if !controlled && !nominal && !verbal &&
      bindings.any (·.size > 2) && (bindings.map (·.size)).toList.eraseDups.length > 1 && parts.size >= 2 &&
      (parts.toList.map directConjunct == false :: List.replicate (parts.size - 1) true) then
    if let some rows ← structuredMembers? mapping parts then return rows
  let mut arity := 0
  for line in parts, keys in bindings, relation in relations do
    if directConjunct line == members.isEmpty then
      Macro.throwErrorAt line "expected one initial member followed by .conj members"
    let values := keys.map fun key =>
      if mapping.isAnonymous then key else mkIdentFrom key (mapping ++ key.getId)
    if controlled then
      let #[head, complement] := values |
        Macro.throwErrorAt line "expected one head and one complement per predicate"
      let dep ← match relation with
        | some .obj => `(UD.DepRel.obj)
        | some .xcomp => `(UD.DepRel.xcomp)
        | _ => Macro.throwErrorAt line "expected an object or a controlled complement"
      members := members.push (keys, ← `(($head, $dep, $complement)))
      continue
    if nominal || verbal then
      match values with
      | #[head] => members := members.push (keys, ← `(($head, none)))
      | #[first, second] =>
        let (head, dependent) := if nominal then (second, first) else (first, second)
        members := members.push (keys, ← `(($head, some $dependent)))
      | _ => Macro.throwErrorAt line "expected a single head with at most one local dependent"
      continue
    if values.isEmpty || (!members.isEmpty && arity != values.size) then
      Macro.throwErrorAt line "each coordinated member needs the same nonempty typed structure"
    arity := values.size
    let mut value : TSyntax `term := ⟨values.back!.raw⟩
    for word in values.pop.reverse do
      value ← `(($word, $value))
    members := members.push (keys, value)
  if members.size < 2 then Macro.throwErrorAt id "expected at least two coordinated members"
  return members

/-- A common member type is a semantic choice of the enclosing collection.
Project each actual source member through the existing Lean coercion
mechanism, before forming the collection, including across editions. -/
private def coordinationModels (mapping : Name) (id : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine))
    (resolve : TSyntax `articleIndentedLine → MacroM (Array Ident) := memberBindings)
    (target : Option (TSyntax `term) := none) :
    MacroM (Array (Array Ident × TSyntax `term)) := do
  let members ← rawCoordinationModels mapping id children resolve
  if let some target := target then
    members.mapM fun (keys, value) => do return (keys, ← `((↑$value : $target)))
  else return members

private def fixedCoordination (mapping : Name) (id : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine))
    (resolve : TSyntax `articleIndentedLine → MacroM (Array Ident) := memberBindings)
    (target : Option (TSyntax `term) := none) :
    MacroM (TSyntax `term) := do
  let members := (← coordinationModels mapping id children resolve target).map (·.2)
  `([$members,*])

/-- A fixed predicate collection can include one named, distributive
modifier and a coordinated predicate directly beside it. The modifier is
then a typed input to the same sentence, not a separately authored list. -/
private def scopedCoordination (tag : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array (TSyntax `articleIndentedLine)) := do
  guard (tag.getId == `VERB)
  let parts := children.filter fun line => match line with
    | `(articleIndentedLine| | $pos:ident $_:str . $dep:ident) =>
      !(pos.getId == `PUNCT && dep.getId == `punct)
    | _ => true
  let (first, predicate) ← match parts with
    | #[first, predicate] => some (first, predicate)
    | #[first, predicate, complement] => do
      -- The object belongs to the predicate, never to its verb list.
      let `(articleIndentedLine| | $pos:ident $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) := complement | none
      guard (pos.getId == `NOUN)
      some (first, predicate)
    | _ => none
  let `(articleIndentedLine| | $_:ident . $mark:ident
      ($_name:ident := $_:term) $_:articleIndentedLine* , $_:term) := first | none
  guard (mark.getId == `adjunction)
  let `(articleIndentedLine| | $pos:ident $[. $modes:ident]* $_:articlePhraseExport* $members:articleIndentedLine* $[, $_:term]?) := predicate | none
  guard (modes.all fun m => [`all, `any, `not].contains m.getId)
  guard (pos.getId == tag.getId)
  return members

/-- In a nominal coordination a single prenominal adjunct can qualify
the group. Return the members and the qualifier together, without mixing
the qualifier into the list or selecting a head among multiple bindings. -/
private def fixedNominalGroup (mapping : Name) (id tag : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine)) (target : Option (TSyntax `term) := none) :
    MacroM (TSyntax `term) := do
  if tag.getId == `NOUN then
    if let some first := children.toList.head? then
      if let `(articleIndentedLine| | $_:ident . $mark:ident $_:articleIndentedLine* $[, $_:term]?) := first then
        -- In “A 的、B 的” both adjuncts are members. Look past the separator.
        let next := children.toList.tail.find? (fun line => !coordinationSeparator line)
        if mark.getId == `adjunction && !next.any directConjunct then
          let #[key] := selectedWordIds first.raw |
            Macro.throwErrorAt first "a shared modifier needs exactly one typed value"
          let qualifier := mkIdentFrom key (mapping ++ key.getId)
          let members ← fixedCoordination mapping id (children.extract 1 children.size) (target := target)
          return ← `(($members, $qualifier))
  fixedCoordination mapping id children (target := target)

/-- A coordinator contributes its linguistic role only to the immediate
condition group. Ordinary coordination has no implication for evidence. -/
private def conditionLink? (line : TSyntax `articleIndentedLine) :
    Option ConditionGrouping := do
  let s := line.raw
  guard (s.isOfKind `CnLaw.Syntax.articleWrittenLeaf || s.isOfKind `CnLaw.Syntax.articleWrittenFieldsLeaf)
  guard (s[1].getId == `CCONJ)
  let some role := s[3].getArgs.back? | none
  match role.getId with
  | `any => some .any
  | `all => some .all
  | _ => none

/-- Erase only the checked evidence operation for the lexical collection
lookup. Both the source audit and expansion still require a real collection. -/
private def lexicalCoordinator (c : TSyntax `articleIndentedLine) : TSyntax `articleIndentedLine :=
  if (conditionLink? c).isNone then c else ⟨c.raw.setArg 3 (mkNullNode #[])⟩

/-- A bare coordinator can refer only to the unique fixed collection
on its immediate parent. Never search through a nested or versioned phrase.
The source audit uses the same decision as the model expander. -/
def collectionLink? (parent child : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × TSyntax `ident × TSyntax `str) := do
  let (pos, text, explicit) ← match lexicalCoordinator child with
    | `(articleIndentedLine| | $pos:ident $text:str) => some (pos, text, false)
    | `(articleIndentedLine| | $pos:ident $text:str []) => some (pos, text, true)
    | _ => none
  guard (pos.getId == `CCONJ)
  let `(articleIndentedLine| | $_:ident $[. $_:ident]* $exports:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := parent | none
  let #[id] := exports.filterMap (fun spec => match spec with
    | `(articlePhraseExport| as $id:ident $[: $_:term]?) => some id
    | _ => none) | none
  unless flatCollection parent.raw do
    guard (!containsVersionedNode parent.raw && children.any directConjunct)
    guard (explicit || simpleCoordination children)
  return (id, pos, text)

private partial def conditionRoots (s : Syntax) (wanted : Option Name := none) :
    Array (TSyntax `ident) := Id.run do
  if s.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
    -- A directly typed phrase owns its semantic binding. Its lexical
    -- components are not independent facts of the enclosing condition.
    -- An inferred composition can also be selected by its actual name;
    -- otherwise its explicit grammatical argument may be the condition.
    let typed := s[4].getArgs.filterMap fun spec => match (⟨spec⟩ : TSyntax `articlePhraseExport) with
      | `(articlePhraseExport| model $id:ident : $_:term := $_:term) => some id
      | _ => none
    unless typed.isEmpty do return typed
    let selected := (phraseModels s).filter fun id => wanted == some id.getId
    unless selected.isEmpty do return selected
  if s.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf then
    let some value := s.getArgs.back? | return #[]
    let some id := conditionWordName? ⟨value⟩ | return #[]
    return #[id]
  return s.getArgs.flatMap (fun child => conditionRoots child wanted)

private def nodeReading (review : Option (TSyntax `term)) (addition : TSyntax `term) :
    MacroM (TSyntax `term) := do
  let `({ $field:structInstField }) := addition | Macro.throwErrorAt addition "expected one field"
  let some note := review | return ← `({ description := "", $field:structInstField })
  let `({ $fields:structInstField,* }) := note | Macro.throwErrorAt note "expected named review fields"
  `({ $field:structInstField, $fields,* })

/-- The supporting phrase names its Linglib relation. Derive both indexed
endpoints from the immediate siblings without using word forms or order. -/
private def clauseEndpoints (children : TSyntaxArray `articleIndentedLine) :
    MacroM (Option (TSyntax `ident × Nat × Nat)) := do
  let mut roles := #[]
  let mut predicates := #[]
  for c in children, i in [:children.size] do
    unless c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
    let eligible := [`S, `VERB].contains c.raw[1].getId
    if eligible then predicates := predicates.push i
    for mark in c.raw[2].getArgs do
      let id := mark[1]
      if [`conditional, `purpose].contains id.getId then
        unless eligible do Macro.throwErrorAt id "expected a supporting clause or predicate"
        roles := roles.push (id, i)
  if roles.isEmpty then return none
  let #[(role, supporting)] := roles | Macro.throwErrorAt roles[0]!.1 "expected one supporting constituent"
  let #[focal] := predicates.filter (· != supporting) |
    Macro.throwErrorAt role "expected one focal sibling for the clause relation"
  return some (mkIdentFrom role (`Clause.Linking ++ role.getId), supporting, focal)

/-- A qualifier may itself contain many bindings. A marked constituent
with only adjuncts and one lexical head takes its input from the head.
Never collapse an argument, a conjunct or a competing phrase model. -/
private def qualifiedConditionHead? (line : TSyntax `articleIndentedLine) : Option Name := do
  let mut heads := #[]
  for child in line.raw[6].getArgs do
    if child.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
      guard (child[2].getArgs.map (·[1].getId) == #[`adjunction])
      continue
    let `(articleIndentedLine| | $pos:ident $_:str $[export_term $_:ident]? => $rhs:term) :=
      (⟨child⟩ : TSyntax `articleIndentedLine) | none
    let key ← conditionWordName? rhs
    heads := heads.push (PhraseStructure.Tree.terminal pos.getId key)
  let #[head] := heads | none
  let production := PhraseStructure.Tree.node line.raw[1].getId heads.toList
  guard (PhraseStructure.Tree.headIndex? production == some 0)
  let PhraseStructure.Tree.Label.terminal _ key := head.value | none
  return key.getId

/-- A condition naming a direct word on an effect-bearing phrase belongs
to that effect. It is not an input to the enclosing coordination. -/
private def localOperand? (line : Syntax) : Option Name := do
  guard (line.isOfKind `CnLaw.Syntax.articleIndentedPhrase)
  let #[modelId] := phraseModels line | none
  let #[key] := line[4].getArgs.filterMap (fun spec =>
    match (⟨spec⟩ : TSyntax `articlePhraseExport) with
    | `(articlePhraseExport| condition $key:ident) => some key.getId
    | _ => none) | none
  guard (key != modelId.getId)
  let words := line[6].getArgs.filter (·.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf)
  guard ((words.flatMap (fun w => conditionRoots w)).countP (·.getId == key) == 1)
  return key

/-- The declarations owned by this review's node, excluding bindings inside
values, descendants and unrelated review text. -/
private def attachedModelNames (line : TSyntax `articleIndentedLine) : MacroM (Array Ident) := do
  let `(articleIndentedLine| | $_:ident $[. $_:ident]* $[$_window:articleNodeWindow]? $_:articlePhraseExport* $[($_name:ident := $_value:term)]? $_:articleIndentedLine* , $review:term) := line | return #[]
  let some (_, some body) ← splitPhraseFields review | return #[]
  let `(fun $node:ident => $chain:term) := body | return #[]
  let mut current := chain
  let mut ids := #[]
  repeat
    let `(model $[$_role:generatedModelOutput]? $id:ident $[: $_:term]? := $_:term => $rest:term) := current | break
    ids := ids.push id
    current := rest
  return if current.raw.isIdent && current.raw.getId == node.getId then ids else #[]

private def conditionAnchor? (line : TSyntax `articleIndentedLine) : MacroM (Option Name) := do
  unless line.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return none
  let keys := line.raw[4].getArgs.filterMap fun spec =>
    match (⟨spec⟩ : TSyntax `articlePhraseExport) with
    | `(articlePhraseExport| condition $[$key:ident]?) => some key
    | _ => none
  if keys.isEmpty then return none
  let #[key] := keys | Macro.throwErrorAt line "duplicate condition anchor"
  -- A grouped collection can be observed by member identity or receive
  -- independent positional facts. Only the former is itself an input.
  if line.raw[4].getArgs.any (·[0].getAtomVal == "as") then
    if key.isSome || !line.raw[2].getArgs.any (fun mark => [`any, `all].contains mark[1].getId) then
      Macro.throwErrorAt line "a collection condition requires a grouped collection"
    return none
  if (localOperand? line.raw).isSome then return none
  let models := phraseModels line.raw
  let attached ← attachedModelNames line
  let descendants := line.raw[6].getArgs.flatMap (fun child => conditionRoots child (key.map (·.getId)))
  let candidates := if !models.isEmpty then models ++ attached
    else if key.isSome then attached ++ descendants
    else if descendants.isEmpty then attached else descendants
  let hits := candidates.filter fun id =>
    key.all (·.getId == id.getId)
  if key.isNone && models.isEmpty && hits.size > 1 then
    if let some head := qualifiedConditionHead? line then return some head
  let #[found] := hits | Macro.throwErrorAt line "condition must name a unique operand within this scope"
  return some found.getId

private def namedOperation? (spec : TSyntax `articlePhraseExport) : Option (TSyntax `ident) :=
  match spec with
  | `(articlePhraseExport| model $id:ident := $v:term) =>
    if v.raw.isIdent && [`ConditionGrouping.all, `ConditionGrouping.any].contains v.raw.getId
    then some id else none
  | _ => none

/-- An explicit logical group selects its direct typed operands, independently
of clause linking. Follow matching heads and conjuncts, never descend into
objects or modifier subtrees. A direct adverbial operand must itself carry
a typed key. -/
private partial def predicateInput (head : Name) (line : TSyntax `articleIndentedLine) :
    MacroM (Array Name) := do
  match line with
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $rel:ident]? $[export_term $_term:ident]? => $v:term) =>
    let modifier := (tag.getId == `ADV && rel.any (·.getId == `advmod)) ||
      (head == `NOUN && tag.getId == `ADJ && rel.any (·.getId == `amod))
    unless tag.getId == head || modifier do return #[]
    -- A typed lexical nominal modifier still belongs to its head's
    -- meaning. It is not another selected operand of the logical group.
    if head == `NOUN && rel.any (fun r => [`compound, `nmod].contains r.getId) then return #[]
    if !modifier && rel.any (·.getId != `conj) then
      Macro.throwErrorAt line "expected a predicate head or conjunct in the condition"
    -- The emitted withConditionInput checks the elaborated ObjectId, including
    -- inherited term models and inferred types, at the actual occurrence.
    let some id := conditionWordName? v |
      Macro.throwErrorAt v "expected a single typed condition predicate"
    return #[id.getId]
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $_exports:articlePhraseExport* $children:articleIndentedLine* $[, $review:term]?) =>
    unless (tag.getId == `S || tag.getId == head) &&
        marks.all (fun m => [`conj, `not, `all, `any].contains m.getId) do return #[]
    let nested ← children.mapM (predicateInput (if tag.getId == `S then `VERB else tag.getId))
    if (nested.filter (fun ks => !ks.isEmpty)).size > 1 &&
        !(marks.any (fun m => [`all, `any].contains m.getId) ||
          children.any (fun c => (conditionLink? c).isSome)) then
      Macro.throwErrorAt line "ambiguous condition predicates require a grouping"
    return nested.flatten
  | _ => return #[]

/-- The overt arguments of a two-argument predicate. These are syntactic
positions, not a claim that the subject is always the legal actor. -/
structure PredicateArguments (Subject Predicate Object : Type) where
  subject : Subject
  predicate : Predicate
  object : Object
  deriving BEq, Repr

/-- A predicate phrase can own its action and object while its subject
remains an immediate sibling. This is the same grammatical frame as the
flat three-constituent clause, not a new legal relation. -/
def PredicateArguments.ofPredicate (subject : Subject) (predicate : Predicate × Object) :
    PredicateArguments Subject Predicate Object :=
  ⟨subject, predicate.1, predicate.2⟩

/-- Only operand types with a canonical interpretation compose implicitly.
For example, two natural numbers alone do not select a comparison. -/
class PhraseComposition (Input Operator : Type) (Result : outParam Type) where
  apply : Input → Operator → Result

instance : PhraseComposition (Nat × Nat) VotingThreshold.ThresholdKind VotingThreshold.RatioThreshold :=
  ⟨VotingThreshold.RatioThreshold.ofRatio⟩

/-- Exporting a phrase is metadata, not an additional semantic operand.
The same node may both publish a term and supply one named model. -/
private def operandExports (exports : Array (TSyntax `articlePhraseExport)) :=
  exports.filter fun spec =>
    match spec with
    | `(articlePhraseExport| export_term $_:ident) => false
    | `(articlePhraseExport| export_term $_:ident [$_:str,*]) => false
    | _ => true

/-- A phrase contributes its own named model. For an unmodelled
nominal, project the unique direct head, never a nested modifier or a
same-category conjunct. A dependency-marked compound is not a head. -/
private partial def fixedOperand (line : TSyntax `articleIndentedLine) : MacroM (TSyntax `ident) := do
  match line with
  | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $[export_term $_:ident]? => $rhs:term) =>
    let some id := conditionWordName? rhs | Macro.throwErrorAt line "expected a single named operand"
    return id
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $exports:articlePhraseExport* $children:articleIndentedLine* $[, $review:term]?) =>
    let operands := operandExports exports
    if let #[spec] := operands then
      if let `(articlePhraseExport| model $id:ident $[: $_:term]? := $_:term) := spec then return id
      if let `(articlePhraseExport| as $id:ident $[: $_:term]?) := spec then return id
      Macro.throwErrorAt spec "expected one unambiguous phrase operand"
    else unless operands.isEmpty do Macro.throwErrorAt line "multiple phrase operands"
    let appositive := marks.any (fun mark => mark.getId == `appos)
    let transparentReview ← match review with
      | none => pure true
      | some note => do
        let some (_, body) ← splitPhraseFields note | pure false
        pure body.isNone
    if (marks.any (fun mark => mark.getId == `adjunction) && review.isNone) ||
        (appositive && transparentReview) then
      let operands := children.filter fun child =>
        match child with
        | `(articleIndentedLine| | $punct:ident $_:str , $note:term) =>
          let grammar := [`ADP, `PART, `PUNCT, `DET, `AUX].contains punct.getId
          let introduced := appositive && match (⟨note.raw⟩ : TSyntax `term) with
            | `({ $fields:structInstField,* }) => fields.getElems.any fun field =>
              match field with
              | `(Lean.Parser.Term.structInstField| value := .fromSyntax) => true
              | _ => false
            | _ => false
          !(grammar || introduced)
        | _ => true
      if let #[operand] := operands then return ← fixedOperand ⟨operand⟩
    if appositive then Macro.throwErrorAt line "apposition needs one typed content operand"
    unless tag.getId == `NOUN && review.isNone do Macro.throwErrorAt line "missing phrase operand"
    let mut heads := #[]
    for child in children do
      let `(articleIndentedLine| | $pos:ident $_:str $[. $dep:ident]? => $rhs:term) := child |
        Macro.throwErrorAt child "expected a direct lexical head"
      if dep.any (fun r => [`compound, `nmod].contains r.getId) then continue
      if dep.isSome then Macro.throwErrorAt child "ambiguous head dependency"
      let some key := conditionWordName? rhs | Macro.throwErrorAt child "missing operand"
      heads := heads.push (PhraseStructure.Tree.terminal pos.getId key)
    let production := PhraseStructure.Tree.node tag.getId heads.toList
    let some i := PhraseStructure.Tree.headIndex? production | Macro.throwErrorAt line "no unique head"
    let some child := heads[i]? | Macro.throwErrorAt line "missing head"
    let PhraseStructure.Tree.Label.terminal _ key := child.value | Macro.throwErrorAt line "missing key"
    return key
  | _ => Macro.throwErrorAt line "expected a direct named operand"

/-- A predicate with one object forms an action–object pair. Dependency,
not word order, identifies the object. Named predicates remain opaque. -/
private def directOperands (line : TSyntax `articleIndentedLine) :
    MacroM (Array (TSyntax `ident)) := do
  if let `(articleIndentedLine| | $pos:ident $parts:articleIndentedLine*) := line then
    if pos.getId == `VERB then
      let (targets, heads) := parts.partition fun part =>
        part.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
          part.raw[2].getArgs.any (fun m => m[1].getId == `obj)
      if let (#[target], #[verb]) := (targets, heads) then
        if let `(articleIndentedLine| | $tag:ident $_:str => $_:term) := verb then
          if tag.getId == `VERB then return #[← fixedOperand verb, ← fixedOperand target]
  return #[← fixedOperand line]

private def directMemberSequence (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  let members := children.filter (fun child => !coordinationSeparator child)
  members.size > 1 && !directConjunct members[0]! && (members.extract 1).all directConjunct

/-- The same direct coordination supplies an operand in fixed and selected trees.
   Its members are read from the applicable tree. -/
private def unnamedCoordination? (line : TSyntax `articleIndentedLine) :
    Option (Ident × Option (TSyntax `articleNodeWindow) × Array (TSyntax `articleIndentedLine)) := do
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := line | none
  guard (exports.isEmpty && [`NOUN, `VERB].contains tag.getId &&
    marks.all (fun mark => ![`any, `all, `not].contains mark.getId) && directMemberSequence children)
  return (tag, window, children)

/-- Extract the immediate role once from the native author tree. A
review-only copula supplies syntax but never an independent semantic value.
A named nominal or verbal head can be unmarked. -/
private def directPredicateRole? (node : TSyntax `articleIndentedLine) : Option Name :=
  match node with
  | `(articleIndentedLine| | $pos:ident $_:str . $dep:ident , $_:term) =>
    if pos.getId == `AUX && dep.getId == `cop then some `cop else none
  | `(articleIndentedLine| | $pos:ident $_:str $[. $dep:ident]? $[export_term $_:ident]? => $_:term) =>
    if dep.isSome then dep.map (·.getId)
    else if pos.getId == `VERB then some `verbalPredicate
    else if [`NOUN, `PROPN, `ADJ].contains pos.getId then some `nominalPredicate
    else none
  | `(articleIndentedLine| | $pos:ident $[. $marks:ident]* $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) =>
    let relations := marks.filter fun mark => ![`adjunction, `projection].contains mark.getId
    if let #[mark] := relations then some mark.getId
    else if relations.isEmpty && !marks.any (·.getId == `adjunction) then
      if [`NOUN, `PROPN, `ADJ].contains pos.getId then some `nominalPredicate
      else if pos.getId == `VERB then some `verbalPredicate else none
    else none
  | _ => none

/-- Match exactly one immediate constituent for every requested role.
Unrecognized, repeated or extra constituents are not silently selected. -/
private def directRoleOrder? (children : Array (TSyntax `articleIndentedLine))
    (roles : Array (List Name)) : Option (Array Nat) := do
  let members := children.toList.zipIdx.filter fun (node, _) =>
    !coordinationSeparator node &&
      !(match node with
        | `(articleIndentedLine| | $pos:ident $_:str $[. $_dep:ident]? , { $fields:structInstField,* }) =>
          directPredicateRole? node == none &&
            [`ADP, `PART, `PUNCT, `DET, `AUX, `CCONJ, `SCONJ].contains pos.getId &&
            fields.getElems.any (fun field => match field with
              | `(Lean.Parser.Term.structInstField| value := .fromSyntax) => true
              | _ => false)
        | _ => false)
  guard (members.length == roles.size)
  let order ← roles.mapM fun candidates => do
    let [(_, index)] := members.filter (fun (node, _) =>
      (directPredicateRole? node).any candidates.contains) | none
    some index
  guard (order.toList.eraseDups.length == roles.size)
  return order

/-- Direct transitive roles, independent of word order. -/
private def directClauseOrder? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array Nat) :=
  directRoleOrder? children #[[`nsubj, `csubj], [`verbalPredicate], [`obj]]

/-- The same role resolver identifies the two operands of a copular
predication; the third source constituent is grammatical, not a model. -/
private def directCopularOrder? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array Nat) :=
  (directRoleOrder? children #[[`nsubj, `csubj], [`nominalPredicate], [`cop]]).map
    (·.extract 0 2)

/-- Composition follows the actual marked roles of a direct
constituent. A nominal modifier qualifies its head; a complement is the
content of its governing predicate. The chosen model constructor, not
this syntax operation, decides the resulting legal meaning. -/
private def directCompositionOrder? (category : Name)
    (children : Array (TSyntax `articleIndentedLine)) : Option (Array Nat) :=
  if category == `S then
    (directClauseOrder? children).orElse (fun _ =>
      (directCopularOrder? children).orElse (fun _ =>
        directRoleOrder? children #[[`nsubj, `csubj], [`verbalPredicate]]))
  else if category == `NOUN then
    directRoleOrder? children #[[`nominalPredicate], [`amod, `nmod, `compound, `det, `appos, `acl]]
  else if category == `VERB then
    (directRoleOrder? children #[[`verbalPredicate], [`obj]]).orElse
      (fun _ => directRoleOrder? children #[[`xcomp, `ccomp], [`verbalPredicate]])
  else none

/-- The checked direct operands, rather than every lexical descendant,
are the dependencies of the selected composition. A named child phrase
owns its own source bindings. -/
private def directCompositionKeys (category : Name)
    (children : Array (TSyntax `articleIndentedLine)) : MacroM (Array Name) := do
  let some order := directCompositionOrder? category children |
    Macro.throwError "expected an unambiguous direct composition"
  let operands ← order.mapM fun index => directOperands children[index]!
  return operands.flatten.map (·.getId)

/-- Compose immediate models only. A single adjunct and its head bind
in head–modifier order independently of their surface order. -/
private def fixedApplication (mapping : Name) (op : TSyntax `term)
    (children : Array (TSyntax `articleIndentedLine)) (subject : Option (TSyntax `ident))
    (selected : Std.HashMap Nat (TSyntax `term) := {}) (category : Name := .anonymous) : MacroM (TSyntax `term) := do
  unless op.raw.isIdent && children.size >= 2 do
    Macro.throwErrorAt op "expected a function on direct named operands"
  let mut args := #[]
  let mut seen : NameSet := {}
  -- An externally supplied subject selects the existing actor/action/target
  -- composition. Its action is the governing verbal head, not its content.
  let roleOrder := if subject.isSome && category == `VERB then
      directRoleOrder? children #[[`verbalPredicate], [`obj, `xcomp, `ccomp]]
    else directCompositionOrder? category children
  let order := roleOrder.getD (Array.range children.size)
  for i in order do
    let line := children[i]!
    -- The role-ordered and source-ordered cases share grammatical separator
    -- treatment. Only an actual named semantic binding can be an operand.
    if coordinationSeparator line && (selectedWordIds line.raw).isEmpty then continue
    if let `(articleIndentedLine| | $_:ident $_:str , $_:term) := line then continue
    if let some value := selected[i]? then
      args := args.push value
      continue
    if !containsVersionedNode line.raw then
      if let some (tag, none, members) := unnamedCoordination? line then
        args := args.push (← fixedNominalGroup mapping tag tag members)
        continue
    let names ← directOperands line
    for id in names do
      if seen.contains id.getId then
        Macro.throwErrorAt line "ambiguous phrase operand"
      seen := seen.insert id.getId
    let bound := names.map fun id =>
      if mapping.isAnonymous then id else mkIdentFrom id (mapping ++ id.getId)
    let arg ← match bound with
      | #[a, b] => `(($a:ident, $b:ident))
      | #[a] => pure (⟨a.raw⟩ : TSyntax `term)
      | _ => Macro.throwErrorAt line "ambiguous phrase operand"
    args := args.push arg
  if args.size < 2 then Macro.throwErrorAt op "expected two or more semantic operands"
  if roleOrder.isNone then if let #[a, b] := children then
    let modifier := fun (c : TSyntax `articleIndentedLine) =>
      match c with
      | `(articleIndentedLine| | $_:ident $_:str . $rel:ident => $_:term) =>
        [`acl, `amod, `nmod].contains rel.getId
      | _ => c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
          c.raw[2].getArgs.any (fun mark => mark[1].getId == `adjunction)
    if modifier a && modifier b then Macro.throwErrorAt op "two modifiers without a head"
    if modifier a then args := args.reverse
  if let some actor := subject then
    let #[action, target] := args | Macro.throwErrorAt op "ambiguous predicate arguments"
    return ← `(PhraseComposition.apply ($actor, $action, $target) $op)
  `($op $args*)

-- Only descend through syntax-tree children. A condition in a quoted
-- example or an unrelated review term does not supply an operand.
private partial def containsCondition (line : Syntax) : Bool :=
  line.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    (line[2].getArgs.any (fun mark => [`all, `any].contains mark[1].getId) ||
     line[4].getArgs.any (fun spec => spec[0].getAtomVal == "condition") ||
     line[6].getArgs.any fun child =>
       (conditionLink? ⟨child⟩).isSome || containsCondition child)

/-- An effect can have one requirement without a redundant unary conjunction.
Only follow unconsumed condition operands. A nested model owns its own scope. -/
private partial def hasFreeCondition (line : Syntax) : Bool :=
  line.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    (localOperand? line).isNone &&
    (line[4].getArgs.any (·[0].getAtomVal == "condition") ||
      ((phraseModels line).isEmpty &&
        line[6].getArgs.any hasFreeCondition))

private def bindsCondition (line : Syntax) : Bool :=
  line.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    !(phraseModels line).isEmpty &&
    ((localOperand? line).isSome ||
      (!line[4].getArgs.any (·[0].getAtomVal == "condition") && line[6].getArgs.any hasFreeCondition))

/-- Keep declaration identity on the source constituent independently
of its public projection or the operation that gives it meaning. -/
private def markPhraseFields (mapping : Name) (names : Array Ident) (tree : TSyntax `term) :
    MacroM (TSyntax `term) := do
  if mapping.isAnonymous || names.isEmpty then return tree
  let fields ← names.mapM fun n => do
    let target := mkIdentFrom n (mapping ++ n.getId)
    `(``$target)
  `(ClauseTree.withModelNames $tree [$fields,*])

/-- Attach the stable source names collected from the actual retained
phrase headers. The transient parser positions are discarded on lowering. -/
private def markRetainedPhraseFields (tag : Ident)
    (fields : Std.HashMap Nat (List Name)) (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let some pos := tag.raw.getPos? | return tree
  let some names := fields[pos.byteIdx]? | return tree
  `(ClauseTree.withModelNames $tree $(quote names))

/-- Resolve a default conjunction on the existing constituent before
both declaration scheduling and tree lowering. A predicate that already
owns an effect does not donate its inputs to another predicate. -/
private def defaultConditionGroup (s : Syntax) (withinEffect : Bool := false) : MacroM Syntax := do
  unless s.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return s
  let marks := s[2].getArgs
  let children := s[6].getArgs
  if marks.any (fun m => [`any, `all].contains m[1].getId) ||
      children.any (fun c => (conditionLink? ⟨c⟩).isSome) then return s
  -- A closed rule owns its observations. Bare operator projections
  -- may be used as operands but two such projections alone do not
  -- create a new enclosing condition across sibling effects.
  let free := children.filter fun c =>
    containsCondition c && (localOperand? c).isNone && ((phraseModels c).isEmpty || c[4].getArgs.any (·[0].getAtomVal == "condition"))
  let specs := s[4].getArgs
  let bare := fun (e : Syntax) => e[0].getAtomVal == "condition" && e[1].getArgs.isEmpty
  let head := if s[1].getId == `S then `VERB else s[1].getId
  let direct := children.filter fun c =>
    let tag := c[1].getId
    tag == head || (tag == `ADJ && head == `NOUN) || (tag == `ADV && head == `VERB)
  let marked := specs.any bare && (direct.size > 1 || (!free.isEmpty && !direct.isEmpty))
  -- Unconsumed sibling condition groups within the same governing
  -- effect already declare their logical meaning. Their enclosing
  -- constituent does not need a redundant condition or .all marker.
  let sameScope := free.size >= 2 &&
    (withinEffect || !(phraseModels s).isEmpty || children.any hasFreeCondition)
  if !marked && !sameScope && !marks.any (·[1].getId == `not) then return s
  let tag : Ident := ⟨s[1]⟩
  let parts := children.map fun c => (⟨c⟩ : TSyntax `articleIndentedLine)
  let op := mkIdentFrom s `all
  let node ← `(articleIndentedLine| | $tag:ident . $op:ident $parts:articleIndentedLine*)
  let result := s.setArg 2 (mkNullNode (marks ++ node.raw[2].getArgs))
  if marked then return result.setArg 4 (mkNullNode (specs.filter fun e => !bare e))
  return result

/-- Normalize free condition groups in the context of their nearest
authored effect. Only tree children inherit that scope; review terms
and independently modeled branches do not supply sibling inputs. -/
private partial def normalizeConditionScopes (s : Syntax) (inEffect : Bool := false) :
    MacroM Syntax := do
  if s.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
    let withinEffect := inEffect || (!(phraseModels s).isEmpty && containsCondition s)
    let children ← s[6].getArgs.mapM fun child => normalizeConditionScopes child withinEffect
    defaultConditionGroup (s.setArg 6 (s[6].setArgs children)) withinEffect
  else
    match s with
    | .node info kind args =>
      return .node info kind (← args.mapM fun arg => normalizeConditionScopes arg false)
    | _ => return s

/-- Only an explicit condition on the subject can supply a shared
observation. A syntactic subject by itself says nothing about applicability.
Capture only the predicate or its direct coordination, never a nested verb. -/
private def subjectRequirements (lines : Array (TSyntax `articleIndentedLine)) :
    MacroM (NameMap (Ident × Option (TSyntax `term))) := do
  let mut subjects := #[]
  let mut predicates := #[]
  for line in lines do
    if coordinationSeparator line then continue
    if !line.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
      if let `(articleIndentedLine| | $_:ident $_:str . $dep:ident $[export_term $_:ident]? => $_:term) := line then
        if dep.getId == `nsubj then subjects := subjects.push none
      continue
    let marks := line.raw[2].getArgs.map (·[1].getId)
    if marks.contains `nsubj || marks.contains `csubj then
      subjects := subjects.push ((← conditionAnchor? line).map (mkIdentFrom line ·))
    else if line.raw[1].getId == `VERB then predicates := predicates.push line
  if subjects.all Option.isNone then return {}
  let #[some subject] := subjects | Macro.throwError "ambiguous condition subject"
  let parts : Array (TSyntax `articleIndentedLine) := if let #[predicate] := predicates then
    if !predicate.raw[4].getArgs.isEmpty then #[predicate] else
      (predicate.raw[6].getArgs.map fun x => (⟨x⟩ : TSyntax `articleIndentedLine)).filter
        (fun x => !coordinationSeparator x)
    else predicates
  if parts.isEmpty then Macro.throwErrorAt subject "missing governing predicate"
  let mut result : NameMap (Ident × Option (TSyntax `term)) := {}
  for part in parts, i in [:parts.size] do
    let `(articleIndentedLine| | $pos:ident $[. $rel:ident]* $specs:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) := part |
      Macro.throwErrorAt part "expected a governed predicate model"
    let #[id] := specs.filterMap (fun spec => match spec with
      | `(articlePhraseExport| model $id:ident $[: $_:term]? := $_:term) => some id
      | _ => none) |
      Macro.throwErrorAt part "expected a governed predicate model"
    unless pos.getId == `VERB && rel.map (·.getId) == (if i == 0 then #[] else #[`conj]) do
      Macro.throwErrorAt part "expected a direct predicate or conjunct"
    if result.contains id.getId then Macro.throwErrorAt id "duplicate predicate model"
    -- Each predicate owns its own conditions. Attach that same
    -- conjunction to the sentence only when it has a single effect.
    let group ← if bindsCondition part.raw then pure (some (← `(ConditionGrouping.all))) else pure none
    result := result.insert id.getId (subject, group)
  return result

inductive ConditionError where
  | invalidScope | incompatibleEffects
  | missingRoot | missingOperand | ungroupedOperands | nonLeafOperand
  | unresolvedInput (key : Lean.Name) | duplicateInput
  deriving DecidableEq, Repr

open CnLaw.Organization in
/-- A source fact may be evaluated against any evidence context. Missing facts stay unknown. -/
structure CompiledCondition (Facts : Type) (Result : Type := FactStatus) (Input : Type := Lean.Name) where
  evaluate : Facts → Result
  inputs : List Input

open CnLaw.Organization in
/-- One three-valued operation for the realized tree and for rules
generated while elaborating that tree. Negation covers the entire group. -/
def ConditionGrouping.evaluate (group : ConditionGrouping)
    (first : FactStatus) (rest : List FactStatus) : FactStatus :=
  match group with
  | .not inner => (inner.evaluate first rest).not
  | .all => rest.foldl FactStatus.and first
  | .any => rest.foldl FactStatus.or first

/-- Combine the resolved children of one source node in source order. -/
def CompiledCondition.ofChildren {Facts Result Input Op : Type}
    (applyGroup : Op → Result → List Result → Result) (group : Option Op)
    (parts : List (CompiledCondition Facts Result Input)) :
    Except ConditionError (Option (CompiledCondition Facts Result Input)) :=
  match group, parts with
  | some _, [] => .error .missingOperand
  | some op, first :: rest =>
    .ok (some ⟨fun facts => applyGroup op (first.evaluate facts) (rest.map (·.evaluate facts)),
      first.inputs ++ rest.flatMap (·.inputs)⟩)
  | none, [] => .ok none
  | none, [part] => .ok (some part)
  | none, _ => .error .ungroupedOperands

/-- Input types for an authored rule. The source tree determines grouping and scope. -/
private inductive ConditionSlot where
  | fact (key : Name)
  | observation (key : Ident)
  | objects (keys : List Name)

private def ConditionSlot.factKey? : ConditionSlot → Option Name
  | .fact key => some key
  | _ => none

private def conditionBinding (mapping : Name) (ref : Ident) (slots : List ConditionSlot) : MacroM (TSyntax `term) := do
  let single := mkIdentFrom ref `CnLaw.Syntax.ConditionEvidence.single
  let product := mkIdentFrom ref `CnLaw.Syntax.ConditionEvidence.product
  let bindings ← slots.mapM fun slot => do
    match slot with
    | .fact key =>
      let operand := mkIdentFrom ref (if key.isAtomic then mapping ++ key else key)
      let observe := mkIdentFrom ref `CnLaw.Syntax.ConditionOperand.observe
      `($single $(quote key) ($observe $operand))
    | .observation key =>
      let read := mkIdentFrom ref `CnLaw.Syntax.Observation.read
      `($single ``$key ($read $key))
    | .objects names =>
      let lookup := mkIdentFrom ref `CnLaw.Syntax.ConditionEvidence.objects
      `($lookup $(quote names))
  let last :: previous := bindings.reverse | Macro.throwErrorAt ref "empty condition scope"
  previous.foldlM (fun acc part => `($product $part $acc)) last

private def derivedConditionRule (ns mapping : Name) (id : Ident) (binding effect : TSyntax `term) :
    MacroM (TSyntax `term) := do
  let tree := mkIdentFrom id (mapping.str "syntax")
  let reading := mkIdentFrom id (mapping.str "reading")
  let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.deriveRule
  let specialize := mkIdentFrom id `CnLaw.Syntax.ClauseTree.specializeRule
  `($specialize ($derive $tree $reading $(quote (ns ++ mapping ++ id.getId)) $binding $effect))

private partial def lowerLineWithEvidence (line : TSyntax `articleIndentedLine)
    (mapping : Name := .anonymous) (ancestors : List (Option IndentedParentRelation) := [])
    (path : Name := `inheritedRelation) (shared : Bool := false) (supporting : Bool := false)
    (inputs : Array Name := #[]) (scopeKey : Option Name := none) (governedGroup := false) (predicate := false)
    (subject : Option (TSyntax `ident) := none) (requirements : NameMap (Ident × Option (TSyntax `term)) := {})
    (inRule : Bool := false) (ns : Name := .anonymous) (inheritedModifier := false)
    (linkedConditional : Bool := false) (retainedFields : Std.HashMap Nat (List Name) := {}) :
    MacroM (TSyntax `labelledTree × Array (List ConditionSlot)) := do
  let plain := fun (tree : MacroM (TSyntax `labelledTree)) => do
    return (← tree, (#[] : Array (List ConditionSlot)))
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str [- $depth:num]
        $[, $note:term]?) =>
    if depth.getNat == 0 then Macro.throwErrorAt depth "use [] for the direct parent"
    let some relation := ancestors[depth.getNat]? |
      Macro.throwErrorAt depth "ancestor reference goes above the authored phrase tree"
    let anchor := mkIdentFrom text path
    let (selected, slot) ← match relation with
      | some (.projected name modifier _) => pure (.projected name modifier false, some anchor)
      | _ => Macro.throwErrorAt depth "the selected ancestor must declare a typed relation"
    let marker ← `(articleIndentedLine| | $tag $text [] $[at_slot $slot]? $[, $note]?)
    lowerLineWithEvidence (← inheritParentRelation (some selected) marker) mapping ancestors path
      (retainedFields := retainedFields)
  | `(articleIndentedLine| | ($node:term)) => plain `(labelledTree| ($node))
  | `(articleIndentedLine| | $tag:ident $text:str [$reference:ident]
        $[at_slot $anchor:ident]? , $annotation:term) => do
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let anchor := anchor.map fun id => quote id.getId
    let review ← do
      let `({ $fields:structInstField,* }) := annotation |
        Macro.throwErrorAt annotation "expected named review fields"
      `(({ text := $text, category := "", value := .fromSyntax, $fields,* } :
          CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding))
    let direct := mkIdentFrom tag `NodeProjection.localWord
    let reused := mkIdentFrom tag `NodeProjection.refWord
    let render ← match anchor with
      | none => `($direct $reference $review)
      | some slot => `($reused $reference $slot $review)
    plain `(labelledTree| (ClauseTree.writtenTokenUsing $pos $text (fun _ => $render)))
  | `(articleIndentedLine| | $tag:ident $text:str $[. $relation:ident]? , $annotation:term) =>
    let `({ $fields:structInstField,* }) := annotation |
      Macro.throwErrorAt annotation "expected named review fields"
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let tree ← `(ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
      ClauseTree.word ({ text := spelling, category := "", $fields,* } :
        CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding)))
    let tree ← lowerDependency tree relation
    plain `(labelledTree| ($tree))
  | `(articleIndentedLine| | $tag:ident $text:str $[. $relation:ident]?
        $[export_term $exported:ident]? => $render:term) =>
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    -- The node header supplies the quotation and, when present, the export.
    -- Lower it to the same stable term ID and interpretation collector.
    let render : TSyntax `term := ⟨← supplyWordReviewText text render.raw⟩
    let model := conditionWordName? render
    let condition := model.filter fun name => inputs.contains name.getId
    let referent := if !mapping.isAnonymous &&
        relation.any (fun dep => [`nsubj, `obj, `iobj, `obl].contains dep.getId) then model else none
    -- Recording a condition does not choose a sentence result field.
    -- The declaration still has a source occurrence and may be read by name.
    let render ← match exported with
      | some id =>
        let render ← if tag.getId == `PROPN || tag.getId == `NOUN then
            `(owned_organization_word% $text in $render)
          else pure render
        `(export_term $id => $render)
      | none => pure render
    let spelling := mkIdentFrom text `spelling
    let tree ← lowerDependency
      (← `(ClauseTree.writtenTokenUsing $pos $text (fun $spelling => $render))) relation
    let tree ← match referent with
      | some key => do
        let bound := mkIdentFrom key (mapping ++ key.getId)
        -- Do not turn an arbitrary ObjectId (which may be a category key)
        -- into a concrete referent. The node must bind its own ObjectRef.
        `(ClauseTree.withObjectReferent $tree
          (let value := $bound
           by first | exact some value | exact none))
      | none => pure tree
    let tree ← match condition with
      | some key =>
        if predicate && !mapping.isAnonymous then
          let bound := mkIdentFrom key (mapping ++ key.getId)
          -- Resolve the declaration unconditionally. Only an object-valued
          -- operand also supports the object-specific evidence reader.
          `(ClauseTree.withConditionInput $tree $(quote key.getId)
              (let operand := $bound
               by first | exact some operand | exact none))
        else `(ClauseTree.withConditionInput $tree $(quote key.getId))
      | none => pure tree
    let some source := condition | return (← `(labelledTree| ($tree)), #[])
    return (← `(labelledTree| ($tree)), #[[.fact source.getId]])
  | `(articleIndentedLine| | $tag:ident $text:str $[. $relation:ident]?) =>
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let tree ← lowerDependency (← `(ClauseTree.writtenToken $pos $text)) relation
    plain `(labelledTree| ($tree))
  | `(articleIndentedLine| | $tag:ident ⟨$word⟩) => plain `(labelledTree| [$tag ⟨$word⟩])
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?) => do
    let endpoints ← clauseEndpoints children
    let linkedPremise := supporting && marks.any (·.getId == `conditional)
    let marks := if supporting then marks.filter (fun m => !([`conditional, `purpose].contains m.getId)) else marks
    let (modes, marks) := marks.partition (fun m => [`not, `all, `any].contains m.getId)
    let negate := modes[0]?.any (·.getId == `not)
    let operation := if negate then modes.extract 1 modes.size else modes
    if operation.size > 1 || operation.any (·.getId == `not) then
      Macro.throwErrorAt line "expected one operation optionally preceded by negation"
    let links := children.filterMap conditionLink?
    let head := if tag.getId == `S then `VERB else tag.getId
    -- A named operator can be consumed by the rule and reviewed on this
    -- very node. Never infer a condition from the POS or a bare collection.
    let named := exports.filterMap namedOperation?
    unless named.isEmpty do
      Macro.throwErrorAt named[0]! "duplicate condition reading"
    let mut review := review
    let mut grouping : Option (TSyntax `term) := none
    let anchor ← conditionAnchor? line
    let attached ← if anchor.isSome then attachedModelNames line else pure #[]
    let inputs := if let some key := anchor <|> localOperand? line.raw then #[key] else inputs
    let selectedHeaders := exports.filterMap fun spec =>
      match spec with
      | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $_:term) =>
        -- An untyped operation explicitly marked on this very node retains
        -- the existing derived-observation path. A typed node, or a model
        -- selected by an enclosing condition, supplies its ordinary value.
        if inputs.contains id.getId && (anchor != some id.getId || ty.isSome) then some id else none
      | _ => none
    if selectedHeaders.size > 1 then Macro.throwErrorAt line "ambiguous condition model"
    let ownHeader := selectedHeaders[0]?.map (·.getId)
    let attachedInput := anchor.filter fun key => attached.any (fun id => id.getId == key)
    if ownHeader.isSome && attachedInput.isSome then Macro.throwErrorAt line "ambiguous condition model"
    let ownInput := ownHeader <|> attachedInput
    if let some note := review then
      if let some (fields, _) ← splitPhraseFields note then
        for field in fields do
          if let `({ conditionGrouping := $_:term }) := (← `({ $field:structInstField })) then
            Macro.throwErrorAt field "put the operation on its condition node"
    let modifier := fun (c : TSyntax `articleIndentedLine) =>
      c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
        c.raw[2].getArgs.any (fun mark => mark[1].getId == `adjunction)
    let anchors ← children.mapM conditionAnchor?
    let grouped := !operation.isEmpty || !links.isEmpty
    if anchor.isSome && (grouped || anchors.any Option.isSome) then
      Macro.throwErrorAt line "a condition operand cannot also be a condition group"
    let explicit := anchors.any Option.isSome
    -- A marked group can be an operand even when its syntactic category
    -- differs from its parent (e.g. action and object). Keep its own scope.
    let nested := children.mapIdx fun i child => grouped && anchors[i]!.isNone && containsCondition child.raw
    -- An unselected predicate is the target of the marked adjuncts. A
    -- selected head instead contributes its own fact to the same group.
    let governedHead := children.zipIdx.any fun (c, i) =>
      c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase && !modifier c &&
        anchors[i]!.isNone && !nested[i]!
    -- A logical group of genuine direct conjuncts supplies each local
    -- head as its own condition, even across different word classes.
    -- E.g. a nominal state, an adjectival state and a verbal event are
    -- not three separate authoring mechanisms. Do not extend the group
    -- to a trailing object or a free modifier.
    let localHeads := grouped && !explicit && directMemberSequence children
    -- The conditional link itself declares a premise. Where that premise
    -- has one unambiguous typed predicate, no redundant condition anchor
    -- is needed. Explicit nested scopes or grouping keep their own plan.
    let inferPremise := linkedPremise && !grouped && anchor.isNone &&
      !explicit && !children.any (fun child => containsCondition child.raw)
    let selections ← children.mapIdxM fun i child => do
      if let some key := anchors[i]! then return #[key]
      if inferPremise then return ← predicateInput head child
      if !grouped || nested[i]! then return #[]
      if localHeads then
        if coordinationSeparator child then return #[]
        let category := child.raw[1].getId
        return ← predicateInput (if category == `S then `VERB else category) child
      -- Explicit operands and nested groups already identify the scope.
      -- A carrier verb is not another fact merely because it shares the POS.
      if explicit && (nested.any id || governedHead || child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase ||
          child.raw[1].getId != head) then return #[]
      predicateInput head child
    if inferPremise && selections.flatten.size != 1 then
      Macro.throwErrorAt line "condition premise needs one predicate or an explicit grouping"
    let scopes := children.mapIdx fun i c =>
      -- Only predicate projections can distribute a shared modifier.
      -- Nominal qualifications remain operands in their own group.
      if grouped && tag.getId == `VERB && governedHead && modifier c then anchors[i]! else none
    if !modes.isEmpty || !links.isEmpty then
      let operands := selections.mapIdx (fun i keys => nested[i]! || !keys.isEmpty)
      if (operands.filter id).size < (if negate && links.isEmpty && operation[0]?.any (·.getId == `all) then 1 else 2) then
        Macro.throwErrorAt line "expected separate condition operands"
      let disjunction := links.contains .any || operation.any (·.getId == `any)
      if links.contains .any && links.contains .all then
        Macro.throwErrorAt line "nest mixed condition groups explicitly"
      if !links.isEmpty && !operation.isEmpty then Macro.throwErrorAt line "duplicate condition reading"
      if !links.isEmpty then
        let mut pending := false
        for c in children, operand in operands do
          if (conditionLink? c).isSome then
            unless pending do Macro.throwErrorAt c "misplaced condition coordinator"
            pending := false
          else if operand then
            if pending then Macro.throwErrorAt c "missing condition coordinator"
            pending := true
        unless pending do Macro.throwErrorAt line "missing final condition operand"
      if links.isEmpty && operation.isEmpty then Macro.throwErrorAt line "negation needs a condition operation"
      let group ← if disjunction then `(ConditionGrouping.any) else `(ConditionGrouping.all)
      let group ← if negate then `(ConditionGrouping.not $group) else pure group
      grouping := some group
    let children := children.map lexicalCoordinator
    if scopeKey.isSome then
      review := some (← nodeReading review (← `({ adjunctDistribution := .distributive })))
    -- Only native clause relations participate in this inherited scope.
    let dependencies := marks.filter fun mark => ![`adjunction, `projection].contains mark.getId
    let clauseModifier := tag.getId == `S &&
      (dependencies.any (fun mark => [`acl, `advcl].contains mark.getId) ||
        (inheritedModifier && (dependencies.isEmpty || dependencies.any (·.getId == `conj))))
    let projectsModifier := clauseModifier || marks.any (·.getId == `adjunction)
    let parent ← match name with
      | some name =>
        let markers := children.filterMap fun child => match child with
          | `(articleIndentedLine| | $tag:ident $_text:str [] $[, $_note:term]?) => some tag.getId
          | `(articleIndentedLine| | $tag:ident $_text:str , { $fields:structInstField,* }) =>
            if tag.getId == `ADP && projectsModifier &&
                !hasWordReviewValue fields.getElems then some tag.getId else none
          | _ => none
        pure (some (.projected name projectsModifier ((markers.filter (· != `PART)) == #[`ADP, `VERB])) : Option IndentedParentRelation)
      | none =>
        if hasGrammarRelation marks children then
          pure (some (.grammatical (some (String.join (children.toList.map (writtenQuotation ·.raw))))))
        else pure none
    -- A conjunction linking this collection denotes its actual ordered
    -- members. It does not decide how evidence for those members combines.
    let collections := exports.filterMap fun spec => match spec with
      | `(articlePhraseExport| as $id:ident $[: $_:term]?) => some id
      | _ => none
    if collections.size > 1 then
      Macro.throwErrorAt line "expected one collection per coordination"
    let governed := if collections.isEmpty then none else scopedCoordination tag children
    let subjects := (children.zip anchors).filterMap fun (c, key) =>
      if c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
          c.raw[2].getArgs.any (fun mark => [`nsubj, `csubj].contains mark[1].getId) then key else none
    let sharedSubject := grouped && !subjects.isEmpty
    let unary := !grouped && bindsCondition line.raw
    if subjects.size > 1 then Macro.throwErrorAt line "ambiguous condition subject"
    let native ← children.mapIdxM fun index (child : TSyntax `articleIndentedLine) => do
      if let some (id, pos, text) := collectionLink? line child then
        let members := mkIdentFrom id (mapping ++ id.getId)
        return ← lowerLineWithEvidence (← `(articleIndentedLine| | $pos $text ,
          { explanation := "连接本短语内按原文顺序列举的成员。", value := .term $members })) mapping
      lowerLineWithEvidence (← inheritParentRelation parent child line.raw
          (directSeparator parent children index)) mapping (parent :: ancestors) (path.num index)
        (governed.isSome && (directPhraseRelation child).isSome) (endpoints.any (·.2.1 == index))
        (if ownInput.isSome || nested[index]! then #[] else if inputs.isEmpty then selections[index]! else inputs) scopes[index]! (scopes.any Option.isSome)
        (predicate || grouped || unary || endpoints.any (fun (role, support, _) =>
          role.getId == `Clause.Linking.conditional && support == index)) (requirements := requirements) (inRule := inRule || sharedSubject || unary) (ns := ns)
        (inheritedModifier := clauseModifier && children.any directConjunct)
        (linkedConditional := endpoints.any (fun (role, _, focus) =>
          role.getId == `Clause.Linking.conditional && focus == index))
        (retainedFields := retainedFields)
    let tree ← lowerPhraseTags tag marks (native.map Prod.fst)
    if grouped then
      for (_, parts) in native, c in children do
        if parts.size > 1 then Macro.throwErrorAt c "ambiguous condition predicates require a grouping"
    let mut evidence := native.flatMap Prod.snd
    if grouping.isSome then
      if evidence.isEmpty then Macro.throwErrorAt tag "missing condition model"
      evidence := #[evidence.toList.flatten]
    let tree ← match ownInput with
      | none => pure tree
      | some key => do
        unless evidence.isEmpty do Macro.throwErrorAt line "ambiguous condition scope"
        let source := ns ++ mapping ++ key
        evidence := #[[.fact source]]
        let named := if ownHeader.isSome then selectedHeaders else attached.filter (fun id => id.getId == key)
        let tree ← markPhraseFields mapping named tree
        if mapping.isAnonymous then `(ClauseTree.withConditionInput $tree $(quote source)) else
          let bound := mkIdentFrom line (mapping ++ key)
          `(ClauseTree.withConditionInput $tree $(quote source)
              (by first | exact some $bound | exact none))
    let tree ← match endpoints with
      | none => pure tree
      | some (role, support, focus) =>
        `(ClauseTree.withClauseLink $tree $role (some $(quote support)) (some $(quote focus)))
    let tree ← match grouping with
      | some group => `(ClauseTree.withConditionGrouping $tree $group)
      | none => pure tree
    let bound := phraseModels line.raw
    -- Use exactly the dependency that supplies the generated rule. The
    -- selected predicate may have siblings with unrelated local conditions.
    let tree ← match bound.filterMap (fun id => requirements.find? id.getId) with
      | #[] => pure tree
      | #[(owner, _)] => `(ClauseTree.withConditionSubject $tree $(quote owner.getId))
      | _ => Macro.throwErrorAt line "ambiguous condition subject"
    let tree ← markPhraseFields mapping bound tree
    let tree ← markRetainedPhraseFields tag retainedFields tree
    let child ← attachPhraseReview tree review
    let child ← match name, relation with
      | some name, some relation =>
        if shared then
          let some note := review | Macro.throwErrorAt name "expected a distribution reading"
          `(model $[$generatedOutput:generatedModelOutput]? $name : (type_of% $relation) :=
              (let _ : ($note : PhraseReview).adjunctDistribution = AdjunctDistribution.distributive := by rfl
               $relation) => $child)
        else `(model $name:ident := ($relation:term) => $child:term)
      | _, _ => pure child
    let mut child := child
    if (exports.filterMap phraseSource?).size > 1 then
      Macro.throwErrorAt line "use one source binding per node"
    for spec in exports.reverse do
      match spec with
      | `(articlePhraseExport| source $article:num $address:articleSourceParagraph) =>
        let `(articleSourceParagraph| $position:str) := address
          | Macro.throwErrorAt spec "edition-specific source requires a retained clause"
        let declared ← positionTerm position
        child ← `(ClauseTree.withAuthoredSource $child $article $declared)
      | `(articlePhraseExport| export_term $id:ident [$parts:str,*]) =>
        -- Validate selectors once against the elaborated tree and its exact offsets.
        child ← `(export_term $id [$parts:str,*] => $child)
      | `(articlePhraseExport| export_term $id:ident) =>
        child ← `(export_term $id => $child)
      | `(articlePhraseExport| condition $[$_:ident]?) => pure ()
      | `(articlePhraseExport| as $id:ident $[: $target:term]?) =>
        if mapping.isAnonymous then Macro.throwErrorAt id "expected a fixed sentence owner"
        let observed := exports.any (fun spec => spec.raw[0].getAtomVal == "condition")
        -- The condition already resolved a unique member of each subtree.
        -- Use that same binding for lookup, not all the words of its modifiers.
        let values ← if observed then
          fixedCoordination mapping id children (fun c => do
            if let some key ← conditionAnchor? c then return #[mkIdentFrom c key]
            memberBindings c) target
        else if tag.getId == `S && (directClauseOrder? children).isSome then
          let op ← `(PredicateArguments.mk)
          let frame ← fixedApplication mapping op children none (category := `S)
          match target with
          | none => pure frame
          | some ty => `(($frame : $ty))
        else fixedNominalGroup mapping id tag (governed.getD children) target
        if observed then
          unless grouping.isSome do Macro.throwErrorAt id "missing collection grouping"
          if nested.contains true || selections.any (·.size > 1) then
            Macro.throwErrorAt id "grouped collection needs direct condition operands"
          let #[plan] := evidence | Macro.throwErrorAt id "missing collection condition"
          let keys := plan.filterMap ConditionSlot.factKey?
          unless keys.length == plan.length do Macro.throwErrorAt id "expected object condition operands"
          evidence := #[[.objects keys]]
        child ← if governedGroup then `(model $id:ident : (type_of% $values) := $values => $child)
          else `(model $[$generatedOutput:generatedModelOutput]? $id : (type_of% $values) := $values => $child)
      | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $rhs:term) =>
        let value ← match ty with
          | none => pure rhs
          | some ty => `(($rhs : $ty))
        if let some op := grouping then
          if value.raw.isIdent && value.raw.getId.eraseMacroScopes == `PhraseComposition.apply then
            child ← `(model $[$generatedOutput:generatedModelOutput]? $id:ident : ConditionGrouping := $op:term => $child:term)
          else
            let #[expr] := evidence | Macro.throwErrorAt id "ambiguous condition"
            let mut effect := value
            -- A shared group binds the sentence subject and the governed
            -- coordination. Read each modifier from the same case by identity.
            let sharedModifiers := scopes.any Option.isSome
            if sharedModifiers && sharedSubject then
              Macro.throwErrorAt id "ambiguous governing subject"
            if sharedModifiers then
              let some actor := subject | Macro.throwErrorAt id "expected one governing subject"
              let heads := children.filterMap fun c => do
                let `(articleIndentedLine| | $pos:ident as $members:ident $_:articleIndentedLine* $[, $_:term]?) := c | none
                guard (pos.getId == tag.getId)
                return members
              let #[members] := heads | Macro.throwErrorAt id "expected one governed coordination"
              effect ← `(($value, $actor, $(mkIdentFrom members (mapping ++ members.getId)):ident))
            if sharedModifiers || sharedSubject then
              let keys := expr.filterMap ConditionSlot.factKey?
              if sharedModifiers then
                let canonical := fun key => if key.isAtomic then ns ++ mapping ++ key else key
                if keys.toArray.map canonical != (scopes.filterMap (fun x => x)).map canonical then
                  Macro.throwErrorAt id "ambiguous shared condition"
              unless keys.length == expr.length && keys.eraseDups.length == keys.length do
                Macro.throwErrorAt line "ambiguous shared condition"
            let binding ← if sharedModifiers || sharedSubject then
              let cls := mkIdentFrom id `CnLaw.Syntax.ConditionEvidence
              `((inferInstance : $cls (CnLaw.Objects.ObjectId → CnLaw.Organization.FactStatus)))
            else conditionBinding mapping id expr
            let rule ← derivedConditionRule ns mapping id binding effect
            child ← `(model $[$generatedOutput:generatedModelOutput]? $id:ident := $rule => $child:term)
        else if linkedConditional then
          -- The focal model owns the linked supporting constituent. The
          -- realized tree, rather than a second author expression, resolves
          -- the condition scope through the same deriveRule entry.
          let cls := mkIdentFrom id `CnLaw.Syntax.ConditionEvidence
          let operand := mkIdentFrom id `CnLaw.Syntax.BoundCondition
          let binding ← `((inferInstance : $cls ($operand → CnLaw.Organization.FactStatus)))
          let #[key] := (← children.mapM (predicateInput head)).flatten |
            Macro.throwErrorAt line "linked rule needs a unique typed focal head"
          let action := mkIdentFrom id (mapping ++ key)
          let effect ← `(PhraseComposition.apply $action $value)
          let rule ← derivedConditionRule ns mapping id binding effect
          child ← `(model $[$generatedOutput:generatedModelOutput]? $id:ident := $rule => $child:term)
        else if let some (_, group) := requirements.find? id.getId then
          let cls := mkIdentFrom id `CnLaw.Syntax.ConditionEvidence
          let withSubject := mkIdentFrom id `CnLaw.Syntax.ConditionEvidence.withSubject
          let byId ← `((inferInstance : $cls
            (CnLaw.Objects.ObjectId → CnLaw.Organization.FactStatus)))
          let binding ← match evidence with
            | #[] =>
              if group.isSome then Macro.throwErrorAt id "missing local condition"
              pure byId
            | #[localPlan] => do
              unless group.isSome do Macro.throwErrorAt id "missing condition scope"
              let indexed := (anchors.zip children).any fun (key, c) => modifier c && key.isSome
              let localEvidence ← if indexed then pure byId else conditionBinding mapping id localPlan
              `($withSubject $localEvidence)
            | _ => Macro.throwErrorAt id "ambiguous condition predicates require a grouping"
          let rule ← derivedConditionRule ns mapping id binding value
          child ← `(model $[$generatedOutput:generatedModelOutput]? $id:ident := $rule => $child:term)
        else if unary then
          let #[plan] := evidence | Macro.throwErrorAt id "expected a single condition or explicit grouping"
          let rule ← derivedConditionRule ns mapping id (← conditionBinding mapping id plan) value
          child ← if (localOperand? line.raw).isSome then
            `(model $id:ident := $rule => $child:term)
          else `(model $[$generatedOutput:generatedModelOutput]? $id:ident := $rule => $child:term)
          evidence := #[]
        else if anchor == some id.getId && ownHeader != some id.getId then
          unless evidence.isEmpty && scopeKey.isNone do Macro.throwErrorAt id "ambiguous condition model"
          let application ← fixedApplication mapping value children none
          let key := mkIdentFrom id (mapping ++ id.getId)
          evidence := #[[.observation key]]
          child ← `(model $id:ident : (type_of% $application) := $application =>
            ClauseTree.withConditionInput $child ``$key)
        else
          let application ← match ty with
            | some _ => pure value
            | none => do
              unless (operandExports exports).size == 1 do Macro.throwErrorAt spec "ambiguous phrase operation"
              fixedApplication mapping value children (if tag.getId == `VERB then subject else none) (category := tag.getId)
          let resultType ← nodeValueType ty application
          child ← `(model $[$generatedOutput:generatedModelOutput]? $id:ident : $resultType := $application => $child:term)
      | _ => Macro.throwErrorAt spec "invalid phrase term export"
    if let some key := scopeKey then
      let canonical := ns ++ mapping ++ key
      let name := if evidence.any (fun slots => slots.any (fun slot => slot.factKey? == some canonical)) then
        canonical else key
      child ← `(ClauseTree.withConditionInput $child $(quote name))
    return (← `(labelledTree| ($child)), evidence)
  | _ =>
    if line.raw.isOfKind `CnLaw.Syntax.articleParentRelationLeaf then
      Macro.throwErrorAt line "an inherited relation requires one relation on the direct parent"
    Macro.throwErrorAt line "expected a Linglib category or a typed child node"

private def lowerIndentedLine (line : TSyntax `articleIndentedLine)
    (mapping : Name := .anonymous) (path : Name := `inheritedRelation) (subject : Option (TSyntax `ident) := none)
    (retainedFields : Std.HashMap Nat (List Name) := {}) :
    MacroM (TSyntax `labelledTree) := do
  let normalized ← normalizeConditionScopes (normalizeArticleReviewOrder line.raw)
  return (← lowerLineWithEvidence ⟨normalized⟩ mapping (path := path) (subject := subject)
    (retainedFields := retainedFields)).1

syntax:max (name := articleIndentedTerm) withPosition(
  "(|" ident ("." ident)* colGt many1Indent(ppLine colEq articleIndentedLine)
  (colGt "," term:max)? ")") : term

private def lowerIndentedTerm (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let `((| $tag:ident $[. $marks:ident]* $children:articleIndentedLine* $[, $review:term]?)) := tree
    | Macro.throwErrorAt tree "expected an indented tree"
  let native ← children.mapIdxM (fun index child => lowerIndentedLine child (path := .num `inheritedRelation index))
  let tree ← lowerPhraseTags tag marks native
  attachPhraseReview tree review

@[macro articleIndentedTerm] private def expandIndentedTerm : Macro :=
  fun stx => return (← lowerIndentedTerm ⟨stx⟩).raw

/-- AI: Lower nested indented phrases before collecting their named model fields,
including phrases inside an explicit Lean expression. -/
private partial def lowerNestedIndentedTerms (tree : Syntax) : MacroM Syntax := do
  if tree.isOfKind `CnLaw.Syntax.articleIndentedTerm then
    let lowered ← lowerIndentedTerm ⟨tree⟩
    lowerNestedIndentedTerms lowered.raw
  else
    match tree with
    | .node info kind children =>
      return .node info kind (← children.mapM lowerNestedIndentedTerms)
    | other => pure other

syntax (name := articleSourceAddressInForce) withPosition(
  "|" &"S" ident &" source " num articleSourceParagraph (articleEditionScope)?
  (articleModelIntro ident (":" term:max)? " := " term:max)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleDeclaredSourceModel) withPosition(
  "|" &"S" ident &" source " num articleSourceParagraph term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleInheritedSourceAddress) withPosition(
  "|" &"S" ident &" source " articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

syntax (name := articleInheritedSourceModel) withPosition(
  "|" &"S" ident &" source " articleSourceParagraph term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : articleSentenceSpec

-- Macro-only forms after resolving the author's source coordinate.
-- Neither form belongs to the author-facing sentence category.
declare_syntax_cat loweredArticleSentence
syntax (name := articleSourceAddressAtRoot) withPosition(
  "|" &"S" ident &" source " term:max num articleSourceParagraph (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : loweredArticleSentence

syntax (name := articleSourceAtRoot) withPosition(
  "|" &"S" ident &" source " term:max (articleEditionScope)?
  colGt many1Indent(ppLine colEq articleIndentedLine)) : loweredArticleSentence

/-- Check resolved locals, so a global or shadowing binder with the same spelling is legal. -/
elab "selected_scope% " "[" forbidden:ident,* "] " value:term : term => do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize value none)
  for id in forbidden.getElems do
    if let some decl := (← getLCtx).findFromUserName? id.getId then
      if e.containsFVar decl.fvarId then
        logErrorAt id m!"model cannot read {id} outside this phrase"
  return e

private structure SelectedPhrase where
  name : TSyntax `ident
  value : Option (TSyntax `term)
  members : Array Name
  windows : Array (Option (TSyntax `term) × Option (TSyntax `term))
  numbered : Bool := false
  operandType : Option (TSyntax `term) := none
  memberModels : Array (Array Name × TSyntax `term) := #[]
  sourcePosition : Option Nat := none

-- A distributed binary relation requires coordinated subjects and a
-- distributive marker. Endpoint, predicate and role readers belong to each
-- individual predicate, independently of where a malformed input puts them.
-- The retained-tree planner anchors words before the ordinary word review
-- is lowered. Normalize only the reviewed lexical leaf, not phrase offers.
private partial def lowerLexicalModelTerms (s : Syntax) : MacroM Syntax := do
  if (wordModel? s).isSome then return s
  if let some model := articleModelTerm? s then
    return (← lowerNodeModel model).raw
  match s with
  | .node info kind children =>
    return .node info kind (← children.mapM lowerLexicalModelTerms)
  | _ => pure s

/-- Derive the same named word before computing anchors, lists or condition
inputs. Only the lexical node owns the alias; phrase interpretations remain
with the competition selector. -/
private def resolveTermWords (children : TSyntaxArray `articleIndentedLine)
    (scope : TSyntax `term) : MacroM (TSyntaxArray `articleIndentedLine) :=
  children.mapM fun child => do
    let raw ← child.raw.rewriteBottomUpM fun leaf => do
      unless leaf.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
          leaf.isOfKind `CnLaw.Syntax.articleWindowedLeaf do return leaf
      let some render := leaf.getArgs.back? | return leaf
      let some model ← namedTermWord? render (some scope) | return leaf
      return leaf.setArg (leaf.getNumArgs - 1) model
    return ⟨raw⟩

private def normalizeLexicalLine (s : Syntax) : MacroM Syntax := do
  if s.isOfKind `CnLaw.Syntax.articleWrittenReviewedLeaf ||
      s.isOfKind `CnLaw.Syntax.articleWindowedLeaf then
    lowerLexicalModelTerms s
  else pure s

private partial def relationAnchors (subjects : Array Name) (s : Syntax) : MacroM Syntax := do
  let s ← normalizeLexicalLine s
  if let some model := wordModel? s then
    if let `(model $id:ident : $ty:term := $v:term => $body:term) := model then
      let expected ← if subjects.contains id.getId || ty.raw.isIdent && ty.raw.getId.getString! == "RelationalNormEffect" then
          `(PhraseKind.coordination) else `(PhraseKind.predicate)
      let key := quote id.getId
      return (markWordModel (← `(model $id:ident : $ty:term := $v:term at_slot (⟨$key, $expected⟩ : Anchor) => $body))).raw
  match s with
  | .node info k args => return .node info k (← args.mapM (relationAnchors subjects))
  | _ => return s

/-- A selected word inherits its immediate phrase, never an adjacent
phrase's role. The checked source projection independently verifies the
actual parent in each printing, including optional conjuncts. -/
private partial def selectedAnchors (wanted : Option (Name → Bool)) (role : TSyntax `term) (s : Syntax) : MacroM Syntax := do
  let s ← normalizeLexicalLine s
  if let some model := wordModel? s then
    if let `(model $[$decl:generatedModelOutput]? $id:ident : $ty:term := $v:term => $body:term) := model then
      if !(wanted.map (· id.getId)).getD decl.isNone then return s
      let key := quote id.getId
      return (markWordModel (← `(model $[$decl:generatedModelOutput]? $id:ident : $ty:term := $v:term at_slot (⟨$key, $role⟩ : Anchor) => $body))).raw
  match s with
  | .node info k args => return .node info k (← args.mapM (selectedAnchors wanted role))
  | _ => return s

private partial def anchorSelectedLine (wanted : Option (Name → Bool)) (parent : TSyntax `term)
    (line : TSyntax `articleIndentedLine) : MacroM (TSyntax `articleIndentedLine) := do
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?) := line |
    return ⟨← selectedAnchors wanted parent line.raw⟩
  let role ← if tag.getId == `S then `(PhraseKind.sentence)
    else if children.any (fun c => directConjunct c && !containsVersionedNode c.raw) then `(PhraseKind.coordination)
    else if marks.any (·.getId == `adjunction) then `(PhraseKind.modifier)
    else if [`NOUN, `PROPN].contains tag.getId then `(PhraseKind.nominal)
    else if [`VERB, `AUX, `ADJ].contains tag.getId then `(PhraseKind.predicate)
    else pure parent
  let nested ← children.mapM (anchorSelectedLine wanted role)
  `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $nested:articleIndentedLine* $[, $review:term]?)

private def numberedChild (child : TSyntax `articleIndentedLine) :=
  child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    child.raw[4].getArgs.any fun spec =>
      match phraseSource? ⟨spec⟩ with
      | some (_, address) =>
        let first : TSyntax `str := ⟨address.raw[0]⟩
        match CnLaw.LawSource.ArticlePosition.parse? first.getString with
        | some (.sentence _ _ path) => !path.isEmpty
        | _ => false
      | none => false

/-- A local phrase reference can reuse the typed leaves of a previously
exported collection. Match the authored positions before generating bindings.
A different reading, nested window or computed member needs its own evidence. -/
private structure CollectedSource where
  owner : Name
  scope : Option (TSyntax `articleEditionScope)
  line : TSyntax `articleIndentedLine

/-- Only a complete flat export with one plain model per word supplies an
ordered selection. Check a named member without a type annotation against
the common declared type at reuse. Never infer a type from spelling or POS. -/
private def flatTerm? (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × TSyntax `ident × Option (TSyntax `articleNodeWindow) ×
      Array (TSyntax `articleIndentedLine) × TSyntax `term) := do
  let `(articleIndentedLine| | $root:ident $[$range:articleNodeWindow]? export_term $key:ident $words:articleIndentedLine*) := line | none
  guard (!words.isEmpty)
  let mut types := #[]
  for word in words do
    let `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? => $render:term) := word | none
    let `(model $_:ident $[: $ty:term]? := $value:term => { $_:structInstField,* }) := render | none
    if let some declared := ty then types := types.push declared
    else guard value.raw.isIdent
  let some common := types[0]? | none
  guard (types.all (· == common))
  return (key, root, range, words, common)

/-- Project just the language categories of this one production. An explicit
adjectival dependent requires a unique unmarked head. With no dependency
claim only the original order is available. -/
private def termSelection (root key : TSyntax `ident)
    (words : Array (TSyntax `articleIndentedLine)) : MacroM (TSyntax `articlePhraseExport) := do
  let mut labels := #[]
  let mut modifiers := #[]
  for word in words do
    let `(articleIndentedLine| | $pos:ident $_:str $[. $dep:ident]? => $render:term) := word |
      Macro.throwErrorAt word "expected a direct term member"
    let some name := conditionWordName? render | Macro.throwErrorAt word "expected a typed member"
    if let some dep := dep then
      unless dep.getId == `amod && pos.getId == `ADJ do
        Macro.throwErrorAt dep "expected an adjectival modifier"
      modifiers := modifiers.push name
    labels := labels.push (PhraseStructure.Tree.terminal pos.getId name)
  if modifiers.isEmpty then return ← `(articlePhraseExport| as $key:ident)
  let production := PhraseStructure.Tree.node root.getId labels.toList
  let (some i, #[modifier], 2) := (PhraseStructure.Tree.headIndex? production, modifiers, words.size) |
    Macro.throwErrorAt root "expected one head and one adjectival modifier"
  let some child := labels[i]? | Macro.throwErrorAt root "missing head"
  let PhraseStructure.Tree.Label.terminal _ head := child.value | Macro.throwErrorAt root "expected a lexical head"
  if head.getId == modifier.getId then Macro.throwErrorAt root "modifier cannot also be the head"
  `(articlePhraseExport| model $key:ident := ($head:ident, $modifier:ident))

private def selectExportedPhrase (history : Syntax) (child : TSyntax `articleIndentedLine) :
    MacroM (TSyntax `articleIndentedLine) := do
  let some (key, root, range, words, _) := flatTerm? child | return child
  unless (history.find? (fun s => s.isIdent && s.getId == key.getId)).isSome do return child
  let selection ← termSelection root key words
  `(articleIndentedLine| | $root:ident $[$range:articleNodeWindow]? $selection:articlePhraseExport export_term $key:ident $words:articleIndentedLine*)

private def inheritCollectedWords (sources : Array CollectedSource)
    (scope : Option (TSyntax `articleEditionScope)) (termId tag : TSyntax `ident)
    (window : Option (TSyntax `articleNodeWindow)) (spelling : TSyntax `str) :
    MacroM (TSyntax `ident × Array (TSyntax `articleIndentedLine)) := do
  let mut matchesFound := #[]
  for src in sources do
    let some (key, root, range, words, common) := flatTerm? src.line | continue
    unless termExportName src.owner key.getId == termId.getId do continue
    unless root.getId == tag.getId && src.scope == scope && range == window do
      Macro.throwErrorAt termId "collected term has a different category or edition window"
    matchesFound := matchesFound.push (src.owner, key, words, common)
  let #[(owner, collection, words, common)] := matchesFound |
    Macro.throwErrorAt termId "expected one earlier exported collection in this article"
  let mut printed := ""
  let mut inherited := #[]
  for word in words do
    let `(articleIndentedLine| | $pos:ident $text:str $[. $dep:ident]? => $render:term) := word |
      Macro.throwErrorAt word "expected a direct typed member in the exported collection"
    printed := printed ++ text.getString
    let localPos := mkIdentFrom tag pos.getId
    let localText : TSyntax `str := ⟨Syntax.mkStrLit text.getString (info := spelling.raw.getHeadInfo)⟩
    let `(model $id:ident $[: $_:term]? := $_:term => { $fields:structInstField,* }) := render |
      Macro.throwErrorAt word "expected a single plain model on the exported member"
    let ref := mkIdentFrom localPos (owner ++ id.getId)
    let localId := mkIdentFrom localPos id.getId
    inherited := inherited.push (← `(articleIndentedLine| | $localPos $localText $[. $dep:ident]? =>
      model $localId:ident : $common:term := $ref:ident => { $fields:structInstField,* }))
  unless !words.isEmpty && printed == spelling.getString do
    Macro.throwErrorAt spelling "collected term differs from its exported spelling"
  return (mkIdentFrom termId collection.getId, inherited)

/-- Preserve direct member boundaries when the retained tree selects which
members are present. The fixed and retained paths construct the same values. -/
private def selectedCoordination (id : Ident)
    (children : Array (TSyntax `articleIndentedLine))
    (windows : Array (Option (TSyntax `term) × Option (TSyntax `term)))
    (target : Option (TSyntax `term) := none) :
    MacroM SelectedPhrase := do
  let models := (← coordinationModels .anonymous id children (target := target)).map fun (keys, value) =>
    (keys.map (·.getId), value)
  return ⟨id, none, models.flatMap (·.1), windows, false, none, models, none⟩

/-- Collect phrase bindings in dependency order before lowering the native tree.
A collection owns its lexical children, including version-specific alternatives. -/
private partial def selectedPhrases (inlineModel : Bool) (line : TSyntax `articleIndentedLine)
    (bindings : Array SelectedPhrase) (sources : Array CollectedSource)
    (scope : Option (TSyntax `articleEditionScope))
    (windows : Array (Option (TSyntax `term) × Option (TSyntax `term)) := #[]) :
    MacroM (TSyntax `articleIndentedLine × Array SelectedPhrase) := do
  let line ← match line with
    | `(articleIndentedLine| | $tag:ident $spelling:str $[$window:articleNodeWindow]?
        use_term $termId:ident $[, $note:term]?) => do
      unless inlineModel && windows.isEmpty do
        Macro.throwErrorAt termId "expected an inline model without an enclosing edition window"
      let (collection, words) ← inheritCollectedWords sources scope termId tag window spelling
      let field := mkIdentFrom termId `formalization
      let review ← if let some note := note then
        let `({ $key:ident := $description:str }) := note |
          Macro.throwErrorAt note "only a local description is allowed on a collected term"
        unless key.getId == `description do
          Macro.throwErrorAt key "only a local description is allowed on a collected term"
        `({ $key:ident := $description:str, $field:ident := fun node => use_term $termId => node })
      else
        `({ $field:ident := fun node => use_term $termId => node })
      let selection ← termSelection tag collection words
      `(articleIndentedLine| | $tag:ident $[$window:articleNodeWindow]? $selection:articlePhraseExport $words:articleIndentedLine* , $review:term)
    | _ => pure line
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?) := line | return (line, bindings)
  let windows ← match window with
    | none => pure windows
    | some window => do pure (windows.push (← nodeWindowBounds window))
  let start := bindings.size
  let mut bindings := bindings
  let mut nested := #[]
  for child in children do
    let (child, more) ← selectedPhrases inlineModel child bindings sources scope windows
    nested := nested.push child
    bindings := more
  -- A reference acquires its member bindings during descent. Collect them
  -- from the expanded children, including when nested inside another group.
  let selectedMembers := fun _ : Unit => nested.flatMap fun child => selectedWords child.raw
  let numbered := children.size > 1 && children.all numberedChild
  let mut keep := #[]
  for spec in exports do
    match spec with
    | `(articlePhraseExport| as $id:ident $[: $operandType:term]?) =>
      if children.any numberedChild && !numbered then
        Macro.throwErrorAt id "each direct item needs its own source address"
      -- A stable coordination inside a changing sentence still has the
      -- same member boundaries as a fixed sentence. Compose its checked
      -- locals instead of flattening multi-word members into one list.
      if inlineModel && tag.getId == `S && !children.any (fun c => containsVersionedNode c.raw) &&
          (directClauseOrder? children).isSome then
        let op ← `(PredicateArguments.mk)
        let frame ← fixedApplication .anonymous op children none (category := `S)
        let value ← match operandType with
          | none => pure frame
          | some ty => `(($frame : $ty))
        let members ← directCompositionKeys `S children
        bindings := bindings.push ⟨id, some value, members, windows, false, none, #[], none⟩
      else if inlineModel && windows.isEmpty && !containsVersionedNode line.raw &&
          children.any directConjunct then
        let value ← fixedCoordination .anonymous id children
          (target := if numbered then none else operandType)
        bindings := bindings.push ⟨id, some value, selectedMembers (), windows, numbered, operandType, #[], none⟩
      else if inlineModel && !numbered && directMemberSequence children &&
          marks.all (fun mark => ![`any, `all, `not].contains mark.getId) &&
          !children.any (fun child => (conditionLink? child).isSome) then
        bindings := bindings.push (← selectedCoordination id children windows operandType)
      else
        if operandType.isSome && !numbered then
          Macro.throwErrorAt id "a common member type requires a checked coordination"
        bindings := bindings.push ⟨id, none, selectedMembers (), windows, numbered, operandType, #[], none⟩
    | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $rhs:term) =>
      let direct := inlineModel && ty.isNone && rhs.raw.isIdent &&
        !children.any (fun c => containsVersionedNode c.raw) &&
        (directCompositionOrder? tag.getId children).isSome
      let value ← match ty with
        | none =>
          if inlineModel && rhs.raw.isIdent &&
              (direct || (windows.isEmpty && children.any (fun child => (unnamedCoordination? child).isSome))) then
            let mut selected : Std.HashMap Nat (TSyntax `term) := {}
            for i in [:children.size] do
              let child := children[i]!
              if containsVersionedNode child.raw then
                if let some (_, window, members) := unnamedCoordination? child then
                  let groupWindows ← match window with
                    | none => pure windows
                    | some window => pure (windows.push (← nodeWindowBounds window))
                  let groupId ← withFreshMacroScope do
                    pure (mkIdentFrom child (← MonadQuotation.addMacroScope `selectedMembers))
                  bindings := bindings.push (← selectedCoordination groupId members groupWindows)
                  selected := selected.insert i ⟨groupId.raw⟩
            fixedApplication .anonymous rhs children none selected (category := tag.getId)
          else pure rhs
        | some ty => `(($rhs : $ty))
      let members ← if direct then directCompositionKeys tag.getId children
        else pure (selectedMembers () ++ (bindings.extract start bindings.size).map (·.name.getId))
      bindings := bindings.push ⟨id, some value, members, windows, false, none, #[], none⟩
    | _ => keep := keep.push spec
  if inlineModel then
    if let some pos := tag.raw.getPos? then
      let own := exports.filterMap fun spec => match spec with
        | `(articlePhraseExport| as $id:ident $[: $_:term]?) => some id.getId
        | `(articlePhraseExport| model $id:ident $[: $_:term]? := $_:term) => some id.getId
        | _ => none
      bindings := bindings.map fun binding =>
        if own.contains binding.name.getId then { binding with sourcePosition := some pos.byteIdx }
        else binding
  let result ← `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $keep:articlePhraseExport* $[($name:ident := $relation:term)]? $nested:articleIndentedLine* $[, $review:term]?)
  return (result, bindings)

/-- Numbered children select the edition-specific evaluator on their own.
A target type is useful only when operands need a common coercion. -/
private partial def hasDerivedSelection (s : Syntax) : Bool :=
  if let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$_window:articleNodeWindow]? $exports:articlePhraseExport* $[($_name:ident := $_relation:term)]? $children:articleIndentedLine* $[, $_review:term]?) :=
      (⟨s⟩ : TSyntax `articleIndentedLine) then
    let declared := exports.any fun spec =>
      match spec with
      | `(articlePhraseExport| as $_:ident $[: $target:term]?) =>
        target.isSome || children.any numberedChild
      | _ => false
    declared || children.any (hasDerivedSelection ·.raw)
  else s.getArgs.any hasDerivedSelection

/-- Compare grammatical structure before reusing a selected evaluator. The
preorder with child counts preserves nesting even for identical token streams.
Review notes and executable payloads are deliberately not syntax. -/
def ClauseTree.grammar {Component : Type u} (tree : ClauseTree Component) :=
  tree.fold fun label children =>
    let node := match label with
      | .terminal _ w => Sum.inl w.text
      | .phrase _ k => Sum.inr (Sum.inl k)
      | .trace i _ => Sum.inr (Sum.inr (false, i))
      | .bind i _ => Sum.inr (Sum.inr (true, i))
    (node, children.length, label.cat.linguistic, label.cat.dependency,
      label.cat.kind, label.cat.anchor) :: children.flatten

/-- A fixed authored node has one actual typed declaration. Only its
edition-specific reading changes. The compiler invokes this using the
selected sentence of that same fixed source, never a varying realization. -/
def SourceQuery.fixedNodeIn? (node : SourceQuery Component Value)
    (sentence : SourceQuery Component (LegalModel Model)) : Option (SourceQuery Component Value) :=
  if node.reading.source.provision.law == sentence.reading.source.provision.law &&
    node.reading.source.quotation == sentence.reading.source.quotation &&
    node.tree.grammar == sentence.tree.grammar then
    match node.tree.fieldOccurrence? node.name, sentence.tree.fieldOccurrence? node.name with
    | some (original, _), some (selected, _) =>
      if original == selected && node.syntaxOrigins == sentence.syntaxOrigins then
        some ⟨sentence.tree, sentence.reading, node.name, node.value, node.syntaxOrigins⟩
      else none
    | _, _ => none
  else none

/-- A distributed relation may reuse a printing only when the supplied
tree has the requested subject bindings, dependencies and word order.
Equal printings can share a tree across editions. -/
def RetainedSource.forGrammar {Edition Value : Type} {Component : Type u}
    (syntaxAt : RetainedNode Edition Component) (source : RetainedSource Edition Component Value) :
    RetainedSource Edition Component Value :=
  { source with evaluate := fun edition tree => do
      guard (((syntaxAt edition).join).any fun expected =>
        ClauseTree.grammar expected == ClauseTree.grammar tree)
      source.evaluate edition tree }

private abbrev SelectedWindows :=
  Array (Option (TSyntax `term) × Option (TSyntax `term))

/-- A separately modeled word can declare its own presence window. The
same role reader then distinguishes inactive, missing, and repeated words. -/
private partial def selectedLeafWindows (line : TSyntax `articleIndentedLine)
    (acc : NameMap SelectedWindows) (parents : SelectedWindows := #[]) :
    MacroM (NameMap SelectedWindows) := do
  if let `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
      $window:articleNodeWindow => $render:term) := line then
    let some word := conditionWordName? render | return acc
    return acc.insert word.getId (parents.push (← nodeWindowBounds window))
  if let `(articleIndentedLine| | $_tag:ident $_text:str $[. $_dep:ident]?
      $[export_term $_:ident]? => $render:term) := line then
    if parents.isEmpty then return acc
    let some word := conditionWordName? render | return acc
    return acc.insert word.getId parents
  if let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_value:term)]? $children:articleIndentedLine* $[, $_review:term]?) := line then
    let parents ← match window with
      | none => pure parents
      | some window => pure (parents.push (← nodeWindowBounds window))
    children.foldlM (fun acc child => selectedLeafWindows child acc parents) acc
  else pure acc

/-- The tree selected for an edition-local interpretation. It is available
only while that interpretation supplies the value of the retained model. -/
class RetainedModelContext where
  tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding

/-- The already elaborated retained syntax determines its edition type. -/
private abbrev RetainedNode.editionType {Edition : Type} (_ : RetainedNode Edition Component) : Type :=
  Edition

/-- A required node must be present. A collection discards only absent branches;
a repeated slot or a role mismatch fails the entire evaluation. -/
private def selectedEvaluator (editions : TSyntax `term) (syntaxAt : TSyntax `ident) (words : Array NamedModelWord) (phrases : Array SelectedPhrase)
    (result : TSyntax `term) (wordWindows : NameMap SelectedWindows := {}) :
    MacroM (TSyntax `term) := do
  let tree ← MonadQuotation.addMacroScope `selectedTree
  let tree := mkIdent tree
  let index := mkIdent (← MonadQuotation.addMacroScope `selectedAnchors)
  let readLocal (word : NamedModelWord) : MacroM (TSyntax `term) := do
    let some anchor := word.anchor | Macro.throwErrorAt word.name "selected words require a typed slot"
    let bound := word.bound
    `(ClauseTree.localIndexedValueAt $index $anchor $bound)
  let edition := mkIdent (← MonadQuotation.addMacroScope `selectedEdition)
  let editionList := mkIdent (← MonadQuotation.addMacroScope `selectedEditionList)
  let isActive (windows : SelectedWindows) : MacroM (TSyntax `term) := do
    let mut active ← `(true)
    for (first, last) in windows do
      let lo ← match first with
        | some x => `(List.idxOf ($x : RetainedNode.editionType $syntaxAt) $editionList)
        | none => `(0)
      let hi ← match last with
        | some x => `(List.idxOf ($x : RetainedNode.editionType $syntaxAt) $editionList)
        | none => `(List.length $editionList - 1)
      active ← `($active && decide ($lo ≤ List.idxOf $edition $editionList ∧ List.idxOf $edition $editionList ≤ $hi))
    return active
  let mut body := result
  let mut names := NameSet.empty
  let mut grouped := NameSet.empty
  for phrase in phrases.reverse do
    let id := phrase.name
    if names.contains id.getId || words.any (·.name.getId == id.getId) then
      Macro.throwErrorAt id "duplicate selected node name"
    names := names.insert id.getId
    let active ← isActive phrase.windows
    if let some value := phrase.value then
      let outside := (words.map (·.name) ++ phrases.map (·.name)).filter fun key =>
        !names.contains key.getId && !phrase.members.contains key.getId
      if phrase.windows.isEmpty then
        body ← `(let $id := selected_scope% [$outside,*] ($value); $body)
      else
        -- A versioned binding consumes its heterogeneous inputs as a unit.
        -- Reject a partial group in either direction. Reader failure is never absence.
        if phrase.members.isEmpty then Macro.throwErrorAt id "empty versioned binding"
        let mut present ← `(some (selected_scope% [$outside,*] ($value)))
        let mut absent ← `(true)
        for key in phrase.members.reverse do
          if let some member := phrases.find? (·.name.getId == key) then
            unless !names.contains key && member.value.isSome && member.windows == phrase.windows do
              Macro.throwErrorAt id "a versioned binding requires an active direct phrase operand"
            let localName := member.name
            present ← `(do
              let $localName:ident ← ($localName:ident)
              ($present:term))
            absent ← `($absent && Option.isNone $localName)
            continue
          let some word := words.find? (·.name.getId == key) |
            Macro.throwErrorAt id "a versioned binding requires a typed source operand"
          if word.anchor.isNone || grouped.contains key then
            Macro.throwErrorAt word.name "a selected member needs one unique anchored role"
          grouped := grouped.insert key
          let localName := word.name
          let reader ← readLocal word
          present ← `(do
            let $localName ← ($reader).join
            ($present:term))
          absent ← `($absent && ($reader).any Option.isNone)
        body ← `(do
          let $id ← (if $active then Option.map some $present
            else if $absent then some none else none)
          ($body:term))
    else
      if phrase.members.isEmpty then Macro.throwErrorAt id "empty selected group"
      let mut readers := #[]
      let singleton (key : Name) :=
        (#[key], (⟨(mkIdent key).raw⟩ : TSyntax `term))
      let members := if phrase.memberModels.isEmpty then phrase.members.map singleton else phrase.memberModels
      let mut usedPhrases : NameSet := {}
      for (keys, model) in members do
        if let #[key] := keys then
          if let some member := phrases.find? (·.name.getId == key) then
            if phrase.numbered || names.contains key || usedPhrases.contains key ||
                member.value.isNone || !model.raw.isIdent || model.raw.getId != key then
              Macro.throwErrorAt id "expected a preceding unique selected phrase model"
            usedPhrases := usedPhrases.insert key
            let selected := member.name
            -- The preceding binding already checked the selected tree and its
            -- active window. Preserve its absence independently of lookup failure.
            let reader ← if member.windows.isEmpty then `(some (some $selected))
              else `(some $selected)
            readers := readers.push reader
            continue
        let mut inputs := #[]
        for key in keys do
          let some word := words.find? (·.name.getId == key) |
            Macro.throwErrorAt id "unknown selected group member"
          if word.anchor.isNone || grouped.contains key then
            Macro.throwErrorAt word.name "a selected member needs one unique anchored role"
          grouped := grouped.insert key
          inputs := inputs.push word
        let reader ← if let #[word] := inputs then
          let reader ← readLocal word
          if phrase.numbered then
            let some anchor := word.anchor | Macro.throwErrorAt word.name "expected a typed slot"
            if let some target := phrase.operandType then
              let sourceType := word.type
              `(($reader).map (Option.map (fun (value : $sourceType) => ($anchor, (↑value : $target)))))
            else `(($reader).map (Option.map (fun value => ($anchor, value))))
          else if phrase.memberModels.isEmpty then pure reader
          else
            let name := word.name
            let sourceType := word.type
            `(($reader).map (Option.map (fun ($name:ident : $sourceType) => $model)))
        else
          let mut bindings := #[]
          for word in inputs do
            let slot ← withFreshMacroScope do
              pure (mkIdent (← MonadQuotation.addMacroScope `memberSlot))
            bindings := bindings.push (word, slot, ← readLocal word)
          let mut allAbsent ← `(true)
          let mut present ← `(pure (some $model))
          for (word, slot, _) in bindings.reverse do
            let name := word.name
            allAbsent ← `($allAbsent && Option.isNone $slot)
            present ← `(do
              let $name:ident ← ($slot)
              ($present:term))
          let mut read ← `(if $allAbsent then some none else $present)
          for (_, slot, reader) in bindings.reverse do
            read ← `(do
              let $slot:ident ← ($reader)
              ($read:term))
          pure read
        readers := readers.push reader
      if phrase.numbered then
        body ← `(do
          let $id ← ([$readers,*].mapM id).map List.reduceOption
          guard ((!List.isEmpty $id) == $active)
          let $id ← if $active then ClauseTree.numberedSelection $tree $id else some []
          ($body:term))
      else
        body ← `(do
          let $id ← ([$readers,*].mapM id).map List.reduceOption
          guard ((!List.isEmpty $id) == $active)
          ($body:term))
  for word in words.reverse do
    if grouped.contains word.name.getId then continue
    if word.anchor.isNone then Macro.throwErrorAt word.name "selected words require a typed slot"
    let reader ← readLocal word
    let id := word.name
    if let some windows := wordWindows.find? id.getId then
      let active ← isActive windows
      body ← `(do
        let $id ← if $active then ($reader).join.map some
          else if ($reader).any Option.isNone then some none else none
        ($body:term))
    else
      body ← `(do
        let $id ← ($reader).join
        ($body:term))
  `(fun ($edition : RetainedNode.editionType $syntaxAt) ($tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) =>
    (show Option _ from do
      let $editionList : List (RetainedNode.editionType $syntaxAt) := $editions
      guard ((($syntaxAt $edition).join).any fun (expected : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) =>
        expected.layout.requiredAnchors == ($tree).layout.requiredAnchors &&
        ClauseTree.grammar expected == ClauseTree.grammar $tree)
      let $index := ($tree).localAnchorIndex
      letI : RetainedModelContext := ⟨$tree⟩
      ($body:term)))

/-- A selected word follows the real edition tree and, where the compiler
has a lexical anchor, that same occurrence. The existing retained reader
validates the selected syntactic role before supplying its typed value. -/
def SourceQuery.retainedNodeIn? (sentence : SourceQuery Component (LegalModel Model))
    (name : Lean.Name) (slot : Option Lean.Name) (value : Value) :
    Option (SourceQuery Component Value) := do
  let some (_, part) := sentence.tree.fieldOccurrence? name | none
  if let some key := slot then
    unless part.value.cat.anchor.any (·.slot == key) do none
  return SourceQuery.forNode sentence.tree sentence.reading name value

/-- Reuse the same selected phrase evaluator, with its checked edition
windows and operand dependency order. Query-only payloads are one typed
internal product, never additional sentence result fields. -/
private def appendRetainedPhraseQueries (ns : Name) (mapping : Ident)
    (editions : TSyntax `term) (syntaxAt : Ident) (words : Array NamedModelWord)
    (phrases : Array SelectedPhrase) (wordWindows : NameMap SelectedWindows)
    (initial : Array (TSyntax `command)) : MacroM (Array (TSyntax `command)) := do
  let exposed := phrases.filter (·.sourcePosition.isSome)
  if exposed.isEmpty then return initial
  let payloads := mkIdentFrom mapping (mapping.getId.str "selectedPhrasePayloads")
  let sentenceQuery := mkIdentFrom mapping (mapping.getId.str "queryAt")
  let mut tuple ← `(())
  for phrase in exposed.reverse do
    let name := phrase.name
    tuple ← `(($name, $tuple))
  let evaluator ← selectedEvaluator editions syntaxAt words phrases (← `(some $tuple)) wordWindows
  let mut commands := initial.push (← `(
    @[legal_auxiliary "AI: one checked edition-local payload plan for named phrases"]
    private def $payloads := $evaluator))
  for phrase in exposed, i in [:exposed.size] do
    let key := ns ++ mapping.getId ++ phrase.name.getId
    let query := mkIdentFrom phrase.name ((mapping.getId ++ phrase.name.getId).str "queryAt")
    let values := mkIdent (← MonadQuotation.addMacroScope `selectedPayloads)
    let mut value : TSyntax `term := ⟨values.raw⟩
    for _ in [:i] do value ← `(($value).2)
    value ← `(($value).1)
    let body ← if phrase.value.isSome && !phrase.windows.isEmpty then
      `(fun edition => do
        let some sentence := $sentenceQuery edition | none
        let some $values := $payloads edition sentence.tree | none
        let some result := $value | none
        SourceQuery.retainedNodeIn? sentence $(quote key) none result)
    else
      `(fun edition => do
        let some sentence := $sentenceQuery edition | none
        let some $values := $payloads edition sentence.tree | none
        SourceQuery.retainedNodeIn? sentence $(quote key) none $value)
    commands := commands.push (← `(
      @[legal_auxiliary "AI: generated query of a selected retained phrase"]
      def $query := $body))
  return commands

private def inferredNumberedInterpretation (authoredItem : TSyntax `articleSentenceSpec)
    (editions : TSyntax `term) (retainedSyntax : TSyntax `ident) (words : Array NamedModelWord)
    (selected : Array SelectedPhrase) : MacroM (TSyntax `term) := do
  let #[group] := selected |
    Macro.throwErrorAt authoredItem "a derived numbered sentence needs exactly one typed collection"
  unless group.numbered do
    Macro.throwErrorAt group.name "expected a numbered collection"
  let operand ← match group.operandType with
    | some target => pure target
    | none => do
      let some first := words.find? (fun word => group.members.contains word.name.getId) |
        Macro.throwErrorAt group.name "empty numbered collection"
      -- Without an explicit coercion target, the checked reader list must
      -- elaborate at the common type declared by its members.
      pure first.type
  let mut contextType ← `(Unit)
  let mut context ← `(())
  for word in words.reverse do
    if group.members.contains word.name.getId then continue
    let some anchor := word.anchor |
      Macro.throwErrorAt word.name "a numbered sentence context needs a typed anchor"
    let ty := word.type
    let name := word.name
    contextType ← `((Anchor × $ty) × $contextType)
    context ← `((($anchor, $name), $context))
  let derivation := mkIdent (← MonadQuotation.addMacroScope `numberedSentence)
  let items := group.name
  let result ← `(NumberedSentence.evaluate $context $items)
  let evaluate ← selectedEvaluator editions retainedSyntax words selected result
  `(letI $derivation : NumberedSentence $contextType $operand _ := inferInstance
    ({ conclusion := NumberedSentence.conclusion (self := $derivation)
       scopeNote := NumberedSentence.scopeNote (self := $derivation)
       evaluate := $evaluate } : RetainedInterpretation _ _ _))

private def retainedEditionsTerm (family : TSyntax `ident) (windows first : TSyntax `term)
    (last : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match last with
  | some last => `(CnLaw.Edition.Family.between $family $first $last)
  | none => `(CnLaw.Edition.Family.recordedFrom $family $windows $first)

/-- All declared coordinates use the same range and uniqueness rules.
The caller supplies coordinates of the appropriate type for its layer. -/
private def sourceAddressWindows (context : Option (TSyntax `ident × TSyntax `term))
    (entries : Array (TSyntax `term × TSyntax `articleSourceWindow)) : MacroM (TSyntax `term) := do
  let alternatives ← entries.mapM fun (coordinate, window) => do
    let some (family, windows) := context |
      Macro.throwErrorAt window "source windows require the registered edition family"
    let `(articleSourceWindow| retained_from $first:term $[through $last:term]?) := window |
      Macro.throwErrorAt window "expected an edition window"
    let editions ← retainedEditionsTerm family windows first last
    `(($editions, $coordinate))
  `(RetainedSource.addressInWindows [$alternatives,*])

private def articleParagraphAt (path : TSyntax `articleSourceParagraph) (article : TSyntax `num)
    (context : Option (TSyntax `ident × TSyntax `term))
    (lower : TSyntax `str → MacroM (TSyntax `term) := fun spelling => pure ⟨spelling.raw⟩) :
    MacroM (TSyntax `term) := do
  match path with
  | `(articleSourceParagraph| $literal:str) => do
    let position ← lower literal
    `(fun _ => some $position)
  | _ => do
    unless path.raw.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows do
      Macro.throwErrorAt path "expected a source address or edition windows"
    let mut entries := #[(← lower ⟨path.raw[0]⟩, ⟨path.raw[1]⟩)]
    for row in path.raw[2].getArgs do
      let number : Option (TSyntax `num) := (row[1].getArgs[0]?).map fun stx => ⟨stx⟩
      if number.any (·.getNat != article.getNat) then
        Macro.throwErrorAt row "declare article number changes at the article source"
      entries := entries.push (← lower ⟨row[2]⟩, ⟨row[3]⟩)
    sourceAddressWindows context entries

-- Lower only the changed native spine. Unaffected children still
-- use the ordinary authoring pipeline. The independent quotation is bound later.
private partial def lowerRetainedLine (inlineModel : Bool) (defaults editions : TSyntax `term)
    (line : TSyntax `articleIndentedLine) (retainedFields : Std.HashMap Nat (List Name) := {}) :
    MacroM (TSyntax `term) := do
  if !containsVersionedNode line.raw then
    let child ← lowerIndentedLine line (retainedFields := retainedFields)
    return ← `(RetainedNode.fixedFor (CnLaw.Edition.ArticleDefaults.family $defaults) (ltree% $child))
  let restrict (window : TSyntax `articleNodeWindow) (child : TSyntax `term) : MacroM (TSyntax `term) := do
    let (first, last) ← nodeWindowBounds window
    let first ← match first with
      | some edition => `(some $edition)
      | none => `(none)
    let last ← match last with
      | some edition => `(some $edition)
      | none => `(none)
    `(RetainedNode.within $defaults $editions $first $last $child)
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? $window:articleNodeWindow
      $[=> $review:term]?) => do
    let plain ← match review with
      | some termValue => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? => $termValue)
      | none => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]?)
    let child ← lowerIndentedLine plain
    restrict window (← `(RetainedNode.fixed (ltree% $child)))
  | `(articleIndentedLine| | ([$branches:term,*])) =>
    for branch in branches.getElems do
      unless containsVersionedNode branch.raw do
        Macro.throwErrorAt branch "all alternatives must specify an edition range"
    `(RetainedNode.byEdition $defaults [$branches,*])
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?) => do
    if let some window := window then
      let plain ← `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?)
      return ← restrict window (← lowerRetainedLine inlineModel defaults editions plain retainedFields)
    let sources := exports.filterMap phraseSource?
    unless sources.size == exports.size && sources.size ≤ 1 && name.isNone &&
        relation.isNone do
      Macro.throwErrorAt line "edition-dependent export or model binding is not yet supported on the varied parent"
    let (kinds, relations) := marks.partition fun mark => [`adjunction, `projection].contains mark.getId
    unless kinds.size ≤ 1 && relations.size ≤ 1 do
      Macro.throwErrorAt tag "expected at most one attachment and one dependency"
    let selected := mkIdentFrom tag `selectedChildren
    let attachment := kinds[0]?.getD (mkIdentFrom tag `projection)
    let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
    let native ← if tag.getId == `S then
        `(ClauseTree.nativeClause $attachment $selected)
      else do
        unless kinds.size == 1 || [`NOUN, `VERB, `ADJ, `PROPN].contains tag.getId do
          Macro.throwErrorAt tag "the varied parent requires S or a native phrase category"
        let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
        `(ClauseTree.nativePhrase $pos $attachment $selected)
    let built ← lowerDependency native relations[0]?
    let built ← markRetainedPhraseFields tag retainedFields built
    let built ← attachPhraseReview built review
    let built ← if inlineModel && children.any directConjunct then
        `(ClauseTree.selectConjuncts $built) else pure built
    -- Only stable direct children can establish the shared grammatical role.
    -- The parent quotation itself depends on the selected edition.
    let stable := children.filter hasStablePrinting
    let parent : Option IndentedParentRelation := if hasGrammarRelation marks stable then some (.grammatical none) else none
    let retained ← children.mapIdxM fun index child => do
      if let `(articleIndentedLine| | $tag:ident $text:str $window:articleNodeWindow => $review:term) :=
          (child : TSyntax `articleIndentedLine) then
        if let `({ $fields:structInstField,* }) := review then
          let separator := parent.isSome && finalCoordinator children index (some window)
          if !hasWordReviewValue fields.getElems &&
              (directGrammarMarker line.raw tag.getId || separator) then
            let plain ← `(articleIndentedLine| | $tag $text [] , $review)
            let inherited ← inheritParentRelation parent plain (separator := separator)
            return ← restrict window (← lowerRetainedLine inlineModel defaults editions inherited retainedFields)
      if let `(articleIndentedLine| | $tag:ident $text:str [] $window:articleNodeWindow
          $[at_slot $slot:ident]? $[, $note:term]?) := (child : TSyntax `articleIndentedLine) then
        let plain ← `(articleIndentedLine| | $tag $text [] $[at_slot $slot]? $[, $note]?)
        let inherited ← inheritParentRelation parent plain
        restrict window (← lowerRetainedLine inlineModel defaults editions inherited retainedFields)
      else
        lowerRetainedLine inlineModel defaults editions (← inheritParentRelation parent child line.raw
          (directSeparator parent children index)) retainedFields
    let tree ← `(RetainedNode.assemble [$retained,*] (fun $selected => $built))
    if let some (article, address) := sources[0]? then
      let family := mkIdent (← MonadQuotation.addMacroScope `sourceFamily)
      let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
      let addressAt ← articleParagraphAt address article (some (family, windows)) positionTerm
      `(let $family := CnLaw.Edition.ArticleDefaults.family $defaults
        RetainedNode.withAuthoredSource $tree $article $addressAt)
    else pure tree
  | _ => Macro.throwErrorAt line "put the edition range on the changed word or phrase"

declare_syntax_cat articleRootSource
syntax num : articleRootSource
syntax (name := articleRootSourceWindows) atomic(
  num articleSourceWindow
  (ppLine colGt &" source " num articleSourceWindow)+) : articleRootSource

private def rootArticleAt (source : TSyntax `articleRootSource) (family : TSyntax `ident)
    (windows : TSyntax `term) : MacroM (TSyntax `term) := do
  let first : TSyntax `num := ⟨source.raw[0]⟩
  if !source.raw.isOfKind `CnLaw.Syntax.articleRootSourceWindows then
    return ← `(RetainedSource.addressInWindows
      [(CnLaw.Edition.Family.registered $family |>.map Prod.fst, CnLaw.ArticleId.ordinary $first)])
  let mut entries := #[(← `(CnLaw.ArticleId.ordinary $first), ⟨source.raw[1]⟩)]
  for row in source.raw[2].getArgs do
    let number : TSyntax `num := ⟨row[1]⟩
    entries := entries.push (← `(CnLaw.ArticleId.ordinary $number), ⟨row[2]⟩)
  sourceAddressWindows (some (family, windows)) entries

syntax (name := formalizedArticleCmd) "formalized_article " ident
  (" retained_from " term:max (&" through " term:max)? (" in " ident " with_windows " term)?)?
  (&" source " articleRootSource)? " where " articleSentenceSpec+ : command

/-- A root family explicitly abstracts over the sentence's time type.
Only specialize the first binder. The generated composedFieldAt checks
the family in Lean, leaving clock and other arguments untouched. -/
private partial def timeFamilyType (ty : TSyntax `term) : Bool :=
  match ty with
  | `(($inner:term)) => timeFamilyType inner
  | `(($_:ident : Type) → $_:term) | `(Type → $_:term) => true
  | _ => false

private def temporalRoot (word : NamedModelWord) : Bool :=
  word.output && timeFamilyType word.type

/-- Dependency discovery runs before elaboration. In a non-recursive let
the declaration is in the outer scope and only its body sees the new name.
Keep this analysis separate from the expression Lean actually elaborates. -/
private def localScope? (stx : Syntax) : Option (Name × Syntax) := do
  let t : TSyntax `term := ⟨stx⟩
  if let `(let $id:ident $[: $_:term]? := $_:term; $body:term) := t then
    return (id.getId, body.raw)
  if let `(fun $id:ident => $body:term) := t then
    return (id.getId, body.raw)
  if let `(fun ($id:ident : $_:term) => $body:term) := t then
    return (id.getId, body.raw)
  none

/-- A qualified field such as `sentence.view.id` reads `sentence.view`.
The identity generated for an owned organization already exists before
its view, so constructing the view from that identity is not a cycle. -/
private partial def readsSentenceNode (word : NamedModelWord) (stx : Syntax) : Bool :=
  if stx.isIdent then
    let name := stx.getId
    (word.bound.getId.isPrefixOf name &&
      !word.organization.any (fun org => org.id.getId.isPrefixOf name)) ||
      word.exportedTerm.any fun term =>
        name == exportedValueName (termExportName word.bound.getId.getPrefix term.getId)
  else if let some (id, body) := localScope? stx then
    stx.getArgs.any fun arg =>
      (!(id.isPrefixOf word.bound.getId) || arg != body) && readsSentenceNode word arg
  else stx.getArgs.any (readsSentenceNode word)

/-- A phrase can depend on root fields of its own children. Schedule only
qualified references within this sentence. The constructor below still uses
the original field order. -/
private partial def scheduleModelNode (words : Array NamedModelWord) (node : NamedModelWord)
    (active : NameSet) (done : NameSet) (order : Array NamedModelWord)
    (opened : NameMap NameSet := {}) :
    MacroM (NameSet × Array NamedModelWord) := do
  let key := node.name.getId
  if done.contains key then return (done, order)
  if active.contains key then
    Macro.throwErrorAt node.name "cyclic dependency between typed sentence nodes"
  let mut seen := done
  let mut scheduled := order
  for child in words do
    if !seen.contains child.name.getId &&
        ((opened.find? key).any (·.contains child.name.getId) ||
         readsSentenceNode child node.value.raw ||
         readsSentenceNode child node.type.raw) then
      let (next, earlier) ← scheduleModelNode words child (active.insert key) seen scheduled opened
      seen := next
      scheduled := earlier
  return (seen.insert key, scheduled.push node)

/-- Declaration order follows actual references even for nodes that are
not fields of the sentence. The source tree and constructor stay ordered. -/
private def scheduleModelNodes (words requested : Array NamedModelWord)
    (done : NameSet := {}) (opened : NameMap NameSet := {}) : MacroM (NameSet × Array NamedModelWord) := do
  let mut bound := done
  let mut order := #[]
  for node in requested do
    let (next, scheduled) ← scheduleModelNode words node {} bound order opened
    bound := next
    order := scheduled
  return (bound, order)

/-- Private words and phrases can depend on one another in either direction.
Schedule the original declarations, including local opens, without changing
the syntax tree, exports or the set of public sentence fields. -/
private def schedulePrivateModels (mapping : Name) (words : Array NamedModelWord)
    (bound : NameSet) (scope : Option (TSyntax `term))
    (phrases : Array (TSyntax `command)) :
    MacroM (Array NamedModelWord × Array (TSyntax `command)) := do
  let mut nodes := words
  let mut opened : NameMap NameSet := {}
  let mut payloads : NameMap (TSyntax `command) := {}
  let mut keys := #[]
  for cmd in phrases do
    let (decl, locals) := match cmd with
      | `(open $_:ident ($ids:ident*) in $inner:command) =>
        (inner, ids.foldl (fun (s : NameSet) id => s.insert id.getId) {})
      | _ => (cmd, {})
    let `(@[formalized_node_payload, legal_auxiliary $_:str]
        def $id:ident $[: $ty:term]? := $value:term) := decl | do
      keys := keys.push none
      continue
    let name := mkIdentFrom id (id.getId.replacePrefix mapping .anonymous)
    let k := name.getId
    if payloads.contains k || words.any (fun w => w.name.getId == k) then
      Macro.throwErrorAt id "a typed node must have a unique name in this syntax tree"
    nodes := nodes.push ⟨name, id, ← nodeValueType ty value, value, false, none, none, none, none⟩
    keys := keys.push (some k)
    payloads := payloads.insert k cmd
    opened := opened.insert k locals
  let mut output := #[]
  let (done, early) ← scheduleModelNodes nodes words bound opened
  for word in early do
    if let some cmd := payloads.find? word.name.getId then
      output := output.push cmd
    else
      let (id, ty, value) := (word.bound, word.type, word.value)
      output := output.push (← `(@[formalized_node_payload, legal_auxiliary "AI: typed value of the named syntax node"]
        def $id : $ty := $value))
      if let some editions := scope then
        if let some exported := word.exportedTerm then
          output := output.push (← exportedWordDeclaration words mapping word exported editions)
  let mut seen := done
  for cmd in phrases, key in keys do
    let some k := key | do
      output := output.push cmd
      continue
    if seen.contains k then continue
    let some node := nodes.find? (fun n => n.name.getId == k) | unreachable!
    let (next, order) ← scheduleModelNodes nodes #[node] seen opened
    seen := next
    for n in order do
      let some declaration := payloads.find? n.name.getId | unreachable!
      output := output.push declaration
  return (early.filter (fun w => !payloads.contains w.name.getId), output)

private def finalWords (words : Array NamedModelWord) : Array NamedModelWord :=
  words.filter fun node => !words.any fun consumer =>
    readsSentenceNode node consumer.value.raw || readsSentenceNode node consumer.type.raw

/-- A tuple of operands can be the complete data result even though the
predicate also owns an operator. Require a partition of the actual inputs:
all operands exactly once, and one separate function used by the companion.
Neither a display value nor an arbitrary extra noun qualifies as an operator. -/
private partial def operandResult? (functions operators : NameSet) (words phrases : Array NamedModelWord) (phrase : NamedModelWord) :
    Option (NameSet × Ident × Ident) := do
  guard (phrases.size == 2 && phrase.value.raw.isOfKind ``Lean.Parser.Term.tuple)
  let some other := phrases.find? (·.name.getId != phrase.name.getId) | none
  let rec operands (t : Syntax) (seen : NameSet) : Option NameSet := do
    if t.isOfKind ``Lean.Parser.Term.tuple then
      let first ← operands t[1][0] seen
      return ← t[1][2].getSepArgs.foldlM (fun acc part => operands part acc) first
    guard t.isIdent
    let w ← words.find? (·.bound.getId == t.getId)
    guard (!seen.contains w.name.getId)
    return seen.insert w.name.getId
  let seen ← operands phrase.value.raw {}
  let #[op] := words.filter (!seen.contains ·.name.getId) | none
  guard (operators.contains op.name.getId && functions.contains op.bound.getId)
  guard (readsSentenceNode op other.value.raw ||
    readsSentenceNode { op with bound := op.name } other.value.raw)
  return (seen.insert phrase.name.getId, other.bound, op.bound)

/-- A phrase operation can supply a named input to a result. Logical
groups and collections retain their own independent projections. -/
private def operationInput? (spec : TSyntax `articlePhraseExport) : Option Name := do
  let `(articlePhraseExport| model $id:ident := $op:term) := spec | none
  guard (op.raw.isIdent && (namedOperation? spec).isNone)
  return id.getId

private structure QueryDomain where
  unary : Bool := false
  relational : Bool := false
  objects : Nat := 0
  reduction : Bool := false
  result : Expr

private def promoteResults (selected : NameSet) (tree : Syntax) : MacroM Syntax :=
  tree.rewriteBottomUpM fun stx => do
    if let `(use_term $termName:ident as $name:ident => $body:term) := (⟨stx⟩ : TSyntax `term) then
      if selected.contains name.getId then
        return (← `(use_term $termName as $[$generatedOutput:generatedModelOutput]? $name => $body)).raw
    let `(model $name:ident $[: $ty:term]? := $value:term => $body:term) :=
        (⟨stx⟩ : TSyntax `term) | return stx
    unless selected.contains name.getId do return stx
    return (← `(model $[$generatedOutput:generatedModelOutput]? $name:ident $[: $ty:term]? := $value => $body)).raw

private def predicateArguments? (children : Array (TSyntax `articleIndentedLine)) :
    Option (TSyntax `ident × TSyntax `articleIndentedLine) := do
  let subjects := children.filterMap fun c => do
    let `(articleIndentedLine| | $_:ident $_:str . $rel:ident => $term:term) := c | none
    guard (rel.getId == `nsubj)
    if let `(use_term $_:ident as $key:ident => $_:term) := term then return key
    conditionWordName? term
  let #[agent] := subjects | none
  let #[predicate] := children.filter (fun c => c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    c.raw[1].getId == `VERB) | none
  return (agent, predicate)

/-- Project grammatical arguments before lowering the words. Only actual
subject, predicate and object heads participate. A qualified nominal
contributes its head, never every word in its subtree. -/
private def grammaticalArguments (mapping : Name) (children : Array (TSyntax `articleIndentedLine)) :
    MacroM (Array (TSyntax `articleIndentedLine) × Option (TSyntax `ident)) := do
  let some (agent, predicate) := predicateArguments? children | return (children, none)
  let mut slots := ({} : NameSet).insert agent.getId
  let parts := predicate.raw[6].getArgs.map fun n => (⟨n⟩ : TSyntax `articleIndentedLine)
  for part in parts do
    if localWord `VERB part then
      if let #[verb] := selectedWordIds part.raw then slots := slots.insert verb.getId
    if let `(articleIndentedLine| | $tag:ident as $_:ident $members:articleIndentedLine* $[, $_:term]?) := part then
      unless tag.getId == `VERB do continue
      for member in members do
        if coordinationSeparator member then continue
        -- Coordinated bare actions share the predicate's own complement.
        -- Their lexical declarations remain private to the collection.
        if localWord `VERB member || localWord `VERB member (some `conj) then continue
        let some (v, obj) := localPair? `VERB member | return (children, none)
        let #[verb] := selectedWordIds v.raw | return (children, none)
        let some (head, _) := nominalFields? obj | return (children, none)
        slots := (slots.insert verb.getId).insert head.getId
  -- A reference to an existing node shares its slot.
  for child in children do
    for t in child.raw.topDown do
      if let `(model $id:ident := $ref:ident => $_:term) := (⟨t⟩ : TSyntax `term) then
        if ref.getId.getPrefix == mapping && slots.contains id.getId && slots.contains (Name.mkSimple ref.getId.getString!) then
          slots := slots.erase id.getId
  let result ← children.mapM fun child => return (⟨← promoteResults slots child.raw⟩ : TSyntax `articleIndentedLine)
  return (result, some (mkIdentFrom agent (mapping ++ agent.getId)))

/-- Project the participants of a unique relation. For an attribution
    nested inside another attribution, the enclosing one fixes the scope.
    Coordinated properties retain their own ordered slots. -/
private def relationOperands (children : Array (TSyntax `articleIndentedLine))
    (direct : NameSet) (words phrases : Array NamedModelWord) :
    MacroM (Option (NameSet × Array (TSyntax `command))) := do
  let mut roles := #[]
  let mut nominals : NameSet := {}
  for child in children do
    for line in child.raw.topDown do
      if let `(articleIndentedLine| | $pos:ident $_:str $[. $_rel:ident]? $[export_term $_term:ident]? => $_:term) :=
          (⟨line⟩ : TSyntax `articleIndentedLine) then
        if pos.getId == `NOUN then
          for key in selectedWordIds line do nominals := nominals.insert key.getId
  let mut relations := 0
  let mut attributes := #[]
  for p in phrases do
    let t := if p.type.raw.isOfKind ``Lean.Parser.Term.paren then p.type.raw[1] else p.type.raw
    unless t.isOfKind ``Lean.Parser.Term.app && t[0].isIdent do continue
    let [(decl, [])] ← Macro.resolveGlobalName t[0].getId | continue
    if decl == `CnLaw.Objects.ObjectRelation then
      unless direct.contains p.name.getId do return none
      roles := roles.push (p, some nominals)
      relations := relations + 1
    if decl == `CnLaw.Objects.PropertyCoordination then
      -- Only the coordinated properties are peers. The bearer is in a
      -- separate modifier and is not another coordinated property.
      let mut members : NameSet := {}
      for c in children do
        for line in c.raw.topDown do
          unless line.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
          let parts := line[6].getArgs
          if parts.any (fun x => localWord `NOUN ⟨x⟩ (some `conj)) then
            for part in parts do
              if localWord `NOUN ⟨part⟩ || localWord `NOUN ⟨part⟩ (some `conj) then
                for name in selectedWords part do members := members.insert name
      roles := roles.push (p, some members)
    if decl == `CnLaw.Objects.PropertyAttribution then attributes := attributes.push p
  unless relations == 1 do return none
  let owns := fun (q : NamedModelWord) (part : Syntax) =>
    match (⟨part⟩ : TSyntax `term) with
    | `(model $id:ident $[: $_:term]? := $_:term => $_:term) => id.getId == q.name.getId
    | _ => false
  for p in attributes do
    let nested := fun (phrase : Syntax) => Id.run do
      let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$_window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_key:ident := $_val:term)]? $parts:articleIndentedLine* , $note:term) := (⟨phrase⟩ : TSyntax `articleIndentedLine) | return false
      return parts.any (fun part => (part.raw.find? (owns p)).isSome) &&
        attributes.any (fun q => (note.raw.find? (owns q)).isSome)
    if children.any (fun child => (child.raw.find? nested).isSome) then continue
    roles := roles.push (p, none)
  let mut fields : NameSet := {}
  let mut checks := #[]
  for (p, nominal) in roles do
    -- Use the named constituents actually read, including through local
    -- bindings. Require the elaborated declaration to confirm both edges.
    let args := words.filter fun w =>
      (nominal.all (·.contains w.name.getId)) &&
        (readsSentenceNode w p.value.raw || readsSentenceNode {w with bound := w.name} p.value.raw)
    unless args.size == 2 do return none
    for w in args do
      if fields.contains w.name.getId then return none
      fields := fields.insert w.name.getId
      checks := checks.push (← verifyModelRead p.bound w.bound "relation does not read its named participant")
  return some (fields, checks)

/-- A generated collection already belongs to the sentence. A single
phrase may also combine it with independent inputs. Require the same complete
dependency proof as for an ordinary phrase, and keep the original field order. -/
private def inferPhraseResult (functions : NameSet) (domains : NameMap QueryDomain) (deferred : Array NamedModelWord) (mapping : Name) (children : Array (TSyntax `articleIndentedLine)) (tree : Syntax) (words : Array NamedModelWord) :
    MacroM (Option (Syntax × NameSet × Array (TSyntax `command))) := do
  if (finalWords words).size < 2 then return none
  -- A collection can be nested in a subject or object. In that case only
  -- consider models of direct sentence children, never a local operation.
  -- A nominal collection may inline a nested group's members. Keep this
  -- information for dependency coverage only, never synthesize a second value.
  let mut inlined : Array (Name × Name) := #[]
  let mut operations : NameSet := {}
  let mut nested := false
  for word in words do
    if !word.output then continue
    let matchesOutput := fun (stx : Syntax) =>
      match (⟨stx⟩ : TSyntax `articlePhraseExport) with
      | `(articlePhraseExport| as $id:ident $[: $_:term]?) => id.getId == word.name.getId
      | spec => (operationInput? spec) == some word.name.getId
    if children.any (fun c => (c.raw.find? fun part =>
        operationInput? ⟨part⟩ == some word.name.getId).isSome) then
      operations := operations.insert word.name.getId
    if children.any (fun c => c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
        c.raw[4].getArgs.any matchesOutput) then continue
    unless children.any (fun c => (c.raw.find? matchesOutput).isSome) do return none
    nested := true
    let members := words.filter fun w => readsSentenceNode w word.value.raw
    if members.isEmpty then continue
    for parent in words do
      unless parent.output && parent.name.getId != word.name.getId &&
          members.all (fun w => readsSentenceNode w parent.value.raw) do continue
      let encloses := fun (stx : Syntax) => Id.run do
        unless stx.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return false
        for spec in stx[4].getArgs do
          if let `(articlePhraseExport| as $n:ident $[: $_:term]?) := (⟨spec⟩ : TSyntax `articlePhraseExport) then
            if n.getId == parent.name.getId then return (stx.find? matchesOutput).isSome
        return false
      if children.any (fun c => (c.raw.find? encloses).isSome) then
        inlined := inlined.push (parent.name.getId, word.name.getId)
  let mut directResults : NameSet := {}
  let mut chains := #[]
  let mut operators : NameSet := {}
  for child in children do
    let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$_window:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_value:term)]? $_children:articleIndentedLine* , $review:term) := child | continue
    let some (_, some body) ← splitPhraseFields review | continue
    let `(fun $node:ident => $chain:term) := body | continue
    let mut current := chain
    let mut names := #[]
    repeat
      let `(model $id:ident $[: $_:term]? := $_:term => $rest:term) := current | break
      names := names.push id.getId
      current := rest
    if current.raw.isIdent && current.raw.getId == node.getId then
      if !names.isEmpty then chains := chains.push names
      if names.size == 2 then
        for part in _children do
          for name in selectedWords part.raw do
            operators := operators.insert name
      for name in names do directResults := directResults.insert name
  if nested && directResults.isEmpty then return none
  -- Collect named computations before selecting a result. An intermediate
  -- phrase can itself depend on other phrases; only qualified edges count.
  let gather : Syntax → StateT (Array NamedModelWord) MacroM Syntax := fun stx => do
    let `(model $name:ident $[: $ty:term]? := $value:term => $_:term) :=
        (⟨stx⟩ : TSyntax `term) | return stx
    if words.any (fun word => word.name.getId == name.getId) then return stx
    let bound := mkIdentFrom name (mapping ++ name.getId)
    let node : NamedModelWord := ⟨name, bound, ← nodeValueType ty value, value,
      false, none, none, none, none⟩
    modify (·.push node)
    return stx
  let (_, phrases) ← (tree.rewriteBottomUpM gather).run #[]
  let mut names : NameSet := {}
  for phrase in phrases do
    if names.contains phrase.name.getId then return none
    names := names.insert phrase.name.getId
  -- Preserve the direct summary when a separate case query also reaches
  -- all words indirectly. Never break a tie by declaration order.
  let mut results := #[]
  let mut operatorField : Option Name := none
  let mut checks := #[]
  for pool in #[words, words ++ phrases] do
    for phrase in phrases do
      if nested && !directResults.contains phrase.name.getId then continue
      let (seen, _) ← scheduleModelNode pool phrase {} {} #[]
      if words.all (fun word => seen.contains word.name.getId) then
        results := results.push (phrase.name.getId, seen)
    if !operators.isEmpty && results.isEmpty && pool.size == words.size && words.all (! ·.output) &&
        phrases.all (fun p => directResults.contains p.name.getId) then
      for phrase in phrases do
        if let some (covered, query, op) := operandResult? functions operators words phrases phrase then
          checks := checks.push (← verifyModelRead query op "the query must use the local operator")
          results := results.push (phrase.name.getId, covered)
          -- A direct operator projection completes the dated rule. A case
          -- evaluator taking extra facts is not a field of the rule.
          operatorField := (phrases.find? (·.value.raw.isIdent)).map (·.name.getId)
    unless results.isEmpty do break
  let isQuery := fun (p : NamedModelWord) => functions.contains (mapping ++ p.name.getId)
  -- A single data model shared by the local evaluators is the
  -- sentence's data result. Check the actual constants after elaboration:
  -- a shadowed binder or a value-equal copy cannot establish this edge.
  let verifyReads := fun (source : Ident) (queries : Array NamedModelWord) =>
    queries.mapM fun query =>
      verifyModelRead query.bound source "inferred sentence result is not read by its query"
  let soleEvaluator := match results with
    | #[(name, _)] => phrases.any (fun p => p.name.getId == name && isQuery p)
    | _ => false
  if results.isEmpty || soleEvaluator then
    let evaluated := chains.filter fun chain =>
      phrases.any fun p => chain.contains p.name.getId && isQuery p
    if let #[chain] := (if operations.isEmpty then chains else evaluated) then
      let direct := phrases.filter fun p => chain.contains p.name.getId
      let referenced := direct.filter fun p => direct.any fun q =>
        isQuery q && readsSentenceNode p q.value.raw
      let dataNodes := direct.filter (fun p => !isQuery p)
      let candidates := if dataNodes.isEmpty then referenced else dataNodes
      if let #[data] := candidates then
        let queries := direct.filter fun p => isQuery p && p.name.getId != data.name.getId
        let localData := { data with bound := data.name }
        let consumes := fun (q : NamedModelWord) =>
          let shadows := q.value.raw.find? fun part =>
            (localScope? part).any (fun b => b.1 == data.name.getId)
          readsSentenceNode data q.value.raw ||
            (shadows.isNone && readsSentenceNode localData q.value.raw)
        if !queries.isEmpty && queries.all consumes then
          let (covered, _) ← scheduleModelNode (words ++ phrases) data {} {} #[]
          -- Operators outside the returned data must participate in
          -- a query of that same data. Verify the compiled edge below.
          let needsUser := fun (w : NamedModelWord) =>
            !covered.contains w.name.getId && (w.output || isQuery w)
          let uses := fun (q w : NamedModelWord) =>
            readsSentenceNode w q.value.raw ||
              readsSentenceNode { w with bound := w.name } q.value.raw
          let supported := fun (w : NamedModelWord) =>
            !needsUser w || queries.any (uses · w)
          if (words.filter (fun w => covered.contains w.name.getId)).size >= 2 &&
              words.all supported && !deferred.any (fun earlier =>
                readsSentenceNode earlier data.value.raw || readsSentenceNode earlier data.type.raw) then
            results := #[(data.name.getId, covered)]
            let source := data.bound
            checks := checks.push (← `(run_cmd do
              let sourceInfo ← Lean.getConstInfo ``$source
              let ty ← Lean.Elab.Command.liftTermElabM do Lean.Meta.whnf sourceInfo.type
              if ty.isForall != $(quote (isQuery data)) then
                throwError "the selected node has an incompatible query type"))
            checks := checks ++ (← verifyReads source queries)
            for input in words.filter needsUser do
              checks := checks ++ (← verifyReads input.bound (queries.filter (uses · input)))
  -- Multiple evaluators projecting the same named value can share its
  -- single field. Only accept an actual dependency of every compiled body.
  if results.isEmpty && words.all (! ·.output) && phrases.size > 1 &&
      phrases.all (fun p => directResults.contains p.name.getId && isQuery p) then
    let common := words.filter fun w => phrases.all fun p =>
      let localWord := { w with bound := w.name }
      readsSentenceNode localWord p.value.raw &&
        (p.value.raw.find? fun stx => stx.isIdent && stx.getId.getPrefix == w.name.getId).isSome
    if let #[data] := common then
      unless data.value.raw.isIdent do return none
      results := #[(data.name.getId, ({} : NameSet).insert data.name.getId)]
      checks := checks ++ (← verifyReads data.bound phrases)
  -- A data summary must cover every input. A query on collections can
  -- leave lexical detail on the tree: each direct predicate must own a
  -- unique function, read its own inputs and consume its local collections.
  -- The predicates together must consume all shared collections too.
  let mut selected : NameSet := {}
  let mut seen : NameSet := {}
  -- A shared term may connect several distinct relations. Only expose the
  -- whole connected set when each contributes a unique operand and the
  -- union accounts for the entire clause. No tie-breaking by order.
  if results.isEmpty && chains.size == 1 && phrases.all (fun p => directResults.contains p.name.getId) then
    let data := phrases.filter (fun p => !isQuery p)
    let queries := phrases.filter isQuery
    if data.size > 1 && !queries.isEmpty && data.all (fun p => p.value.raw.isOfKind ``Lean.Parser.Term.tuple) then
      let mut sets := #[]
      for p in data do
        let (covered, _) ← scheduleModelNode words p {} {} #[]
        sets := sets.push covered
      let connected := words.any fun w => sets.all (fun deps => deps.contains w.name.getId)
      let complete := words.all fun w => sets.any (fun deps => deps.contains w.name.getId)
      let distinct := sets.all fun deps => words.any fun w =>
        deps.contains w.name.getId && (sets.filter (fun dep => dep.contains w.name.getId)).size == 1
      if connected && complete && distinct then
        for p in data do selected := selected.insert p.name.getId
        for w in words do seen := seen.insert w.name.getId
  -- In the absence of a result, a direct predicate may own a typed
  -- evaluator. Other evaluators must consume this one, never compete
  -- with it. Check the actual declarations after Lean has resolved names.
  if results.isEmpty && selected.isEmpty && words.all (! ·.output) &&
      (finalWords words).size > 1 then
    let evaluators := phrases.filter fun p => directResults.contains p.name.getId && isQuery p
    let bases := evaluators.filter fun p =>
      let localRef := { p with bound := p.name }
      evaluators.all fun q => p.name.getId == q.name.getId ||
        readsSentenceNode p q.value.raw || readsSentenceNode localRef q.value.raw
    if let #[base] := bases then
      let operands := words.filter fun w => readsSentenceNode w base.value.raw
      if domains.contains base.bound.getId && operands.size >= 2 &&
          !deferred.any (fun d => readsSentenceNode d base.value.raw || readsSentenceNode d base.type.raw) then
        let (covered, _) ← scheduleModelNode (words ++ phrases) base {} {} #[]
        results := #[(base.name.getId, covered)]
        checks := checks ++ (← verifyReads base.bound (evaluators.filter (·.name.getId != base.name.getId)))
        for w in operands do
          checks := checks.push (← verifyModelRead base.bound w.bound "predicate does not read its declared operand")
  -- A simple predication can expose the actual lexical arguments without
  -- duplicating a list of field names. Only a single subject and predicate
  -- qualify; a second lexical reading or a computed argument is not a slot.
  if results.isEmpty && selected.isEmpty && words.all (! ·.output) &&
      (finalWords words).size > 1 then
    let content := children.filter fun c => c.raw[1].isIdent && c.raw[1].getId != `PUNCT
    let owns := fun (child : TSyntax `articleIndentedLine) (p : NamedModelWord) =>
      (child.raw.find? fun s => match (⟨s⟩ : TSyntax `term) with
        | `(model $id:ident $[: $_:term]? := $_:term => $_:term) => id.getId == p.name.getId
        | _ => false).isSome
    if let #[subject, predicate] := content then
      if subject.raw[1].getId == `NOUN && predicate.raw[1].getId == `VERB &&
          chains.size == 1 && phrases.all (fun p => owns predicate p && directResults.contains p.name.getId) then
        let mut effects := 0
        let mut relations := 0
        for p in phrases do
          let t := if p.type.raw.isOfKind ``Lean.Parser.Term.paren then p.type.raw[1] else p.type.raw
          if t.isIdent then
            if let [(decl, [])] ← Macro.resolveGlobalName t.getId then
              if decl == `CnLaw.NKind || decl == `CnLaw.LegalModel.SimpleNormEffect then
                effects := effects + 1
          if t.isOfKind ``Lean.Parser.Term.app && t[0].isIdent then
            if let [(`CnLaw.Objects.ObjectRelation, [])] ← Macro.resolveGlobalName t[0].getId then
              relations := relations + 1
        if effects == 1 && relations <= 1 && phrases.size == effects + relations then
          let mut slots : NameSet := {}
          let mut valid := true
          for w in words do
            if w.value.raw.isIdent && words.any (fun x => x.bound.getId == w.value.raw.getId) then continue
            if w.type.raw.isIdent then
              let [(decl, [])] ← Macro.resolveGlobalName w.type.raw.getId | return none
              unless decl == `CnLaw.Objects.ObjectId || decl == `CnLaw.LegalModel.ScopeQuantifier do valid := false
            else
              let `(Terminology.ExportedModel.reuse $_ $_ $_) := w.value | return none
            if words.any (fun x => readsSentenceNode x w.value.raw) then valid := false
            slots := slots.insert w.name.getId
          if valid && slots.toList.length > 1 then selected := slots
    if selected.isEmpty then
      if let some (slots, verified) ← relationOperands children directResults words phrases then
        selected := slots
        checks := checks ++ verified
    -- For parallel clauses, keep one evidence fold per clause only when
    -- its own query actually consumes it. Check the resolved dependency.
    if selected.isEmpty && content.size > 1 && content.all (fun c => c.raw[1].getId == `S) then
      let mut folds : NameSet := {}
      let mut verified := #[]
      for clause in content do
        let localModels := phrases.filter (owns clause)
        let candidates := localModels.filter fun p =>
          (domains.get? (mapping ++ p.name.getId)).any (·.reduction)
        let #[fold] := candidates | break
        let users := localModels.filter fun q =>
          domains.contains (mapping ++ q.name.getId) && q.name.getId != fold.name.getId &&
            (readsSentenceNode fold q.value.raw || readsSentenceNode { fold with bound := fold.name } q.value.raw)
        if users.isEmpty then break
        verified := verified ++ (← verifyReads fold.bound users)
        folds := folds.insert fold.name.getId
      if folds.toList.length == content.size then
        selected := folds
        checks := checks ++ verified
  if let #[(result, covered)] := results then
    selected := selected.insert result
    if let some op := operatorField then selected := selected.insert op
    seen := covered
  else if selected.isEmpty then
    unless results.isEmpty do return none
    let mut complete := true
    let mut queries := words.any (·.output)
    let mut queryInputs : NameSet := {}
    let mut count := 0
    for child in children do
      -- A single clausal constituent may own all coordinated inputs too.
      unless child.raw[1].isIdent && (child.raw[1].getId == `VERB ||
          (child.raw[1].getId == `S && chains.size == 1 && nested)) do continue
      let `(articleIndentedLine| | $_tag:ident $[. $marks:ident]* $_exports:articlePhraseExport* $parts:articleIndentedLine* , $review:term) := child | return none
      unless (if count == 0 then marks.isEmpty else marks.size == 1 && directConjunct child) do return none
      let some (_, some body) ← splitPhraseFields review | return none
      let `(fun $node:ident => model $id:ident $[: $_:term]? := $_:term => $out:ident) := body | return none
      unless out.getId == node.getId do return none
      let some phrase := phrases.find? (·.name.getId == id.getId) | return none
      let (covered, _) ← scheduleModelNode (words ++ phrases) phrase {} {} #[]
      -- Match declarations, never a mention in a review or query.
      let declares := fun (key : Name) (part : Syntax) => Id.run do
        let t : TSyntax `term := ⟨part⟩
        if let `(model $n:ident $[: $_:term]? := $_:term => $_:term) := t then
          return n.getId == key
        if let `(use_term $_:ident as $n:ident => $_:term) := t then
          return n.getId == key
        if let `(articlePhraseExport| as $n:ident $[: $_:term]?) :=
            (⟨part⟩ : TSyntax `articlePhraseExport) then return n.getId == key
        return false
      let localInputs := words.filter fun word =>
        parts.any fun part => (part.raw.find? (declares word.name.getId)).isSome
      let queryCoverage := inlined.foldl (fun acc pair =>
        if covered.contains pair.1 then acc.insert pair.2 else acc) covered
      let used := fun (w : NamedModelWord) => covered.contains w.name.getId
      unless localInputs.any used do return none
      complete := complete && localInputs.all used
      queries := queries && isQuery phrase &&
        localInputs.all (fun w => !w.output || queryCoverage.contains w.name.getId) &&
        localInputs.any (fun w => !w.output && used w)
      queryInputs := queryCoverage.foldl (fun acc key => acc.insert key) queryInputs
      selected := selected.insert id.getId
      seen := covered.foldl (fun acc key => acc.insert key) seen
      count := count + 1
    let summary := count > 1 && complete && words.all (fun w => seen.contains w.name.getId)
    let querySet := queries && count > 0 && phrases.size == count &&
      words.all (fun w => !w.output || queryInputs.contains w.name.getId)
    -- A previous clause can publish a node only after sentence models
    -- have been built. Do not move a query ahead of its actual dependencies.
    if querySet && !summary && !deferred.isEmpty then
      for input in words ++ phrases do
        if seen.contains input.name.getId && deferred.any (fun earlier =>
            readsSentenceNode earlier input.value.raw || readsSentenceNode earlier input.type.raw) then
          return none
    unless summary || querySet do return none
  let mut inputs : NameSet := {}
  -- A direct predicate's standalone norm kind needs no case evidence.
  -- Select it only in the chain owning the unique evidence evaluator.
  -- Keep the evaluator itself on the tree, with all its normal inputs.
  if let [answer] := selected.toList then
    if let #[chain] := chains.filter (·.contains answer) then
      let direct := phrases.filter fun p => chain.contains p.name.getId
      let mut kinds := #[]
      let mut evidence := false
      for p in direct do
        if p.type.raw.isIdent then
          if let [(`CnLaw.NKind, [])] ← Macro.resolveGlobalName p.type.raw.getId then
            kinds := kinds.push p
        if p.name.getId == answer && isQuery p then
          let t := if p.type.raw.isOfKind ``Lean.Parser.Term.paren then p.type.raw[1] else p.type.raw
          if let `($arg:ident → $_) := (⟨t⟩ : TSyntax `term) then
            if let [(`CnLaw.Organization.FactStatus, [])] ← Macro.resolveGlobalName arg.getId then
              evidence := true
      if let #[kind] := kinds then
        let localKind := { kind with bound := kind.name }
        if evidence &&
            words.all (! ·.output) && !phrases.any (fun p =>
            readsSentenceNode kind p.value.raw || readsSentenceNode localKind p.value.raw) then
          selected := ({} : NameSet).insert kind.name.getId
          seen := selected
  -- Reuse the same input classification as explicit phrase dependencies.
  -- A computed threshold remains queryable on its node. Only its enclosing
  -- rule belongs to the sentence result when the rule consumes it.
  for key in operations.toList do
    if seen.contains key && !selected.contains key then inputs := inputs.insert key
  for phrase in phrases do
    let key := phrase.name.getId
    if !selected.contains key && seen.contains key then inputs := inputs.insert key
  let promoted ← promoteResults selected tree
  return some (promoted, inputs, checks)

private def compileSentenceModel (mapping reading : TSyntax `ident) (words : Array NamedModelWord)
    (termScope : Option (TSyntax `term)) (inputs : NameSet)
    (initial : Array (TSyntax `command)) :
    MacroM (TSyntax `term × TSyntax `ident × TSyntax `ident × NameSet × Array NamedModelWord × NameSet ×
      Array (TSyntax `command)) := do
  let explicit := words.filter fun node =>
    node.output && (!inputs.contains node.name.getId || node.field.isSome)
  -- Without an interface choice, infer only a unique final result. The same
  -- dependency walk used for scheduling must account for every other node.
  let outputs ← if explicit.isEmpty then do
    let candidates := finalWords words
    if candidates.isEmpty then
      -- A cycle leaves no final result. Report the offending edge first.
      discard <| scheduleModelNodes words words
    let #[node] := candidates | Macro.throwErrorAt mapping "the sentence needs a unique result or a model on the owning phrase"
    let (seen, _) ← scheduleModelNode words node {} {} #[]
    unless words.all (fun word => seen.contains word.name.getId) do
      Macro.throwErrorAt mapping "disconnected sentence model dependencies"
    pure #[{ node with output := true }]
  else pure explicit
  let model := mkIdentFrom mapping (mapping.getId.str "model")
  let shape := mkIdentFrom mapping (model.getId.str "Shape")
  let timeParam := mkIdentFrom mapping `Instant
  -- A prerequisite still participates in scheduling and term resolution.
  -- These operations do not require returning it as a separate result.
  let indexed := outputs.any temporalRoot
  let mut commands := initial
  let mut fields : Array Syntax := #[]
  let mut values : Array (TSyntax `term) := #[]
  -- Preserve lexical scope for unqualified local names. Qualified forward
  -- references still go through the same dependency scheduler.
  let requested := words.filter fun w =>
    inputs.contains w.name.getId || w.field.isSome || outputs.any (·.name.getId == w.name.getId)
  let (resultNodes, order) ← scheduleModelNodes words requested
  -- Term exports must be available to later clauses. Compiling them early
  -- does not make them part of this sentence's result dependency graph.
  let (boundWords, termOnly) ← scheduleModelNodes words (words.filter (·.exportedTerm.isSome)) resultNodes
  for node in order ++ termOnly do
    let (bound, nodeType, nodeValue) := (node.bound, node.type, node.value)
    let description := Syntax.mkStrLit (if node.output then
      "AI: typed value of the named syntax node"
      else "AI: typed source node referenced by a later root field")
    commands := commands.push (← `(@[formalized_node_payload, legal_auxiliary $description:str]
      def $bound : $nodeType := $nodeValue))
    -- The next dependent may be a typed use_term within this very sentence.
    if let some scope := termScope then
      if let some exported := node.exportedTerm then
        commands := commands.push (← exportedWordDeclaration words mapping.getId node exported scope)
  for node in outputs do
    let (slot, bound) := (node.name, node.bound)
    let (fieldType, fieldValue) ← if temporalRoot node then
      pure (← `(composedFieldAt $bound $timeParam), ← `($bound $timeParam))
      else pure (← `(type_of% $bound), ← `($bound))
    let one ← `(structure $shape where $(slot):ident : $fieldType)
    let some binder := findGeneratedModelField one.raw |
      Macro.throwErrorAt slot "internal error locating generated model field"
    fields := fields.push binder
    values := values.push fieldValue
  let template ← if indexed then
    `(@[legal_auxiliary "AI: fields generated from the typed syntax nodes"]
      structure $shape ($timeParam:ident : Type) where modelFieldPlaceholder : Unit)
    else `(@[legal_auxiliary "AI: fields generated from the typed syntax nodes"]
      structure $shape where modelFieldPlaceholder : Unit)
  commands := commands.push ⟨replaceGeneratedModelFields fields template.raw⟩
  let ctor := mkIdentFrom model (shape.getId.str "mk")
  let result ← if indexed then do
    commands := commands.push (← `(@[legal_model] def $model ($timeParam:ident : Type) :
      LegalModel ($shape $timeParam) := ⟨$reading, $ctor $values*⟩))
    `($model CnLaw.TemporalValidity.Day)
  else do
    commands := commands.push (← `(@[legal_model] def $model : LegalModel $shape :=
      ⟨$reading, $ctor $values*⟩))
    `($model)
  -- A family indexed by Instant is not its value at a single instant.
  let projections := outputs.foldl (fun acc n =>
    if temporalRoot n then acc else acc.insert n.bound.getId) ({} : NameSet)
  return (result, model, shape, boundWords, termOnly, projections, commands)

/-- Collect explicit sentence field reads before expanding any sentence.
    Keep the full target name even when a later projection selects a subfield. -/
private partial def articleReads (seen : NameSet) (stx : Syntax) (inValue := false)
    (locals : NameSet := {}) (direct := false) (includeLocal := false) : NameSet := Id.run do
  if stx.isIdent then
    let mut id := stx.getId
    if locals.contains id.getRoot then return seen
    if includeLocal && inValue && id.isAtomic then return seen.insert id
    if direct && id == (id.getRoot.str "model").str "Shape" then return seen.insert id
    while !id.isAnonymous do
      if let .str (.str (.str _ "model") "expected") _ := id then
        return seen.insert id
      if inValue then
        if let .str (.str .anonymous _) _ := id then return seen.insert id
      id := id.getPrefix
    return seen
  if let some (id, body) := localScope? stx then
    return stx.getArgs.foldl (fun acc arg =>
      articleReads acc arg inValue (if arg == body then locals.insert id else locals) direct includeLocal) seen
  -- Only a declared sentence field RHS can request a phrase result. Display metadata
  -- and sibling text must not change the sentence's public shape.
  if stx.isOfKind `CnLaw.Syntax.articleNodeModel then
    if let `(model $[$role:generatedModelOutput]? $_:ident $[: $_:term]? := $value:term
          $[at_slot $_:term]? $[, $_:term]? => $_:term) := (⟨stx⟩ : TSyntax `term) then
      return stx.getArgs.foldl (fun acc arg => articleReads acc arg ((direct || role.isSome) && arg == value.raw) locals direct includeLocal) seen
  return stx.getArgs.foldl (fun acc arg => articleReads acc arg inValue locals direct includeLocal) seen

/-- A projection receives the sentence Shape even when its fields are read
through a local binder. Count only selectors of this sentence's binding. -/
private def shapeSelectors (mapping : Name) (item : Syntax) : MacroM NameSet := do
  let mut fields : NameSet := {}
  for part in item.topDown do
    if let `(model $[$_:generatedModelOutput]? $_:ident $[: $_:term]? := $_:term =>
        { $review:structInstField,* }) := (⟨part⟩ : TSyntax `term) then
      for field in review.getElems do
        let `(Lean.Parser.Term.structInstField| $key:ident := .classification $a:term $b:term) :=
          field | continue
        unless key.getId == `value do continue
        for sel in #[a, b] do
          unless sel.raw.isOfKind ``Lean.Parser.Term.paren do continue
          let v := sel.raw[1]
          if v.isOfKind ``Lean.Parser.Term.proj && v[0].isOfKind ``Lean.Parser.Term.cdot &&
              v[2].isIdent then
            fields := fields.insert v[2].getId
    unless part.isOfKind ``Lean.Parser.Term.app && part[0].isIdent do continue
    let args := part[1].getArgs
    unless args.size >= 3 && args[0]!.isIdent && args[0]!.getId == mapping.str "subjectBinding" do continue
    let [(head, [])] ← Macro.resolveGlobalName part[0].getId | continue
    let some idx := (match head with
      | `CnLaw.Syntax.NodeProjection.field => some 3
      | `CnLaw.Syntax.NodeProjection.fixedModifierWord => some 2
      | _ => none) | continue
    let some arg := args[idx]? | continue
    let sel := if arg.isOfKind ``Lean.Parser.Term.paren then arg[1] else arg
    unless sel.isOfKind ``Lean.Parser.Term.«fun» do continue
    let some (binder, body) := localScope? sel | continue
    for n in (articleReads {} body true).toList do
      if n.getPrefix == binder then fields := fields.insert (Name.mkSimple n.getString!)
  return fields

/-- A coordination can supply an ordered group of independently named results.
Keep the actual members: either an enclosing model reads every member result,
or each verb–object branch reads its own verbal heads. Never include modifiers
or descend into the object looking for additional actions. -/
private def coordinatedResults (mapping : Name) (item : Syntax) :
    MacroM (NameSet × Array (TSyntax `command)) := do
  unless (item.find? fun t => t.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
      directConjunct ⟨t⟩).isSome do return ({}, #[])
  let mut readers : Array (Ident × NameSet) := #[]
  for part in item.topDown do
    if let `(model $id:ident $[: $_:term]? := $value:term => $_:term) :=
        (⟨part⟩ : TSyntax `term) then
      readers := readers.push (id, articleReads {} value.raw true (includeLocal := true))
  let readBy := fun (id : Ident) (names : NameSet) =>
    names.contains (mapping ++ id.getId) || names.contains id.getId
  let qualify := fun (id : Ident) => mkIdentFrom id (mapping ++ id.getId)
  let mut candidates := #[]
  for group in item.topDown do
    unless group.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
    let `(articleIndentedLine| | $pos:ident $parts:articleIndentedLine* $[, $_:term]?) :=
      (⟨group⟩ : TSyntax `articleIndentedLine) | continue
    let members := parts.filter fun p => !coordinationSeparator p
    unless members.size > 1 && !directConjunct members[0]! && (members.extract 1).all directConjunct &&
        !containsVersionedNode group do continue
    let mut results := #[]
    let mut edges := #[]
    for member in members do
      let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $_:articlePhraseExport* $_:articleIndentedLine* , $review:term) := member | break
      unless tag.getId == pos.getId && marks.all (·.getId == `conj) do break
      let some result ← memberRoot? review false | break
      if pos.getId == `VERB then
        let some (head, object) := localPair? `VERB member | break
        unless object.raw[1].getId == `NOUN do break
        let mut verbs := #[head]
        unless localWord `VERB head do
          let `(articleIndentedLine| | $v:ident $children:articleIndentedLine*) := head | break
          unless v.getId == `VERB do break
          verbs := children.filter fun c => !coordinationSeparator c
        unless !verbs.isEmpty && localWord `VERB verbs[0]! &&
            (verbs.extract 1).all (fun c => localWord `VERB c (some `conj)) do break
        -- A verb can carry a modality or an entire rule. Only action
        -- identifiers belong to this projection, never those other values.
        let mut keys := #[]
        for verb in verbs do
          let `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? => $rhs:term) := verb | break
          let `(model $key:ident : $ty:term := $_:term => $_:term) := rhs | break
          unless ty.raw.isIdent do break
          let [(`CnLaw.Objects.ObjectId, [])] ← Macro.resolveGlobalName ty.raw.getId | break
          keys := keys.push key
        unless keys.size == verbs.size do break
        let some (_, body) := readers.find? (·.1.getId == result.getId) | break
        unless keys.all (fun k => readBy k body) do break
        edges := edges ++ keys.map (fun k => (result, k))
      results := results.push result
    unless results.size == members.size do continue
    if pos.getId == `NOUN then
      for (consumer, body) in readers do
        if results.all (fun k => readBy k body) then
          edges := edges ++ results.map (fun k => (consumer, k))
    unless edges.isEmpty do candidates := candidates.push edges
  let #[edges] := candidates | return ({}, #[])
  let mut selected : NameSet := {}
  let mut checks := #[]
  for (consumer, key) in edges do
    selected := selected.insert key.getId
    checks := checks.push (← verifyModelRead (qualify consumer) (qualify key)
      "the coordinated result is not read by its enclosing model")
  return (selected, checks)

/- Inspect complete elaborated domains, so an abbreviation or extra
parentheses cannot turn a binary observation into a unary one. -/
open Lean.Meta in
private def queryDomain? (type : Expr) : MetaM (Option QueryDomain) := withReducible do
  forallTelescopeReducing type fun args result => do
    if args.isEmpty || result.hasFVar then return none
    let mut domain : QueryDomain := { result := ← whnf result }
    for arg in args do
      let t ← whnf (← inferType arg)
      -- One product input, at least two components of the result type.
      -- Stop at the result itself, which may also be a product.
      if args.size == 1 then
        let mut tail := t
        while tail.isAppOfArity ``Prod 2 do
          unless ← isDefEq tail.appFn!.appArg! result do break
          tail ← whnf tail.appArg!
          if ← isDefEq tail result then
            domain := { domain with reduction := true }
            break
      if t.isConstOf `CnLaw.Objects.ObjectId then
        domain := { domain with objects := domain.objects + 1 }
      unless t.isForall do continue
      let arity ← forallTelescopeReducing t fun params output => do
        unless (← whnf output).isConstOf `CnLaw.Organization.FactStatus do return 0
        for param in params do
          unless (← whnf (← inferType param)).isConstOf `CnLaw.Objects.ObjectId do return 0
        return params.size
      if arity == 1 then domain := { domain with unary := true }
      if arity > 1 then domain := { domain with relational := true }
    return some domain

open Lean.Elab Lean.Elab.Term Lean.Meta in
private def ruleBindings (item : Syntax)
    (previous : NameMap (AbstractMVarsResult × Syntax)) :
    TermElabM (NameSet × NameSet × NameMap QueryDomain × NameMap (AbstractMVarsResult × Syntax)) := do
  let mut functions : NameSet := {}
  let mut domains : NameMap QueryDomain := {}
  let mapping := item[2].getId
  let mut collections : NameSet := {}
  let localWords := selectedWords item
  for part in item.topDown do
    if let `(articlePhraseExport| as $id:ident $[: $_:term]?) :=
        (⟨part⟩ : TSyntax `articlePhraseExport) then
      collections := collections.insert (mapping ++ id.getId)
  let mut rules : NameSet := {}
  for part in item.topDown do
    unless part.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
    let `(articleIndentedLine| | $_:ident $[. $marks:ident]* $specs:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := (⟨part⟩ : TSyntax `articleIndentedLine) | continue
    if let some (role, _, focus) ← liftMacroM (clauseEndpoints children) then
      if role.getId == `Clause.Linking.conditional then
        for id in phraseModels children[focus]!.raw do
          rules := rules.insert (mapping ++ id.getId)
    unless marks.any (fun m => [`all, `any].contains m.getId) do continue
    for spec in specs do
      if let `(articlePhraseExport| model $id:ident := $_:term) := spec then
        rules := rules.insert (mapping ++ id.getId)
  -- A known result head may still contain unsolved parameters (e.g. a
  -- collection element). Abstract them before leaving this elaboration
  -- context. Each dependent declaration gets fresh parameters.
  -- The continuation bounds the unqualified name to its actual model chain.
  -- Reuse earlier sentences' inferred types only at qualified references.
  -- Their local aliases and unresolved metavariables cannot enter this scope.
  let mut known := previous
  for part in item.topDown do
    unless part.isOfKind `CnLaw.Syntax.articleNodeModel do continue
    let `(model $[$_:generatedModelOutput]? $name:ident $[: $ty:term]? := $value:term => $rest:term) :=
      (⟨part⟩ : TSyntax `term) | continue
    let key := mapping ++ name.getId
    -- Look only at the resulting type. Local declarations are scheduled
    -- later; a provisional argument must never decide the result head.
    let term := ty.getD value
    let reads := articleReads {} term.raw true {} false true
    let mut deps := reads.toList.filter fun n => n.getPrefix == mapping || previous.contains n
    for short in (reads.toList.map Name.getRoot).eraseDups do
      if short == mapping then continue
      if localWords.contains short ||
          (known.get? (mapping ++ short)).any (fun t => (t.2.find? (· == part)).isSome) then
        deps := short :: deps
    let types := known
    let rec infer : List Name → TermElabM (Bool × Bool × Option AbstractMVarsResult)
      | [] => do
        let t ← if ty.isSome then elabType term else inferType (← elabTerm term none)
        let t ← instantiateMVars t
        let head ← withReducible (whnf t)
        let rule := head.isAppOf `CnLaw.RulePair.Rule
        if t.hasFVar || t.hasLooseBVars || head.isMVar then return (rule, head.isForall, none)
        let closed ← abstractMVars t
        return (rule, head.isForall, if closed.expr.hasFVar || closed.expr.hasMVar then none else some closed)
      | n :: ns => do
        let full := if n.isAtomic then mapping ++ n else n
        let domain ← if let some (t, _) := types.get? full then do
            let (_, _, ty) ← openAbstractMVarsResult t
            pure ty
          else if collections.contains full then do
            let u ← mkFreshLevelMVar
            let element ← mkFreshExprMVar (mkSort (.succ u))
            pure (mkApp (mkConst ``List [u]) element)
          else mkFreshTypeMVar
        withLocalDeclD n domain fun _ => infer ns
    let some (isRule, isFunction, type?) ← withoutModifyingState (observing? (withoutErrToSorry (infer deps))) | continue
    -- A function head can already be known while a collection element
    -- is unresolved. Only a closed type can supply an evidence domain.
    if isFunction then functions := functions.insert key
    if let some t := type? then
      known := known.insert key (t, rest.raw)
      if ty.isSome && t.numMVars == 0 && t.paramNames.isEmpty then
        if let some d ← queryDomain? t.expr then domains := domains.insert key d
    -- A result consuming the completed tree cannot also be a prerequisite
    -- for building that tree. Schedule it with the downstream queries.
    if isRule && !(articleReads {} value.raw true {} false true).contains (mapping.str "syntax") then
      rules := rules.insert key
  return (rules, functions, domains, known)

/-- Infer a rule's direct evidence query only when the typed consumer
    is unique. A query on the completed tree must remain downstream. -/
private def inferEvidenceQueries (rules : NameSet) (domains : NameMap QueryDomain) (item : Syntax) : MacroM (Syntax × Array (TSyntax `command)) := do
  let mapping := item[2].getId
  let exportedInputs := articleReads {} item
  let mut scopes : NameMap Syntax := {}
  let mut users : NameMap NameSet := {}
  let mut evaluators : Array (NamedModelWord × Bool × Nat × Expr) := #[]
  let mut queries : NameSet := {}
  let mut operators : NameMap Ident := {}
  for part in item.topDown do
    unless part.isOfKind `CnLaw.Syntax.articleNodeModel do continue
    -- A named binary fold can be supplied directly by the kernel.
    -- Restrict it to the immediately enclosing model chain.
    if let `(model $op:ident := $fn:ident => model $consumer:ident : $_:term := $_:term => $_:term) :=
        (⟨part⟩ : TSyntax `term) then
      if let [(decl, [])] ← Macro.resolveGlobalName fn.getId then
        if decl == `CnLaw.Organization.FactStatus.and || decl == `CnLaw.Organization.FactStatus.or then
          operators := operators.insert (mapping ++ consumer.getId) op
    let `(model $[$role:generatedModelOutput]? $name:ident $[: $ty:term]? := $value:term => $rest:term) :=
      (⟨part⟩ : TSyntax `term) | continue
    let key := mapping ++ name.getId
    if rules.contains key && (rest.raw.isIdent || rest.raw.isOfKind `CnLaw.Syntax.articleNodeModel) then
      scopes := scopes.insert key rest.raw
    let some ty := ty | continue
    let some ⟨evidence, relational, objects, grouped, cursor⟩ := domains.get? key | continue
    let reads := articleReads {} value.raw true
    if reads.contains (mapping.str "syntax") then continue
    if role.isNone && (relational || reads.toList.any (·.getPrefix == mapping) || grouped) then
      evaluators := evaluators.push (⟨name, mkIdentFrom name key, ty, value,
          false, none, none, none, none⟩, relational, objects, cursor)
    unless evidence do continue
    for ref in reads.toList do
      users := users.insert ref ((users.getD ref {}).insert key)
    if role.isNone then queries := queries.insert key
  let mut selected : NameSet := {}
  let mut checks := #[]
  -- A query taking multi-object evidence may refine a simpler decision.
  -- Keep the unique decision it evaluates, never choose by field order.
  let mut pairs : Array (Ident × Ident) := #[]
  let mut actionQueries : NameSet := {}
  for (q, relational, _, result) in evaluators do
    unless relational do continue
    unless result.isAppOfArity ``List 1 do continue
    let entry := result.appArg!
    unless entry.isAppOfArity ``Prod 2 &&
        entry.appFn!.appArg!.isConstOf `CnLaw.Objects.ObjectId &&
        entry.appArg!.isConstOf `CnLaw.Organization.FactStatus do continue
    actionQueries := actionQueries.insert q.bound.getId
    if let some op := operators.get? q.bound.getId then
      let bound := mkIdentFrom op (mapping ++ op.getId)
      if (articleReads {} q.value.raw true).contains bound.getId then
        pairs := pairs.push (bound, q.bound)
  for (p, detailed, inputs, base) in evaluators do
    if detailed then continue
    for (q, richer, supplied, result) in evaluators do
      if richer && (readsSentenceNode p q.value.raw ||
          readsSentenceNode { p with bound := p.name } q.value.raw) then
        -- A refinement either keeps the decision type, or maps evidence
        -- over a list of results. An arbitrary helper is not an output.
        let object := mkConst `CnLaw.Objects.ObjectId
        let status := mkConst `CnLaw.Organization.FactStatus
        let pair := fun a b => mkApp2 (mkConst ``Prod [.zero, .zero]) a b
        let list := fun a => mkApp (mkConst ``List [.zero]) a
        let enriches := base == list (pair object object) &&
          result == list (pair object (pair object status))
        -- Refining just a callback on the same arguments may expose
        -- an intermediate step of a longer chain. Require a new object
        -- argument or a decision unpacking a tuple of facts.
        let grouped := (domains.get? p.bound.getId).any (·.reduction)
        -- A single applicability decision can govern multiple actions.
        -- The richer query must actually read that decision.
        let perAction := actionQueries.contains q.bound.getId
        let decision := base == status || (base.isAppOfArity ``Prod 2 && base.appFn!.appArg! == status)
        let same := decision && base == result && (supplied > inputs || grouped)
        if same || enriches || (grouped && perAction) then pairs := pairs.push (p.bound, q.bound)
  if let #[(source, consumer)] := pairs then
    selected := selected.insert source.getId
    checks := checks.push (← verifyModelRead consumer source "inferred sentence result is not read by its query")
  for rule in rules.toList do
    let [q] := (users.getD rule {}).toList | continue
    if exportedInputs.contains q || !queries.contains q then continue
    unless (rules.toList.filter fun r => (users.getD r {}).contains q).length == 1 do continue
    if let some scope := scopes.get? rule then
      unless (scope.find? fun x => x.isOfKind `CnLaw.Syntax.articleNodeModel &&
          mapping ++ x[2].getId == q).isSome do continue
    selected := selected.insert q
    let source := mkIdent rule
    let target := mkIdent q
    -- Verify the elaborated receiver, including local let aliases. A rule
    -- read elsewhere in the same body is not evidence for this call.
    checks := checks.push (← `(run_cmd do
      let info ← Lean.getConstInfo ``$target
      let some body := info.value? | throwError "missing rule query"
      let env ← Lean.getEnv
      let expr ← Lean.Elab.Command.liftTermElabM do
        let expanded ← Lean.Meta.deltaExpand (← Lean.Meta.zetaReduce body) fun n =>
          n != ``$source && match env.find? n with
          | some (.defnInfo d) => d.hints.isAbbrev
          | _ => false
        Lean.Meta.zetaReduce expanded
      unless (expr.find? fun e => e.isAppOf $(quote `CnLaw.RulePair.Rule.activeStatus) &&
          e.getAppArgs[2]?.any (fun arg => arg.isConstOf ``$source)).isSome do
        throwError "inferred evidence query does not evaluate its source rule"))
  let (members, memberChecks) ← coordinatedResults mapping item
  for member in members.toList do selected := selected.insert (mapping ++ member)
  checks := checks ++ memberChecks
  if selected.isEmpty then return (item, #[])
  let names := selected.foldl (fun acc key => acc.insert (Name.mkSimple key.getString!)) ({} : NameSet)
  let result ← promoteResults names item
  return (result, checks)

/-- Follow named dependencies once, independently of which projections
    will be placed in the sentence constructor. -/
private def dependencyClosure (deps : NameMap NameSet) (seeds : NameSet) : NameSet := Id.run do
  let mut visited := seeds
  let mut pending := seeds.toList
  while let key :: rest := pending do
    pending := rest
    for child in (deps.getD key {}).toList do
      unless visited.contains child do
        visited := visited.insert child
        pending := child :: pending
  return visited

/-- A rule composed from local models can coexist with independent
    sentence fields. Follow the inputs of selected results transitively:
    a helper used by a public query does not become a second result. -/
private def sentenceRuleResults (rules : NameSet) (item : Syntax) : MacroM (Syntax × NameMap NameSet) := do
  let mapping := item[2].getId
  let mut candidates : NameSet := {}
  let mut dependencies : NameMap NameSet := {}
  let mut inputs : NameSet := {}
  for part in item.topDown do
    unless part.isOfKind `CnLaw.Syntax.articleNodeModel do continue
    let `(model $[$role:generatedModelOutput]? $name:ident $[: $ty:term]? := $value:term => $_:term) :=
      (⟨part⟩ : TSyntax `term) | continue
    let key := mapping ++ name.getId
    let reads := articleReads {} value.raw true
    dependencies := dependencies.insert key reads
    if role.isNone then
      unless rules.contains key do continue
      candidates := candidates.insert key
    inputs := reads.foldl (fun acc id => acc.insert id) inputs
  if candidates.isEmpty then return (item, dependencies)
  let used := dependencyClosure dependencies inputs
  let result ← item.rewriteBottomUpM fun part => do
    let `(model $name:ident $[: $ty:term]? := $value:term => $rest:term) :=
      (⟨part⟩ : TSyntax `term) | return part
    let key := mapping ++ name.getId
    unless candidates.contains key && !used.contains key do return part
    let some refs := dependencies.find? key | return part
    unless refs.toList.any dependencies.contains do return part
    return (← `(model $[$generatedOutput:generatedModelOutput]? $name:ident $[: $ty:term]? := $value => $rest)).raw
  return (result, dependencies)

/-- A declared field needs its phrase inputs before sentence construction.
Reads from downstream queries must not promote private computations
(particularly those that depend on the completed syntax tree). -/
private def inferPhraseFields (mapping : Name) (reads composed rules : NameSet) (stx : Syntax) :
    StateT NameSet MacroM Syntax := do
  if let `(articlePhraseExport| model $id:ident) := (⟨stx⟩ : TSyntax `articlePhraseExport) then
    return (← `(articlePhraseExport| model $id:ident := PhraseComposition.apply)).raw
  if let `(articlePhraseExport| model $id:ident := $_:term) :=
      (⟨stx⟩ : TSyntax `articlePhraseExport) then
    -- A direct named input to a public query stays on its source
    -- constituent. Only an actual projection needs another result field.
    if !composed.contains (mapping ++ id.getId) &&
        (rules.contains (mapping ++ id.getId) || (operationInput? ⟨stx⟩).isSome) &&
        reads.contains (mapping ++ id.getId) &&
        !reads.contains ((mapping.str "model").str "expected" ++ id.getId) then
      modify fun names => names.insert id.getId
    return stx
  let `(Lean.Parser.Term.structInstField| $key:ident := fun $node:ident => $chain:term) :=
    (⟨stx⟩ : TSyntax ``Lean.Parser.Term.structInstField) | return stx
  unless key.getId == `formalization do return stx
  -- A term export may enclose the chain. Keep its scope and proof terms
  -- intact and visit only named results rendered by this phrase.
  let body ← chain.raw.rewriteBottomUpM fun part => do
    let `(model $id:ident $[: $ty:term]? := $value:term => $rest:term) :=
      (⟨part⟩ : TSyntax `term) | return part
    unless reads.contains (mapping ++ id.getId) do return part
    unless rest.raw.isOfKind `CnLaw.Syntax.articleNodeModel ||
        (rest.raw.isIdent && rest.raw.getId == node.getId) do return part
    unless reads.contains ((mapping.str "model").str "expected" ++ id.getId) do
      modify fun names => names.insert id.getId
      return part
    return (← `(model $[$generatedOutput:generatedModelOutput]? $id:ident $[: $ty:term]? := $value => $rest)).raw
  if body == chain.raw then return stx
  return (← `(Lean.Parser.Term.structInstField| $key:ident := fun $node:ident => $(⟨body⟩):term)).raw

/-- Record only referenced phrase fields on the original constituent.
Use the same named declarations and occurrence lookup as leaf references. -/
private def citePhraseFields (mapping : Name) (wanted : Name → Bool) (stx : Syntax) :
    StateT (Array (TSyntax `ident)) MacroM Syntax := do
  let `(($body:term) $part:term) := (⟨stx⟩ : TSyntax `term) | return stx
  let `(fun $node:ident => $chain:term) := body | return stx
  let mut current := chain
  let mut names := #[]
  repeat
    let `(model $[$_role:generatedModelOutput]? $id:ident $[: $_:term]? := $_:term => $rest:term) := current | break
    if wanted (mapping ++ id.getId) then names := names.push id
    current := rest
  unless !names.isEmpty && current.raw.isIdent && current.raw.getId == node.getId do return stx
  modify (· ++ names)
  let marked ← markPhraseFields mapping names part
  return (← `(($body) $marked)).raw

-- Internal to citation generation. Inspect the structure that Lean actually
-- declared so that a node can be cited independently of sentence field selection.
open Elab Term in
elab "clause_node_projection% " node:ident field:ident : term <= expectedType => do
  let name ← realizeGlobalConstNoOverloadWithInfo node
  let selector := (name.getPrefix.str "model").str "Shape" |>.str name.getString!
  let projection := (← getEnv).getProjectionFnInfo? selector
  let value ← if projection.any (·.numParams == 0) then
    `(CnLaw.LegalModel.ClauseField.mk ``$field $(mkIdentFrom node selector))
  else
    `(CnLaw.LegalModel.ClauseField.mk ``$node (fun _ => $node))
  elabTerm value expectedType

private def appendNodeCitations (mapping authored family : TSyntax `ident)
    (targets : TSyntax `term) (admit : Option (TSyntax `term)) (windows : Option (TSyntax `term))
    (base : TSyntax `term) (words : Array NamedModelWord) (phrases : Array (TSyntax `ident))
    (initial : Array (TSyntax `command)) : MacroM (Array (TSyntax `command)) := do
  let windowFor ← match windows with
    | some evidence => `(CnLaw.LegalModel.editionWindowFor? $family $evidence)
    | none => `(fun _ => none)
  let mut clauseCommands := initial
  let leaves ← words.filterMapM fun input => do
    let (some anchor, some field) := (input.anchor, input.field) | return none
    return some (input.name, ← `(some $anchor), field, input.exportedTerm)
  let others ← phrases.mapM fun (word : Ident) => do
    let id := mkIdentFrom word (mapping.getId ++ word.getId)
    return (word, ← `(none), id, (none : Option Ident))
  for (word, anchor, field, exportedTerm) in leaves ++ others do
    let reference := mkIdentFrom word (mapping.getId.str (word.getId.getString! ++ "Ref"))
    let node := mkIdentFrom word (mapping.getId ++ word.getId)
    let identity ← match exportedTerm with
      | some name => do
        let exported := modelExportName (mkIdentFrom name (termExportName mapping.getId name.getId))
        `(($exported).term)
      | none => `((⟨``$node⟩ : Terminology.TermId))
    let args := admit.toArray
    clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: typed citation generated by the target node"]
      def $reference :=
        let projection : CnLaw.LegalModel.ClauseField (type_of% ($base).expected) (type_of% $node) :=
          clause_node_projection% $node $field
        have : projection.select ($base).expected = $node := rfl
        ClauseTree.bindField $authored $anchor projection $base $targets $identity $windowFor $args*))
  return clauseCommands

/-- Inspect the elaborated declaration, not the author's type spelling.
An existing legal time family keeps its Instant parameter. All ordinary
payloads use the same typed query descriptor directly. -/
private def sourceQueryHasInstant (declaration : Name) : Lean.Elab.Command.CommandElabM Bool := do
  let info ← Lean.getConstInfo declaration
  Lean.Elab.Command.liftTermElabM do
    let type ← Lean.Meta.whnf info.type
    let .forallE _ domain _ _ := type | return false
    return (← Lean.Meta.whnf domain) == Lean.mkSort (.succ .zero)

/-- This is a semantic classification of the elaborated function type,
not a test for an author spelling or name. -/
def sourceQueryConsumesTree (declaration : Name) : Lean.Elab.Command.CommandElabM Bool := do
  let info ← Lean.getConstInfo declaration
  Lean.Elab.Command.liftTermElabM do
    let actual ← Lean.Elab.Term.elabTerm (← `(ClauseTree CnLaw.LegalModel.ReviewTypeBinding)) none
    Lean.Meta.forallTelescopeReducing info.type fun arguments _ => do
      for argument in arguments do
        if ← Lean.Meta.isDefEq (← Lean.Meta.inferType argument) actual then return true
      return false

/-- The name and source occurrence are generated from the actual declared
payload. A time family is instantiated only by the query caller. -/
private def declareFixedSourceNodeQuery (queryName treeName readingName nodeName : Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  let query := mkIdent queryName
  let tree := mkIdent treeName
  let reading := mkIdent readingName
  let node := mkIdent nodeName
  if ← sourceQueryConsumesTree nodeName then
    Lean.Elab.Command.elabCommand (← `(attribute [manual_source_query] $node))
    return
  if ← sourceQueryHasInstant nodeName then
    Lean.Elab.Command.elabCommand (← `(@[legal_auxiliary "AI: generated time-indexed source-node query entry"]
      def $query (Instant : Type) := SourceQuery.forNode $tree $reading ``$node ($node Instant)))
  else
    Lean.Elab.Command.elabCommand (← `(@[legal_auxiliary "AI: generated source-node query entry"]
      def $query := SourceQuery.forNode $tree $reading ``$node $node))

private def declareFixedSourceNodeQueryAt (queryAtName selectedName nodeName : Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  if manualSourceQueryTag.hasTag (← getEnv) nodeName then return
  let queryName := nodeName.str "query"
  let queryAt := mkIdent queryAtName
  let selected := mkIdent selectedName
  let query := mkIdent queryName
  if ← sourceQueryHasInstant queryName then
    Lean.Elab.Command.elabCommand (← `(@[legal_auxiliary "AI: time-indexed source node in the selected printed edition"]
      def $queryAt := fun edition (Instant : Type) =>
        ($selected edition).bind (SourceQuery.fixedNodeIn? ($query Instant))))
  else
    Lean.Elab.Command.elabCommand (← `(@[legal_auxiliary "AI: typed source node in the selected printed edition"]
      def $queryAt := fun edition => ($selected edition).bind (SourceQuery.fixedNodeIn? $query)))

private def declareRetainedWordQueryAt (queryName selectedName nodeName : Name)
    (readerName slot : Option Name) : Lean.Elab.Command.CommandElabM Unit := do
  if ← sourceQueryConsumesTree nodeName then
    Lean.Elab.Command.elabCommand (← `(attribute [manual_source_query] $(mkIdent nodeName)))
    return
  let query := mkIdent queryName
  let selected := mkIdent selectedName
  let node := mkIdent nodeName
  let slot := quote slot
  let time ← sourceQueryHasInstant nodeName
  let body ← match readerName with
    | some readerName => do
      let reader := mkIdent readerName
      if time then
        `(fun edition (Instant : Type) => do
          let some sentence := $selected edition | none
          let some (some bound) := $reader sentence.tree | none
          SourceQuery.retainedNodeIn? sentence ``$node $slot (bound Instant))
      else
        `(fun edition => do
          let some sentence := $selected edition | none
          let some (some bound) := $reader sentence.tree | none
          SourceQuery.retainedNodeIn? sentence ``$node $slot bound)
    | none =>
      if time then
        `(fun edition (Instant : Type) => do
          let some sentence := $selected edition | none
          SourceQuery.retainedNodeIn? sentence ``$node none ($node Instant))
      else
        `(fun edition => do
          let some sentence := $selected edition | none
          SourceQuery.retainedNodeIn? sentence ``$node none $node)
  Lean.Elab.Command.elabCommand (← `(
    @[legal_auxiliary "AI: generated query of the selected retained word"]
    def $query := $body))

private def appendRetainedWordQueries (mapping : Ident) (words : Array NamedModelWord)
    (initial : Array (TSyntax `command)) : MacroM (Array (TSyntax `command)) := do
  let mut commands := initial
  let selected := mkIdentFrom mapping (mapping.getId.str "queryAt")
  for word in words do
    let node := word.bound
    let query := mkIdentFrom node (node.getId.str "queryAt")
    let (reader, slot) ← match word.anchor with
      | some anchor => do
        let reader := mkIdentFrom node (node.getId.appendAfter "AtNode")
        pure (← `(some ``$reader), ← `(some ($anchor).slot))
      | none => pure (← `(none), ← `(none))
    commands := commands.push (← `(run_cmd
      declareRetainedWordQueryAt $(quote query.getId) ``$selected ``$node $reader $slot))
  return commands

/-- All actual named payloads at a fixed source occurrence already
have generated Lean declarations. Their query descriptors do not promote
anything into a sentence field. -/
private def appendFixedSourceNodeQueries (mapping authored reading : Ident)
    (rules : NameSet) (words : Array NamedModelWord) (attached : Array Ident)
    (children : Array (TSyntax `articleIndentedLine)) (initial : Array (TSyntax `command)) :
    MacroM (NameSet × Array (TSyntax `command)) := do
  let mut queryNodes := rules
  let mut commands := initial
  for word in words do
    queryNodes := queryNodes.insert word.bound.getId
  for id in attached do
    queryNodes := queryNodes.insert (mapping.getId ++ id.getId)
  for child in children do
    for part in child.raw.topDown do
      unless part.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
      for id in phraseModels part do
        queryNodes := queryNodes.insert (mapping.getId ++ id.getId)
  for key in queryNodes.toList do
    let node := mkIdentFrom mapping key
    let query := mkIdentFrom mapping (key.str "query")
    commands := commands.push (← `(run_cmd
      declareFixedSourceNodeQuery $(quote query.getId) ``$authored ``$reading ``$node))
  return (queryNodes, commands)

/-- A query at a printed edition follows the compiler's existing fixed
sentence selection. Typed named rule declarations remain the same
nodes, not duplicated edition-specific author expressions. -/
private def appendFixedNodeQueries (mapping : Ident) (rules : NameSet)
    (initial : Array (TSyntax `command)) : MacroM (Array (TSyntax `command)) := do
  let mut commands := initial
  let selected := mkIdentFrom mapping (mapping.getId.str "queryAt")
  for key in rules.toList do
    let node := mkIdentFrom mapping key
    let queryAt := mkIdentFrom mapping (key.str "queryAt")
    commands := commands.push (← `(run_cmd
      declareFixedSourceNodeQueryAt $(quote queryAt.getId) ``$selected ``$node))
  return commands

private def appendRetainedBinding (mapping authored history adapter : TSyntax `ident)
    (initial : Array (TSyntax `command)) : MacroM (Array (TSyntax `command) × TSyntax `term) := do
  let mut clauseCommands := initial
  let cached := mkIdentFrom mapping (mapping.getId.str "preparedLayout")
  clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: reuse the verified text layout across retained editions"]
    private def $cached :=
      (ClauseTree.layout $authored).prepareForReview (($mapping).components.map CnLaw.LegalModel.SourceComponent.text)))
  let key := quote mapping.getId
  let checked := mkIdentFrom mapping (mapping.getId.str "retainedBinding")
  clauseCommands := clauseCommands.push (← `(
    def $checked := fun edition =>
      ArticleSentence.atEdition? $key $history $mapping (ClauseTree.layout $authored) $adapter edition
        (fun _ => []) (fun source => ClauseTree.references source $authored)
        (ClauseTree.editionSubreadings $authored) (some $cached)))
  let queryAt := mkIdentFrom mapping (mapping.getId.str "queryAt")
  clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: edition-specific query from the selected model"]
    def $queryAt := fun edition =>
      (($history).ruleAt? edition).map (SourceQuery.forModel $authored ``$history)))
  let view ← `(fun edition => ($checked edition).map RetainedSentenceBinding.view)
  return (clauseCommands, view)

private def appendDeclaredSentence (mapping authored family : Ident)
    (editions addressAt base : (TSyntax `term)) (windows : Option (TSyntax `term)) (hasTerms : Bool)
    (words : Array NamedModelWord) (citedPhrases : Array Ident) (initial : Array (TSyntax `command)) :
    MacroM (Array (TSyntax `command) × Ident × Ident) := do
  let mut clauseCommands := initial
  let key := quote mapping.getId
  let fixed := mkIdentFrom mapping (mapping.getId.str "retainedSyntax")
  let checked := mkIdentFrom mapping (mapping.getId.str "retainedBinding")
  let view := mkIdentFrom mapping (mapping.getId.str "retainedView")
  let modelAt := mkIdentFrom mapping (mapping.getId.str "modelAt")
  clauseCommands := clauseCommands.push (← `(
    @[legal_auxiliary "AI: the same sentence tree at every printed location"]
    def $fixed := RetainedNode.fixedFor $family $authored))
  let source := mkIdentFrom mapping (mapping.getId.str "retainedSource")
  clauseCommands := clauseCommands.push (← `(
    def $source := RetainedSource.fromDeclaredTree $family $addressAt $fixed {
      conclusion := ($base).reading.conclusion
      scopeNote := ($base).reading.scopeNote
      methods := ($base).reading.methods
      evaluate := fun _ _ => some ($base).expected }))
  clauseCommands := clauseCommands.push (← `(
    def $checked := ArticleSentence.declaredViewBinding? $key $family $editions $source $fixed))
  clauseCommands := clauseCommands.push (← `(
    def $modelAt := RetainedSource.declaredModelAt? $family $editions $source $fixed))
  let queryAt := mkIdentFrom mapping (mapping.getId.str "queryAt")
  clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: generated query at the exact printed edition"]
    def $queryAt := RetainedSource.declaredQueryAt? ``$modelAt $family $editions $source $fixed))
  clauseCommands := clauseCommands.push (← `(
    @[legal_auxiliary "AI: edition review projected from the exact printed source"]
    def $view := fun edition => ($checked edition).map RetainedSentenceBinding.view))
  if hasTerms then
    let evidence ← match windows with | some known => pure known | none => `([])
    let name := mkIdentFrom mapping (mapping.getId.str "termEntries")
    clauseCommands := clauseCommands.push (← `(
      @[terminology_projection, legal_auxiliary "AI: exact edition-specific terminology occurrences"]
      def $name := (($editions).flatMap (ArticleSentence.retainedTermEntries $family $evidence $fixed $view)).map
        fun occurrence => { occurrence with printedProjection := some $(quote name.getId) }))
  -- Match the selected reading at its own printed address, including moves.
  let targets ← `(($editions).filterMap $modelAt)
  let admit ← `(fun target => ($editions).any fun e =>
    (($source).readingAt e).any fun reading => reading.source == target)
  clauseCommands ← appendNodeCitations mapping authored family targets (some admit)
    windows base words citedPhrases clauseCommands
  return (clauseCommands, fixed, view)

/-- Name a written occurrence through the same lexical anchor used by typed
models. A leaf with no interpretation supplies its spelling. -/
private def nameWrittenLeaf (s : Syntax) : MacroM Syntax := do
  let `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? $[$window:articleNodeWindow]? as $id:ident) :=
    (⟨s⟩ : TSyntax `articleIndentedLine) | return s
  let word ← `(model $id:ident : String := $text => { explanation := "" })
  let line ← match window with
    | some window => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? $window:articleNodeWindow => $word)
    | none => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? => $word)
  return line.raw

private def prepareSentence (item : TSyntax `articleSentenceSpec) (ruleKeys originalReads : NameSet) (domains : NameMap QueryDomain) :
    MacroM (TSyntax `articleSentenceSpec × NameSet × NameMap NameSet × Array (TSyntax `command) × NameSet) := do
  let item : TSyntax `articleSentenceSpec := ⟨← item.raw.rewriteBottomUpM nameWrittenLeaf⟩
  let mut rules := ruleKeys.filter fun k => k.getPrefix == item.raw[2].getId
  -- A modal predicate with a subject is composed by the same mechanism
  -- as a grouped rule. Its elaborated declaration is checked below.
  let lines := item.raw.getArgs.back!.getArgs.map fun x => (⟨x⟩ : TSyntax `articleIndentedLine)
  if let some (_, predicate) := predicateArguments? lines then
    if let `(articleIndentedLine| | $_:ident model $id:ident := $_:term $_:articleIndentedLine* $[, $_:term]?) := predicate then
      rules := rules.insert (item.raw[2].getId ++ id.getId)
  let composedRules := rules
  for part in item.raw.topDown do
    if bindsCondition part then
      for id in phraseModels part do
        rules := rules.insert (item.raw[2].getId ++ id.getId)
  for (id, _) in (← subjectRequirements lines).toList do
    rules := rules.insert (item.raw[2].getId ++ id)
  let (queried, evidenceChecks) ← inferEvidenceQueries rules domains item.raw
  -- Validate the actual scheduled declaration, after all local inputs
  -- have concrete types. Inference must not publish a non-rule.
  let mut checks := evidenceChecks
  for rule in rules.toList do
    let id := mkIdent rule
    checks := checks.push (← `(run_cmd do
      let info ← Lean.getConstInfo ``$id
      let type ← Lean.Elab.Command.liftTermElabM do Lean.Meta.withReducible (Lean.Meta.whnf info.type)
      unless type.isAppOf $(quote `CnLaw.RulePair.Rule) do
        throwError "the compiled node is not a rule"))
  let selectors ← shapeSelectors item.raw[2].getId queried
  let selected ← if selectors.isEmpty then pure queried else promoteResults selectors queried
  let (results, deps) ← sentenceRuleResults rules selected
  let mapping := item.raw[2].getId
  let initial := if results == item.raw then originalReads else articleReads {} results
  let requested := dependencyClosure deps initial
  let (withDependencies, inputs) ← (results.rewriteBottomUpM
    (inferPhraseFields mapping requested composedRules rules)).run {}
  let authoredItem : TSyntax `articleSentenceSpec := ⟨withDependencies.rewriteBottomUp inferCollectedDependencies⟩
  return (authoredItem, inputs, deps, checks, rules)

/-- Emit source values before the tree and defer consumers of its realized nodes. -/
private def scheduleSourceTree (ns : Name) (mapping authored model shape : Ident)
    (words : Array NamedModelWord) (projectable : NameSet)
    (commands phraseCommands : Array (TSyntax `command)) (start : Nat) (tree : TSyntax `term) :
    MacroM (Array (TSyntax `command) × TSyntax `term × Nat × Array (TSyntax `command)) := do
  let mut commands := commands
  let mut authoredTree := tree
  -- A phrase query may consume the finished tree. Preserve declaration order
  -- from that query onward, leaving tree inputs ahead of the tree itself.
  -- The receiver of a dotted Lean projection is the same dependency
  -- as the explicit argument. Respect binders as in model selection.
  let split := phraseCommands.findIdx fun cmd => (articleReads {} cmd.raw true).contains authored.getId
  -- Resolve forward declaration identities in the current namespace.
  let mut late : NameSet := {}
  for n in words do
    if mentionsBinding authored.getId n.value.raw then late := late.insert n.bound.getId
  let readsDeferred (keys : NameSet) (cmd : TSyntax `command) := Id.run do
    let (decl, opened) := match cmd with
      | `(open $owner:ident ($ids:ident*) in $inner:command) =>
        (inner, ids.any fun id => keys.contains (owner.getId ++ id.getId))
      | _ => (cmd, false)
    let reads := articleReads {} decl.raw true {} false true
    return opened || reads.toList.any (fun ref =>
      keys.contains ref || (!ref.isAtomic && keys.contains (mapping.getId ++ ref.getRoot)))
  -- Private phrase declarations can depend on the source just like sentence fields.
  -- Keep their generated identities available to the tree before their values exist.
  let phrasePayload := fun (cmd : TSyntax `command) => Id.run do
    let decl := match cmd with
      | `(open $_:ident ($_:ident*) in $inner:command) => inner
      | _ => cmd
    if let `(@[formalized_node_payload, legal_auxiliary $_:str]
        def $id:ident $[: $_:term]? := $_:term) := decl then return some id.getId
    return none
  for cmd in phraseCommands.extract split phraseCommands.size do
    if let some key := phrasePayload cmd then late := late.insert key
  let mut tail := #[]
  if !late.isEmpty then
    -- Tree-dependent nodes may themselves be inputs to other node models.
    -- Visit dependencies first so forward references keep their source identity.
    let (_, ordered) ← scheduleModelNodes words words
    for node in ordered do
      if words.any (fun input => late.contains input.bound.getId &&
          (readsSentenceNode input node.value.raw || readsSentenceNode input node.type.raw)) then
        late := late.insert node.bound.getId
    late := late.insert model.getId
    let phraseSplit := min split (phraseCommands.findIdx (readsDeferred late))
    let mut forwardKeys := late
    for cmd in phraseCommands.extract phraseSplit phraseCommands.size do
      if let some key := phrasePayload cmd then forwardKeys := forwardKeys.insert key
    for key in projectable.toList do
      forwardKeys := forwardKeys.insert (shape.getId.str key.getString!)
    let forward := fun (stx : Syntax) => Id.run do
      if let `(``$id:ident) := (⟨stx⟩ : TSyntax `term) then
        if forwardKeys.contains id.getId then return (quote (ns ++ id.getId) : TSyntax `term).raw
      return stx
    let display := fun (stx : Syntax) => Id.run do
      if let `(.term $id:ident) := (⟨stx⟩ : TSyntax `term) then
        if forwardKeys.contains id.getId then return some (ns ++ id.getId)
      return none
    authoredTree := ⟨← (authoredTree.raw.rewriteBottomUp forward).rewriteBottomUpM fun stx => do
      if let some k := display stx then
        return (← `(CnLaw.LegalModel.ReviewTypeBinding.polymorphicTerm $(quote k))).raw
      return stx⟩
    let mut before := commands.extract 0 start
    let mut shapeStarted := false
    for cmd in commands.extract start commands.size do
      let cmd := (⟨cmd.raw.rewriteBottomUp forward⟩ : TSyntax `command)
      if mentionsBinding shape.getId cmd.raw then shapeStarted := true
      if shapeStarted || readsDeferred late cmd then
        tail := tail.push cmd
      else before := before.push cmd
    commands := before
  let split := if late.isEmpty then split else min split (phraseCommands.findIdx (readsDeferred late))
  return (commands, authoredTree, split, tail)

private def expandFormalizedArticle (ns : Name) (functions : NameSet) (rootModels : NameSet) (ruleKeys : NameSet) (domains : NameMap QueryDomain) (stx : Syntax) : MacroM Syntax :=
  match stx with
  | `(formalized_article $name:ident
      $[retained_from $first:term $[through $last:term]? $[in $retainedFamily:ident with_windows $windows:term]?]?
      $[source $rootSource:articleRootSource]? where $items:articleSentenceSpec*) => do
    let reads := items.map fun item => articleReads {} item.raw
    let citations := items.map fun item => articleReads {} item.raw (direct := true)
    let mut commands : Array (TSyntax `command) := #[]
    -- AI: Without explicit compatibility inputs, resolve the single declaration
    -- from the authored namespace, not by searching or guessing an instrument.
    let explicitFamily := retainedFamily.join
    let explicitWindows := windows.join
    let (retainedFamily, windows, defaultSuffixes) ← match first, explicitFamily, explicitWindows with
      | some _, none, none =>
        let defaults := mkIdentFrom name (Name.mkSimple "articleEditionDefaults")
        let family := mkIdentFrom name (name.getId.str "editionFamily")
        commands := commands.push (← `(@[legal_auxiliary "AI: reference to the registered article edition family"]
          private def $family := CnLaw.Edition.ArticleDefaults.family $defaults))
        let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
        let suffixes ← `(CnLaw.Edition.ArticleDefaults.historySuffixes $defaults)
        pure (some family, some windows, some suffixes)
      | _, family, windows => pure (family, windows, none)
    let articleWindows := retainedFamily.bind fun family => windows.map (family, ·)
    let mut rootReader : Option (TSyntax `ident × TSyntax `num) := none
    if let some source := rootSource then
      let some (family, retainedWindows) := articleWindows
        | Macro.throwErrorAt source "article source requires a registered edition family"
      let reader := mkIdentFrom name (name.getId.str "sourceArticleAt")
      let address ← rootArticleAt source family retainedWindows
      commands := commands.push (← `(def $reader (edition : _) := $address edition))
      rootReader := some (reader, ⟨source.raw[0]⟩)
    let declared := mkIdentFrom name (name.getId.str "retainedEditions")
    if let (some first, some family, some evidence) := (first, retainedFamily, windows) then
      let window := mkIdentFrom name (name.getId.str "retainedWindow")
      let retained ← retainedEditionsTerm family evidence first last.join
      commands := commands.push (← `(def $declared := $retained))
      commands := commands.push (← `(def $window :=
        CnLaw.Edition.Family.retainedWindow $family $evidence $declared))
      let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
      commands := commands.push (← `(@[legal_auxiliary "AI: exact delegated windows for the article's source references"]
        def $sourceWindow := CnLaw.LegalModel.editionWindowFor? $family $evidence))
      let sourceInForceAt := mkIdentFrom name (name.getId.str "sourceInForceAt")
      commands := commands.push (← `(@[legal_auxiliary "AI: retained article evidence at the case's legal day"]
        def $sourceInForceAt {Instant : Type} (clock : CnLaw.TemporalValidity.EditionClock Instant)
            (instant : Instant) (source : CnLaw.LawSource.SourceText) : Bool :=
          CnLaw.LegalModel.sourceInForce $sourceWindow
            (clock.legalDay instant) source))
    let mut clauseCommands : Array (TSyntax `command) := #[]
    let mut competitionCommands : Array (TSyntax `command) := #[]
    let mut reviewFamily : Option (TSyntax `ident) := none
    let mut views : Array (TSyntax `term) := #[]
    let mut inheritedChecks : Array (TSyntax `term) := #[]
    let mut insertions : Array (TSyntax `term) := #[]
    let mut collectedSources : Array CollectedSource := #[]
    let mut deferredNodes : Array NamedModelWord := #[]
    for item in items, idx in [:items.size] do
      let otherCitations := citations.eraseIdxIfInBounds idx
      let hereCitations := citations[idx]!
      let others := reads.eraseIdxIfInBounds idx
      let projections := fun key =>
        if let .str (.str (.str _ "model") "expected") _ := key then
          (reads[idx]!.contains key, others.any (·.contains key))
        else (false, false)
      -- Close over named dependencies without reclassifying their nodes
      -- as public fields. Resolve a chain once, including cyclic inputs,
      -- and leave cycle reporting to the existing declaration scheduler.
      let mapping := item.raw[2].getId
      let (authoredItem, inputs, deps, evidenceChecks, queryRules) ← prepareSentence item ruleKeys reads[idx]! domains
      if rootReader.isSome &&
          (authoredItem.raw.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel ||
            authoredItem.raw.isOfKind `CnLaw.Syntax.articleSourceAddressInForce) then
        Macro.throwErrorAt authoredItem
          "declare the article number on the article source, then give the sentence's relative position"
      -- All sentence forms put the optional edition scope before the children.
      -- Keep the event on its own edition while reusing the retained window.
      let derivedAddress (s : Syntax) :=
        s.isOfKind `CnLaw.Syntax.articleInheritedSourceAddress && hasDerivedSelection s
      let derived := if authoredItem.raw.isOfKind `choice then
          authoredItem.raw.getArgs.find? derivedAddress
        else if derivedAddress authoredItem.raw then some authoredItem.raw else none
      let inferred := derived.isSome
      let authoredItem : TSyntax `articleSentenceSpec := ⟨derived.getD authoredItem.raw⟩
      let inheritedFixed := authoredItem.raw.isOfKind `CnLaw.Syntax.articleInheritedSourceAddress
      let mut normalized := authoredItem
      do
        let raw := authoredItem.raw
        let idx := raw.getNumArgs - 2
        if let some scope := raw[idx].getArgs[0]? then
          if let `(articleEditionScope| inserted_from $start:term $[through $stop:term]?) :=
              (⟨scope⟩ : TSyntax `articleEditionScope) then
            let some (family, _) := articleWindows |
              Macro.throwErrorAt scope "inserted_from requires a registered article edition family"
            let key := quote raw[2].getId
            insertions := insertions.push (← `( ($key, CnLaw.Edition.Family.reference? $family $start) ))
            let retained ← `(articleEditionScope| retained_from $start:term $[through $stop:term]?)
            normalized := (⟨normalized.raw.setArg idx (raw[idx].setArg 0 retained.raw)⟩ : TSyntax `articleSentenceSpec)
      let (authoredItem, sourceAddress) :
          TSyntax `articleSentenceSpec × Option (TSyntax `term) ←
        if normalized.raw.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel then do
          let args := normalized.raw.getArgs
          unless args.size == 9 do
            Macro.throwErrorAt normalized "unexpected declared source structure"
          let sentence := Syntax.node normalized.raw.getHeadInfo `CnLaw.Syntax.articleSourceAtRoot
            (args.extract 0 4 ++ args.extract 6 9)
          let number : TSyntax `num := ⟨args[4]!⟩
          let paragraphAt ← articleParagraphAt ⟨args[5]!⟩ number articleWindows
          let address ← `(fun edition => ($paragraphAt edition).map
            (fun path => (CnLaw.ArticleId.ordinary $number, path)))
          pure (⟨sentence⟩, some address)
        else if inferred || normalized.raw.isOfKind `CnLaw.Syntax.articleInheritedSourceModel then do
          let some (articleAt, firstNumber) := rootReader
            | Macro.throwErrorAt normalized "a relative sentence source needs an article source"
          let args := normalized.raw.getArgs
          let fields ← if inferred then do
            let emptyModel ← `(())
            pure (args.extract 0 4 ++ #[emptyModel.raw] ++ args.extract 5 7)
          else pure (args.extract 0 4 ++ args.extract 5 8)
          let sentence := Syntax.node normalized.raw.getHeadInfo `CnLaw.Syntax.articleSourceAtRoot fields
          let paragraphAt ← articleParagraphAt ⟨args[4]!⟩ firstNumber articleWindows
          let address ← `(fun edition => do
            let article ← ($articleAt edition)
            let path ← ($paragraphAt edition)
            return (article, path))
          pure (⟨sentence⟩, some address)
        else pure (normalized, none)
      -- AI: Use the retained start as the candidate witness, not as proof
      -- of text identity. Explicit edition locators remain available.
      let authoredItem ←
        if (inheritedFixed && !inferred) ||
            authoredItem.raw.isOfKind `CnLaw.Syntax.articleSourceAddressInForce then do
          let args := authoredItem.raw.getArgs
          let scopeIndex := if inheritedFixed then 5 else 6
          let scope := args[scopeIndex]!
          let version ← if scope.getArgs.isEmpty then
            match first with
            | some starts => pure starts.raw
            | none => Macro.throwErrorAt authoredItem "a source locator needs a retained start"
          else if scope[0][0].getAtomVal == "retained_from" then
            pure scope[0][1]
          else
            Macro.throwErrorAt authoredItem "a noncontiguous retained selection needs an explicit source edition"
          let headArgs := (args.extract 0 4).push version
          let fields ← if inheritedFixed then do
            let some (_, number) := rootReader
              | Macro.throwErrorAt authoredItem "a relative sentence source needs an article source"
            pure (headArgs.push number.raw ++ args.extract 4 7)
          else pure (headArgs ++ args.extract 4 8)
          pure (⟨Syntax.node authoredItem.raw.getHeadInfo `CnLaw.Syntax.articleSourceAddressAtRoot
            fields⟩ : TSyntax `articleSentenceSpec)
        else pure authoredItem
      -- A versioned source term already carries independent per-edition
      -- quotations and values. Only the changed tree route uses it; the ordinary
      -- source-address branch below continues to reject unchecked alternatives.
      if let `(loweredArticleSentence| | S $mapping:ident source $history:term
          $[$editionScope:articleEditionScope]? $children:articleIndentedLine*) :=
          (⟨authoredItem.raw⟩ : TSyntax `loweredArticleSentence) then
        -- Inline tree models use the same checked readers even when only
        -- the whole sentence has a retention window.
        let inlineModel := match history with
          | `(({ conclusion := $_:str, scopeNote := $_:str, value := $_:term })) => true
          | _ => inferred
        if sourceAddress.isSome || inlineModel || children.any (fun node => containsVersionedNode node.raw) then
          let some (family, windows) := articleWindows |
            Macro.throwErrorAt authoredItem "edition-varying syntax requires a registered family and windows"
          let (editions, family) ← match editionScope with
            | none => pure ((⟨declared.raw⟩ : TSyntax `term), family)
            | some scope => match scope with
              | `(articleEditionScope| retained_from $first:term $[through $last:term]?) =>
                pure (← retainedEditionsTerm family windows first last, family)
              | _ => Macro.throwErrorAt scope "unsupported sentence edition scope"
          if reviewFamily.isNone then reviewFamily := some family
          let termScope ← `(Terminology.editionRefs $family $editions)
          let children ← resolveTermWords children termScope
          let defaults ← `(({ family := $family, windows := $windows } : CnLaw.Edition.ArticleDefaults _))
          let mut selected := #[]
          let mut prepared := children
          let mut subjectGroup : Option SelectedPhrase := none
          if inlineModel then
            prepared := #[]
            for child in children do
              -- Use an exported phrase's own name for its ordered value when
              -- requested. An unrelated export must not consume the word locals.
              let child ← selectExportedPhrase history.raw child
              let (child, bindings) ← selectedPhrases true child selected collectedSources editionScope
              selected := bindings
              prepared := prepared.push (← anchorSelectedLine none (← `(PhraseKind.sentence)) child)
            for child in children do
              collectedSources := collectedSources.push ⟨mapping.getId, editionScope, child⟩
          else if let some first := children[0]? then
            let (subject, groups) ← selectedPhrases false first #[] collectedSources editionScope
            if let #[group] := groups then
              if group.value.isSome || group.members.isEmpty then Macro.throwErrorAt first "expected coordinated subjects"
              subjectGroup := some group
              prepared ← (children.set! 0 subject).mapM fun child => do
                pure ⟨← relationAnchors group.members child.raw⟩
          let retainedFields := selected.foldl (fun (fields : Std.HashMap Nat (List Name)) phrase =>
            match phrase.sourcePosition with
            | some pos => fields.insert pos ((fields[pos]?.getD []) ++ [ns ++ mapping.getId ++ phrase.name.getId])
            | none => fields) {}
          let rows ← prepared.mapM fun child => lowerRetainedLine inlineModel defaults editions child retainedFields
          let assembled ← `(RetainedNode.assemble [$rows,*] (PhraseStructure.Tree.node ClauseCategory.S))
          let (assembled, words) ← lowerNamedModelWords {} projections mapping.getId
            (← lowerNestedIndentedTerms assembled.raw) #[] none (some termScope)
          let mut seen : NameSet := {}
          for word in words do
            if seen.contains word.name.getId then
              Macro.throwErrorAt word.name "a typed node must have one stable name across the alternatives"
            seen := seen.insert word.name.getId
            if word.output || word.field.isSome || word.organization.isSome then
              Macro.throwErrorAt word.name "edition-varying root field or organization export is not supported by this route"
            let (bound, nodeType, nodeValue) := (word.bound, word.type, word.value)
            -- A later sentence's typed fields can cite an earlier retained
            -- node. Schedule its stable value before later root models, just
            -- as for fixed author-tree fields; its occurrence remains versioned.
            commands := commands.push (← `(
              @[formalized_node_payload, legal_auxiliary "AI: typed payload of the retained source node"]
              def $bound : $nodeType := $nodeValue))
            if let some exported := word.exportedTerm then
              if children.any (stableWordExport exported.getId) then
                commands := commands.push (← exportedWordDeclaration words mapping.getId word exported termScope)
            if let some anchor := word.anchor then
              let atNode := mkIdentFrom bound (bound.getId.appendAfter "AtNode")
              let read ← if inlineModel then `(ClauseTree.localValueAt) else `(ClauseTree.boundValueAt)
              clauseCommands := clauseCommands.push (← `(
                @[legal_auxiliary "AI: edition-local access to this typed retained node"]
                def $atNode (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) :=
                  $read tree $anchor $bound))
          if let some group := subjectGroup then
            let collection := mkIdentFrom group.name (mapping.getId ++ group.name.getId)
            let readers := group.members.map fun key =>
              mkIdentFrom group.name ((mapping.getId ++ key).appendAfter "AtNode")
            clauseCommands := clauseCommands.push (← `(
              @[legal_auxiliary "AI: subject readers collected from the direct nominal phrase"]
              def $collection := [$readers,*]))
          -- Keep the same phrase-level declarations on fixed and varying trees.
          -- A phrase can share one effect across edition-local coordinated children.
          let (assembled, reports) ← collectAuthoredCompetitions mapping.getId assembled
          competitionCommands := competitionCommands ++ reports
          let (assembled, phraseCommands) ← bindModelPhrases functions mapping.getId words assembled
          clauseCommands := clauseCommands ++ phraseCommands
          let (assembled, termExports) ← bindTermExports mapping.getId assembled
          clauseCommands := clauseCommands ++ termExports
          let retainedSyntax := mkIdentFrom mapping (mapping.getId.str "retainedSyntax")
          let assembled : TSyntax `term := ⟨assembled⟩
          clauseCommands := clauseCommands.push (← `(def $retainedSyntax := $assembled))
          let some addressAt := sourceAddress
            | Macro.throwErrorAt authoredItem "declare a source address before the sentence model"
          let interpretation ← match history with
            | `(({ conclusion := $conclusion:str, scopeNote := $scope:str, value := $model:term })) => do
              let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
              let evaluate ← selectedEvaluator editions retainedSyntax words selected model wordWindows
              `(({ conclusion := $conclusion, scopeNote := $scope, evaluate := $evaluate } :
                RetainedInterpretation _ _ _))
            | _ =>
              if inferred then
                inferredNumberedInterpretation authoredItem editions retainedSyntax words selected
              else pure history
          let history ← `(RetainedSource.fromDeclaredTree $family
            $addressAt $retainedSyntax $interpretation)
          let history ← if subjectGroup.isSome then
              `(RetainedSource.forGrammar $retainedSyntax $history)
            else pure history
          let retainedSource := mkIdentFrom mapping (mapping.getId.str "retainedSource")
          clauseCommands := clauseCommands.push (← `(
            @[legal_auxiliary "AI: one retained source and evaluation for all article projections"]
            def $retainedSource := ($history : RetainedSource _ CnLaw.LegalModel.ReviewTypeBinding _)))
          let readingAt := mkIdentFrom mapping (mapping.getId.str "readingAt")
          clauseCommands := clauseCommands.push (← `(
            @[legal_auxiliary "AI: exact source lookup without reducing the typed model"]
            def $readingAt := RetainedSource.readingAt $retainedSource))
          let binding := mkIdentFrom mapping (mapping.getId.str "retainedBinding")
          let view := mkIdentFrom mapping (mapping.getId.str "retainedView")
          let modelAt := mkIdentFrom mapping (mapping.getId.str "modelAt")
          let key := quote mapping.getId
          clauseCommands := clauseCommands.push (← `(
            set_option maxRecDepth 4096 in
            run_cmd validateRetainedSyntaxReferences $key $family $editions $retainedSyntax))
          let modelIn := mkIdentFrom mapping (mapping.getId.str "modelInEdition")
          if sourceAddress.isSome then
            clauseCommands := clauseCommands.push (← `(
              def $binding :=
                ArticleSentence.declaredViewBinding? $key $family $editions $retainedSource $retainedSyntax))
            clauseCommands := clauseCommands.push (← `(
              def $modelAt := RetainedSource.declaredModelAt? $family $editions $retainedSource $retainedSyntax))
            clauseCommands := clauseCommands.push (← `(
              def $modelIn (edition : CnLaw.Edition.Selection $editions)
                  (available : ($modelAt edition.val).isSome = true := by decide +kernel) :=
                ($modelAt edition.val).get available))
          else
            let coverage := mkIdentFrom mapping (mapping.getId.str "retainedCoverageProof")
            -- This bound is local to elaborating a single closed equality.
            -- Full multi-edition compilations can include longer, heavily annotated sentences.
            -- This does not change the tested property, accepted axioms, or audit budget.
            clauseCommands := clauseCommands.push (← `(
              set_option maxRecDepth 4096 in
              set_option maxHeartbeats 900000 in
              @[legal_auxiliary "AI: reuse one kernel-checked retained coverage proof"]
              private theorem $coverage :
                  ArticleSentence.retainedCoverage $key $family $editions $retainedSource $retainedSyntax =
                    true := by decide +kernel))
            clauseCommands := clauseCommands.push (← `(
              def $binding :=
                ArticleSentence.checkedRetainedSourceFor $key $family $editions $retainedSource $retainedSyntax $coverage))
            clauseCommands := clauseCommands.push (← `(
              def $modelAt := fun edition => ($binding edition).map RetainedSentenceBinding.model))
            clauseCommands := clauseCommands.push (← `(
              def $modelIn := fun edition =>
                ArticleSentence.checkedRetainedModelAt $key $family $editions $retainedSource $retainedSyntax edition $coverage))
          let queryAt := mkIdentFrom mapping (mapping.getId.str "queryAt")
          clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: generated query for the actual retained edition tree"]
            def $queryAt := RetainedSource.declaredQueryAt? ``$modelAt $family $editions $retainedSource $retainedSyntax))
          clauseCommands ← appendRetainedWordQueries mapping words clauseCommands
          if inlineModel then
            let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
            clauseCommands ← appendRetainedPhraseQueries ns mapping editions retainedSyntax words selected wordWindows clauseCommands
          clauseCommands := clauseCommands.push (← `(
            def $view := fun edition => ($binding edition).map RetainedSentenceBinding.view))
          let occurrences := mkIdentFrom mapping (mapping.getId.str "termOccurrencesAt")
          clauseCommands := clauseCommands.push (← `(
            def $occurrences := ArticleSentence.retainedTermEntries $family $windows $retainedSyntax $view))
          let entries := mkIdentFrom mapping (mapping.getId.str "termEntries")
          clauseCommands := clauseCommands.push (← `(
            @[terminology_projection, legal_auxiliary "AI: selected retained trees and edition-local term spans"]
            def $entries := (($editions).flatMap $occurrences).map fun occurrence =>
              { occurrence with printedProjection := some $(quote entries.getId), varyingTree := true }))
          views := views.push ⟨view.raw⟩
          inheritedChecks := inheritedChecks.push (← `(
            ArticleSentence.checkProjectedModels $editions
              (fun edition => (($retainedSyntax edition).join).map ClauseTree.layout) $view))
          continue
      let (mapping, reading, evidence, editions, family, tree, declaredAddress, directChildren) ←
        match (⟨authoredItem.raw⟩ : TSyntax `loweredArticleSentence) with
        | `(loweredArticleSentence| | S $mapping:ident source $edition:term $article:num $paragraph:articleSourceParagraph
            $[$editionScope:articleEditionScope]? $children:articleIndentedLine*) => do
          let some family := retainedFamily |
            Macro.throwErrorAt authoredItem "a compact source requires the article's registered family"
          if children.any (fun node => containsVersionedNode node.raw) then
            Macro.throwErrorAt authoredItem "give a version-specific source for a tree with textual alternatives"
          let text := String.join (children.toList.map (fun node => writtenQuotation node.raw))
          if text.isEmpty then
            Macro.throwErrorAt authoredItem "compact source requires explicit original words"
          let quotation := quote text
          let reading := mkIdentFrom mapping (mapping.getId.str "reading")
          let editions ← match editionScope with
            | some scope =>
              let `(articleEditionScope| retained_from $first:term $[through $last:term]?) := scope |
                Macro.throwErrorAt scope "unsupported sentence edition scope"
              let some (_, windows) := articleWindows |
                Macro.throwErrorAt scope "a sentence's retained_from requires the article's registered edition family"
              retainedEditionsTerm family windows first last
            | none => pure (⟨declared.raw⟩ : TSyntax `term)
          let requirements ← subjectRequirements children
          let (children, subject) ← grammaticalArguments mapping.getId children
          let children ← resolveTermWords children (← `(Terminology.editionRefs $family $editions))
          let children ← if otherCitations.any (fun names => names.toList.any (fun n => n.getRoot == mapping.getId)) then do
            let wanted := fun id => otherCitations.any (·.contains (mapping.getId ++ id))
            children.mapM (anchorSelectedLine (some wanted) (← `(PhraseKind.sentence)))
          else pure children
          let native ← children.mapIdxM (fun index child => do
            return (← lowerLineWithEvidence child mapping.getId (path := .num `inheritedRelation index) (subject := subject)
              (requirements := requirements) (predicate := !requirements.isEmpty) (inRule := !requirements.isEmpty) (ns := ns)).1)
          let (number, path, declared) ← if inheritedFixed then do
            let some (articleAt, _) := rootReader
              | Macro.throwErrorAt paragraph "a relative sentence source needs an article source"
            let paragraphAt ← articleParagraphAt paragraph article articleWindows
            let addressAt ← `(fun edition => do
              let article ← ($articleAt edition)
              let path ← ($paragraphAt edition)
              return (article, path))
            let number ← `(($articleAt $edition).getD (CnLaw.ArticleId.ordinary $article))
            pure (number, ← `(RetainedSource.baseParagraph $family $paragraphAt $edition), some addressAt)
          else if let `(articleSourceParagraph| $literal:str) := paragraph then
            pure (← `(CnLaw.ArticleId.ordinary $article), ⟨literal.raw⟩, none)
          else do
            let paragraphAt ← articleParagraphAt paragraph article articleWindows
            let number ← `(CnLaw.ArticleId.ordinary $article)
            let addressAt ← `(fun edition => ($paragraphAt edition).map (fun path => ($number, path)))
            pure (number, ← `(RetainedSource.baseParagraph $family $paragraphAt $edition), some addressAt)
          let evidence ← `(
            { source := CnLaw.Edition.Family.source $family $edition $number $path $quotation
              methods := [.literal], conclusion := $quotation
              scopeNote := "逐处的解释、适用条件和证明见对应句法节点。" })
          let tree ← if rootModels.contains mapping.getId then do
            let #[root] := native | Macro.throwErrorAt mapping "expected one sentence root"
            `(ltree% $root)
          else `(ltree% [S $native*])
          let tree ← match requirements.toList with
            | [(_, _, some op)] => `(ClauseTree.withConditionGrouping $tree $op)
            | _ => pure tree
          pure (mapping, reading, evidence, editions, family, tree, declared, children)
        | _ => Macro.throwErrorAt authoredItem "expected a sentence with a source"
      let component ← `(CnLaw.LegalModel.ReviewTypeBinding)
      if reviewFamily.isNone then reviewFamily := some family
      -- AI: Allocate a stable history name when this sentence's tree owns it.
      let history := mkIdentFrom mapping (mapping.getId.appendAfter "History")
      let suffixes ← match defaultSuffixes with
        | some known => pure known
        | none => `([])
      let stem := quote history.getId.getString!
      let names ← `(CnLaw.Edition.Family.historyAliases $family $editions $stem $suffixes)
      let (reading, withSource) ← if declaredAddress.isSome then do
        -- The retained source exposes the selected address rather than a
        -- synthetic history at the first edition's position.
        let baseReading ← `(private def $reading : CnLaw.LegalModel.ConceptReading := $evidence)
        pure (⟨reading.raw⟩, commands.push baseReading)
      else bindNamedSource reading evidence family editions articleWindows commands
      commands := withSource
      let tree ← lowerNestedIndentedTerms tree.raw
      let reuseScope ← `(Terminology.editionRefs $family $editions)
      let termScope := if containsVersionedNode tree then none else some reuseScope
      -- A fixed tree owns the same lexical occurrences at every location.
      -- Edition-selected trees keep their selected evaluators and anchors.
      let fixedReads := fun key =>
        if termScope.isNone then projections key
        else (hereCitations.contains key, otherCitations.any (·.contains key))
      let (tree, citedPhrases) ← if termScope.isSome &&
          otherCitations.any (fun names => names.toList.any (fun n => n.getRoot == mapping.getId)) then
        (tree.rewriteBottomUpM (citePhraseFields mapping.getId (fun n => (fixedReads n).2))).run #[]
      else pure (tree, #[])
      -- Phrase models already carry their own field anchors. Reuse them
      -- for citations just as for models in a review continuation.
      -- A query belongs to its source owner, even if the rule is not
      -- exported as a field or cited from another sentence.
      let (tree, attachedQueries) ←
        (tree.rewriteBottomUpM (citePhraseFields mapping.getId (fun _ => true))).run #[]
      let mut citedPhrases := citedPhrases
      if termScope.isSome then
        for child in directChildren do
          for part in child.raw.topDown do
            unless part.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
            for id in phraseModels part do
              if (fixedReads (mapping.getId ++ id.getId)).2 &&
                  !citedPhrases.any (·.getId == id.getId) then
                citedPhrases := citedPhrases.push id
      -- Expansion has supplied the actual operands of named constituents and other
      -- derived expressions. Schedule their declared dependencies as well.
      -- A read never changes the visibility of an existing result.
      -- Include direct references introduced by expansion (including
      -- collections). Only locally bound declarations can be scheduled.
      let expanded := dependencyClosure deps (articleReads {} tree)
      let lower := fun (required : NameSet) t =>
        let needed := expanded.foldl (fun acc key =>
          if key.getPrefix == mapping.getId then
            acc.insert (Name.mkSimple key.getString!) else acc) required
        lowerNamedModelWords needed fixedReads mapping.getId t #[] none (some reuseScope)
      let (loweredWords, words) ← lower inputs tree
      let (loweredWords, words, sentenceInputs, checks) ← match ← inferPhraseResult functions domains deferredNodes mapping.getId directChildren tree words with
        | some (promoted, privateInputs, checks) => do
          let required := privateInputs.foldl (fun acc key => acc.insert key) inputs
          let (lowered, fields) ← lower required promoted
          pure (lowered, fields, required, checks)
        | none => pure (loweredWords, words, inputs, #[])
      let mut authoredTree : TSyntax `term := ⟨loweredWords⟩
      let mut seen : NameSet := {}
      for word in words do
        if seen.contains word.name.getId then
          Macro.throwErrorAt word.name "a typed node must have a unique name in this syntax tree"
        seen := seen.insert word.name.getId
      for word in words do
        let some org := word.organization | continue
        let model := mkIdentFrom word.name (word.bound.getId.str "organizationIdentity")
        let names := mkIdentFrom word.name (word.bound.getId.str "organizationNames")
        let type ← if org.categoryReadings.isSome then `(CnLaw.Organization.OrgType)
          else `(CnLaw.Objects.ObjectId)
        let keyDecl ← if org.categoryReadings.isSome then
          `(@[legal_auxiliary "AI: category key from the exported word"]
            def $(org.id) : $type := ⟨$(org.key)⟩)
        else
          `(@[legal_auxiliary "AI: organization key from the exported word", indexed_organization_name $(org.spelling)]
            def $(org.id) : $type := ⟨$(org.key)⟩)
        commands := commands.push keyDecl
        clauseCommands := clauseCommands.push (← `(@[legal_model]
          def $model : CnLaw.LegalModel $type := ⟨$reading, $(org.id)⟩))
        clauseCommands := clauseCommands.push (← `(@[legal_model, legal_organization]
          def $names : CnLaw.Organization.IdentityNames $model :=
            ⟨[$(org.spelling)], by decide, by decide, by decide, false, []⟩))
      let (base, model, shape, boundWords, termOnly, projectable, withModel) ←
        compileSentenceModel mapping ⟨reading.raw⟩ words termScope sentenceInputs commands
      let start := commands.size
      commands := withModel
      let (authoredTreeWithProofs, reports) ← collectAuthoredCompetitions mapping.getId authoredTree.raw
      competitionCommands := competitionCommands ++ reports
      let (loweredTree, phraseCommands) ← bindModelPhrases functions mapping.getId words authoredTreeWithProofs termScope
      let (remaining, phraseCommands) ← schedulePrivateModels mapping.getId words boundWords termScope phraseCommands
      deferredNodes := deferredNodes ++ termOnly ++ remaining
      authoredTree := ⟨loweredTree⟩
      let (lowered, termCommands) ← bindTermExports mapping.getId authoredTree.raw
      authoredTree := ⟨lowered⟩
      -- AI: The typed subject already comes from the word in the root model.
      let binding := mkIdentFrom mapping (mapping.getId.str "subjectBinding")
      if mentionsBinding binding.getId authoredTreeWithProofs then
        clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: sentence-to-subject projection"]
          private def $binding :=
            CnLaw.LegalModel.BoundSentenceSyntax.mk (Sentence := $shape) $model (·.subject)))
      if articleWindows.isSome && words.any temporalRoot then
        let retained := mkIdentFrom mapping ((mapping.getId.str "reading").str "retained")
        let validity := mkIdentFrom mapping ((mapping.getId.str "reading").str "retainedWindow")
        let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
        authoredTree ← `(letI : CnLaw.LegalModel.SentenceReviewContext :=
          ⟨$shape, $model, $validity, $retained, $sourceWindow⟩
          $authoredTree)
      -- The source reading precedes the rule. Its review does not
      -- require construction of a sentence model or any query result.
      authoredTree ← `(ClauseTree.withReview $authoredTree ($reading).conclusion
        (some ``$model) (scope := [("适用范围", ($reading).scopeNote)]))
      let authored := mkIdentFrom mapping (mapping.getId.str "syntax")
      let (early, tree, split, tail) ← scheduleSourceTree ns mapping authored model shape
        words projectable commands phraseCommands start authoredTree
      commands := early
      authoredTree := tree
      clauseCommands := clauseCommands ++ termCommands ++ phraseCommands.extract 0 split
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "定稿句法树的机器生成引用"]
        def $authored : ClauseTree $component := $authoredTree))
      if !tail.isEmpty then
        commands := commands ++ clauseCommands ++ tail
        clauseCommands := #[]
      clauseCommands := clauseCommands ++ phraseCommands.extract split phraseCommands.size ++ checks ++ evidenceChecks
      let (queryNodes, queryCommands) ← appendFixedSourceNodeQueries mapping authored ⟨reading.raw⟩
        queryRules words attachedQueries directChildren clauseCommands
      clauseCommands := queryCommands
      -- A fixed sentence can also answer structural questions about
      -- its actual source and existing model, without authored result wrappers.
      let sentenceQuery := mkIdentFrom mapping (mapping.getId.str "query")
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: generated sentence query entry"]
        def $sentenceQuery := SourceQuery.forModel $authored ``$model $base))
      if mentionsBinding `syntaxCandidates authoredTree.raw then
        let key := quote mapping.getId
        clauseCommands := clauseCommands.push (← `(run_cmd validateSyntaxReferences $key $authored))
      if !termCommands.isEmpty then
        clauseCommands := clauseCommands.push (← `(run_cmd validateTermParts $authored))
      if let some addressAt := declaredAddress then
        if words.any (fun word => temporalRoot word || word.organization.isSome) then
          Macro.throwErrorAt authoredItem "printed source lookup does not yet support temporal fields or local organization exports"
        let (declared, fixed, view) ← appendDeclaredSentence mapping authored family editions addressAt
          base windows (!termCommands.isEmpty || registersTermModels authoredTree.raw) words citedPhrases clauseCommands
        clauseCommands ← appendFixedNodeQueries mapping queryNodes declared
        unless citedPhrases.isEmpty do
          commands := commands ++ clauseCommands
          clauseCommands := #[]
          deferredNodes := #[]
        views := views.push ⟨view.raw⟩
        inheritedChecks := inheritedChecks.push (← `(
          ArticleSentence.checkProjectedModels $editions
            (fun edition => (($fixed edition).join).map ClauseTree.layout) $view))
        continue
      let adapter := mkIdentFrom mapping (mapping.getId.str "adaptReview")
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: edition review projected from the syntax tree"]
        def $adapter := ClauseTree.adaptReview $authored))
      clauseCommands := clauseCommands.push (← `(reviewed_clause $mapping : $component of $base at .retained
        $editions in $family as $history aliases_by_edition $names with_review_adapter $adapter :=
        ClauseTree.review $authored (fun binding _ => binding) $base))
      clauseCommands ← appendNodeCitations mapping authored family (← `(($history).rules)) none windows base words citedPhrases clauseCommands
      let (boundCommands, view) ← appendRetainedBinding mapping authored history adapter clauseCommands
      clauseCommands ← appendFixedNodeQueries mapping queryNodes boundCommands
      if !words.isEmpty || !termCommands.isEmpty || registersTermModels authoredTree.raw then
        let registered := mkIdentFrom mapping (mapping.getId.str "termEntries")
        let evidence ← match windows with | some known => pure known | none => `([])
        clauseCommands := clauseCommands.push (← `(@[terminology_projection,
            legal_auxiliary "AI: term and model discovery derived from the authored syntax node"]
          def $registered : List Terminology.Entry :=
            let source := ($base).reading.source
            -- The same prepared layout and token sequence determine the same tree.
            -- Keep only actual bindings, never a location inferred from a window.
            let locations := ($editions).filterMap fun edition =>
              match ($view) edition with
              | none => none
              | some sentence =>
                let target := sentence.tree.reading.source
                if target.provision == { source.provision with edition := target.provision.edition } &&
                    target.quotation == source.quotation &&
                    sentence.reviewTokens == ($mapping).components.map CnLaw.LegalModel.SourceComponent.text
                then some target else none
            ((ClauseTree.termEntries ($base).reading.source 0 $authored).2).map fun entry =>
              { (Terminology.Entry.withRetainedWindows $family $evidence $editions entry) with
                fixedSources := some locations }))
      -- A later sentence may read a private phrase. Publish the complete
      -- source context first, without adding a field to the sentence model.
      unless citedPhrases.isEmpty do
        commands := commands ++ clauseCommands
        clauseCommands := #[]
        deferredNodes := #[]
      views := views.push view
      inheritedChecks := inheritedChecks.push (← `(
        ArticleSentence.checkProjectedModels $editions
          (fun _ => some (ClauseTree.layout $authored)) $view))
    let grouped ← `(@[legal_auxiliary "同一个条文的各版句法、类型化模型和定序复核字段"]
      def $name := fun edition =>
        ([$views,*]).filterMap fun clause => clause edition)
    let compiled := ((commands ++ clauseCommands).push grouped) ++ competitionCommands
    if let some family := reviewFamily then
      let published := mkIdentFrom name (name.getId.str "reviewProjection")
      let entry ← `(@[article_review_projection] def $published : ArticleProjection :=
        Article.projectForReview $name $family [$insertions,*])
      let readings := mkIdentFrom name (name.getId.str "readingProjection")
      let typedEntry ← `(@[legal_auxiliary "AI: per-edition typed candidates with their word coordinates"]
        def $readings : List SentenceReadingProjection := Article.projectReadings $name $family)
      let coverage := mkIdentFrom name (name.getId.str "projectedModelCoverage")
      let checked ← `(@[article_projected_model_coverage, legal_auxiliary "AI: verify inherited models at each actual edition occurrence"]
        def $coverage : List String := List.flatten [$inheritedChecks,*])
      return mkNullNode (compiled.push entry |>.push typedEntry |>.push checked)
    else
      return mkNullNode compiled
  | _ => Macro.throwUnsupported

open Lean.Elab Command in
@[command_elab formalizedArticleCmd] private def elabFormalizedArticle : CommandElab :=
  adaptExpander fun stx => do
    let stx := normalizeArticleReviewOrder stx
    -- A sentence model uses the same binding and dependency scheduling
    -- as any phrase. Its lowered S is the root, never a child of a second S.
    let mut rootModels : NameSet := {}
    let mut items := #[]
    for item in stx.getArgs.back!.getArgs do
      if !item.isOfKind `CnLaw.Syntax.articleSourceAddressInForce then
        items := items.push item
        continue
      let mut children := item[8]
      if !item[7].getArgs.isEmpty then
        let id : Ident := ⟨item[7][1]⟩
        let value : TSyntax `term := ⟨item[7][4]⟩
        let type := item[7][2].getArgs.back?.map (fun ty => (⟨ty⟩ : TSyntax `term))
        let lines := children.getArgs.map fun c => (⟨c⟩ : TSyntax `articleIndentedLine)
        let tag := mkIdentFrom item `S
        let root ← liftMacroM
          `(articleIndentedLine| | $tag:ident model $id:ident $[: $type:term]? := $value:term $lines:articleIndentedLine*)
        children := mkNullNode #[root.raw]
        rootModels := rootModels.insert item[2].getId
      items := items.push (Syntax.node item.getHeadInfo item.getKind (item.getArgs.extract 0 7 |>.push children))
    let stx := stx.setArg (stx.getArgs.size - 1) (mkNullNode items)
    let stx ← liftMacroM (normalizeConditionScopes stx)
    let (rules, functions, domains) ← liftTermElabM do
      let mut functions : NameSet := {}
      let mut result : NameSet := {}
      let mut domains : NameMap QueryDomain := {}
      let mut known := {}
      for item in stx.getArgs.back!.getArgs do
        let (keys, fns, types, updated) ← ruleBindings item known
        known := updated
        for key in fns.toList do functions := functions.insert key
        for key in keys.toList do result := result.insert key
        for (key, d) in types.toList do domains := domains.insert key d
      pure (result, functions, domains)
    liftMacroM (expandFormalizedArticle (← getCurrNamespace) functions rootModels rules domains stx)

end CnLaw.Syntax
