import CnLaw.Kernel.Syntax.Source.Article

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

/-- Explicitly force a generated archival projection only in its reader.
Legacy tagged values may still have their original direct type; the
consumer's expected type independently checks the result. -/
def projectionValueExpr (name : Name) : MetaM Expr := do
  let info ← getConstInfo name
  let ref := mkConst name
  if info.type.isAppOf ``Thunk then Meta.mkAppM ``Thunk.get #[ref]
  else pure ref

open Elab Term in
def projectionValueTerm (name : Name) : TermElabM (TSyntax `term) := do
  let info ← getConstInfo name
  let ref := mkIdent name
  if info.type.isAppOf ``Thunk then `(Thunk.get $ref)
  else `($ref)

open Elab Term in
/-- Aggregate only when the catalogue is queried; contributing articles never import it. -/
elab "terminology_index" : term => do
  let env ← getEnv
  let names := taggedDeclarations env Terminology.indexTag
  let refs ← names.toArray.mapM projectionValueTerm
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
  | [(_, some window)] => window.statusAt? clock now == some .inForce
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
  guard (CnLaw.LegalModel.sourceInForceAt binding.windowFor clock now use.target)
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
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.RecordedWindow)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (Operand : Type) :
    CnLaw.Objects.TemporalObjectRelation Instant (CnLaw.LegalModel.ClauseField Value Operand) Operand
      (CnLaw.LawSource.Provision × Lean.Name) Lean.Name Value CnLaw.LawSource.SourceText :=
  let reading := binding.model.reading
  let key := binding.view.key
  let id := (reading.source.provision, key)
  let period : CnLaw.LegalModel.PropertyPeriod Instant :=
    ⟨fun t => CnLaw.LegalModel.sourceInForceAt windowFor clock t reading.source⟩
  ⟨fun field => field.select binding.model.expected,
    ⟨id, [reading], [⟨id, key, binding.model.expected, period, .interpreted reading⟩]⟩⟩

def RetainedSentenceBinding.queryUseAt {Value Facts Instant Answer : Type}
    (binding : RetainedSentenceBinding Value)
    (context : Terminology.QueryContext Value Facts Instant Answer)
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.RecordedWindow)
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
  let refs ← names.toArray.mapM projectionValueTerm
  elabTerm (← `([$refs,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``ArticleProjection)))

open Elab Term in
/-- Enumerate all typed model-coverage entries emitted by formalized_article. -/
elab "article_projected_model_checks" : term => do
  let env ← getEnv
  let names := taggedDeclarations env articleModelCoverageTag
  let refs ← names.toArray.mapM projectionValueTerm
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

end CnLaw.Syntax
