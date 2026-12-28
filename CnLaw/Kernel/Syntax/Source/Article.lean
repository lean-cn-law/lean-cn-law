import CnLaw.Kernel.Syntax.Source.Query
import CnLaw.Kernel.Syntax.Tree.Retained
import CnLaw.Kernel.Syntax.Source.DeclaredGeometry
import CnLaw.Kernel.Temporal.Edition.Index
import CnLaw.Kernel.Temporal.Edition.Ordinals.Proofs

namespace CnLaw.Syntax

open CnLaw.LegalModel

/-- Bind one typed projection to its exact occurrence, independently of
whether the sentence returns it as part of its public result. -/
structure AnchoredClauseField (Model Value : Type) where
  private mk ::
  field : ClauseField Model Value
  origin : CnLaw.LawSource.SourceText
  archivedTargets : Unit → List (LegalModel Model)
  readTargets : CnLaw.LawSource.SourceText → FieldVersionPolicy → List (LegalModel Model)
  span : Option (Nat × Nat)
  quotation : String
  firstToken : Option Nat
  tokenCount : Nat
  inherited : Terminology.Candidate Value
  admitsSource : CnLaw.LawSource.SourceText → Bool
  windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.RecordedWindow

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

/-- Compatibility archive, realized only when explicitly requested. -/
def AnchoredClauseField.targets (binding : AnchoredClauseField Model Value) :
    List (LegalModel Model) := binding.archivedTargets ()

/-- AI: Only the node that declares this field can supply its anchor. -/
def ClauseTree.bindFieldWithReader (tree : ClauseTree Component) (anchor : Option Anchor)
    (field : ClauseField Model Value) (base : LegalModel Model)
    (archive : Unit → List (LegalModel Model))
    (readTargets : CnLaw.LawSource.SourceText → FieldVersionPolicy → List (LegalModel Model))
    (identity : Terminology.TermId := ⟨field.name⟩)
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.RecordedWindow :=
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
  ⟨field, base.reading.source, archive, readTargets, location.map Prod.snd, String.join texts,
    location.map (·.1.1), (location.map (fun x => x.1.2 - x.1.1)).getD 0,
    ⟨identity, identity.declaration, fun _ => field.select base.expected⟩, admitsSource, windowFor⟩

/-- Existing explicit-archive entrance remains source compatible. -/
def ClauseTree.bindField (tree : ClauseTree Component) (anchor : Option Anchor)
    (field : ClauseField Model Value) (base : LegalModel Model)
    (targets : List (LegalModel Model))
    (identity : Terminology.TermId := ⟨field.name⟩)
    (windowFor : CnLaw.LawSource.Provision → Option CnLaw.TemporalValidity.RecordedWindow :=
      fun _ => none)
    (admitsSource : CnLaw.LawSource.SourceText → Bool := fun target =>
      target.provision.article == base.reading.source.provision.article &&
      target.provision.paragraph == base.reading.source.provision.paragraph) : AnchoredClauseField Model Value :=
  tree.bindFieldWithReader anchor field base (fun _ => targets) (fun _ _ => targets)
    identity windowFor admitsSource

/-- Read one exact registered law/edition, not every historical model. The
existing resolver subsequently verifies policy, exact full quotation and span. -/
def citationTargetsAt [DecidableEq Edition] [Hashable Edition]
    (lookup : CnLaw.Edition.PreparedWindowLookup Edition Time)
    (modelAt : Edition → Option (LegalModel Model))
    (citing : CnLaw.LawSource.SourceText) (policy : FieldVersionPolicy) :
    List (LegalModel Model) :=
  let selected := match policy with
    | .sameEdition => citing
    | .fixed target => target
  (do
    let .registered law := selected.provision.law | none
    let edition ← lookup.editionForReference? ⟨law, selected.provision.edition⟩
    modelAt edition).toList

/-- AI: The citing author supplies no target geometry, field or history separately. -/
def AnchoredClauseField.resolve? (binding : AnchoredClauseField Model Value)
    (citing : CnLaw.LawSource.SourceText) (policy : FieldVersionPolicy := .sameEdition) :
    Option (ClauseFieldUse Value) := do
  let some _ := binding.span | none
  let result ← binding.field.resolve? citing policy (binding.readTargets citing policy)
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

private def Article.reviewRowsAt (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    (edition : Edition) (reference : CnLaw.Edition.Reference)
    (insertions : List (Lean.Name × Option CnLaw.Edition.Reference))
    (branches : List (Lean.Name × List (Edition × Edition × List BranchMark))) [DecidableEq Edition] :
    List SentenceProjection :=
  (sourceSentenceKeys (article edition)).map fun (key, sentence) =>
    ⟨key, sentence.tree.reading.source, sentence.tree.tree, sentence.fieldUses.map (fun use =>
      ⟨use.reference.citing, use.reference.target, use.reference.field, use.reference.policy,
       sentence.tree.tree.uniqueSlotSpan? use.slot, use.readingId, use.readingLabel⟩), sentence.key,
       insertions.contains (sentence.key, some reference),
       (branches.flatMap fun (name, marks) => if name == sentence.key then
         marks.flatMap (fun (e, peer, ms) => if e == edition then
           (family.reference? peer).toList.flatMap fun ref => ms.map (ref, ·)
         else []) else [])⟩

/-- A selected printing uses exactly the same review rows as the archive;
an unregistered edition cannot silently select a different printing. -/
def Article.projectForReviewAt (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    (insertions : List (Lean.Name × Option CnLaw.Edition.Reference) := [])
    (branches : List (Lean.Name × List (Edition × Edition × List BranchMark)) := []) [DecidableEq Edition]
    (edition : Edition) : ArticleProjection :=
  ⟨match family.reference? edition with
   | some reference => article.reviewRowsAt family edition reference insertions branches
   | none => []⟩

def Article.projectForReview (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    (insertions : List (Lean.Name × Option CnLaw.Edition.Reference) := [])
    (branches : List (Lean.Name × List (Edition × Edition × List BranchMark)) := []) [DecidableEq Edition] :
    ArticleProjection :=
  ⟨family.registered.flatMap fun (edition, registered) =>
    article.reviewRowsAt family edition registered.reference insertions branches⟩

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

private def Article.readingRowsAt (article : Article Edition) (edition : Edition) :
    List SentenceReadingProjection :=
  (sourceSentenceKeys (article edition)).filterMap fun (key, sentence) =>
    if sentence.subreadings.isEmpty then none
    else some ⟨key, sentence.tree.reading.source, sentence.subreadings, sentence.key⟩

def Article.projectReadingsAt (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    [DecidableEq Edition] (edition : Edition) : List SentenceReadingProjection :=
  if (family.reference? edition).isSome then article.readingRowsAt edition else []

def Article.projectReadings (article : Article Edition) (family : CnLaw.Edition.Family Edition) :
    List SentenceReadingProjection :=
  family.registered.flatMap fun (edition, _) => article.readingRowsAt edition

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

/-- A checked view of an already selected model. Both compact and old
materialized histories use exactly the same adapted mapping and prepared layout. -/
def ArticleSentence.atSelectedModel? {Value : Type} {Component : Type u}
    (key : Lean.Name) {base : LegalModel Value} (sourced : LegalModel Value)
    (mapping : OrderedSourceMapping base Component) (layout : Layout)
    (adapt : List (SourceComponent Component) → CnLaw.LawSource.SourceText → List (SourceComponent Component))
    (interpretations : Component → List ArticleSubreading := fun _ => [])
    (fieldUses : CnLaw.LawSource.SourceText → List ArticleFieldUse := fun _ => [])
    (nodeReadings : CnLaw.LawSource.SourceText → List (Nat × ArticleSubreading) := fun _ => [])
    (prepared : Option (PreparedReviewLayout layout (mapping.components.map SourceComponent.text)) := none)
    (generatedReview : Bool := false) : Option (RetainedSentenceBinding Value) :=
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
  (versions.ruleAt? edition).bind fun sourced =>
    atSelectedModel? key sourced mapping layout adapt interpretations fieldUses nodeReadings
      prepared generatedReview

/-- AI: Verify the independently sourced edition and quotation before evaluating
the typed model on the selected tree. The same tree supplies review and references. -/
private def ArticleSentence.selectedTreeBinding? {Edition Value : Type} {Component : Type u}
    (key : Lean.Name) (reference : Option CnLaw.Edition.Reference)
    (authored : ClauseTree Component) (reading : ConceptReading)
    (evaluate : Edition → ClauseTree Component → Option Value)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option (RetainedSentenceBinding Value) :=
  if !Versioned.namedProjectionMatchesReference reference reading then none else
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

private def ArticleSentence.retainedTreeBinding? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] (key : Lean.Name) (family : CnLaw.Edition.Family Edition)
    (syntaxAt : RetainedNode Edition Component)
    (readingAt : Edition → Option ConceptReading)
    (evaluate : Edition → ClauseTree Component → Option Value)
    (edition : Edition) (interpretations : Component → List ArticleSubreading := fun _ => []) :
    Option (RetainedSentenceBinding Value) :=
  match readingAt edition, (syntaxAt edition).join with
  | some reading, some authored =>
    let source := reading.source
    if authored.checkedSourceQuotation? source.provision.article source.provision.paragraph ==
        some source.quotation then
      selectedTreeBinding? key (family.reference? edition) authored reading evaluate edition interpretations
    else none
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
  /-- The edition's source and selected native tree travel together. Source-only
  locators carry no tree; an authored model must have one. -/
  selectionAt : Edition → Option (Option (ClauseTree Component) × ConceptReading)
  evaluate : Edition → ClauseTree Component → Option Value

def RetainedSource.readingAt (source : RetainedSource Edition Component Value) (edition : Edition) :
    Option ConceptReading := (source.selectionAt edition).map Prod.snd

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
    [DecidableEq Edition] [Hashable Edition] (lookup : CnLaw.Edition.PreparedWindowLookup Edition Time)
    (addressAt : Edition → Option (CnLaw.ArticleId × String))
    (syntaxAt : RetainedNode Edition Component)
    (interpretation : RetainedInterpretation Edition Component Value) :
    RetainedSource Edition Component Value :=
  ⟨fun edition =>
    match (syntaxAt edition).join with
    | none => none
    | some tree => do
      let some reference := lookup.referenceFor? edition | none
      let some (article, paragraph) := addressAt edition | none
      let some quotation := tree.checkedSourceQuotation? article paragraph | none
      return (some tree, {
        source := CnLaw.LawSource.SourceText.inEdition reference article paragraph quotation
        methods := interpretation.methods
        conclusion := interpretation.conclusion
        scopeNote := interpretation.scopeNote }),
   interpretation.evaluate⟩

/-- An edition belongs to a declared source only when exactly one address applies. -/
def RetainedSource.addressInWindows {Edition Address : Type} [DecidableEq Edition] [Hashable Edition]
    (windows : List (List Edition × Address)) (edition : Edition) : Option Address :=
  match windows.filterMap (fun (editions, paragraph) =>
    if editions.contains edition then some paragraph else none) with
  | [paragraph] => some paragraph
  | _ => none

/-- Each explicit printed address range has one reusable membership index.
An ambiguous overlap still returns no address; a gap is never filled. -/
private def RetainedSource.addressInWindowsIndexed {Edition Address : Type} [DecidableEq Edition] [Hashable Edition]
    (windows : List (List Edition × Address)) : Edition → Option Address :=
  let domains := windows.map fun (editions, address) => (CnLaw.Edition.EditionOrdinals.from editions, address)
  fun edition => match domains.filterMap (fun (domain, address) =>
      if domain.contains edition then some address else none) with
    | [address] => some address
    | _ => none

private theorem RetainedSource.addressInWindowsIndexed_eq [DecidableEq Edition] [Hashable Edition]
    (windows : List (List Edition × Address)) (edition : Edition) :
    addressInWindowsIndexed windows edition = addressInWindows windows edition := by
  unfold addressInWindowsIndexed addressInWindows
  rw [List.filterMap_map]
  congr 1
  apply congrArg (fun f => windows.filterMap f)
  funext row
  rcases row with ⟨eds, addr⟩
  change (if (CnLaw.Edition.EditionOrdinals.from eds).contains edition then some addr else none) =
    (if eds.contains edition then some addr else none)
  rw [CnLaw.Edition.EditionOrdinals.contains_eq]
  rfl

@[csimp] theorem RetainedSource.addressInWindows_compiled : @addressInWindows = @addressInWindowsIndexed := by
  funext Edition Address dec hash windows edition
  exact (addressInWindowsIndexed_eq windows edition).symm

/-- Infer the edition type for the first reading from the law's registered family. -/
def RetainedSource.baseParagraph {Edition : Type} (_ : CnLaw.Edition.Family Edition)
    (paragraphAt : Edition → Option String) (edition : Edition) : String :=
  (paragraphAt edition).getD ""

/-- A model query uses the selected node and authored reading. It does not
construct a review projection or compare the text with an archive. -/
private def RetainedSource.nativeReadingAt? [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition) :
    Option (ClauseTree Component × ConceptReading) :=
  if scope.ordinals.contains edition then
    match source.selectionAt edition with
    | some (some tree, reading) =>
      if Versioned.namedProjectionMatchesReference (scope.lookup.referenceFor? edition) reading then some (tree, reading) else none
    | _ => none
  else none

/-- An article-wide selected source is an ordinary verified source query with
an erased semantic value. The source identity, candidate origins and selected
provision have exactly the same representation as every other source query. -/
abbrev NativeSentenceSource := SourceQuery ReviewTypeBinding Unit

def RetainedSource.nativeSentenceAt? {Edition Value : Type}
    [DecidableEq Edition] [Hashable Edition] (key : Lean.Name)
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition ReviewTypeBinding Value) (edition : Edition) :
    Option NativeSentenceSource := do
  let (tree, reading) ← source.nativeReadingAt? scope edition
  return SourceQuery.forNode tree reading key ()

def SourceQuery.nativeSentence (query : SourceQuery ReviewTypeBinding Value) : NativeSentenceSource :=
  { tree := query.tree, reading := query.reading, name := query.name, value := (),
    syntaxOrigins := query.syntaxOrigins, selectedProvision := query.selectedProvision,
    originCertificate := query.originCertificate }

private def RetainedSource.declaredSelection? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition) :
    Option (ClauseTree Component × LegalModel Value) :=
  match source.nativeReadingAt? scope edition with
  | some (tree, reading) => (source.evaluate edition tree).map fun value => (tree, ⟨reading, value⟩)
  | none => none

def RetainedSource.declaredModelAt? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition) : Option (LegalModel Value) :=
  (source.declaredSelection? scope edition).map Prod.snd

/-- A constant evaluator can expose its checked judgment without reducing its
source selection. The actual selected model is still the evidence boundary. -/
theorem RetainedSource.declaredModelAt_expected_of_constant
    {Edition Value : Type} {Component : Type u} [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition)
    (value : Value) (constant : ∀ tree, source.evaluate edition tree = some value)
    (ready : (declaredModelAt? scope source edition).isSome = true) :
    ((declaredModelAt? scope source edition).get ready).expected = value := by
  have selectedEq (selected : Option (LegalModel Value)) (ok : selected.isSome = true) :
      selected = some (selected.get ok) := by
    cases selected with
    | none => simp at ok
    | some model => rfl
  have actual := selectedEq (declaredModelAt? scope source edition) ready
  cases found : source.nativeReadingAt? scope edition with
  | none =>
    simp [declaredModelAt?, declaredSelection?, found] at ready
  | some pair =>
    obtain ⟨tree, reading⟩ := pair
    have selected : declaredModelAt? scope source edition = some ⟨reading, value⟩ := by
      simp [declaredModelAt?, declaredSelection?, found, constant]
    exact congrArg LegalModel.expected (Option.some.inj (actual.symm.trans selected))

/-- Expose the value definitionally for a proved constant evaluator; the
reading, existence evidence and selected edition remain those of the same
reader. This does not return a value for an absent or unresolved selection. -/
def RetainedSource.constantModelKnown
    {Edition Value : Type} {Component : Type u} [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition)
    (value : Value) (_constant : ∀ tree, source.evaluate edition tree = some value)
    (ready : (declaredModelAt? scope source edition).isSome = true) : LegalModel Value :=
  ⟨((declaredModelAt? scope source edition).get ready).reading, value⟩

theorem RetainedSource.constantModelKnown_eq_selected
    {Edition Value : Type} {Component : Type u} [DecidableEq Edition] [Hashable Edition]
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition)
    (value : Value) (constant : ∀ tree, source.evaluate edition tree = some value)
    (ready : (declaredModelAt? scope source edition).isSome = true) :
    constantModelKnown scope source edition value constant ready =
      (declaredModelAt? scope source edition).get ready := by
  have h := declaredModelAt_expected_of_constant scope source edition value constant ready
  unfold constantModelKnown
  rw [← h]

/-- Both model access and generated queries consume one edition selection,
including its actual typed tree and printed source. -/
def RetainedSource.declaredQueryAt? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (name : Lean.Name) (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value)
    (edition : Edition) : Option (SourceQuery Component (LegalModel Value)) :=
  (source.declaredSelection? scope edition).map fun (tree, model) => SourceQuery.forModel tree name model

def ArticleSentence.declaredViewBinding? {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (key : Lean.Name) (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition) :
    Option (RetainedSentenceBinding Value) :=
  match source.nativeReadingAt? scope edition with
  | some (tree, reading) => selectedTreeBinding? key (scope.lookup.referenceFor? edition) tree reading source.evaluate edition
  | none => none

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
      let some ref := family.reference? edition | none
      let some number := retainedNumber? base.provision ref.key links | none
      let some source := locate ref number base.quotation | none
      if (source.provision.law == .registered ref.instrument &&
        source.provision.law == base.provision.law &&
        source.provision.edition == ref.key &&
        source.provision.article == number &&
        !source.provision.paragraph.isEmpty &&
        (ref.key != base.provision.edition || source.provision.paragraph == base.provision.paragraph) &&
        source.quotation == base.quotation) then
        return (none, { base.reading with source := source })
      else none,
   fun _ _ => some base.expected⟩

/-- AI: The selected edition tree supplies exact wording; the independent
archive supplies its printed address. No reuse by normalized text, ambiguous
locations, or a guessed previous paragraph. Evaluation still uses the checked
tree, not a model copied from the source index. -/
def RetainedSource.fromPrintedTree {Edition Value : Type} {Component : Type u} [DecidableEq Edition] [Hashable Edition]
    (lookup : CnLaw.Edition.PreparedWindowLookup Edition Time) (archive : CnLaw.LawSource.PrintedSentenceIndex)
    (article : CnLaw.ArticleId) (syntaxAt : RetainedNode Edition Component)
    (conclusion scopeNote : String) (evaluate : Edition → ClauseTree Component → Option Value) :
    RetainedSource Edition Component Value :=
  ⟨fun edition =>
    match (syntaxAt edition).join with
    | none => none
    | some tree => do
      let some reference := lookup.referenceFor? edition | none
      let quotation := String.join ((ClauseTree.components tree).map SourceComponent.text)
      let some source := archive.find? reference article quotation | none
      if tree.checkedSourceQuotation? source.provision.article source.provision.paragraph == some source.quotation then
        return (some tree, { source := source, methods := [.literal], conclusion := conclusion, scopeNote := scopeNote })
      else none,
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

/-- Check that every claimed retained edition supplies an exact tree and its
typed model. The checked sub-tree, not a source span count, is the witness. -/
def ArticleSentence.retainedCoverage {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (key : Lean.Name) (scope : CnLaw.Edition.QueryScope Edition Time) (source : RetainedSource Edition Component Value) : Bool :=
  !scope.ordinals.editions.isEmpty && scope.ordinals.editions.all (fun edition =>
    (declaredViewBinding? key scope source edition).isSome)

/-- The covered source has a single native selection for both its model and
review. Coverage never substitutes a different syntax plan. -/
def ArticleSentence.checkedRetainedSourceFor {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (key : Lean.Name) (scope : CnLaw.Edition.QueryScope Edition Time) (source : RetainedSource Edition Component Value)
    (_covered : retainedCoverage key scope source = true := by decide) :
    Edition → Option (RetainedSentenceBinding Value) :=
  declaredViewBinding? key scope source

/-- A named edition already covered by the authoring check has a total typed accessor. -/
def ArticleSentence.checkedRetainedModelAt {Edition Value : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (key : Lean.Name) (scope : CnLaw.Edition.QueryScope Edition Time) (source : RetainedSource Edition Component Value)
    (edition : CnLaw.Edition.Selection scope.ordinals.editions)
    (covered : retainedCoverage key scope source = true := by decide) : LegalModel Value :=
  let selected := checkedRetainedSourceFor key scope source covered edition.val
  have ready : selected.isSome = true := by
    unfold retainedCoverage at covered
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp covered).2 edition.val edition.property
  (selected.get ready).model

/-- AI: Occurrences must follow the verified, selected tree: the same stable
term can move, and a later insertion must not appear in an earlier edition.
This is an edition-specific view, not a second global term declaration. -/
def ArticleSentence.retainedTermEntries [DecidableEq Edition] [Hashable Edition]
    (lookup : CnLaw.Edition.PreparedWindowLookup Edition Time)
    (syntaxAt : RetainedNode Edition ReviewTypeBinding)
    (verified : Edition → Option ArticleSentence) (edition : Edition) : List Terminology.Entry :=
  match verified edition, (syntaxAt edition).join with
  | some sentence, some node =>
    let windows := lookup.recordedWindows [edition]
    (node.termEntries sentence.tree.reading.source 0).2.map
      (fun entry => { entry with recordedWindows := windows })
  | _, _ => []

/-- AI: Resolve the retained edition before constructing its sentence views. Only the
source-window operation uses day precision; the authored reading filter receives the full instant. -/
def Article.atInstant [DecidableEq Edition] [Hashable Edition] [LT Time]
    [DecidableRel ((· < ·) : Time → Time → Prop)] [basis : CnLaw.TemporalValidity.BoundaryClock Time]
    (article : Article Edition) (family : CnLaw.Edition.Family Edition)
    (evidence : List (CnLaw.Edition.WindowEvidence Edition Time))
    (editions : List Edition) (clock : CnLaw.TemporalValidity.EditionClock Instant)
    (readingAt : ConceptReading → Instant → Bool) : Instant → List ArticleSentence :=
  let lookup := family.prepareWindowLookup basis evidence
  let index := lookup.windowIndex editions
  fun instant =>
  match clock.boundaryAt? basis.basis instant with
  | none => []
  | some point =>
    let validReference := fun ref =>
      match (lookup.windowForReference? ref).bind basis.recordedWindow? with
      | none => false
      | some window => window.statusAt? clock instant == some .inForce
    match index.selectionAtObservation point with
    | .unique edition current => (article edition).filterMap fun clause =>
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
  if node.hasSelectedProvision && sentence.hasSelectedProvision &&
    node.reading.source.provision.law == sentence.reading.source.provision.law &&
    node.reading.source.quotation == sentence.reading.source.quotation &&
    node.tree.grammar == sentence.tree.grammar then
    match node.tree.fieldOccurrence? node.name, sentence.tree.fieldOccurrence? node.name with
    | some (original, _), some (selected, _) =>
      if original == selected && node.syntaxOrigins == sentence.syntaxOrigins then
        some ⟨sentence.tree, sentence.reading, node.name, node.value, sentence.syntaxOrigins, none,
          sentence.selectedProvision, sentence.originCertificate⟩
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

/-- The tree selected for an edition-local interpretation. It is available
only while that interpretation supplies the value of the retained model. -/
class RetainedModelContext where
  tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding

/-- A selected word follows the real edition tree and, where the compiler
has a lexical anchor, that same occurrence. The existing retained reader
validates the selected syntactic role before supplying its typed value. -/
def SourceQuery.retainedNodeIn? (sentence : SourceQuery Component (LegalModel Model))
    (name : Lean.Name) (slot : Option Lean.Name) (value : Value) :
    Option (SourceQuery Component Value) := do
  let some (_, part) := sentence.tree.fieldOccurrence? name | none
  if let some key := slot then
    unless part.value.cat.anchor.any (·.slot == key) do none
  unless sentence.hasSelectedProvision do none
  return SourceQuery.forNode sentence.tree sentence.reading name value

/-- If the actual retained sentence value is a projection of its checked
payload plan, a successful root query retains that exact projection. -/
theorem RetainedSource.declaredQueryAt_payload {Edition Value Payload : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (name : Lean.Name)
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition)
    (payloads : ClauseTree Component → Option Payload) (project : Payload → Value)
    (evaluate : ∀ tree, source.evaluate edition tree = (payloads tree).map project)
    (sentence : SourceQuery Component (LegalModel Value))
    (selected : source.declaredQueryAt? name scope edition = some sentence) :
    (payloads sentence.tree).map project = some sentence.value.expected := by
  unfold declaredQueryAt? declaredSelection? at selected
  cases native : source.nativeReadingAt? scope edition with
  | none => simp [native] at selected
  | some actual =>
    obtain ⟨tree, reading⟩ := actual
    cases payload : payloads tree with
    | none => simp [native, evaluate tree, payload] at selected
    | some value =>
      have exactSentence : SourceQuery.forModel tree name ⟨reading, project value⟩ = sentence := by
        simpa [native, evaluate tree, payload, Option.map_some] using selected
      subst sentence
      simp [SourceQuery.forModel, SourceQuery.forNode, payload]

/-- Reusing an exact root field is extensionally the previous named query
that re-ran the same plan, including absent source or absent payload. -/
theorem RetainedSource.namedQuery_reusesRoot {Edition Value Payload : Type} {Component : Type u}
    [DecidableEq Edition] [Hashable Edition] (name field : Lean.Name) (slot : Option Lean.Name)
    (scope : CnLaw.Edition.QueryScope Edition Time)
    (source : RetainedSource Edition Component Value) (edition : Edition)
    (payloads : ClauseTree Component → Option Payload) (project : Payload → Value)
    (evaluate : ∀ tree, source.evaluate edition tree = (payloads tree).map project) :
    (match source.declaredQueryAt? name scope edition with
     | none => none
     | some sentence => SourceQuery.retainedNodeIn? sentence field slot sentence.value.expected) =
    (match source.declaredQueryAt? name scope edition with
     | none => none
     | some sentence => match payloads sentence.tree with
       | none => none
       | some value => SourceQuery.retainedNodeIn? sentence field slot (project value)) := by
  cases selected : source.declaredQueryAt? name scope edition with
  | none => rfl
  | some sentence =>
    have exact := source.declaredQueryAt_payload name scope edition payloads project evaluate sentence selected
    cases payload : payloads sentence.tree with
    | none => simp [payload] at exact
    | some value =>
      have equal : project value = sentence.value.expected := by simpa [payload] using exact
      simp [payload, equal]

end CnLaw.Syntax
