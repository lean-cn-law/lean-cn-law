import CnLaw.Kernel.Syntax.Compiler.Grammar
import CnLaw.Kernel.Syntax.Reference.Interpretations
import CnLaw.Kernel.Temporal.Edition.Range

namespace CnLaw.Syntax

open Lean

/-! Compiler implementation; the stable author-facing entry is `CnLaw.Syntax.Article`. -/

macro_rules
  | `(use_term $termId:term => $node:term) => `(ClauseTree.terminology $node $termId false [])

partial def registersTermModels (tree : Syntax) : Bool :=
  tree.isOfKind `CnLaw.Syntax.articleRegisterTermModels ||
    (match tree with | .node _ _ args => args.any registersTermModels | _ => false)

macro_rules
  | `(register_term_models $termId:term models $catalogue:term => $node:term) =>
    `(ClauseTree.terminology $node $termId false $catalogue)

/-- AI: A relocated definition can retain its published root-qualified declaration
name. Ordinary surface identifiers still belong to their own sentence. -/
def termExportName (sentence authored : Name) : Name :=
  if (`_root_).isPrefixOf authored then authored else sentence ++ authored

partial def bindTermExports (mapping : Name) (tree : Syntax) :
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

/-- AI: A sentence may name the reading it declares for reuse by its own nodes
and by a later sentence. A named reading also exposes its retained variants for
the exact family and editions bound by this sentence. -/
def bindNamedSource (name : TSyntax `ident) (evidence : TSyntax `term)
    (family : TSyntax `ident) (editions : TSyntax `term)
    (articleWindows : Option ((TSyntax `ident) × (TSyntax `term)))
    (commands : Array (TSyntax `command)) (prepared : Option Ident := none) :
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
      let registeredLookup ← match prepared with
        | some known => pure (⟨known.raw⟩ : TSyntax `term)
        | none => `(CnLaw.Edition.Family.prepareWindowLookup $registeredFamily inferInstance $windows)
      let context := mkIdentFrom name (name.getId.str "editionContext")
      let context ← `(@[legal_auxiliary "AI: cite this named reading with its exact registered edition window"]
        private def $context
            (witnessed : (CnLaw.LegalModel.preparedEditionWindowFor? $registeredLookup
              ($name).source.provision).isSome = true := by decide) :
            CnLaw.LegalModel.RequiredEditionContext :=
          ⟨($name).source, (CnLaw.LegalModel.preparedEditionWindowFor? $registeredLookup
            ($name).source.provision).get witnessed⟩)
      let lookup ← if family.getId == registeredFamily.getId then pure registeredLookup
        else `(CnLaw.Edition.Family.prepareWindowLookup $family inferInstance $windows)
      let retainedWindow := mkIdentFrom name (name.getId.str "retainedWindow")
      let retainedWindow ← `(@[legal_auxiliary "AI: the window of the editions actually retained by this reading"]
        private def $retainedWindow
            (witnessed : (CnLaw.Edition.PreparedWindowLookup.retainedWindow? $lookup $editions).isSome = true := by decide) :=
          (CnLaw.Edition.PreparedWindowLookup.retainedWindow? $lookup $editions).get witnessed)
      pure ((commands.push context).push retainedWindow)
  return (⟨name.raw⟩, commands)

partial def findGeneratedModelField (stx : Syntax) : Option Syntax :=
  if stx.isOfKind `Lean.Parser.Command.structSimpleBinder then some stx
  else stx.getArgs.findSome? findGeneratedModelField

partial def replaceGeneratedModelFields (fields : Array Syntax) : Syntax → Syntax
  | .node info kind args =>
    if args.size == 1 && args[0]!.isOfKind `Lean.Parser.Command.structSimpleBinder then
      .node info kind fields
    else .node info kind (args.map (replaceGeneratedModelFields fields))
  | other => other

/-- AI: Infer a time-dependent field's type from its already typed node. -/
abbrev composedFieldAt {Field : Type → Type} (_ : (Instant : Type) → Field Instant)
    (instant : Type) : Type := Field instant
-- No parser produces this marker. It carries an output decision between lowering passes.
def generatedOutput : Option (TSyntax `generatedModelOutput) :=
  some ⟨Syntax.node .none `CnLaw.Syntax.generatedModelOutput #[]⟩

def exportedValueName (termName : Name) : Name := termName.str "exportedModel"

def modelExportName (termName : TSyntax `ident) : TSyntax `ident :=
  mkIdentFrom termName (exportedValueName termName.getId)

private def reuseEditionEvidence (scope : Option (TSyntax `term)) (site : Syntax) :
    MacroM (TSyntax `term) := do
  let some editions := scope |
    Macro.throwErrorAt site "typed use_term requires registered editions"
  return editions

/-- Parentheses from earlier author files are accepted as ordinary Lean grouping. -/
def articleModelTerm? (s : Syntax) : Option (TSyntax `term) :=
  if s.isOfKind `CnLaw.Syntax.articleNodeModel then some ⟨s⟩
  else if let `(($body:term)) := (⟨s⟩ : TSyntax `term) then
    if body.raw.isOfKind `CnLaw.Syntax.articleNodeModel then some body else none
  else none

/-- Follow the explicit interpretation offers and renderer of a model
chain. A term reference or export on a word can interpret its whole tree. -/
partial def rendersModelTree (term : TSyntax `term) : Bool :=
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
def markWordModel (model : TSyntax `term) : TSyntax `term :=
  ⟨Syntax.node .none `loweredWordModel #[model.raw]⟩

def wordModel? (s : Syntax) : Option (TSyntax `term) :=
  if s.isOfKind `loweredWordModel then some ⟨s[0]⟩ else none

private def checkPhraseModel (tree : TSyntax `term) : MacroM Unit := do
  let `(model $[$role:generatedModelOutput]? $_:ident $[: $ty:term]? := $_:term
      $[at_slot $anchor:term]? $[, $offer:term]? => $_:term) := tree |
    Macro.throwErrorAt tree "invalid node model"
  if let some anchor := anchor then
    Macro.throwErrorAt anchor "at_slot belongs to a word model"
  if role.isSome && offer.isSome then
    Macro.throwErrorAt tree "a phrase root field cannot declare an interpretation offer"

def nodeValueType (ty : Option (TSyntax `term)) (value : TSyntax `term) :
    MacroM (TSyntax `term) := do
  if let some ty := ty then
    unless ty.raw.isOfKind ``Lean.Parser.Term.hole do return ty
  `(type_of% $value)

/-- Inferred payloads were lowered with a type_of% copy of their own value.
Elaborate that proof-bearing value once, using Lean's ordinary inferred
definition. An authored explicit type (or a different type expression)
continues to supply the expected type exactly as before. -/
def namedPayloadDeclaration (bound : Ident) (ty value : TSyntax `term)
    (description : TSyntax `str) : MacroM (TSyntax `command) := do
  if let `(type_of% $inferred:term) := ty then
    if inferred.raw == value.raw then
      return ← `(@[formalized_node_payload, legal_auxiliary $description:str]
        def $bound := $value)
  `(@[formalized_node_payload, legal_auxiliary $description:str]
      def $bound : $ty := $value)

def lowerNodeModel (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let `(model $[$role:generatedModelOutput]? $name:ident $[: $ty:term]? := $value:term
      $[at_slot $anchor:term]? $[, $offer:term]? => $body:term) := tree |
    Macro.throwErrorAt tree "invalid node model"
  if offer.isSome || rendersModelTree body then
    checkPhraseModel tree
    return tree
  let ty ← nodeValueType ty value
  return markWordModel (← `(model $[$role:generatedModelOutput]? $name:ident : $ty := $value
    $[at_slot $anchor]? => $body))

structure OwnedOrganizationWord where
  id : TSyntax `ident
  key : TSyntax `str
  spelling : TSyntax `str
  /-- A present interpretation list makes this a category, never a concrete OrgId. -/
  categoryReadings : Option (TSyntax `term) := none

-- Internal lowering marker; only a lexical leaf with its own export creates it.
/-- AI: Typed data and model role from the authored node; only words can carry a citation slot. -/
structure NamedModelWord where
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
partial def mentionsBinding (name : Name) (stx : Syntax) : Bool :=
  stx.getId == name || stx.getArgs.any (mentionsBinding name)

private partial def isExportedModelWord (s : Syntax) : Bool :=
  (wordModel? s).isSome ||
    (match (⟨s⟩ : TSyntax `term) with
    | `(owned_organization_word% $_:str in $inner:term) | `(($inner:term)) => isExportedModelWord inner.raw
    | _ => false)

def hasWordReviewValue (fields : TSyntaxArray ``Lean.Parser.Term.structInstField) : Bool :=
  fields.any fun field =>
    let head := field.raw[0][0]
    if head.isIdent then head.getId.eraseMacroScopes.getRoot == `value
    else head.isNatLit? == some 4  -- SourceComponent.value is the fourth field.

/-- A word alias with review fields uses the unique exported value. A phrase
continuation or an explicit choice of readings belongs to bindModelPhrases. -/
def namedTermWord? (tree : Syntax) (scope : Option (TSyntax `term)) :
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

/-- One declaration reader for the actual direct alias; a function which
computes an equal value is not a direct source reference. -/
def directSourceDeclaration? (env : Environment) (node : Name) : Option Name := do
  let some (.defnInfo info) := env.find? node | none
  let .const target _ := info.value.consumeMData | none
  return target

open Elab Term in
/-- The same typed declaration selected by the generated reference query is
registered on the actual citing node. No target tree is loaded here. -/
elab "direct_source_target% " declaration:ident : term => do
  -- The same lowering also registers forward phrase/model names before
  -- their declarations exist. Only a resolved actual constant certifies
  -- an alias; an unresolved name contributes no reference evidence.
  let candidate ← withoutModifyingState (observing? (withoutErrToSorry
    (realizeGlobalConstNoOverloadWithInfo declaration)))
  let env ← getEnv
  let target := candidate.bind (directSourceDeclaration? env)
  return Lean.toExpr target

/-- Word and phrase payloads are registered by the same Lean type
check. Non-identity models contribute their declared names only; the exact
reference type, not a name or automatic coercion, establishes a referent. -/
def sourcePayloadTerm (declaration : Ident) (value : TSyntax `term) :
    MacroM (TSyntax `term) :=
  `(SourcePayloadBinding.mk (some ``$declaration)
    (by first | exact some (ClauseTree.SourceObjectIdentity.identity $value) | exact none)
    (by first | exact some (ClauseTree.SourceObjectReference.reference $value) | exact none)
    (by first | exact some (ClauseTree.SourceAtomicValue.meaning $value) | exact none))

private def markSourcePayload (node : TSyntax `term) (bound : Ident) :
    MacroM (TSyntax `term) := do
  let payload ← sourcePayloadTerm bound (← `($bound))
  `(let payload := $payload
    ClauseTree.withDirectSourceReference
      (ClauseTree.withSourcePayload (ClauseTree.withModelNames $node [``$bound]) ``$bound
        payload.identity payload.referent payload.meaning) ``$bound (direct_source_target% $bound))

/-- AI: Collect and lower named words in source order. No traversal per model field. -/
partial def lowerNamedModelWords (required : NameSet) (projections : Name → Bool × Bool) (mapping : Name) (tree : Syntax)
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
      let (node, loweredWords) ← lowerNamedModelWords required projections mapping body.raw
        (words.push ⟨name, bound, ty, value, role.isSome, none, none, none, none⟩) ownedSpelling scope
      -- The generated payload belongs to this actual phrase even when
      -- no review continuation or external citation happens to mention it.
      -- The declaration identity does not require evaluating its model.
      let node : TSyntax `term := ⟨node⟩
      let marked ← markSourcePayload node bound
      return (marked.raw, loweredWords)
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
    -- Semantic role markers belong to the actual model-bearing node,
    -- rather than its display record or a second list on the sentence.
    let (render, relationSlot) ← match render with
      | `({ $fields:structInstField,* }) => do
        let mut regular := #[]
        let mut slot : Option (TSyntax `term) := none
        for field in fields.getElems do
          if let `(Lean.Parser.Term.structInstField| relationSlot := $value:term) := field then
            if slot.isSome then Macro.throwErrorAt field "duplicate relation slot"
            slot := some value
          else regular := regular.push field
        let review ← `({ $regular:structInstField,* })
        pure (review, slot)
      | _ => pure (render, none)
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
    let lowered ← markSourcePayload lowered bound
    let lowered ← match relationSlot with
      | some slot => `(ClauseTree.withRelationSlot $lowered $slot)
      | none => pure lowered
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
    MacroM (TSyntax `term × TSyntax `command × Option (TSyntax `term) × Ident) := do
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
  return (body, declaration, offer, bound)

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

partial def collectAuthoredCompetitions (mapping : Name) (tree : Syntax) :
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
  let (body, declaration, offer, bound) ← lowerPhraseModel mapping inputs tree
  let (body, nested, offers) ← phraseModelChain mapping inputs body.raw
  let marked ← markSourcePayload ⟨body⟩ bound
  return (marked.raw, #[declaration] ++ nested, offer.toArray ++ offers)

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
def verifyModelRead (target source : Ident) (message : String) : MacroM (TSyntax `command) := do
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

partial def bindModelPhrases (functions : NameSet) (mapping : Name) (inputs : Array NamedModelWord) (tree : Syntax)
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
    let (body, declaration, offer, bound) ← lowerPhraseModel mapping inputs tree
    if offer.isSome then
      Macro.throwErrorAt tree "place the interpretation inside the term export or reference of its own syntax node"
    let (body, nested) ← bindModelPhrases functions mapping inputs body.raw scope
    let marked ← markSourcePayload ⟨body⟩ bound
    return (marked.raw, #[declaration] ++ nested)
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

end CnLaw.Syntax
