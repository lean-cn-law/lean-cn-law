import CnLaw.Kernel.Syntax.Compiler.Bindings
import CnLaw.Kernel.Syntax.Query.Effects

namespace CnLaw.Syntax

open Lean

/-! Compiler implementation; the stable author-facing entry is `CnLaw.Syntax.Article`. -/

def nodeWindowBounds (window : TSyntax `articleNodeWindow) :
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
  else if attachment.isSome || [`NOUN, `VERB, `ADJ, `PROPN, `PRON].contains tag.getId then
    let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
    let attachment := attachment.getD (mkIdentFrom tag `projection)
    let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
    let children ← children.mapM fun child => `(ltree% $child)
    `(ClauseTree.nativePhrase $pos $attachment [$children,*])
  else `(ltree% [$tag $children*])

def lowerDependency (tree : TSyntax `term)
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

def articleIdValue (source : TSyntax `articleSourceNumber) : MacroM CnLaw.ArticleId := do
  match source with
  | `(articleSourceNumber| $number:num) => return .ordinary number.getNat
  | `(articleSourceNumber| $label:str) =>
      let some article := CnLaw.ArticleId.parseKey? label.getString |
        Macro.throwErrorAt label "invalid printed article identity"
      return article
  | _ => Macro.throwErrorAt source "expected an article identity"

def articleIdTerm (source : TSyntax `articleSourceNumber) : MacroM (TSyntax `term) := do
  let article ← articleIdValue source
  match article.extension with
  | .plain => `(CnLaw.ArticleId.ordinary $(quote article.base))
  | .inserted suffix _ => `(CnLaw.ArticleId.inserted $(quote article.base) $(quote suffix))
  | .dotted label _ => `(CnLaw.ArticleId.dotted $(quote article.base) $(quote label))

def positionTerm (spelling : TSyntax `str) : MacroM (TSyntax `term) := do
  match CnLaw.LawSource.ArticlePosition.parse? spelling.getString with
  | some .article => `(CnLaw.LawSource.ArticlePosition.article)
  | some (.paragraph label) => `(CnLaw.LawSource.ArticlePosition.paragraph $(quote label))
  | some (.sentence label ordinal nodes) =>
    `(CnLaw.LawSource.ArticlePosition.sentence $(quote label) $(quote ordinal) $(quote nodes))
  | none => Macro.throwErrorAt spelling "invalid structural source address"

def optionalArticleIdTerm (source : Option (TSyntax `articleSourceNumber)) :
    MacroM (TSyntax `term) := do
  match source with
  | none => `((none : Option CnLaw.ArticleId))
  | some number =>
    let identity ← articleIdTerm number
    `(some $identity)

def phraseSource? (spec : TSyntax `articlePhraseExport) :
    Option (Option (TSyntax `articleSourceNumber) × TSyntax `articleSourceParagraph) :=
  -- Lookahead only disambiguates the quoted article identity from a
  -- relative position. It adds no syntax node to the source export.
  if spec.raw.isOfKind `CnLaw.Syntax.articlePhraseSource then
    some (some ⟨spec.raw[1]⟩, ⟨spec.raw[2]⟩)
  else if spec.raw.isOfKind `CnLaw.Syntax.articleRelativePhraseSource then
    some (none, ⟨spec.raw[1]⟩)
  else none

private def withPhraseNote (tree : ClauseTree Component) (note : PhraseReview) :
    ClauseTree Component :=
  ClauseTree.annotate (fun c => { c with note := some note }) tree

def splitPhraseFields (annotation : TSyntax `term) :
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

def attachPhraseReview (tree : TSyntax `term)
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
partial def writtenQuotation (stx : Syntax) : String :=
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

inductive IndentedParentRelation where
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

/-- Only the path to this word determines whether the sentence's full edition
scope is valid. A window on a sibling does not shorten it. Unknown or opaque
branches cannot certify a stable export. -/
partial def stableWordExport (key : Name) (line : TSyntax `articleIndentedLine) : Bool :=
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

def exportedWordDeclaration (words : Array NamedModelWord) (mapping : Name) (word : NamedModelWord)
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

/-- A dated connective in an already checked logical condition group
belongs to the two actual adjacent operands. A connective may disappear
with either operand, but cannot remain when neither neighbouring operand
is selected. It supplies no additional condition or model. -/
def windowedConditionCoordinator (children : Array (TSyntax `articleIndentedLine))
    (operands : Array Bool) (index : Nat) (window : TSyntax `articleNodeWindow) : Bool := Id.run do
  unless index > 0 && index + 1 < children.size &&
      children[index]!.raw[1].getId == `CCONJ &&
      !operands[index]! && operands[index - 1]! && operands[index + 1]! do return false
  let sameWindow (line : TSyntax `articleIndentedLine) : Bool :=
    match line with
    | `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $w:articleNodeWindow $[=> $_:term]?) =>
      w.raw == window.raw
    | `(articleIndentedLine| | $_:ident $[. $_:ident]* $[$w:articleNodeWindow]? $_:articlePhraseExport*
        $[($_:ident := $_:term)]? $_:articleIndentedLine* $[, $_:term]?) =>
      w.any (fun selected => selected.raw == window.raw)
    | _ => false
  let left := children[index - 1]!
  let right := children[index + 1]!
  let leftWindow := sameWindow left
  let rightWindow := sameWindow right
  return (leftWindow || rightWindow) &&
    (leftWindow || hasStablePrinting left) && (rightWindow || hasStablePrinting right)

/-- Only a separator between stable siblings, immediately before a direct
conjunct, inherits a grammatical scope. Do not inspect its spelling or
infer the legal interpretation of coordination. -/
def directSeparator (parent : Option IndentedParentRelation)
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
def inheritParentRelation (parent : Option IndentedParentRelation)
    (line : TSyntax `articleIndentedLine) (owner : Syntax := .missing)
    (separator : Bool := false) (linkedConnector : Bool := false) : MacroM (TSyntax `articleIndentedLine) := do
  -- A connective between verified clause-link endpoints is grammar-only,
  -- not a nominal/coordination model and not a named parent's projection.
  let parent := if linkedConnector then some (.grammatical none) else parent
  let separator := separator && !linkedConnector
  -- A reviewed particle inherits a named adjunct. An adposition can
  -- share its projection only with an explicitly linked verb.
  let projectedMarker := fun (pos : Name) => match parent with
    | some (.projected _ modifier paired) =>
      modifier && (pos == `PART || (paired && pos == `ADP))
    | _ => false
  -- Reuse the explicit parent expansion, including its source and facets.
  let line ← match line with
    | `(articleIndentedLine| | $tag:ident $text:str) => do
      if separator || linkedConnector || directGrammarMarker owner tag.getId then
        `(articleIndentedLine| | $tag $text [])
      else pure line
    | `(articleIndentedLine| | $tag:ident $text:str , $review:term) => do
      let `({ $fields:structInstField,* }) := review | pure line
      if hasWordReviewValue fields.getElems then pure line
      else if separator || linkedConnector || directGrammarMarker owner tag.getId || projectedMarker tag.getId then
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
      -- An internally bound structural marker is not an author-facing tree form.
      return ⟨Syntax.node line.raw.getHeadInfo `CnLaw.Syntax.internalBoundLine #[node.raw]⟩
    | none => Macro.throwErrorAt line "an inherited relation requires one relation on the direct parent"
  | _ => pure line

private def modelWordName? (s : TSyntax `term) : Option (TSyntax `ident) := do
  let model ← wordModel? s.raw
  match model with
  | `(model $[$_:generatedModelOutput]? $id:ident : $_:term := $_:term
      $[at_slot $_:term]? => $_:term) => some id
  | _ => none

partial def conditionWordName? (s : TSyntax `term) : Option (TSyntax `ident) :=
  match s with
  | `(use_term $_:ident as $id:ident => $_:term) => some id
  | `(use_term $_:term => $body:term) => conditionWordName? body
  | `(($body:term)) => conditionWordName? body
  | `(model $[$_:generatedModelOutput]? $id:ident $[: $_:term]? := $_:term
        $[at_slot $_:term]? $[, $offer:term]? => $body:term) =>
    if offer.isSome || rendersModelTree body then none else some id
  | _ => modelWordName? s

partial def selectedWordIds (s : Syntax) : Array (TSyntax `ident) :=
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

def selectedWords (s : Syntax) : Array Name :=
  (selectedWordIds s).map (·.getId)

/-- A written separator keeps its grammatical POS regardless of an
edition window or review annotation. An actual nonterminal or a
non-separator word cannot acquire a separator role from its spelling. -/
def coordinationSeparator (line : TSyntax `articleIndentedLine) : Bool :=
  match line with
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]?)
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]? $_window:articleNodeWindow
      $[=> $_review:term]?)
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]?
      $[export_term $_id:ident]? => $_binding:term)
  | `(articleIndentedLine| | $tag:ident $_text:str $[. $_relation:ident]? , $_annotation:term)
  | `(articleIndentedLine| | $tag:ident $_text:str [] $[$_window:articleNodeWindow]?
      $[at_slot $_slot:ident]? $[, $_note:term]?) =>
    [`PUNCT, `CCONJ].contains tag.getId
  | _ => false

def localWord (kind : Name) (node : TSyntax `articleIndentedLine)
    (relation : Option Name := none) : Bool :=
  match node with
  | `(articleIndentedLine| | $pos:ident $_text:str $[. $dep:ident]? $[export_term $_id:ident]? => $_val:term) =>
    pos.getId == kind && (dep.map (·.getId)) == relation && (selectedWordIds node.raw).size == 1
  | _ => false

/-- A review with no independent value is grammatical by default, just
like an older explicitly written spelling of that same default. -/
private def grammarOnlyWordReview (fields : TSyntaxArray ``Lean.Parser.Term.structInstField) : Bool :=
  !hasWordReviewValue fields || fields.any fun field =>
    match field with
    | `(Lean.Parser.Term.structInstField| value := .fromSyntax) => true
    | _ => false

/-- A lexical carrier can be grammatical only. It does not stand in for
an actual semantic payload; the realized frame retains its source address. -/
private def localPredicateWord (kind : Name) (node : TSyntax `articleIndentedLine) : Bool :=
  localWord kind node ||
    (match node with
    | `(articleIndentedLine| | $pos:ident $_:str , { $fields:structInstField,* }) =>
      pos.getId == kind && grammarOnlyWordReview fields.getElems
    | _ => false)

def localPair? (category : Name) (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `articleIndentedLine × TSyntax `articleIndentedLine) := do
  let `(articleIndentedLine| | $pos:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $_model:term)]? $children:articleIndentedLine* $[, $_note:term]?) := line | none
  if marks.any (·.getId != `conj) || window.isSome || name.isSome then failure
  for spec in exports do
    unless (match spec with
      | `(articlePhraseExport| export_term $_:ident) => true
      | `(articlePhraseExport| use_term $_:ident) => true
      | _ => false) do failure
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
partial def nominalFields? (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × Array (TSyntax `ident)) := do
  if localWord `NOUN line || localWord `NOUN line (some `conj) then
    let #[key] := selectedWordIds line.raw | none
    return (key, #[])
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $_model:term)]? $children:articleIndentedLine* $[, $_note:term]?) := line | none
  guard (tag.getId == `NOUN && marks.all (·.getId == `conj) && window.isNone &&
    exports.all (fun e => match e with
      | `(articlePhraseExport| export_term $_:ident [$_parts:str,*]) => true
      | `(articlePhraseExport| export_term $_:ident) => true
      | `(articlePhraseExport| use_term $_:ident) => true
      | _ => false) && name.isNone && !children.any directConjunct)
  let mut head := none
  let mut fields := #[]
  for child in children do
    let modifier := match child with
      | `(articleIndentedLine| | $_:ident . $mark:ident $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) =>
        mark.getId == `adjunction
      | _ => localWord `ADJ child || localWord `NOUN child (some `compound) ||
        localWord `VERB child (some `acl) || localWord `DET child (some `det)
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
def memberRoot? (note : TSyntax `term) (requireReuse : Bool) : MacroM (Option (TSyntax `ident)) := do
  let some (_, some body) ← splitPhraseFields note | return none
  let `(fun $node:ident => $inner:term) := body | return none
  let inner ← match inner with
    | `(use_term $_:term => $rest:term) => pure rest
    | _ => if requireReuse then return none else pure inner
  let `(model $[$_role:generatedModelOutput]? $id:ident $[: $_:term]? := $_:term => $out:ident) := inner | return none
  return if out.getId == node.getId then some id else none

/-- Evidence belongs to the marked subtree. The evaluator may refer to its
readers through a local name, a function or an imported declaration. -/
def phraseModels (line : Syntax) : Array Ident :=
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
  if let `(articleIndentedLine| | $_:ident $[. $_:ident]* $exports:articlePhraseExport* $_:articleIndentedLine* , $note:term) := line then
    let hasNativeReuse := exports.any fun spec => match spec with
      | `(articlePhraseExport| use_term $_:ident) => true
      | _ => false
    if let some id ← memberRoot? note (!hasNativeReuse) then return #[id]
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
      localWord `NOUN child (some `nsubj) || localWord `PROPN child (some `nsubj) || localWord `PRON child (some `nsubj))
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
def coordinationModels (mapping : Name) (id : TSyntax `ident)
    (children : Array (TSyntax `articleIndentedLine))
    (resolve : TSyntax `articleIndentedLine → MacroM (Array Ident) := memberBindings)
    (target : Option (TSyntax `term) := none) :
    MacroM (Array (Array Ident × TSyntax `term)) := do
  let members ← rawCoordinationModels mapping id children resolve
  if let some target := target then
    members.mapM fun (keys, value) => do return (keys, ← `((↑$value : $target)))
  else return members

def fixedCoordination (mapping : Name) (id : TSyntax `ident)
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

def nodeReading (review : Option (TSyntax `term)) (addition : TSyntax `term) :
    MacroM (TSyntax `term) := do
  let `({ $field:structInstField }) := addition | Macro.throwErrorAt addition "expected one field"
  let some note := review | return ← `({ description := "", $field:structInstField })
  let `({ $fields:structInstField,* }) := note | Macro.throwErrorAt note "expected named review fields"
  `({ $field:structInstField, $fields,* })

/-- The supporting phrase names its Linglib relation. Derive both indexed
endpoints from the immediate siblings without using word forms or order. -/
def clauseEndpoints (children : TSyntaxArray `articleIndentedLine) :
    MacroM (Option (TSyntax `ident × Nat × Nat)) := do
  let mut roles := #[]
  let mut predicates := #[]
  for c in children, i in [:children.size] do
    unless c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase do continue
    let eligible := [`S, `VERB].contains c.raw[1].getId
    if eligible then predicates := predicates.push i
    for mark in c.raw[2].getArgs do
      let id := mark[1]
      if [`conditional, `purpose, `contrast].contains id.getId then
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
      let marks := child[2].getArgs.map (·[1].getId)
      guard (marks.contains `adjunction && marks.all (fun mark =>
        [`adjunction, `amod, `nmod, `acl, `advmod, `det, `compound].contains mark))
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

def conditionAnchor? (line : TSyntax `articleIndentedLine) : MacroM (Option Name) := do
  unless line.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return none
  let keys := line.raw[4].getArgs.filterMap fun spec =>
    match (⟨spec⟩ : TSyntax `articlePhraseExport) with
    | `(articlePhraseExport| condition $[$key:ident]?) => some key
    | _ => none
  if keys.isEmpty then return none
  let #[key] := keys | Macro.throwErrorAt line "duplicate condition anchor"
  -- A grouped collection can be observed by member identity or receive
  -- independent positional facts. Only the former is itself an input.
  let named := line.raw[4].getArgs.filterMap fun spec =>
    match (⟨spec⟩ : TSyntax `articlePhraseExport) with
    | `(articlePhraseExport| as $id:ident $[: $_:term]?) => some id
    | _ => none
  if !named.isEmpty then
    if line.raw[2].getArgs.any (fun mark => [`any, `all].contains mark[1].getId) then
      if key.isSome then Macro.throwErrorAt line "a collection condition requires a grouped collection"
      return none
    let #[id] := named | Macro.throwErrorAt line "a structural condition needs one named frame"
    if key.all (·.getId == id.getId) then return some id.getId
    -- An explicitly named different operand remains an independent condition.
    -- Resolve it below against the actual scoped bindings, just like a phrase
    -- that does not expose a structural projection.
  if key.isNone && line.raw[2].getArgs.any (fun mark => [`any,`all].contains mark[1].getId) &&
      [`NOUN,`PROPN,`PRON].contains line.raw[1].getId &&
      (nominalChoiceMembers? (line.raw[6].getArgs.map fun child => ⟨child⟩)).isSome then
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

def namedOperation? (spec : TSyntax `articlePhraseExport) : Option (TSyntax `ident) :=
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
  | `(articleIndentedLine| | $tag:ident $text:str $[. $rel:ident]? $_window:articleNodeWindow => $v:term) =>
    predicateInput head (← `(articleIndentedLine| | $tag:ident $text:str $[. $rel:ident]? => $v:term))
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
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$_window:articleNodeWindow]? $_exports:articlePhraseExport* $children:articleIndentedLine* $[, $review:term]?) =>
    unless (tag.getId == `S || tag.getId == head) &&
        marks.all (fun m => [`conj, `not, `all, `any].contains m.getId) do return #[]
    let localHead := if tag.getId == `S then `VERB else tag.getId
    -- A lexical modifier of the one actual local head qualifies that
    -- predicate; it is not a second observed logical operand. Independent
    -- grouped states retain their existing operand treatment.
    let oneHead := (children.filter (fun child => localWord localHead child)).size == 1 &&
      !marks.any (fun m => [`all, `any].contains m.getId)
    let nested ← children.mapM fun (child : TSyntax `articleIndentedLine) => do
      if oneHead then
        if let `(articleIndentedLine| | $pos:ident $_:str . $role:ident
            $[export_term $_:ident]? => $_:term) := child then
          if (localHead == `VERB && pos.getId == `ADV && role.getId == `advmod) ||
              (localHead == `NOUN && pos.getId == `ADJ && role.getId == `amod) then
            return #[]
      predicateInput localHead child
    if (nested.filter (fun ks => !ks.isEmpty)).size > 1 &&
        !(marks.any (fun m => [`all, `any].contains m.getId) ||
          children.any (fun c => (conditionLink? c).isSome)) then
      Macro.throwErrorAt line "ambiguous condition predicates require a grouping"
    return nested.flatten
  | _ => return #[]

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
            | `({ $fields:structInstField,* }) => grammarOnlyWordReview fields.getElems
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

def directMemberSequence (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  let members := children.filter (fun child => !coordinationSeparator child)
  members.size > 1 && !directConjunct members[0]! && (members.extract 1).all directConjunct

/-- The same direct coordination supplies an operand in fixed and selected trees.
   Its members are read from the applicable tree. -/
def unnamedCoordination? (line : TSyntax `articleIndentedLine) :
    Option (Ident × Option (TSyntax `articleNodeWindow) × Array (TSyntax `articleIndentedLine)) := do
  let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := line | none
  guard (exports.isEmpty && [`NOUN, `VERB].contains tag.getId &&
    marks.all (fun mark => ![`any, `all, `not].contains mark.getId) && directMemberSequence children)
  return (tag, window, children)

/-- Extract the immediate role once from the native author tree. A
review-only copula supplies syntax but never an independent semantic value.
A named nominal or verbal head can be unmarked. -/
private def directPredicateRole? (node : TSyntax `articleIndentedLine)
    (grammatical : Bool := false) : Option Name :=
  match node with
  | `(articleIndentedLine| | $pos:ident $_:str . $dep:ident , $_:term) =>
    if grammatical || (pos.getId == `AUX && dep.getId == `cop) then some dep.getId else none
  | `(articleIndentedLine| | $pos:ident $_:str $[. $dep:ident]? $[export_term $_:ident]? => $_:term) =>
    if dep.isSome then dep.map (·.getId)
    else if pos.getId == `VERB then some `verbalPredicate
    else if [`NOUN, `PROPN, `PRON, `ADJ].contains pos.getId then some `nominalPredicate
    else none
  | `(articleIndentedLine| | $pos:ident $[. $marks:ident]* $[$_:articleNodeWindow]? $_:articlePhraseExport* $_:articleIndentedLine* $[, $_:term]?) =>
    let relations := marks.filter fun mark => ![`adjunction, `projection].contains mark.getId
    let relations := if relations.any (fun mark => [`acl,`amod].contains mark.getId) then
      relations.filter (fun mark => ![`not,`all,`any].contains mark.getId)
      else relations
    if let #[mark] := relations then some mark.getId
    else if relations.isEmpty && !marks.any (·.getId == `adjunction) then
      if [`NOUN, `PROPN, `PRON, `ADJ].contains pos.getId then some `nominalPredicate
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
            grammarOnlyWordReview fields.getElems
        | _ => false)
  guard (members.length == roles.size)
  let order ← roles.mapM fun candidates => do
    let [(_, index)] := members.filter (fun (node, _) =>
      (directPredicateRole? node).any candidates.contains) | none
    some index
  guard (order.toList.eraseDups.length == roles.size)
  return order

/-- Direct transitive roles, independent of word order. -/
def directClauseOrder? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array Nat) :=
  directRoleOrder? children #[[`nsubj, `csubj], [`verbalPredicate], [`obj]]

/-- The same role resolver identifies the two operands of a copular
predication; the third source constituent is grammatical, not a model. -/
private def directCopularOrder? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array Nat) :=
  (directRoleOrder? children #[[`nsubj, `csubj], [`nominalPredicate], [`cop]]).map
    (·.extract 0 2)

/-- One clause's direct predicate or copular complement is a grammatical
frame, not a positional product of its semantic children. -/
private def directSourcePredicateShape (children : Array (TSyntax `articleIndentedLine))
    (withinCoordination : Bool := false) : Bool :=
  let roles := children.map (fun child => directPredicateRole? child false)
  let subjects := (roles.filter (fun role => [some `nsubj, some `csubj].contains role)).size
  let copular := (roles.filter (· == some `cop)).size == 1 &&
    (roles.filter (· == some `nominalPredicate)).size == 1
  (subjects == 1 || (withinCoordination && subjects == 0)) &&
    (children.any (localPredicateWord `VERB) || copular)

private def sourcePredicateShapeWithin (children : Array (TSyntax `articleIndentedLine))
    (withinCoordination : Bool) : Bool :=
  let subjects := ((children.map (fun child => directPredicateRole? child false)).filter (fun role =>
      [some `nsubj, some `csubj].contains role)).size
  directSourcePredicateShape children withinCoordination ||
    (subjects == 1 || (withinCoordination && subjects == 0)) &&
    (children.filter (fun line => line.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
      line.raw[1].getId == `VERB && (directPredicateRole? line) == some `verbalPredicate)).size == 1

def sourcePredicateShape (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  sourcePredicateShapeWithin children false

/-- A marked adverbial prepositional phrase can supply a nominal
argument without inventing a semantic model for the preposition. -/
private def adpositionalArgumentShape (line : TSyntax `articleIndentedLine) : Bool :=
  if let `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$_:articleNodeWindow]? $_:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := line then
    tag.getId == `ADP && marks.any (·.getId == `advmod) &&
      (children.filter (fun child => (directPredicateRole? child) == some `obl)).size == 1
  else false

/-- Grammatical dependents of a predicate projection. They constrain
the compiler's type dispatch, not its legal model; the same actual source
resolver checks uniqueness, attachment and legal payloads after elaboration. -/
private def predicateShapeDependent (child : TSyntax `articleIndentedLine) : Bool :=
  [some `nsubj, some `csubj, some `obj, some `iobj, some `ccomp, some `xcomp,
    some `obl, some `advmod, some `amod, some `nmod, some `acl, some `advcl,
    some `aux, some `cop].contains (directPredicateRole? child true) ||
    (child.raw[1].getId == `PUNCT && coordinationSeparator child) ||
    (match child with
      | `(articleIndentedLine| | $pos:ident $_:str , {$fields:structInstField,*}) =>
        pos.getId == `PART && grammarOnlyWordReview fields.getElems
      | `(articleIndentedLine| | $pos:ident $_:str . $role:ident , {$fields:structInstField,*}) =>
        pos.getId == `VERB && role.getId == `compound && grammarOnlyWordReview fields.getElems
      | _ => false)

/-- The syntactic dispatcher follows one transparent verbal projection, with
exactly the same grammatical dependents for a single head or a coordinated
head. The source resolver still checks actual attachment and identity. -/
private def transparentPredicateChildren? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array (TSyntax `articleIndentedLine)) :=
  let nested := children.zipIdx.filterMap fun (child, index) =>
    match child with
    | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$_:articleNodeWindow]?
        $exports:articlePhraseExport* $parts:articleIndentedLine* $[, $_:term]?) =>
      if tag.getId == `VERB && directPredicateRole? child == some `verbalPredicate &&
          !(marks.any (·.getId == `adjunction)) &&
          (operandExports exports).all (fun spec => match spec with
            | `(articlePhraseExport| as $_:ident) => true
            | _ => false) then
        some (index, parts) else none
    | _ => none
  -- Recognize a transparent grammatical head projection for dispatch;
  -- the actual source resolver still validates every attachment and scope.
  match nested with
  | #[(index, parts)] =>
    if children.zipIdx.all (fun (child, i) =>
      index == i || predicateShapeDependent child) then some parts else none
  | _ => none

/-- A single actual governing lexical head is a predicate even when
intransitive or when its subject or object occurs on an enclosing projection.
A second unmarked head or bare nominal sibling is not an argument. A
prepositional predicate still needs its grammatical complement. -/
partial def localPredicateShape (children : Array (TSyntax `articleIndentedLine)) (category : Name := `VERB) : Bool :=
  let head := fun child => if category == `ADP then localWord `ADP child
    else localPredicateWord `VERB child || localPredicateWord `ADJ child
  let lexical := children.filter head
  let complement := (children.map (fun child => directPredicateRole? child true)).any (fun role =>
    [some `obj, some `iobj, some `obl, some `ccomp, some `xcomp].contains role) ||
    (category == `VERB && children.any adpositionalArgumentShape)
  if children.any directConjunct then false
  else if lexical.size == 1 then
    if category == `ADP then complement
    else complement || ((children.any (fun child => localWord `VERB child || localWord `ADJ child) ||
      children.any (fun child => (directPredicateRole? child true).isSome && predicateShapeDependent child)) &&
      children.all (fun child => head child || predicateShapeDependent child))
  else if category == `VERB && lexical.isEmpty then
    (transparentPredicateChildren? children).any (fun parts => localPredicateShape parts)
  else false

/-- A local constituent has a true shared dependent and an actual
coordinated predicate projection. The members use the very same single-head
shape test rather than reconstructing a second lexical/argument recognizer.
Bare lexical lists with no such grammar retain their former value semantics. -/
private def localPredicateGroupShape (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  (children.any (fun child =>
    (directPredicateRole? child true).any (fun role =>
      [`nsubj,`csubj,`obj,`iobj,`obl,`ccomp,`xcomp,`aux,`advmod,`amod,`nmod,`acl,`advcl].contains role) ||
      adpositionalArgumentShape child)) &&
  (children.filter (fun child =>
    if child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
      let heads : Array (TSyntax `articleIndentedLine) := child.raw[6].getArgs.map fun head => ⟨head⟩
      let members := heads.filter (fun head => !coordinationSeparator head)
      child.raw[1].getId == `VERB && directPredicateRole? child == some `verbalPredicate &&
        directMemberSequence heads && members.all (fun member =>
          let dep := if directConjunct member then some `conj else none
          localWord `VERB member dep || localWord `ADJ member dep ||
          (member.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
            [`VERB,`ADJ].contains member.raw[1].getId &&
            localPredicateShape (member.raw[6].getArgs.map fun part => ⟨part⟩)))
    else false)).size == 1

/-- A coordination of actual predications can expose the entire ordered
collection of role frames, even for a nominal predicate and a verb
predicate in the same group. Pure lexical collections retain their own
meaning; only actual clause or verbal-argument projections select frames. -/
partial def predicateCoordinationShape (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  if localPredicateGroupShape children then true
  else if (transparentPredicateChildren? children).any predicateCoordinationShape then true else
  let substantive := children.filter (fun child => !coordinationSeparator child)
  let modifiers := substantive.takeWhile (fun child => child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    child.raw[2].getArgs.any (fun mark => mark[1].getId == `adjunction))
  let members := substantive.extract modifiers.size
  let hasClause := members.any (fun member => member.raw[1].getId == `S)
  directMemberSequence members && members.all (fun member =>
    if member.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
      let parts := member.raw[6].getArgs.map fun child => ⟨child⟩
      if member.raw[1].getId == `S then
        sourcePredicateShapeWithin parts true
      else member.raw[1].getId == `VERB &&
        (localPredicateShape parts || localPredicateGroupShape parts || predicateCoordinationShape parts ||
          (hasClause && !(phraseModels member.raw).isEmpty))
    else false)

/-- An explicitly attached local nominal qualifier group is not a
coordination. Support any number of actual dependent roles, without
selecting a two-argument constructor or inventing an unmarked qualifier. -/
def nominalFrameShape (children : Array (TSyntax `articleIndentedLine)) : Bool := Id.run do
  let roles := (children.filter (fun child => !coordinationSeparator child)).map (fun child => directPredicateRole? child false)
  let modifiers := [some `amod, some `nmod, some `compound, some `acl, some `advmod, some `det, some `appos]
  return (roles.filter (· == some `nominalPredicate)).size == 1 &&
    roles.any modifiers.contains &&
    roles.all (fun role => role == some `nominalPredicate || modifiers.contains role)

/-- A qualified nominal whose actual governed head is a coordination
projects its members, rather than forcing a singular concrete head.
Follow only the one nominal head of each qualified phrase; modifiers
never contribute independent conjuncts. -/
partial def qualifiedNominalGroupShape (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  if !nominalFrameShape children then false else
  match children.find? (fun child => directPredicateRole? child == some `nominalPredicate) with
  | some child =>
    if child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
      let parts := child.raw[6].getArgs.map fun part => (⟨part⟩ : TSyntax `articleIndentedLine)
      directMemberSequence parts || qualifiedNominalGroupShape parts
    else false
  | none => false

/-- A typed projection of an actual nominal coordination uses the same
native frame projection as a single qualified nominal. A plain lexical
collection without role-bearing members keeps its own value semantics. -/
def nominalCoordinationProjectionShape (children : Array (TSyntax `articleIndentedLine)) : Bool :=
  directMemberSequence children &&
    (children.filter (fun child => !coordinationSeparator child)).all
      (fun child => [`NOUN, `PROPN, `PRON].contains child.raw[1].getId) &&
    children.any fun child =>
      child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
        nominalFrameShape (child.raw[6].getArgs.map fun part => ⟨part⟩)

/-- Composition follows the actual marked roles of a direct
constituent. A nominal modifier qualifies its head; a complement is the
content of its governing predicate. The chosen model constructor, not
this syntax operation, decides the resulting legal meaning. -/
def directCompositionOrder? (category : Name)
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
def directCompositionKeys (category : Name)
    (children : Array (TSyntax `articleIndentedLine)) : MacroM (Array Name) := do
  let some order := directCompositionOrder? category children |
    Macro.throwError "expected an unambiguous direct composition"
  let operands ← order.mapM fun index => directOperands children[index]!
  return operands.flatten.map (·.getId)

/-- Compose immediate models only. A single adjunct and its head bind
in head–modifier order independently of their surface order. -/
def fixedApplication (mapping : Name) (op : TSyntax `term)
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
partial def containsCondition (line : Syntax) : Bool :=
  line.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    (line[2].getArgs.any (fun mark => [`all, `any].contains mark[1].getId) ||
     line[4].getArgs.any (fun spec => spec[0].getAtomVal == "condition") ||
     line[6].getArgs.any fun child =>
       (conditionLink? ⟨child⟩).isSome || containsCondition child)

/-- The only candidates for a conditioned sentence's normative effect are
its actual governing verbal head and marked auxiliary models. Type
elaboration, not an identifier or a keyword, establishes their modality. -/
private partial def collectRetainedModalityModels
    (localModels : Array (TSyntax `articleIndentedLine) → Array (Option (TSyntax `term) × TSyntax `term))
    (projection : TSyntax `articleIndentedLine → Bool)
    (lines : Array (TSyntax `articleIndentedLine)) :
    Array (Option (TSyntax `term) × TSyntax `term) :=
  lines.flatMap fun line =>
    if projection line then
      let children := line.raw[6].getArgs.map fun child => ⟨child⟩
      localModels children ++ collectRetainedModalityModels localModels projection children
    else #[]

def sourceLocalModalityCandidates (parts : Array (TSyntax `articleIndentedLine)) :
    Array (Option (TSyntax `term) × TSyntax `term) :=
  parts.filterMap fun part => do
    guard (localWord `AUX part (some `aux) || localWord `VERB part)
    let `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? $[export_term $_:ident]? => $render:term) := part | none
    let model := (wordModel? render.raw).getD render
    match model with
    | `(model $[$_:generatedModelOutput]? $_:ident $[: $ty:term]? := $value:term
        $[at_slot $_:term]? $[, $_:term]? => $_:term) => some (ty, value)
    | _ => none

def sourceConditionalModalityCandidates (lines : Array (TSyntax `articleIndentedLine)) :
    Array (Option (TSyntax `term) × TSyntax `term) := Id.run do
  let versioned := lines.any (fun line => containsVersionedNode line.raw)
  let possibleSubject := lines.any (fun line =>
    [some `nsubj, some `csubj].contains (directPredicateRole? line))
  unless (sourcePredicateShape lines || versioned && possibleSubject) &&
      lines.any (fun line => containsCondition line.raw) do return #[]
  let localModels := sourceLocalModalityCandidates
  -- A retained family can replace its governing verbal projection,
  -- including a direct modality with an ascription. Only discover typed
  -- candidates here; the selected edition certifies one actual frame.
  let projection := fun (line : TSyntax `articleIndentedLine) =>
    line.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase && line.raw[1].getId == `VERB &&
      (directPredicateRole? line) == some `verbalPredicate
  if !versioned then
    return localModels lines ++ lines.flatMap fun line =>
      if projection line then localModels (line.raw[6].getArgs.map fun child => ⟨child⟩) else #[]
  -- Only walk actual governing verbal projections; the selected edition
  -- later checks the unique grammatical head and legal modality.
  return localModels lines ++ collectRetainedModalityModels localModels projection lines

/-- An effect can have one requirement without a redundant unary conjunction.
Only follow unconsumed condition operands. A nested model owns its own scope. -/
private partial def hasFreeCondition (line : Syntax) : Bool :=
  line.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    (localOperand? line).isNone &&
    (line[4].getArgs.any (·[0].getAtomVal == "condition") ||
      ((phraseModels line).isEmpty &&
        line[6].getArgs.any hasFreeCondition))

def bindsCondition (line : Syntax) : Bool :=
  line.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    !(phraseModels line).isEmpty &&
    ((localOperand? line).isSome ||
      (!line[4].getArgs.any (·[0].getAtomVal == "condition") && line[6].getArgs.any hasFreeCondition))

/-- Keep declaration identity on the source constituent independently
of its public projection or the operation that gives it meaning. -/
def markPhraseFields (mapping : Name) (names : Array Ident) (tree : TSyntax `term) :
    MacroM (TSyntax `term) := do
  if mapping.isAnonymous || names.isEmpty then return tree
  let fields ← names.mapM fun n => do
    let target := mkIdentFrom n (mapping ++ n.getId)
    `(``$target)
  `(ClauseTree.withModelNames $tree [$fields,*])

/-- Attach the stable source names collected from the actual retained
phrase headers. The transient parser positions are discarded on lowering. -/
structure RetainedPhraseField where
  name : Name
  closedEffect : Option (TSyntax `term) := none

def markRetainedPhraseFields (tag : Ident)
    (fields : Std.HashMap Nat (List RetainedPhraseField)) (tree : TSyntax `term) : MacroM (TSyntax `term) := do
  let some pos := tag.raw.getPos? | return tree
  let some bindings := fields[pos.byteIdx]? | return tree
  let names := bindings.map (·.name)
  let mut marked ← `(ClauseTree.withModelNames $tree $(quote names))
  for binding in bindings do
    if let some effect := binding.closedEffect then
      marked ← `(ClauseTree.withSourcePayload $marked $(quote binding.name) none none
        (some (ClauseTree.SourceAtomicValue.meaning ($effect : CnLaw.NKind))))
  return marked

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
partial def normalizeConditionScopes (s : Syntax) (inEffect : Bool := false) :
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
def subjectRequirements (lines : Array (TSyntax `articleIndentedLine)) :
    MacroM (NameMap (SharedConditionSubject × Option (TSyntax `term))) := do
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
      let anchor ← conditionAnchor? line
      let selected : Option SharedConditionSubject := match anchor with
        | some key => some (.operand key)
        | none =>
          -- Only an unconsumed condition can become a sentence-level
          -- shared input. Relative predicate grouping and qualifications
          -- owned by a nominal model remain local.
          if hasFreeCondition line.raw then some .group else none
      subjects := subjects.push selected
    else if line.raw[1].getId == `VERB then predicates := predicates.push line
  if subjects.all Option.isNone then return {}
  let #[some subject] := subjects | Macro.throwError "ambiguous condition subject"
  let parts : Array (TSyntax `articleIndentedLine) := if let #[predicate] := predicates then
    if !predicate.raw[4].getArgs.isEmpty then #[predicate] else
      (predicate.raw[6].getArgs.map fun x => (⟨x⟩ : TSyntax `articleIndentedLine)).filter
        (fun x => !coordinationSeparator x)
    else predicates
  -- A source-only query can have ordinary conditional nominal groups
  -- without declaring any governed model. Its own source geometry is
  -- still lowered, but there is no rule to register or share an input
  -- with. If a rule is present, retain the checked predicate boundary.
  if subject == .group && parts.all (fun part => (phraseModels part.raw).isEmpty) &&
      (← parts.mapM attachedModelNames).all Array.isEmpty then return {}
  if parts.isEmpty then Macro.throwError "missing governing predicate"
  let mut result : NameMap (SharedConditionSubject × Option (TSyntax `term)) := {}
  for part in parts, i in [:parts.size] do
    let `(articleIndentedLine| | $pos:ident $[. $rel:ident]* $specs:articlePhraseExport* $children:articleIndentedLine* $[, $_:term]?) := part |
      Macro.throwErrorAt part "expected a governed predicate model"
    -- Normalization can attach logical grouping to a predicate's local
    -- conditions. It does not change its grammatical sibling relation.
    let grammatical := (rel.map (·.getId)).filter fun mark =>
      ![`all, `any, `not].contains mark
    unless pos.getId == `VERB &&
        (grammatical == (if i == 0 then #[] else #[`conj]) ||
          (predicates.size > 1 && grammatical.isEmpty)) do
      Macro.throwErrorAt part "expected a direct predicate or conjunct"
    -- Structural exports retain the real shared subject in their source
    -- frame. They are not independently authored applicability rules and
    -- must not be published in the rule-only requirements/query registry.
    -- Use exactly the existing native predicate dispatch to distinguish
    -- that read from an unsupported or unbound constituent.
    if let #[spec] := operandExports specs then
      if let `(articlePhraseExport| as $_:ident) := spec then
        if !specs.any (fun s => s.raw[0].getAtomVal == "condition") &&
            (localPredicateShape children || predicateCoordinationShape children) then
          continue
    let modeled := specs.filterMap (fun spec => match spec with
      | `(articlePhraseExport| model $id:ident $[: $_:term]? := $_:term) => some id
      | _ => none)
    -- An independently authored existing review model owns its explicit
    -- applicability; do not attach a generated rule's shared input twice.
    if modeled.isEmpty && !(← attachedModelNames part).isEmpty && !containsCondition part.raw then
      continue
    let #[id] := modeled | Macro.throwErrorAt part "expected a governed predicate model"
    if result.contains id.getId then Macro.throwErrorAt id "duplicate predicate model"
    -- Each predicate owns its own conditions. Attach that same
    -- conjunction to the sentence only when it has a single effect.
    let group ← if bindsCondition part.raw then pure (some (← `(ConditionGrouping.all))) else pure none
    result := result.insert id.getId (subject, group)
  return result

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

/-- Separate linguistic attachments from logical modes once, before either
fixed or retained source lowering. -/
def conditionModes (line : TSyntax `articleIndentedLine) (marks : Array Ident) :
    MacroM (Array Ident × Array Ident × Bool × Array Ident) := do
  let (modes, marks) := marks.partition (fun m => [`not, `all, `any].contains m.getId)
  let negate := modes[0]?.any (·.getId == `not)
  let operation := if negate then modes.extract 1 modes.size else modes
  if operation.size > 1 || operation.any (·.getId == `not) then
    Macro.throwErrorAt line "expected one operation optionally preceded by negation"
  return (modes, marks, negate, operation)

/-- A restrictive relative predicate carries its own logical operation
without introducing a new rule-condition operand. The actual relative
scope is validated by the nominal predicate reader. -/
def relativeConditionGrouping? (line : TSyntax `articleIndentedLine) (marks modes operation : Array Ident)
    (negate : Bool) (links : Array ConditionGrouping) (hasAnchor : Bool) :
    MacroM (Option (TSyntax `term)) := do
  if modes.isEmpty || hasAnchor ||
      !(marks.any (fun m => [`acl,`amod].contains m.getId)) ||
      marks.any (fun m => [`conditional,`purpose,`contrast].contains m.getId) then return none
  -- A local condition anchor still supplies an actual observed operand.
  -- The default conjunction may have been inserted during normalization.
  -- Do not reinterpret that conjunction as a relative-predicate-only
  -- grouping and thereby drop the lexical head's evidence. A closed
  -- nested rule or an unrelated marked nominal is not sufficient.
  let children : Array (TSyntax `articleIndentedLine) :=
    line.raw[6].getArgs.map fun child => ⟨child⟩
  let explicit ← children.mapM conditionAnchor?
  if explicit.any Option.isSome ||
      (children.filter fun child => hasFreeCondition child.raw).size >= 2 then
    return none
  unless links.isEmpty && operation.size == 1 do
    Macro.throwErrorAt line "relative predicate requires one actual operation"
  let group ← if operation[0]!.getId == `any then `(ConditionGrouping.any) else `(ConditionGrouping.all)
  return some (← if negate then `(ConditionGrouping.not $group) else pure group)

/-- Validate the authored logical group at its own source. Its realized
operands may later be restricted by an edition window. The condition
evaluator still rejects an empty realized group. -/
def conditionGroupTerm (line : TSyntax `articleIndentedLine)
    (children : Array (TSyntax `articleIndentedLine)) (negate : Bool)
    (operation : Array Ident) (links : Array ConditionGrouping)
    (operands : Array Bool) (finalCoordinator : Bool := false) : MacroM (Option (TSyntax `term)) := do
  if (operands.filter id).size < (if negate && links.isEmpty && operation[0]?.any (·.getId == `all) then 1 else 2) then
    Macro.throwErrorAt line "expected separate condition operands"
  let disjunction := links.contains .any || operation.any (·.getId == `any)
  if links.contains .any && links.contains .all then
    Macro.throwErrorAt line "nest mixed condition groups explicitly"
  if !links.isEmpty && !operation.isEmpty then Macro.throwErrorAt line "duplicate condition reading"
  if !links.isEmpty && !finalCoordinator then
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
  return some group

/-- A native nominal choice carries its explicit operation on its real
group without manufacturing old condition inputs for the member nouns.
An ordinary nominal list, an anchored condition, or a condition already
supplying explicit operands keeps its existing behavior. The same helper is
used for ordinary and retained syntax. -/
def nominalConditionGrouping? (line : TSyntax `articleIndentedLine)
    (children : Array (TSyntax `articleIndentedLine)) (negate : Bool)
    (operation : Array Ident) (links : Array ConditionGrouping)
    (hasAnchor : Bool) : MacroM (Option (TSyntax `term)) := do
  -- An operation carried by the actual lexical coordinator selects native
  -- nominal members; a group-level mode is an authored condition scope.
  -- Keep that distinction before selecting any observed predicate inputs.
  if hasAnchor || links.isEmpty ||
      ![`NOUN,`PROPN,`PRON].contains line.raw[1].getId then return none
  let some members := nominalChoiceMembers? children | return none
  -- A structural choice is not an implicit list of observed predicates.
  -- Explicit observations, including nested free anchors or an authored
  -- condition-model result on this group, still take precedence.
  let anchors ← children.mapM conditionAnchor?
  if !(phraseModels line.raw).isEmpty ||
      line.raw[4].getArgs.any (·[0].getAtomVal == "condition") ||
      anchors.any Option.isSome || children.any (fun child => hasFreeCondition child.raw) then return none
  -- The actual final coordinator of the already checked native ordered
  -- group supplies the operation to its complete set of members.
  conditionGroupTerm line children negate operation links members
    (finalCoordinator := true)

/-- Selection of condition operands depends on actual grammatical occurrence,
not on the number of declared historical editions. -/
structure ConditionSelections where
  anchors : Array (Option Name)
  nested : Array Bool
  selections : Array (Array Name)
  scopes : Array (Option Name)

def conditionModifier (child : TSyntax `articleIndentedLine) : Bool :=
  child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
    child.raw[2].getArgs.any (fun mark => mark[1].getId == `adjunction)

def conditionSelections (line : TSyntax `articleIndentedLine) (tag : Ident)
    (children : Array (TSyntax `articleIndentedLine)) (anchor : Option Name)
    (grouped linkedPremise : Bool) : MacroM ConditionSelections := do
  let head := if tag.getId == `S then `VERB else tag.getId
  let anchors ← children.mapM conditionAnchor?
  if anchor.isSome && (grouped || anchors.any Option.isSome) then
    Macro.throwErrorAt line "a condition operand cannot also be a condition group"
  let explicit := anchors.any Option.isSome
  -- A marked group can be an operand even when its syntactic category
  -- differs from its parent (e.g. action and object). Keep its own scope.
  let nested := children.mapIdx fun i child => grouped && anchors[i]!.isNone && containsCondition child.raw
  -- An unselected predicate is the target of the marked adjuncts. A
  -- selected head instead contributes its own fact to the same group.
  let governedHead := children.zipIdx.any fun (c, i) =>
    c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase && !conditionModifier c &&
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
    -- Explicit operands already identify the scope. Preserve an actual
    -- independent predicate phrase alongside a nested group: its local
    -- head still supplies an operand of the enclosing logical group.
    if explicit && (nested.any id || governedHead || child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase ||
        child.raw[1].getId != head) then return #[]
    -- A bare carrier is not another fact merely because it shares the
    -- POS of a predicate with nested observed conditions. A true direct
    -- conjunct or independently structured predicate still uses the
    -- same grammatical predicate reader below.
    -- A qualified nominal's head and explicitly typed adjectival
    -- qualification remain separate actual conditions. Only an unselected
    -- bare verbal carrier, not a nominal operand, is suppressed here.
    if nested.any id && head == `VERB && child.raw[1].getId == `VERB &&
        !child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
        !directConjunct child then return #[]
    predicateInput head child
  if inferPremise && selections.flatten.size != 1 then
    Macro.throwErrorAt line "condition premise needs one predicate or an explicit grouping"
  let scopes := children.mapIdx fun i c =>
    -- Only predicate projections can distribute a shared modifier.
    -- Nominal qualifications remain operands in their own group.
    if grouped && tag.getId == `VERB && governedHead && conditionModifier c then anchors[i]! else none
  return { anchors, nested, selections, scopes }

partial def lowerLineWithEvidence (line : TSyntax `articleIndentedLine)
    (mapping : Name := .anonymous) (ancestors : List (Option IndentedParentRelation) := [])
    (path : Name := `inheritedRelation) (shared : Bool := false) (supporting : Bool := false)
    (inputs : Array Name := #[]) (scopeKey : Option Name := none) (governedGroup := false)
    (subject : Option (TSyntax `ident) := none) (requirements : NameMap (SharedConditionSubject × Option (TSyntax `term)) := {})
    (inRule : Bool := false) (ns : Name := .anonymous) (inheritedModifier := false)
    (linkedConditional : Bool := false) (retainedFields : Std.HashMap Nat (List RetainedPhraseField) := {}) :
    MacroM (TSyntax `labelledTree × Array (List ConditionSlot)) := do
  let plain := fun (tree : MacroM (TSyntax `labelledTree)) => do
    return (← tree, (#[] : Array (List ConditionSlot)))
  if line.raw.isOfKind `CnLaw.Syntax.internalBoundLine then
    let node : TSyntax `term := ⟨line.raw[0]⟩
    return ← plain `(labelledTree| ($node))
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
    -- A review alone describes the actual written token. It need not
    -- fabricate an independent model for a grammar-marked source.
    let tree ← if hasWordReviewValue fields.getElems then
      `(ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
        ClauseTree.word ({ text := spelling, category := "", $fields,* } :
          CnLaw.LegalModel.SourceComponent CnLaw.LegalModel.ReviewTypeBinding)))
      else
        `(ClauseTree.writtenTokenUsing $pos $text (fun spelling =>
          ClauseTree.word ({ text := spelling, category := "", value := .fromSyntax, $fields,* } :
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
    let tree ← match condition with
      | some key =>
        `(ClauseTree.withConditionInput $tree $(quote key.getId))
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
    let marks := if supporting then marks.filter (fun m => !([`conditional, `purpose, `contrast].contains m.getId)) else marks
    let (modes, marks, negate, operation) ← conditionModes line marks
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
    let relative ← relativeConditionGrouping? line marks modes operation negate links anchor.isSome
    let requested := relative.isNone && (!operation.isEmpty || !links.isEmpty)
    let nominal ← if relative.isSome then pure none else
      nominalConditionGrouping? line children negate operation links
        (anchor.isSome || ownInput.isSome || !inputs.isEmpty)
    let grouped := requested && nominal.isNone
    let plan ← conditionSelections line tag children anchor grouped (linkedPremise && nominal.isNone)
    let { anchors, nested, selections, scopes } := plan
    let operands := selections.mapIdx (fun i keys => nested[i]! || !keys.isEmpty)
    if let some value := relative.or nominal then grouping := some value
    else if !modes.isEmpty || !links.isEmpty then
      grouping ← conditionGroupTerm line children negate operation links operands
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
      let linkedConnector := endpoints.any (fun (_, supporting, focal) =>
        [`CCONJ, `SCONJ].contains child.raw[1].getId &&
          min supporting focal < index && index < max supporting focal)
      lowerLineWithEvidence (← inheritParentRelation parent child line.raw
          (directSeparator parent children index) linkedConnector) mapping (parent :: ancestors) (path.num index)
        (governed.isSome && (directPhraseRelation child).isSome) (endpoints.any (·.2.1 == index))
        (if ownInput.isSome || nested[index]! then #[] else if inputs.isEmpty then selections[index]! else inputs) scopes[index]! (scopes.any Option.isSome)
        (requirements := requirements) (inRule := inRule || sharedSubject || unary) (ns := ns)
        (inheritedModifier := clauseModifier && children.any directConjunct)
        (linkedConditional := endpoints.any (fun (role, _, focus) =>
          role.getId == `Clause.Linking.conditional && focus == index))
        (retainedFields := retainedFields)
    let tree ← lowerPhraseTags tag marks (native.map Prod.fst)
    if grouped then
      for (_, parts) in native, c in children do
        if parts.size > 1 then Macro.throwErrorAt c "ambiguous condition predicates require a grouping"
    let mut evidence := native.flatMap Prod.snd
    if grouping.isSome && relative.isNone && nominal.isNone then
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
        `(ClauseTree.withConditionInput $tree $(quote source))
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
      | #[(owner, _)] =>
        let selected ← match owner with
          | .operand key => `(SharedConditionSubject.operand $(quote key))
          | .group => `(SharedConditionSubject.group)
        `(ClauseTree.withConditionSubject $tree $selected)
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
      if let some (article, address) := phraseSource? spec then
        let `(articleSourceParagraph| $position:str) := address
          | Macro.throwErrorAt spec "edition-specific source requires a retained clause"
        let declared ← positionTerm position
        let identity ← optionalArticleIdTerm article
        child ← `(ClauseTree.withAuthoredSource $child $identity $declared)
        continue
      match spec with
      | `(articlePhraseExport| export_term $id:ident [$parts:str,*]) =>
        -- Validate selectors once against the elaborated tree and its exact offsets.
        child ← `(export_term $id [$parts:str,*] => $child)
      | `(articlePhraseExport| export_term $id:ident) =>
        child ← `(export_term $id => $child)
      | `(articlePhraseExport| use_term $id:ident) =>
        child ← `(use_term $id:ident => $child)
      | `(articlePhraseExport| condition $[$_:ident]?) => pure ()
      | `(articlePhraseExport| as $id:ident $[: $target:term]?) =>
        if mapping.isAnonymous then Macro.throwErrorAt id "expected a fixed sentence owner"
        let observed := exports.any (fun spec => spec.raw[0].getAtomVal == "condition") &&
          (anchor.isNone || anchor == some id.getId)
        -- The condition already resolved a unique member of each subtree.
        -- Use that same binding for lookup, not all the words of its modifiers.
        let qualifiedNominal := grouping.isNone && tag.getId == `NOUN &&
          (nominalFrameShape (governed.getD children) ||
            (target.isSome && nominalCoordinationProjectionShape (governed.getD children)))
        let nominalGroup := qualifiedNominal && target.isNone &&
          qualifiedNominalGroupShape (governed.getD children)
        let predicateGroup := !observed && target.isNone &&
          [`S, `VERB].contains tag.getId && predicateCoordinationShape children
        let predicateFrame := grouping.isNone && target.isNone && !predicateGroup &&
          (tag.getId == `S && sourcePredicateShape children ||
            [`VERB, `ADP].contains tag.getId && localPredicateShape children tag.getId)
        if observed && grouping.isNone && !(qualifiedNominal || predicateFrame) then
          Macro.throwErrorAt line "a collection condition requires a grouped collection"
        let values ← if predicateGroup || predicateFrame then
          let source := mkIdentFrom id (mapping.str "syntax")
          let derive := mkIdentFrom id (if predicateGroup then `CnLaw.Syntax.ClauseTree.predicateFrames
            else `CnLaw.Syntax.ClauseTree.predicateFrame)
          `($derive $source $(quote (ns ++ mapping ++ id.getId)) (by decide +kernel))
        else if qualifiedNominal then
          let source := mkIdentFrom id (mapping.str "syntax")
          match target with
          | some ty =>
            let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.nominalProject
            `($derive (Value := $ty) $source $(quote (ns ++ mapping ++ id.getId)) (by decide))
          | none =>
            if nominalGroup then
              let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.nominalProject
              `($derive (Value := List SourceNominalMember) $source $(quote (ns ++ mapping ++ id.getId)) (by decide))
            else
              let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.nominalFrame
              `($derive $source $(quote (ns ++ mapping ++ id.getId)) (by decide +kernel))
        else if observed then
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
        if observed && !(qualifiedNominal || predicateFrame) then
          unless grouping.isSome do Macro.throwErrorAt id "missing collection grouping"
          if nested.contains true || selections.any (·.size > 1) then
            Macro.throwErrorAt id "grouped collection needs direct condition operands"
          let #[plan] := evidence | Macro.throwErrorAt id "missing collection condition"
          let keys := plan.filterMap ConditionSlot.factKey?
          unless keys.length == plan.length do Macro.throwErrorAt id "expected object condition operands"
          evidence := #[[.objects keys]]
          child ← `(ClauseTree.withConditionCollection $child)
        let modelType ← if predicateGroup then
            let frame := mkIdentFrom id `CnLaw.Syntax.SourcePredicateFrame
            `(List $frame)
          else if predicateFrame then
            pure (⟨(mkIdentFrom id `CnLaw.Syntax.SourcePredicateFrame).raw⟩ : TSyntax `term)
          else if nominalGroup then `(List SourceNominalMember)
          else if qualifiedNominal then
            pure (target.getD (⟨(mkIdentFrom id `CnLaw.Syntax.SourceNominalFrame).raw⟩ : TSyntax `term))
          else `(type_of% $values)
        if observed && (qualifiedNominal || predicateFrame) then
          unless anchor == some id.getId && evidence.isEmpty && scopeKey.isNone do
            Macro.throwErrorAt id "ambiguous structural condition"
          let key := mkIdentFrom id (mapping ++ id.getId)
          evidence := #[[.observation key]]
          child ← `(model $[$generatedOutput:generatedModelOutput]? $id : $modelType := $values =>
            ClauseTree.withConditionInput $child ``$key)
        else
          child ← if governedGroup then `(model $id:ident : $modelType := $values => $child)
            else `(model $[$generatedOutput:generatedModelOutput]? $id : $modelType := $values => $child)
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
              -- A native grouped collection supplies its own actual
              -- object-addressed keys. It does not need a second author
              -- fact list merely to share the sentence subject.
              let some keyGroups := expr.mapM (fun slot => match slot with
                | .fact key => some [key]
                | .objects keys => some keys
                | .observation _ => none) | Macro.throwErrorAt line "ambiguous shared condition"
              let canonical := fun key => if key.isAtomic then ns ++ mapping ++ key else key
              let keys := keyGroups.flatten.map canonical
              if sharedModifiers then
                if keys.toArray != (scopes.filterMap (fun x => x)).map canonical then
                  Macro.throwErrorAt id "ambiguous shared condition"
              unless !keys.isEmpty && keys.eraseDups.length == keys.length do
                Macro.throwErrorAt line "ambiguous shared condition"
            let binding ← if sharedModifiers || sharedSubject then
              let cls := mkIdentFrom id `CnLaw.Syntax.ConditionEvidence
              `((inferInstance : $cls (CnLaw.Objects.ObjectId → CnLaw.Organization.FactStatus)))
            else conditionBinding mapping id expr
            let binding ← if requirements.contains id.getId then
                let withSubject := mkIdentFrom id `CnLaw.Syntax.ConditionEvidence.withSubject
                `($withSubject $binding)
              else pure binding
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
              let indexed := (anchors.zip children).any fun (key, c) => conditionModifier c && key.isSome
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

def lowerIndentedLine (line : TSyntax `articleIndentedLine)
    (mapping : Name := .anonymous) (path : Name := `inheritedRelation) (subject : Option (TSyntax `ident) := none)
    (retainedFields : Std.HashMap Nat (List RetainedPhraseField) := {})
    (inputs : Array Name := #[]) (scopeKey : Option Name := none) :
    MacroM (TSyntax `labelledTree) := do
  let normalized ← normalizeConditionScopes (normalizeArticleReviewOrder line.raw)
  return (← lowerLineWithEvidence ⟨normalized⟩ mapping (path := path) (subject := subject)
    (inputs := inputs) (scopeKey := scopeKey) (retainedFields := retainedFields)).1

end CnLaw.Syntax
