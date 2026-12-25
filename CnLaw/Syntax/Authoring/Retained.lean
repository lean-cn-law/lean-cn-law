import CnLaw.Syntax.Authoring.TreeLowering

namespace CnLaw.Syntax

open Lean

/-! Compiler implementation; the stable author-facing entry is `CnLaw.Syntax.Article`. -/

/-- Check resolved locals, so a global or shadowing binder with the same spelling is legal. -/
elab "selected_scope% " "[" forbidden:ident,* "] " value:term : term => do
  let e ← instantiateMVars (← Elab.Term.elabTermAndSynthesize value none)
  for id in forbidden.getElems do
    if let some decl := (← getLCtx).findFromUserName? id.getId then
      if e.containsFVar decl.fvarId then
        logErrorAt id m!"model cannot read {id} outside this phrase"
  return e

structure SelectedPhrase where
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
def resolveTermWords (children : TSyntaxArray `articleIndentedLine)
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

partial def relationAnchors (subjects : Array Name) (s : Syntax) : MacroM Syntax := do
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

partial def anchorSelectedLine (wanted : Option (Name → Bool)) (parent : TSyntax `term)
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
structure CollectedSource where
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

def selectExportedPhrase (history : Syntax) (child : TSyntax `articleIndentedLine) :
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
partial def selectedPhrases (inlineModel : Bool) (line : TSyntax `articleIndentedLine)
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
partial def hasDerivedSelection (s : Syntax) : Bool :=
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
partial def selectedLeafWindows (line : TSyntax `articleIndentedLine)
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
def selectedEvaluator (editions : TSyntax `term) (syntaxAt : TSyntax `ident) (words : Array NamedModelWord) (phrases : Array SelectedPhrase)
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
def appendRetainedPhraseQueries (ns : Name) (mapping : Ident)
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

def inferredNumberedInterpretation (authoredItem : TSyntax `articleSentenceSpec)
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

def retainedEditionsTerm (family : TSyntax `ident) (windows first : TSyntax `term)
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

def articleParagraphAt (path : TSyntax `articleSourceParagraph) (article : TSyntax `num)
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
partial def lowerRetainedLine (inlineModel : Bool) (defaults editions : TSyntax `term)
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

def rootArticleAt (source : TSyntax `articleRootSource) (family : TSyntax `ident)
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

end CnLaw.Syntax
