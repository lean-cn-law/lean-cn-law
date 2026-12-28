import CnLaw.Kernel.Syntax.Compiler.TreeLowering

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

inductive SelectedFrameKind where
  | nominal
  | nominalGroup
  | predicate
  | predicateGroup
  | conditionRule
  | normativeRule

structure SelectedPhrase where
  name : TSyntax `ident
  value : Option (TSyntax `term)
  members : Array Name
  windows : Array (Option (TSyntax `term) × Option (TSyntax `term))
  numbered : Bool := false
  operandType : Option (TSyntax `term) := none
  memberModels : Array (Array Name × TSyntax `term) := #[]
  sourcePosition : Option Nat := none
  derivedFrame : Option (Name × SelectedFrameKind) := none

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
    else if [`NOUN, `PROPN, `PRON].contains tag.getId then `(PhraseKind.nominal)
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
  key : Ident
  root : Ident
  windows : Array (TSyntax `articleNodeWindow)
  words : Array (TSyntax `articleIndentedLine)
  common : TSyntax `term

/-- Only a complete flat export with one plain model per word supplies an
ordered selection. Check a named member without a type annotation against
the common declared type at reuse. Never infer a type from spelling or POS. -/
private def flatTerm? (line : TSyntax `articleIndentedLine) :
    Option (TSyntax `ident × TSyntax `ident × Option (TSyntax `articleNodeWindow) ×
      Array (TSyntax `articleIndentedLine) × TSyntax `term) := do
  let `(articleIndentedLine| | $root:ident $[. $marks:ident]* $[$range:articleNodeWindow]?
      $exports:articlePhraseExport* $words:articleIndentedLine*) := line | none
  let #[key] := exports.filterMap (fun spec => match spec with
    | `(articlePhraseExport| export_term $key:ident) => some key
    | _ => none) | none
  -- The original phrase's dependency and condition ownership are not
  -- semantic operands of its terminology. Explicit logical scope or an
  -- independently authored model still needs its own interpretation.
  guard (!words.isEmpty &&
    !marks.any (fun mark => [`all,`any,`not].contains mark.getId) &&
    exports.all (fun spec => match spec with
      | `(articlePhraseExport| export_term $_:ident) => true
      | `(articlePhraseExport| condition $[$_:ident]?) => true
      | _ => false))
  let mut types := #[]
  for word in words do
    let `(articleIndentedLine| | $_:ident $_:str $[. $_:ident]? => $render:term) := word | none
    let `(model $_:ident $[: $ty:term]? := $value:term => { $_:structInstField,* }) := render | none
    if let some declared := ty then types := types.push declared
    else guard value.raw.isIdent
  let some common := types[0]? | none
  guard (types.all (· == common))
  return (key, root, range, words, common)

/-- Collect actual typed exports once, including constituents below a
retained sentence's structural root. Ancestor windows belong to the
same source occurrence and must not disappear during a local reuse. -/
partial def collectTermSources (owner : Name)
    (scope : Option (TSyntax `articleEditionScope))
    (line : TSyntax `articleIndentedLine)
    (ancestors : Array (TSyntax `articleNodeWindow) := #[]) : Array CollectedSource := Id.run do
  let `(articleIndentedLine| | $_tag:ident $[. $_marks:ident]* $[$range:articleNodeWindow]? $_exports:articlePhraseExport* $[($_name:ident := $_value:term)]? $children:articleIndentedLine* $[, $_review:term]?) := line | return #[]
  let windows := match range with | some window => ancestors.push window | none => ancestors
  let own := match flatTerm? line with
    | some (key, root, _, words, common) => #[{ owner, scope, key, root, windows, words, common : CollectedSource }]
    | none => #[]
  return own ++ children.flatMap (fun child => collectTermSources owner scope child windows)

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
  let some (key, root, _, words, _) := flatTerm? child | return child
  unless (history.find? (fun s => s.isIdent && s.getId == key.getId)).isSome do return child
  let selection ← termSelection root key words
  -- Insert the selected export on the actual constituent; keep its
  -- grammatical roles and independent condition ownership intact.
  return ⟨child.raw.setArg 4 (mkNullNode (#[selection.raw] ++ child.raw[4].getArgs))⟩

private def inheritCollectedWords (sources : Array CollectedSource)
    (scope : Option (TSyntax `articleEditionScope)) (termId tag : TSyntax `ident)
    (window : Option (TSyntax `articleNodeWindow)) (spelling : TSyntax `str) :
    MacroM (TSyntax `ident × Array (TSyntax `articleIndentedLine)) := do
  let mut matchesFound := #[]
  for src in sources do
    unless termExportName src.owner src.key.getId == termId.getId do continue
    -- Equal repeated windows represent the same restriction. Distinct
    -- ancestor restrictions cannot be inferred to equal the citing window.
    let sameWindow := match window with
      | none => src.windows.isEmpty
      | some range => !src.windows.isEmpty && src.windows.all (· == range)
    unless src.root.getId == tag.getId && src.scope == scope && sameWindow do
      Macro.throwErrorAt termId "collected term has a different category or edition window"
    matchesFound := matchesFound.push (src.owner, src.key, src.words, src.common)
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
  return ⟨id, none, models.flatMap (·.1), windows, false, none, models, none, none⟩

/-- Collect phrase bindings in dependency order before lowering the native tree.
A collection owns its lexical children, including version-specific alternatives. -/
partial def selectedPhrases (inlineModel : Bool) (line : TSyntax `articleIndentedLine)
    (bindings : Array SelectedPhrase) (sources : Array CollectedSource)
    (scope : Option (TSyntax `articleEditionScope))
    (owner : Name) (effects : NameSet)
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
    let (child, more) ← selectedPhrases inlineModel child bindings sources scope owner effects windows
    nested := nested.push child
    bindings := more
  -- A reference acquires its member bindings during descent. Collect them
  -- from the expanded children, including when nested inside another group.
  let selectedMembers := fun _ : Unit => nested.flatMap fun child => selectedWords child.raw
  let numbered := children.size > 1 && children.all numberedChild
  let ownStart := bindings.size
  let mut keep := #[]
  for spec in exports do
    match spec with
    | `(articlePhraseExport| as $id:ident $[: $operandType:term]?) =>
      if children.any numberedChild && !numbered then
        Macro.throwErrorAt id "each direct item needs its own source address"
      -- A stable coordination inside a changing sentence still has the
      -- same member boundaries as a fixed sentence. Compose its checked
      -- locals instead of flattening multi-word members into one list.
      let derivedKind : Option SelectedFrameKind :=
        if tag.getId == `NOUN && operandType.isNone && qualifiedNominalGroupShape children then
          some .nominalGroup
        else if tag.getId == `NOUN && (nominalFrameShape children ||
            (operandType.isSome && nominalCoordinationProjectionShape children)) then some .nominal
        else if [`S, `VERB].contains tag.getId && predicateCoordinationShape children then some .predicateGroup
        else if (tag.getId == `S && sourcePredicateShape children) ||
          (tag.getId == `VERB && localPredicateShape children) then some .predicate
        else none
      if inlineModel && derivedKind.isSome && (operandType.isNone || tag.getId == `NOUN) then
        -- The retained evaluator reads the same source frame
        -- on the actual edition tree. The compiler supplies its source identity.
        let key := owner ++ id.getId
        let marker ← `(())
        bindings := bindings.push ⟨id, some marker, selectedMembers (), windows,
          false, operandType, #[], none, derivedKind.map (key, ·)⟩
      else if inlineModel && tag.getId == `S && !children.any (fun c => containsVersionedNode c.raw) &&
          (directClauseOrder? children).isSome then
        let op ← `(PredicateArguments.mk)
        let frame ← fixedApplication .anonymous op children none (category := `S)
        let value ← match operandType with
          | none => pure frame
          | some ty => `(($frame : $ty))
        let members ← directCompositionKeys `S children
        bindings := bindings.push ⟨id, some value, members, windows, false, none, #[], none, none⟩
      else if inlineModel && windows.isEmpty && !containsVersionedNode line.raw &&
          children.any directConjunct then
        let value ← fixedCoordination .anonymous id children
          (target := if numbered then none else operandType)
        bindings := bindings.push ⟨id, some value, selectedMembers (), windows, numbered, operandType, #[], none, none⟩
      else if inlineModel && !numbered && directMemberSequence children &&
          marks.all (fun mark => ![`any, `all, `not].contains mark.getId) &&
          !children.any (fun child => (conditionLink? child).isSome) then
        bindings := bindings.push (← selectedCoordination id children windows operandType)
      else
        if operandType.isSome && !numbered then
          Macro.throwErrorAt id "a common member type requires a checked coordination"
        bindings := bindings.push ⟨id, none, selectedMembers (), windows, numbered, operandType, #[], none, none⟩
    | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $rhs:term) =>
      -- Command's source-derived normative root has no author effect
      -- expression. Resolve its effect against this edition's actual tree.
      if inlineModel then
        if let `($derive:ident $_:term $_:term $_:term) := rhs then
          if derive.getId.eraseMacroScopes == `CnLaw.Syntax.ClauseTree.normativeFrame then
            let marker ← `(())
            bindings := bindings.push ⟨id, some marker, selectedMembers (), windows,
              false, none, #[], none, some (owner ++ id.getId, .normativeRule)⟩
            continue
      if inlineModel && effects.contains id.getId then
        let effect ← match ty with
          | some t => `(($rhs : $t))
          | none => pure rhs
        bindings := bindings.push ⟨id, some effect, selectedMembers (), windows,
          false, none, #[], none, some (owner ++ id.getId, .conditionRule)⟩
        continue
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
      bindings := bindings.push ⟨id, some value, members, windows, false, none, #[], none, none⟩
    | _ => keep := keep.push spec
  if inlineModel then
    if let some pos := tag.raw.getPos? then
      let own := exports.filterMap fun spec => match spec with
        | `(articlePhraseExport| as $id:ident $[: $_:term]?) => some id.getId
        | `(articlePhraseExport| model $id:ident $[: $_:term]? := $_:term) => some id.getId
        | _ => none
      bindings := bindings.mapIdx fun i binding =>
        if ownStart ≤ i && own.contains binding.name.getId then
          { binding with sourcePosition := some pos.byteIdx }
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

/-- The already elaborated retained syntax determines its edition type. -/
private abbrev RetainedNode.editionType {Edition : Type} (_ : RetainedNode Edition Component) : Type :=
  Edition

/-- A required node must be present. A collection discards only absent branches;
a repeated slot or a role mismatch fails the entire evaluation. -/
def selectedEvaluator (editions : TSyntax `term) (syntaxAt : TSyntax `ident) (words : Array NamedModelWord) (phrases : Array SelectedPhrase)
    (result : TSyntax `term) (wordWindows : NameMap SelectedWindows := {})
    (sourceNumbered : Bool := false) : MacroM (TSyntax `term) := do
  let tree ← MonadQuotation.addMacroScope `selectedTree
  let tree := mkIdent tree
  let index := mkIdent (← MonadQuotation.addMacroScope `selectedAnchors)
  let readLocal (word : NamedModelWord) : MacroM (TSyntax `term) := do
    let some anchor := word.anchor | Macro.throwErrorAt word.name "selected words require a typed slot"
    let bound := word.bound
    `(ClauseTree.localIndexedValueAt $index $anchor $bound)
  let edition := mkIdent (← MonadQuotation.addMacroScope `selectedEdition)
  let editionList := mkIdent (← MonadQuotation.addMacroScope `selectedEditionList)
  let editionOrdinal := mkIdent (← MonadQuotation.addMacroScope `selectedEditionOrdinal)
  let expectedTree := mkIdent (← MonadQuotation.addMacroScope `expectedSelectedTree)
  let isActive (windows : SelectedWindows) : MacroM (TSyntax `term) := do
    let mut active ← `(true)
    for (first, last) in windows do
      let lo ← match first with
        | some x => `(List.idxOf ($x : RetainedNode.editionType $syntaxAt) $editionList)
        | none => `(0)
      let hi ← match last with
        | some x => `(List.idxOf ($x : RetainedNode.editionType $syntaxAt) $editionList)
        | none => `(List.length $editionList - 1)
      active ← `($active && decide ($lo ≤ $editionOrdinal ∧ $editionOrdinal ≤ $hi))
    return active
  let mut body ← if sourceNumbered then `($result $tree) else pure result
  let mut names := NameSet.empty
  let mut grouped := NameSet.empty
  for phrase in phrases.reverse do
    let id := phrase.name
    if names.contains id.getId || words.any (·.name.getId == id.getId) then
      Macro.throwErrorAt id "duplicate selected node name"
    names := names.insert id.getId
    let active ← isActive phrase.windows
    if let some authored := phrase.value then
      let value ← match phrase.derivedFrame with
        | none => pure authored
        | some (key, .conditionRule) =>
          `((ClauseTree.deriveRule? $tree $(quote key)
              (inferInstance : ConditionEvidence (Lean.Name → CnLaw.Organization.FactStatus)) $authored).toOption)
        | some (key, .normativeRule) =>
          `((do
            let effect ← ClauseTree.normativeFrameFor? $tree $(quote key)
            let expected ← ClauseTree.normativeFrameFor? $expectedTree $(quote key)
            guard (effect == expected)
            (ClauseTree.deriveRule? $tree $(quote key)
              (inferInstance : ConditionEvidence (Lean.Name → CnLaw.Organization.FactStatus)) effect).toOption))
        | some (key, kind) => do
          let resolve ← match kind, phrase.operandType with
            | .nominalGroup, _ => pure (mkIdent `CnLaw.Syntax.ClauseTree.nominalMembersFor?)
            | .nominal, some _ => pure (mkIdent `CnLaw.Syntax.ClauseTree.nominalMembersFor?)
            | .nominal, none => pure (mkIdent `CnLaw.Syntax.ClauseTree.nominalFrameFor?)
            | .predicate, _ => pure (mkIdent `CnLaw.Syntax.ClauseTree.predicateFrameFor?)
            | .predicateGroup, _ => pure (mkIdent `CnLaw.Syntax.ClauseTree.predicateFramesFor?)
            | .conditionRule, _ | .normativeRule, _ => Macro.throwErrorAt id "expected a source frame"
          let frameId := mkIdentFrom id `resolvedSourceFrame
          let result ← match kind, phrase.operandType with
            | .nominalGroup, _ =>
              `(NominalProjection.project (Value := List SourceNominalMember) $frameId)
            | .nominal, some ty => `(NominalProjection.project (Value := $ty) $frameId)
            | _, _ => `(pure $frameId)
          `(do
            let $frameId ← ($resolve:ident $tree $(quote key))
            let expected ← $resolve:ident $expectedTree $(quote key)
            guard ($frameId == expected)
            ($result:term))
      let outside := (words.map (·.name) ++ phrases.map (·.name)).filter fun key =>
        !names.contains key.getId && !phrase.members.contains key.getId
      if phrase.windows.isEmpty then
        if phrase.derivedFrame.isSome then
          body ← `(do
            let $id ← selected_scope% [$outside,*] ($value)
            ($body:term))
        else body ← `(let $id := selected_scope% [$outside,*] ($value); $body)
      else
        -- A versioned binding consumes its heterogeneous inputs as a unit.
        -- Reject a partial group in either direction. Reader failure is never absence.
        if phrase.members.isEmpty then Macro.throwErrorAt id "empty versioned binding"
        let mut present ← if phrase.derivedFrame.isSome then
          `(selected_scope% [$outside,*] ($value))
        else `(some (selected_scope% [$outside,*] ($value)))
        let mut absent ← match phrase.derivedFrame with
          | some (key, _) => `((CnLaw.Syntax.ClauseTree.fieldOccurrence? $tree $(quote key)).isNone)
          | none => `(true)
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
            else if sourceNumbered then
              let value := mkIdent (← MonadQuotation.addMacroScope `sourceOperand)
              let payload ← sourcePayloadTerm word.bound (← `($value))
              let sourceType := word.type
              `(($reader).map (Option.map (fun ($value:ident : $sourceType) => ($anchor, $payload))))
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
        let readGroup ← if sourceNumbered then
          `(if $active then ClauseTree.numberedSource $tree $id
            else some (NumberedSource.mk none []))
        else `(if $active then ClauseTree.numberedSelection $tree $id else some [])
        body ← `(do
          let $id ← ([$readers,*].mapM id).map List.reduceOption
          guard ((!List.isEmpty $id) == $active)
          let $id ← ($readGroup:term)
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
  let checkConditions ← if phrases.any (fun phrase => phrase.derivedFrame.any fun (_, kind) =>
      match kind with | .conditionRule | .normativeRule => true | _ => false) then
    `(guard (ClauseTree.conditionSignature $tree == ClauseTree.conditionSignature $expectedTree))
    else `(pure ())
  `(fun ($edition : RetainedNode.editionType $syntaxAt) ($tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) =>
    (show Option _ from do
      let $editionList : List (RetainedNode.editionType $syntaxAt) := $editions
      let $editionOrdinal := List.idxOf $edition $editionList
      let some $expectedTree:ident := ($syntaxAt $edition).join | none
      guard (($expectedTree).layout.requiredAnchors == ($tree).layout.requiredAnchors &&
        ClauseTree.grammar $expectedTree == ClauseTree.grammar $tree)
      ($checkConditions:term)
      let $index := ($tree).localAnchorIndex
      letI : RetainedModelContext := ⟨$tree⟩
      ($body:term)))

/-- One checked edition-local tuple of exposed source payloads; both a
direct root projection and the named query reuse this exact evaluator. -/
def retainedPhrasePayloadPlan (mapping : Ident)
    (editions : TSyntax `term) (syntaxAt : Ident) (words : Array NamedModelWord)
    (phrases : Array SelectedPhrase) (wordWindows : NameMap SelectedWindows)
    (sourceNumbered : Bool := false) : MacroM (Ident × TSyntax `command) := do
  let exposed := phrases.filter (·.sourcePosition.isSome)
  let payloads := mkIdentFrom mapping (mapping.getId.str "selectedPhrasePayloads")
  let mut tuple ← `(())
  for phrase in exposed.reverse do
    let name := phrase.name
    tuple ← `(($name, $tuple))
  let result ← if sourceNumbered then `(fun _ => some $tuple) else `(some $tuple)
  let evaluator ← selectedEvaluator editions syntaxAt words phrases result wordWindows sourceNumbered
  let command ← `(
    @[legal_auxiliary "AI: one checked edition-local payload plan for named phrases"]
    private def $payloads := $evaluator)
  return (payloads, command)

private def retainedPhraseProjection (values : Ident) (index : Nat) : MacroM (TSyntax `term) := do
  let mut value : TSyntax `term := ⟨values.raw⟩
  for _ in [:index] do value ← `(($value).2)
  `(($value).1)

/-- A retained root may directly expose one already resolved native field.
Only a unique, unversioned compiler-derived frame is eligible: a function,
a versioned optional field or a distinct rule is not inferred equivalent. -/
def directRetainedRootField? (history : TSyntax `term) (phrases : Array SelectedPhrase) :
    Option (Name × Nat) := do
  let `(({ conclusion := $_:str, scopeNote := $_:str, value := $model:term })) := history | none
  let `(some $name:ident) := model | none
  let exposed := phrases.filter (·.sourcePosition.isSome)
  let [(phrase,index)] := exposed.toList.zipIdx.filter (fun (phrase,_) => phrase.name.getId == name.getId) | none
  guard (phrase.windows.isEmpty && !phrase.numbered && phrase.derivedFrame.any (fun (_, kind) =>
    match kind with | .predicate | .predicateGroup | .nominal | .nominalGroup => true | _ => false))
  return (name.getId,index)

def retainedRootProjection (payloads : Ident) (index : Nat) : MacroM (TSyntax `term) := do
  let values := mkIdent (← MonadQuotation.addMacroScope `selectedRootValues)
  let value ← retainedPhraseProjection values index
  `(fun edition tree => ($payloads edition tree).map (fun $values => $value))

/-- Reuse the same selected phrase evaluator, with its checked edition
windows and operand dependency order. Query-only payloads are one typed
internal product, never additional sentence result fields. -/
def appendRetainedPhraseQueries (ns : Name) (mapping : Ident)
    (editions : TSyntax `term) (syntaxAt : Ident) (words : Array NamedModelWord)
    (phrases : Array SelectedPhrase) (wordWindows : NameMap SelectedWindows)
    (initial : Array (TSyntax `command)) (sourceNumbered : Bool := false)
    (sharedRoot : Option (Ident × Name) := none) : MacroM (Array (TSyntax `command)) := do
  let exposed := phrases.filter (·.sourcePosition.isSome)
  if exposed.isEmpty then return initial
  let (payloads, initial) ← match sharedRoot with
    | some (payloads, _) => pure (payloads, initial)
    | none => do
      let (payloads, command) ← retainedPhrasePayloadPlan mapping editions syntaxAt words phrases wordWindows sourceNumbered
      pure (payloads, initial.push command)
  let sentenceQuery := mkIdentFrom mapping (mapping.getId.str "queryAt")
  let mut commands := initial
  for phrase in exposed, i in [:exposed.size] do
    let key := ns ++ mapping.getId ++ phrase.name.getId
    let query := mkIdentFrom phrase.name ((mapping.getId ++ phrase.name.getId).str "queryAt")
    let values := mkIdent (← MonadQuotation.addMacroScope `selectedPayloads)
    let value ← retainedPhraseProjection values i
    let body ← if sharedRoot.any (fun (_, root) => root == phrase.name.getId) then
      `(fun edition => do
        let some sentence := $sentenceQuery edition | none
        SourceQuery.retainedNodeIn? sentence $(quote key) none sentence.value.expected)
    else if phrase.value.isSome && !phrase.windows.isEmpty then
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

/-- A relative-source sentence with real textual alternatives derives its
result from one selected native frame or numbered collection. Both reuse
the existing checked edition-local evaluator; neither enumerates or copies
whole historical syntax trees. -/
def inferredRetainedInterpretation (authoredItem : TSyntax `articleSentenceSpec)
    (editions : TSyntax `term) (retainedSyntax : TSyntax `ident) (words : Array NamedModelWord)
    (selected : Array SelectedPhrase) (wordWindows : NameMap SelectedWindows) : MacroM (TSyntax `term) := do
  let #[group] := selected |
    Macro.throwErrorAt authoredItem "a derived retained sentence needs exactly one native frame or numbered collection"
  unless group.numbered do
    unless group.derivedFrame.isSome do
      Macro.throwErrorAt group.name "expected a native structural result or numbered collection"
    let name := group.name
    let result ← `(some $name)
    let evaluate ← selectedEvaluator editions retainedSyntax words selected result wordWindows
    return ← `(({ conclusion := "由实际选中版的句法结构派生。", scopeNote := "仅对选中版的真实节点、关系和法源求值。", evaluate := $evaluate } : RetainedInterpretation _ _ _))
  let operand ← match group.operandType with
    | some target => pure target
    | none =>
      -- A numbered source needs neither a homogeneous type nor an
      -- author-supplied grammatical role union. Use the existing actual
      -- typed payload registration, independently resolving each member.
      `(SourcePayloadBinding)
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
  let result ← `(fun sourceTree => NumberedSentence.evaluate sourceTree $context $items)
  let evaluate ← selectedEvaluator editions retainedSyntax words selected result {} true
  `(letI $derivation : NumberedSentence $contextType $operand _ := inferInstance
    ({ conclusion := NumberedSentence.conclusion (self := $derivation)
       scopeNote := NumberedSentence.scopeNote (self := $derivation)
       evaluate := $evaluate } : RetainedInterpretation _ _ _))

def retainedEditionsTerm (family : TSyntax `ident) (windows first : TSyntax `term)
    (last : Option (TSyntax `term)) (prepared : Option Ident := none) : MacroM (TSyntax `term) :=
  match last, prepared with
  | some last, _ => `(CnLaw.Edition.Family.between $family $first $last)
  | none, some lookup => `(CnLaw.Edition.PreparedWindowLookup.recordedFrom $lookup $first)
  | none, none => `(CnLaw.Edition.Family.recordedFrom $family $windows $first)

/-- All declared coordinates use the same range and uniqueness rules.
The caller supplies coordinates of the appropriate type for its layer. -/
private def sourceAddressWindows (context : Option (TSyntax `ident × TSyntax `term))
    (entries : Array (TSyntax `term × TSyntax `articleSourceWindow)) (prepared : Option Ident := none) : MacroM (TSyntax `term) := do
  let alternatives ← entries.mapM fun (coordinate, window) => do
    let some (family, windows) := context |
      Macro.throwErrorAt window "source windows require the registered edition family"
    let `(articleSourceWindow| retained_from $first:term $[through $last:term]?) := window |
      Macro.throwErrorAt window "expected an edition window"
    let editions ← retainedEditionsTerm family windows first last prepared
    `(($editions, $coordinate))
  `(RetainedSource.addressInWindows [$alternatives,*])

def articleParagraphAt (path : TSyntax `articleSourceParagraph) (article : Option (TSyntax `articleSourceNumber))
    (context : Option (TSyntax `ident × TSyntax `term))
    (lower : TSyntax `str → MacroM (TSyntax `term) := fun spelling => pure ⟨spelling.raw⟩)
    (prepared : Option Ident := none) :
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
      if let some number := row[1].getArgs[0]? then
        let some declared := article |
          Macro.throwErrorAt row "relative descendant positions inherit the selected article"
        unless (← articleIdValue ⟨number⟩) == (← articleIdValue declared) do
          Macro.throwErrorAt row "declare article number changes at the article source"
      entries := entries.push (← lower ⟨row[2]⟩, ⟨row[3]⟩)
    sourceAddressWindows context entries prepared

-- Lower only the changed native spine. Unaffected children still
-- use the ordinary authoring pipeline. The independent quotation is bound later.
private partial def lowerNormalizedRetainedLine (inlineModel : Bool) (defaults domain : TSyntax `term)
    (line : TSyntax `articleIndentedLine) (retainedFields : Std.HashMap Nat (List RetainedPhraseField) := {})
    (prepared : Option Ident := none) (inputs : Array Name := #[])
    (scopeKey : Option Name := none) : MacroM (TSyntax `term) := do
  if !containsVersionedNode line.raw then
    let child := (← lowerLineWithEvidence line (inputs := inputs) (scopeKey := scopeKey)
      (retainedFields := retainedFields)).1
    return ← `(RetainedNode.fixedFor (CnLaw.Edition.ArticleDefaults.family $defaults) (ltree% $child))
  let restrict (window : TSyntax `articleNodeWindow) (child : TSyntax `term) : MacroM (TSyntax `term) := do
    let (first, last) ← nodeWindowBounds window
    let first ← match first with
      | some edition => `(some $edition)
      | none => `(none)
    let last ← match last with
      | some edition => `(some $edition)
      | none => `(none)
    `(RetainedNode.within $domain $first $last $child)
  match line with
  | `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? $window:articleNodeWindow
      $[=> $review:term]?) => do
    let plain ← match review with
      | some termValue => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]? => $termValue)
      | none => `(articleIndentedLine| | $tag:ident $text:str $[. $dep:ident]?)
    let child := (← lowerLineWithEvidence plain (inputs := inputs) (scopeKey := scopeKey)
      (retainedFields := retainedFields)).1
    restrict window (← `(RetainedNode.fixed (ltree% $child)))
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?) => do
    if let some window := window then
      let plain ← `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $exports:articlePhraseExport* $[($name:ident := $relation:term)]? $children:articleIndentedLine* $[, $review:term]?)
      return ← restrict window (← lowerNormalizedRetainedLine inlineModel defaults domain plain retainedFields prepared inputs scopeKey)
    let anchor ← conditionAnchor? line
    let sources := exports.filterMap phraseSource?
    let conditionExports := exports.filter fun spec => spec.raw[0].getAtomVal == "condition"
    let labels := exports.filter (·.raw.isOfKind `CnLaw.Syntax.articleRetainedPhraseCategory)
    let termRefs := exports.filterMap fun spec => match spec with
      | `(articlePhraseExport| use_term $id:ident) => some id
      | _ => none
    unless sources.size + conditionExports.size + labels.size + termRefs.size == exports.size && sources.size ≤ 1 &&
        conditionExports.size ≤ 1 && name.isNone && relation.isNone do
      Macro.throwErrorAt line "edition-dependent export or model binding is not yet supported on the varied parent"
    let (modes, marks, negate, operation) ← conditionModes line marks
    let links := children.filterMap conditionLink?
    let relative ← relativeConditionGrouping? line marks modes operation negate links anchor.isSome
    let requested := relative.isNone && (!operation.isEmpty || !links.isEmpty)
    let nominal ← if relative.isSome then pure none else
      nominalConditionGrouping? line children negate operation links
        (anchor.isSome || !inputs.isEmpty)
    let grouped := requested && nominal.isNone
    let plan ← conditionSelections line tag children anchor grouped false
    let operands := plan.selections.mapIdx (fun i keys => plan.nested[i]! || !keys.isEmpty)
    let grouping ← if (relative.or nominal).isSome then pure (relative.or nominal)
      else if modes.isEmpty && links.isEmpty then pure none else
        conditionGroupTerm line children negate operation links operands
    let children := children.map lexicalCoordinator
    let (kinds, relations) := marks.partition fun mark => [`adjunction, `projection].contains mark.getId
    unless kinds.size ≤ 1 && relations.size ≤ 1 do
      Macro.throwErrorAt tag "expected at most one attachment and one dependency"
    let selected := mkIdentFrom tag `selectedChildren
    let attachment := kinds[0]?.getD (mkIdentFrom tag `projection)
    let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
    let native ← if tag.getId == `S then
        `(ClauseTree.nativeClause $attachment $selected)
      else do
        unless kinds.size == 1 || [`NOUN, `VERB, `ADJ, `PROPN, `PRON].contains tag.getId do
          Macro.throwErrorAt tag "the varied parent requires S or a native phrase category"
        let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
        `(ClauseTree.nativePhrase $pos $attachment $selected)
    let built ← lowerDependency native relations[0]?
    let built ← match grouping with
      | some group => `(ClauseTree.withConditionGrouping $built $group)
      | none => pure built
    let built ← markRetainedPhraseFields tag retainedFields built
    let review ← if scopeKey.isSome then
      some <$> nodeReading review (← `({ adjunctDistribution := .distributive }))
      else pure review
    let built ← attachPhraseReview built review
    let built ← termRefs.reverse.foldlM (fun child termId => `(use_term $termId:ident => $child)) built
    let built ← match scopeKey with
      | some key => `(ClauseTree.withConditionInput $built $(quote key))
      | none => pure built
    let built ← if inlineModel && children.any directConjunct then
        `(ClauseTree.selectConjuncts $built) else pure built
    -- Only stable direct children can establish the shared grammatical role.
    -- The parent quotation itself depends on the selected edition.
    let stable := children.filter hasStablePrinting
    let parent : Option IndentedParentRelation := if hasGrammarRelation marks stable then some (.grammatical none) else none
    let retained ← children.mapIdxM fun index child => do
      let childInputs := if plan.nested[index]! then #[] else
        if let some key := anchor then #[key] else
          if inputs.isEmpty then plan.selections[index]! else inputs
      let childScope := plan.scopes[index]!
      if let `(articleIndentedLine| | $tag:ident $text:str $window:articleNodeWindow => $review:term) :=
          (child : TSyntax `articleIndentedLine) then
        if let `({ $fields:structInstField,* }) := review then
          let conditionSeparator := grouped && grouping.isSome && !operation.isEmpty &&
            windowedConditionCoordinator children operands index window
          let separator := conditionSeparator || (parent.isSome && finalCoordinator children index (some window))
          if !hasWordReviewValue fields.getElems &&
              (directGrammarMarker line.raw tag.getId || separator) then
            let plain ← `(articleIndentedLine| | $tag $text [] , $review)
            let markerParent : Option IndentedParentRelation :=
              if conditionSeparator then some (.grammatical none) else parent
            let inherited ← inheritParentRelation markerParent plain (separator := separator)
            return ← restrict window (← lowerNormalizedRetainedLine inlineModel defaults domain inherited retainedFields prepared childInputs childScope)
      if let `(articleIndentedLine| | $tag:ident $text:str [] $window:articleNodeWindow
          $[at_slot $slot:ident]? $[, $note:term]?) := (child : TSyntax `articleIndentedLine) then
        let plain ← `(articleIndentedLine| | $tag $text [] $[at_slot $slot]? $[, $note]?)
        let inherited ← inheritParentRelation parent plain
        restrict window (← lowerNormalizedRetainedLine inlineModel defaults domain inherited retainedFields prepared childInputs childScope)
      else
        lowerNormalizedRetainedLine inlineModel defaults domain (← inheritParentRelation parent child line.raw
          (directSeparator parent children index)) retainedFields prepared childInputs childScope
    let tree ← `(RetainedNode.assemble [$retained,*] (fun $selected => $built))
    let tree ← if labels.isEmpty then pure tree else do
      let rows ← labels.mapM fun spec => do
        let `(articlePhraseExport| category $tag:ident $[. $marks:ident]* $window:articleNodeWindow) := spec
          | Macro.throwErrorAt spec "expected a retained native phrase category"
        let (kinds, relations) := marks.partition fun mark => [`adjunction, `projection].contains mark.getId
        unless kinds.size ≤ 1 && relations.size ≤ 1 do
          Macro.throwErrorAt spec "expected at most one attachment and one dependency"
        let category ← if tag.getId == `S then `(PhraseStructure.Cat.S) else do
          let pos := mkIdentFrom tag (`UD.UPOS ++ tag.getId)
          `(PhraseStructure.Cat.lex $pos)
        let attachment := kinds[0]?.getD (mkIdentFrom tag `projection)
        let attachment := mkIdentFrom attachment (`PhraseStructure.Tree.PhraseKind ++ attachment.getId)
        let dependency ← match (relations[0]? : Option (TSyntax `ident)) with
          | none => `(none)
          | some rel =>
            let dep := mkIdentFrom rel (`UD.DepRel ++ rel.getId)
            `(some $dep)
        let (first, last) ← nodeWindowBounds window
        let first ← match first with
          | some edition => `(some $edition)
          | none => `(none)
        let last ← match last with
          | some edition => `(some $edition)
          | none => `(none)
        `(RetainedPhraseLabelWindow.within $domain $first $last ⟨$category, $attachment, $dependency⟩)
      `(RetainedNode.withLabels $tree $domain [$rows,*])
    if let some (article, address) := sources[0]? then
      let family := mkIdent (← MonadQuotation.addMacroScope `sourceFamily)
      let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
      let addressAt ← articleParagraphAt address article (some (family, windows)) positionTerm prepared
      `(let $family := CnLaw.Edition.ArticleDefaults.family $defaults
        RetainedNode.withAuthoredSource $tree $(← optionalArticleIdTerm article) $addressAt)
    else pure tree
  | _ => Macro.throwErrorAt line "put the edition range on the changed word or phrase"

/-- Normalize the authored retained tree once, using the same scope pass as
fixed source. Only the necessary changing spine is then assembled. -/
def lowerRetainedLine (inlineModel : Bool) (defaults domain : TSyntax `term)
    (line : TSyntax `articleIndentedLine) (retainedFields : Std.HashMap Nat (List RetainedPhraseField) := {})
    (prepared : Option Ident := none) : MacroM (TSyntax `term) := do
  let normalized ← normalizeConditionScopes (normalizeArticleReviewOrder line.raw)
  lowerNormalizedRetainedLine inlineModel defaults domain ⟨normalized⟩ retainedFields prepared

def rootArticleAt (source : TSyntax `articleRootSource) (family : TSyntax `ident)
    (windows : TSyntax `term) (prepared : Option Ident := none) : MacroM (TSyntax `term) := do
  let first : TSyntax `articleSourceNumber := ⟨source.raw[0]⟩
  let firstId ← articleIdTerm first
  if !source.raw.isOfKind `CnLaw.Syntax.articleRootSourceWindows then
    let reference ← match prepared with
      | some lookup => `(CnLaw.Edition.PreparedWindowLookup.referenceFor? $lookup)
      | none => `(CnLaw.Edition.Family.reference? $family)
    return ← `(fun edition => if ($reference edition).isSome then
      some $firstId else none)
  let mut entries := #[(firstId, ⟨source.raw[1]⟩)]
  for row in source.raw[2].getArgs do
    let number : TSyntax `articleSourceNumber := ⟨row[1]⟩
    entries := entries.push (← articleIdTerm number, ⟨row[2]⟩)
  sourceAddressWindows (some (family, windows)) entries prepared

end CnLaw.Syntax
