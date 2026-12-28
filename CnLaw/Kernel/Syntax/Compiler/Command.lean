import CnLaw.Kernel.Syntax.Compiler.Queries
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
import CnLaw.Kernel.Syntax.Query.SourceQueries.RelationFrames

namespace CnLaw.Syntax

open Lean

/-! Compiler implementation; the stable author-facing entry is `CnLaw.Syntax.Article`. -/

/-- The changing-source branch writes the same ordered compilation outputs
as the fixed branch; keep its code generation separate from article scheduling. -/
private structure RetainedExpansionState where
  commands : Array (TSyntax `command)
  clauseCommands : Array (TSyntax `command)
  competitionCommands : Array (TSyntax `command)
  reviewFamily : Option (TSyntax `ident)
  views : Array (TSyntax `term)
  nativeViews : Array (TSyntax `term)
  inheritedChecks : Array (TSyntax `term)
  collectedSources : Array CollectedSource

@[noinline] private def expandRetainedSentence (ns : Name) (functions effects : NameSet) (closedEffects : Std.HashMap (Nat × Name) (TSyntax `term))
    (projections : Name → Bool × Bool) (authoredItem : TSyntax `articleSentenceSpec)
    (sourceAddress : Option (TSyntax `term)) (mapping : Ident) (history : TSyntax `term)
    (editionScope : Option (TSyntax `articleEditionScope)) (children : Array (TSyntax `articleIndentedLine))
    (inferred inlineModel : Bool) (articleWindows : Option (Ident × TSyntax `term))
    (declared : Ident) (articlePrepared : Option Ident) (shared : Option SharedTemporalQueries) (state : RetainedExpansionState) : MacroM RetainedExpansionState := do
  let mut commands := state.commands
  let mut clauseCommands := state.clauseCommands
  let mut competitionCommands := state.competitionCommands
  let mut reviewFamily := state.reviewFamily
  let mut views := state.views
  let mut nativeViews := state.nativeViews
  let mut inheritedChecks := state.inheritedChecks
  let mut collectedSources := state.collectedSources
  let some (family, windows) := articleWindows |
    Macro.throwErrorAt authoredItem "edition-varying syntax requires a registered family and windows"
  let (editions, family) ← match editionScope with
    | none => pure ((⟨declared.raw⟩ : TSyntax `term), family)
    | some scope => match scope with
      | `(articleEditionScope| retained_from $first:term $[through $last:term]?) =>
        pure (← retainedEditionsTerm family windows first last articlePrepared, family)
      | _ => Macro.throwErrorAt scope "unsupported sentence edition scope"
  if reviewFamily.isNone then reviewFamily := some family
  let termScope ← `(Terminology.editionRefs $family $editions)
  let children ← resolveTermWords children termScope
  let defaults ← `(({ family := $family, windows := $windows } : CnLaw.Edition.ArticleDefaults _ _))
  let lookup ← match articlePrepared with
    | some known => pure (⟨known.raw⟩ : TSyntax `term)
    | none => `(CnLaw.Edition.ArticleDefaults.preparedWindows $defaults)
  let mut selected := #[]
  let mut prepared := children
  let mut subjectGroup : Option SelectedPhrase := none
  if inlineModel then
    prepared := #[]
    for child in children do
      -- Use an exported phrase's own name for its ordered value when
      -- requested. An unrelated export must not consume the word locals.
      let child ← selectExportedPhrase history.raw child
      let (child, bindings) ← selectedPhrases true child selected collectedSources editionScope (ns ++ mapping.getId) effects
      selected := bindings
      prepared := prepared.push (← anchorSelectedLine none (← `(PhraseKind.sentence)) child)
    for child in children do
      collectedSources := collectedSources ++ collectTermSources mapping.getId editionScope child
  else if let some first := children[0]? then
    let (subject, groups) ← selectedPhrases false first #[] collectedSources editionScope (ns ++ mapping.getId) effects
    if let #[group] := groups then
      if group.value.isSome || group.members.isEmpty then Macro.throwErrorAt first "expected coordinated subjects"
      subjectGroup := some group
      prepared ← (children.set! 0 subject).mapM fun child => do
        pure ⟨← relationAnchors group.members child.raw⟩
  let retainedFields := selected.foldl (fun (fields : Std.HashMap Nat (List RetainedPhraseField)) phrase =>
    match phrase.sourcePosition with
    | some pos =>
      let effect := closedEffects[(pos, mapping.getId ++ phrase.name.getId)]?
      fields.insert pos ((fields[pos]?.getD []) ++ [⟨ns ++ mapping.getId ++ phrase.name.getId, effect⟩])
    | none => fields) {}
  let domain := mkIdentFrom mapping (mapping.getId.str "editionOrdinalDomain")
  clauseCommands := clauseCommands.push (← `(
    @[legal_auxiliary "AI: one verified edition ordinal domain for the retained sentence"]
    def $domain := CnLaw.Edition.RetainedEditionDomain.checked $lookup $editions))
  let rows ← prepared.mapM fun child => lowerRetainedLine inlineModel defaults ⟨domain.raw⟩ child retainedFields articlePrepared
  let assembled ← `(RetainedNode.assemble [$rows,*] (PhraseStructure.Tree.node ClauseCategory.S))
  let (assembled, words) ← lowerNamedModelWords {} projections mapping.getId
    assembled.raw #[] none (some termScope)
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
    commands := commands.push (← namedPayloadDeclaration bound nodeType nodeValue
      (quote "AI: typed payload of the retained source node"))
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
  -- A direct root value is the projection of the exact same prepared tuple
  -- as its named field. Schedule the shared evaluator before both readers.
  -- It has the same selected dependencies as the former root evaluator.
  let directRoot := if subjectGroup.isSome then none else directRetainedRootField? history selected
  let (sharedRoot, rootProjection, sharedCommand) ← match directRoot with
    | none => pure (none, none, none)
    | some (name, index) => do
      let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
      let (payloads, command) ← retainedPhrasePayloadPlan mapping editions retainedSyntax words selected wordWindows
      let projection ← retainedRootProjection payloads index
      pure (some (payloads, name), some projection, some command)
  if let some command := sharedCommand then clauseCommands := clauseCommands.push command
  let interpretation ← match history with
    | `(({ conclusion := $conclusion:str, scopeNote := $scope:str, value := $model:term })) => do
      let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
      let evaluate ← match rootProjection with
        | some projection => pure projection
        | none => selectedEvaluator editions retainedSyntax words selected model wordWindows
      `(({ conclusion := $conclusion, scopeNote := $scope, evaluate := $evaluate } :
        RetainedInterpretation _ _ _))
    | _ =>
      if inferred then
        let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
        inferredRetainedInterpretation authoredItem editions retainedSyntax words selected wordWindows
      else pure history
  let queryScope := mkIdentFrom mapping (mapping.getId.str "queryScope")
  clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "Shared scoped edition lookup for the selected native reader"]
    def $queryScope := (⟨$lookup, ($domain).ordinals⟩ : CnLaw.Edition.QueryScope _ _)))
  let history ← `(RetainedSource.fromDeclaredTree $lookup
    $addressAt $retainedSyntax $interpretation)
  let history ← if subjectGroup.isSome then
      `(RetainedSource.forGrammar $retainedSyntax $history)
    else pure history
  let retainedSource := mkIdentFrom mapping (mapping.getId.str "retainedSource")
  clauseCommands := clauseCommands.push (← `(
    @[legal_auxiliary "AI: one retained source and evaluation for all article projections"]
    def $retainedSource := ($history : RetainedSource _ CnLaw.LegalModel.ReviewTypeBinding _)))
  let native := mkIdentFrom mapping (mapping.getId.str "nativeSourceAt")
  clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "Selected native source occurrence without a review projection"]
    def $native := RetainedSource.nativeSentenceAt? $(quote mapping.getId) $queryScope $retainedSource))
  nativeViews := nativeViews.push ⟨native.raw⟩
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
        ArticleSentence.declaredViewBinding? $key $queryScope $retainedSource))
    clauseCommands := clauseCommands.push (← `(
      def $modelAt := RetainedSource.declaredModelAt? $queryScope $retainedSource))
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
          ArticleSentence.retainedCoverage $key $queryScope $retainedSource =
            true := by decide +kernel))
    clauseCommands := clauseCommands.push (← `(
      def $binding :=
        ArticleSentence.checkedRetainedSourceFor $key $queryScope $retainedSource $coverage))
    clauseCommands := clauseCommands.push (← `(
      def $modelAt := fun edition => ($binding edition).map RetainedSentenceBinding.model))
    clauseCommands := clauseCommands.push (← `(
      def $modelIn := fun edition =>
        ArticleSentence.checkedRetainedModelAt $key $queryScope $retainedSource edition $coverage))
  let queryAt := mkIdentFrom mapping (mapping.getId.str "queryAt")
  clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: generated query for the actual retained edition tree"]
    def $queryAt := RetainedSource.declaredQueryAt? ``$modelAt $queryScope $retainedSource))
  clauseCommands ← appendTemporalQuery mapping family queryAt editions windows clauseCommands shared
  clauseCommands ← appendRetainedWordQueries mapping words clauseCommands
  if inlineModel then
    let wordWindows ← children.foldlM (fun acc child => selectedLeafWindows child acc) {}
    clauseCommands ← appendRetainedPhraseQueries ns mapping editions retainedSyntax words selected wordWindows clauseCommands
      (inferred && selected.any (·.numbered)) sharedRoot
  clauseCommands := clauseCommands.push (← `(
    def $view := fun edition => ($binding edition).map RetainedSentenceBinding.view))
  let occurrences := mkIdentFrom mapping (mapping.getId.str "termOccurrencesAt")
  clauseCommands := clauseCommands.push (← `(
    def $occurrences := ArticleSentence.retainedTermEntries $lookup $retainedSyntax $view))
  let entries := mkIdentFrom mapping (mapping.getId.str "termEntries")
  clauseCommands := clauseCommands.push (← `(
    @[terminology_projection, legal_auxiliary "AI: selected retained trees and edition-local term spans"]
    def $entries : Thunk (List Terminology.Entry) := Thunk.mk fun _ =>
      (($editions).flatMap $occurrences).map fun occurrence =>
        { occurrence with printedProjection := some $(quote entries.getId), varyingTree := true }))
  views := views.push ⟨view.raw⟩
  inheritedChecks := inheritedChecks.push (← `(
    ArticleSentence.checkProjectedModels $editions
      (fun edition => (($retainedSyntax edition).join).map ClauseTree.layout) $view))
  return ⟨commands, clauseCommands, competitionCommands, reviewFamily, views, nativeViews, inheritedChecks, collectedSources⟩

/-- Generate an ordinary typed term export only after its actual source tree
and typed model declarations exist. The evaluation chooses a declaration,
while the kernel checks the same shared source-head predicate. -/
syntax (name := deriveNominalTermExports) "derive_nominal_term_exports% " term:max term:max "[" ident,* "]" : command

@[command_elab deriveNominalTermExports] private unsafe def elabNominalTermExports :
    Lean.Elab.Command.CommandElab := fun stx => do
  let `(derive_nominal_term_exports% $tree:term $editions:term [$terms:ident,*]) := stx |
    Lean.Elab.throwUnsupportedSyntax
  let mut missing : Array (Lean.Name × Ident) := #[]
  for term in terms.getElems do
    let termName ← Lean.Elab.Command.liftTermElabM <|
      Lean.Elab.realizeGlobalConstNoOverloadWithInfo term
    if !(← getEnv).contains (exportedValueName termName) then
      missing := missing.push (termName, term)
  if missing.isEmpty then return
  let keys : Array (TSyntax `term) := missing.map fun (key, _) => quote key
  let selection ← `(ClauseTree.exportedNominalWitnesses $tree [$keys,*])
  let selected ← Lean.Elab.Command.liftTermElabM do
    let resultType ← Lean.Elab.Term.elabType (← `(List (Lean.Name × Option (List Nat × Lean.Name))))
    Lean.Elab.Term.evalTerm (List (Lean.Name × Option (List Nat × Lean.Name))) resultType selection
  unless selected.length == missing.size do
    throwError "nominal term export selection length mismatch"
  if !selected.any (·.2.isSome) then return
  -- The exact occurrence census is checked once at elaboration, not expanded
  -- as a kernel equality for each article. Every emitted alias then carries a
  -- kernel proof about its actual, addressed source phrase and unique head.
  let expected ← (selected.filterMap fun (key, head) =>
    head.map fun (_, declaration) => (key, declaration)).toArray.mapM fun (key, declaration) =>
      `(($(quote key), $(quote declaration)))
  let certificate ← `(ClauseTree.certifiesNominalExports $tree [$expected,*])
  let valid ← Lean.Elab.Command.liftTermElabM do
    let resultType ← Lean.Elab.Term.elabType (← `(Bool))
    Lean.Elab.Term.evalTerm Bool resultType certificate
  unless valid do throwError "nominal term export source occurrence certificate failed"
  for ((name, head), (requested, term)) in selected.toArray.zip missing do
    unless name == requested do
      throwError "nominal term export selection order mismatch"
    let some (path, declaration) := head | continue
    let indices : Array (TSyntax `term) := path.toArray.map (fun index => quote index)
    let key := quote name
    let head := quote declaration
    Lean.Elab.Command.elabCommand (←
      `(example : ClauseTree.exportedNominalHeadAt? $tree [$indices,*] $key = some $head := by
        first | decide +kernel | cbv))
    let bound := mkIdent declaration
    let published := mkIdent (Name.mkSimple "_root_" ++ exportedValueName name)
    Lean.Elab.Command.elabCommand (←
      `(@[legal_auxiliary "AI: typed reusable model of the actual nominal phrase head"]
        def $published := (⟨$term, $bound, $editions⟩ : Terminology.ExportedModel _)))

private def expandFormalizedArticle (ns : Name) (functions : NameSet) (rootModels : NameSet) (ruleKeys conditionEffects : NameSet) (closedConditionEffects : NameMap (Std.HashMap (Nat × Name) (TSyntax `term))) (domains : NameMap QueryDomain) (stx : Syntax) : MacroM Syntax :=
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
    let (retainedFamily, windows) ← match first, explicitFamily, explicitWindows with
      | some _, none, none =>
        let defaults := mkIdentFrom name (Name.mkSimple "articleEditionDefaults")
        let family := mkIdentFrom name (name.getId.str "editionFamily")
        commands := commands.push (← `(@[legal_auxiliary "AI: reference to the registered article edition family"]
          private def $family := CnLaw.Edition.ArticleDefaults.family $defaults))
        let windows ← `(CnLaw.Edition.ArticleDefaults.windows $defaults)
        pure (some family, some windows)
      | _, family, windows => pure (family, windows)
    let articleWindows := retainedFamily.bind fun family => windows.map (family, ·)
    let prepared := mkIdentFrom name (name.getId.str "preparedWindowLookup")
    let articlePrepared ← match articleWindows with
      | some (family, evidence) => do
        let domain ← if explicitFamily.isNone && explicitWindows.isNone then
          pure (⟨(mkIdentFrom name (Name.mkSimple "articlePreparedWindows")).raw⟩ : TSyntax `term)
        else `(CnLaw.Edition.Family.prepareWindowLookup $family inferInstance $evidence)
        commands := commands.push (← `(@[legal_auxiliary "Shared typed source evidence for one article"]
          def $prepared := $domain))
        pure (some prepared)
      | none => pure none
    let mut rootReader : Option (TSyntax `ident × TSyntax `articleSourceNumber) := none
    if let some source := rootSource then
      let some (family, retainedWindows) := articleWindows
        | Macro.throwErrorAt source "article source requires a registered edition family"
      let reader := mkIdentFrom name (name.getId.str "sourceArticleAt")
      let address ← rootArticleAt source family retainedWindows articlePrepared
      commands := commands.push (← `(def $reader (edition : _) := $address edition))
      rootReader := some (reader, ⟨source.raw[0]⟩)
    let declared := mkIdentFrom name (name.getId.str "retainedEditions")
    let mut temporalQueries : Option SharedTemporalQueries := none
    if let (some first, some family, some evidence) := (first, retainedFamily, windows) then
      let window := mkIdentFrom name (name.getId.str "retainedWindow")
      let retained ← retainedEditionsTerm family evidence first last.join articlePrepared
      commands := commands.push (← `(def $declared := $retained))
      let index := mkIdentFrom name (name.getId.str "editionWindowIndex")
      commands := commands.push (← `(@[legal_auxiliary "Shared operative index for the inherited edition range"]
        def $index := CnLaw.Edition.PreparedWindowLookup.windowIndex $prepared $declared))
      temporalQueries := some ⟨family, evidence, declared, prepared, index⟩
      commands := commands.push (← `(def $window :=
        CnLaw.Edition.PreparedWindowLookup.retainedWindow $prepared $declared))
      let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
      commands := commands.push (← `(@[legal_auxiliary "AI: exact delegated windows for the article's source references"]
        def $sourceWindow := CnLaw.LegalModel.preparedEditionWindowFor? $prepared))
      let sourceInForceAt := mkIdentFrom name (name.getId.str "sourceInForceAt")
      commands := commands.push (← `(@[legal_auxiliary "AI: retained article evidence at the case's legal instant"]
        def $sourceInForceAt {Instant : Type} (clock : CnLaw.TemporalValidity.EditionClock Instant)
            (instant : Instant) (source : CnLaw.LawSource.SourceText) : Bool :=
          CnLaw.LegalModel.sourceInForceAt $sourceWindow clock instant source))
    let mut clauseCommands : Array (TSyntax `command) := #[]
    let mut competitionCommands : Array (TSyntax `command) := #[]
    let mut reviewFamily : Option (TSyntax `ident) := none
    let mut views : Array (TSyntax `term) := #[]
    let mut nativeViews : Array (TSyntax `term) := #[]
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
        s.isOfKind `CnLaw.Syntax.articleInheritedSourceAddress && (hasDerivedSelection s ||
          s.getArgs.back?.any containsVersionedNode)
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
          let number : TSyntax `articleSourceNumber := ⟨args[4]!⟩
          let identity ← articleIdTerm number
          let paragraphAt ← articleParagraphAt ⟨args[5]!⟩ (some number) articleWindows (prepared := articlePrepared)
          let address ← `(fun edition => ($paragraphAt edition).map
            (fun path => ($identity, path)))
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
          let paragraphAt ← articleParagraphAt ⟨args[4]!⟩ (some firstNumber) articleWindows (prepared := articlePrepared)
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
          let updated ← expandRetainedSentence ns functions (conditionEffects.foldl (fun acc key => if key.getPrefix == mapping.getId then acc.insert (Name.mkSimple key.getString!) else acc) ({} : NameSet))
            ((closedConditionEffects.get? mapping.getId).getD {})
            projections authoredItem sourceAddress
            mapping history editionScope children inferred inlineModel articleWindows declared articlePrepared temporalQueries
            ⟨commands, clauseCommands, competitionCommands, reviewFamily, views, nativeViews, inheritedChecks, collectedSources⟩
          commands := updated.commands
          clauseCommands := updated.clauseCommands
          competitionCommands := updated.competitionCommands
          reviewFamily := updated.reviewFamily
          views := updated.views
          nativeViews := updated.nativeViews
          inheritedChecks := updated.inheritedChecks
          collectedSources := updated.collectedSources
          continue
      let (mapping, reading, evidence, editions, family, tree, declaredAddress, directChildren) ←
        match (⟨authoredItem.raw⟩ : TSyntax `loweredArticleSentence) with
        | `(loweredArticleSentence| | S $mapping:ident source $edition:term $article:articleSourceNumber $paragraph:articleSourceParagraph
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
              retainedEditionsTerm family windows first last articlePrepared
            | none => pure (⟨declared.raw⟩ : TSyntax `term)
          let requirements ← subjectRequirements children
          let (children, subject) ← grammaticalArguments mapping.getId children
          let children ← resolveTermWords children (← `(Terminology.editionRefs $family $editions))
          let children ← if otherCitations.any (fun names => names.toList.any (fun n => n.getRoot == mapping.getId)) then do
            let wanted := fun id => otherCitations.any (·.contains (mapping.getId ++ id))
            children.mapM (anchorSelectedLine (some wanted) (← `(PhraseKind.sentence)))
          else pure children
          -- Register the same exact, type-checked closed phrase payloads
          -- on fixed-source trees. Retained edition syntax is not required
          -- merely because an article has a retention interval.
          let closedEffects := (closedConditionEffects.get? mapping.getId).getD {}
          let sourceFields := closedEffects.toList.foldl
            (fun (fields : Std.HashMap Nat (List RetainedPhraseField)) ((pos, key), effect) =>
              fields.insert pos ((fields[pos]?.getD []) ++ [⟨ns ++ key, some effect⟩])) {}
          let native ← children.mapIdxM (fun index child => do
            return (← lowerLineWithEvidence child mapping.getId (path := .num `inheritedRelation index) (subject := subject)
              (requirements := requirements) (inRule := !requirements.isEmpty) (ns := ns)
              (retainedFields := sourceFields)).1)
          let (number, path, declared) ← if inheritedFixed then do
            let some (articleAt, _) := rootReader
              | Macro.throwErrorAt paragraph "a relative sentence source needs an article source"
            let paragraphAt ← articleParagraphAt paragraph (some article) articleWindows (prepared := articlePrepared)
            let addressAt ← `(fun edition => do
              let article ← ($articleAt edition)
              let path ← ($paragraphAt edition)
              return (article, path))
            let identity ← articleIdTerm article
            let number ← `(($articleAt $edition).getD $identity)
            pure (number, ← `(RetainedSource.baseParagraph $family $paragraphAt $edition), some addressAt)
          else if let `(articleSourceParagraph| $literal:str) := paragraph then
            pure (← articleIdTerm article, ⟨literal.raw⟩, none)
          else do
            let paragraphAt ← articleParagraphAt paragraph (some article) articleWindows (prepared := articlePrepared)
            let number ← articleIdTerm article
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
      let (reading, withSource) ← if declaredAddress.isSome then do
        -- The retained source exposes the selected address rather than a
        -- synthetic history at the first edition's position.
        let baseReading ← `(private def $reading : CnLaw.LegalModel.ConceptReading := $evidence)
        pure (⟨reading.raw⟩, commands.push baseReading)
      else bindNamedSource reading evidence family editions articleWindows commands articlePrepared
      commands := withSource
      let tree := tree.raw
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
      -- The source reading precedes the rule. Its review does not
      -- require construction of a sentence model or any query result.
      authoredTree ← `(ClauseTree.withReview $authoredTree ($reading).conclusion
        (some ``$model) (scope := [("适用范围", ($reading).scopeNote)]))
      let authored := mkIdentFrom mapping (mapping.getId.str "syntax")
      let (early, tree, split, tail) ← scheduleSourceTree ns mapping authored model shape
        words projectable commands phraseCommands start authoredTree
      commands := early
      authoredTree := tree
      -- A source-dependent model is declared after its realized tree.
      -- Its structural tree must not demand an instance containing the
      -- not-yet-declared model; a review requiring that context must be
      -- bound after model generation rather than create a dependency cycle.
      if articleWindows.isSome && words.any temporalRoot && tail.isEmpty then
        let retained := mkIdentFrom mapping ((mapping.getId.str "reading").str "retained")
        let validity := mkIdentFrom mapping ((mapping.getId.str "reading").str "retainedWindow")
        let sourceWindow := mkIdentFrom name (name.getId.str "sourceWindow")
        authoredTree ← `(letI : CnLaw.LegalModel.SentenceReviewContext :=
          ⟨$shape, $model, $validity, $retained, $sourceWindow⟩
          $authoredTree)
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
        let termNames := termCommands.filterMap fun command =>
          match command with
          | `(@[legal_auxiliary $_:str] def $term:ident : Terminology.TermId := $_:term) => some term
          | _ => none
        if let some scope := termScope then
          unless termNames.isEmpty do
            clauseCommands := clauseCommands.push (←
              `(derive_nominal_term_exports% $authored $scope [$termNames,*]))
      if let some addressAt := declaredAddress then
        if words.any (fun word => temporalRoot word || word.organization.isSome) then
          Macro.throwErrorAt authoredItem "printed source lookup does not yet support temporal fields or local organization exports"
        let (declared, fixed, view) ← appendDeclaredSentence mapping authored family editions addressAt
          base windows (!termCommands.isEmpty || registersTermModels authoredTree.raw) words citedPhrases clauseCommands temporalQueries
        clauseCommands ← appendFixedNodeQueries mapping queryNodes declared
        unless citedPhrases.isEmpty do
          commands := commands ++ clauseCommands
          clauseCommands := #[]
          deferredNodes := #[]
        views := views.push ⟨view.raw⟩
        let nativeQuery := mkIdentFrom mapping (mapping.getId.str "queryAt")
        nativeViews := nativeViews.push (← `(fun edition => ($nativeQuery edition).map SourceQuery.nativeSentence))
        inheritedChecks := inheritedChecks.push (← `(
          ArticleSentence.checkProjectedModels $editions
            (fun edition => (($fixed edition).join).map ClauseTree.layout) $view))
        continue
      let adapter := mkIdentFrom mapping (mapping.getId.str "adaptReview")
      clauseCommands := clauseCommands.push (← `(@[legal_auxiliary "AI: edition review projected from the syntax tree"]
        def $adapter := ClauseTree.adaptReview $authored))
      clauseCommands := clauseCommands.push (← `(
        @[legal_auxiliary "One checked source mapping; actual printings use its typed reader"]
        def $mapping : LegalModel.OrderedSourceMapping $base $component :=
          ClauseTree.review $authored (fun binding _ => binding) $base))
      let evidence ← match windows with | some known => pure known | none => `([])
      let pointLookup ← match sharedPreparedFor temporalQueries family windows with
        | some known => pure (⟨known.raw⟩ : TSyntax `term)
        | none => `(CnLaw.Edition.Family.prepareWindowLookup $family inferInstance $evidence)
      let (boundCommands, view) ← appendRetainedBinding mapping authored family adapter
        editions base pointLookup clauseCommands
      let modelAt := mkIdentFrom mapping (mapping.getId.str "modelAt")
      let reader ← `(citationTargetsAt $pointLookup $modelAt)
      let archive := mkIdentFrom mapping (mapping.getId.str "archive")
      let boundCommands ← appendNodeCitations mapping authored family (← `($archive ())) reader
        none windows base words citedPhrases boundCommands (sharedPreparedFor temporalQueries family windows)
      let queryAt := mkIdentFrom mapping (mapping.getId.str "queryAt")
      let boundCommands ← appendTemporalQuery mapping family queryAt editions evidence boundCommands temporalQueries
      clauseCommands ← appendFixedNodeQueries mapping queryNodes boundCommands
      if !words.isEmpty || !termCommands.isEmpty || registersTermModels authoredTree.raw then
        let registered := mkIdentFrom mapping (mapping.getId.str "termEntries")
        let evidence ← match windows with | some known => pure known | none => `([])
        let lookup ← match sharedPreparedFor temporalQueries family windows with
          | some known => pure (⟨known.raw⟩ : TSyntax `term)
          | none => `(CnLaw.Edition.Family.prepareWindowLookup $family inferInstance $evidence)
        clauseCommands := clauseCommands.push (← `(@[terminology_projection,
            legal_auxiliary "AI: term and model discovery derived from the authored syntax node"]
          def $registered : Thunk (List Terminology.Entry) := Thunk.mk fun _ =>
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
            let windows := CnLaw.Edition.PreparedWindowLookup.recordedWindows $lookup $editions
            ((ClauseTree.termEntries ($base).reading.source 0 $authored).2).map fun entry =>
              { entry with recordedWindows := windows, fixedSources := some locations }))
      -- A later sentence may read a private phrase. Publish the complete
      -- source context first, without adding a field to the sentence model.
      unless citedPhrases.isEmpty do
        commands := commands ++ clauseCommands
        clauseCommands := #[]
        deferredNodes := #[]
      views := views.push view
      nativeViews := nativeViews.push (← `(fun edition => ($queryAt edition).map SourceQuery.nativeSentence))
      inheritedChecks := inheritedChecks.push (← `(
        ArticleSentence.checkProjectedModels $editions
          (fun _ => some (ClauseTree.layout $authored)) $view))
    let grouped ← `(@[legal_auxiliary "同一个条文的各版句法、类型化模型和定序复核字段"]
      def $name := fun edition =>
        ([$views,*]).filterMap fun clause => clause edition)
    let nativeAt := mkIdentFrom name (name.getId.str "nativeSourcesAt")
    let nativeEntry ← `(@[legal_auxiliary "Select actual native source occurrences in the requested edition"]
      def $nativeAt := fun edition => ([$nativeViews,*]).filterMap fun source => source edition)
    let compiled := (((commands ++ clauseCommands).push grouped).push nativeEntry) ++ competitionCommands
    if let some family := reviewFamily then
      let published := mkIdentFrom name (name.getId.str "reviewProjection")
      let entry ← `(@[article_review_projection] def $published : Thunk ArticleProjection :=
        Thunk.mk fun _ => Article.projectForReview $name $family [$insertions,*])
      let pointReview := mkIdentFrom name (name.getId.str "reviewProjectionAt")
      let pointEntry ← `(@[legal_auxiliary "Review the requested printing only"]
        def $pointReview := Article.projectForReviewAt $name $family [$insertions,*] [])
      let readings := mkIdentFrom name (name.getId.str "readingProjection")
      let typedEntry ← `(@[legal_auxiliary "AI: per-edition typed candidates with their word coordinates"]
        def $readings : Thunk (List SentenceReadingProjection) :=
          Thunk.mk fun _ => Article.projectReadings $name $family)
      let pointReadings := mkIdentFrom name (name.getId.str "readingProjectionAt")
      let pointTypedEntry ← `(@[legal_auxiliary "Read typed candidates at the requested printing only"]
        def $pointReadings := Article.projectReadingsAt $name $family)
      let coverage := mkIdentFrom name (name.getId.str "projectedModelCoverage")
      let checked ← `(@[article_projected_model_coverage, legal_auxiliary "AI: verify inherited models at each actual edition occurrence"]
        def $coverage : Thunk (List String) := Thunk.mk fun _ => List.flatten [$inheritedChecks,*])
      return mkNullNode (compiled.push entry |>.push pointEntry |>.push typedEntry |>.push pointTypedEntry |>.push checked)
    else
      return mkNullNode compiled
  | _ => Macro.throwUnsupported

open Lean.Elab Lean.Elab.Term Lean.Meta Command in
@[command_elab formalizedArticleCmd] private def elabFormalizedArticle : CommandElab :=
  adaptExpander fun stx => do
    let stx := normalizeArticleReviewOrder stx
    -- A sentence model uses the same binding and dependency scheduling
    -- as any phrase. Its lowered S is the root, never a child of a second S.
    let namespaceName ← getCurrNamespace
    let modalityTypes (candidates : Array (Option (TSyntax `term) × TSyntax `term)) : CommandElabM (Bool × Bool) := liftTermElabM do
          let mut direct := false
          let mut ascribes := false
          for (ty, value) in candidates do
            let result ← withoutModifyingState (observing? (withoutErrToSorry do
              let actual ← match ty with
                | some declared => elabType declared
                | none => inferType (← elabTerm value none)
              let modality ← Lean.Meta.isDefEq actual (mkConst ``CnLaw.NKind)
              let ascription ← Lean.Meta.isDefEq actual (mkConst ``CnLaw.NormativeAscription)
              pure (modality, ascription)))
            let (modality, ascription) := result.getD (false, false)
            direct := direct || modality
            ascribes := ascribes || ascription
          pure (direct, ascribes)
    let mut rootModels : NameSet := {}
    let mut items := #[]
    for item in stx.getArgs.back!.getArgs do
      if !item.isOfKind `CnLaw.Syntax.articleSourceAddressInForce then
        items := items.push item
        continue
      let owner := item[2].getId
      -- A nested bare model is the same source-native normative declaration
      -- as a named root, but owns only its actual governing predicate.
      -- The common later subject/condition passes resolve inherited scope.
      let mut children ← item[8].rewriteBottomUpM fun node => do
        unless node.isOfKind `CnLaw.Syntax.articleIndentedPhrase do return node
        let exports := node[4].getArgs
        let unnamed := exports.filterMap fun spec => match (⟨spec⟩ : TSyntax `articlePhraseExport) with
          | `(articlePhraseExport| model $id:ident) => some id
          | _ => none
        if unnamed.isEmpty then return node
        let parts := node[6].getArgs.map fun child => (⟨child⟩ : TSyntax `articleIndentedLine)
        -- Bare exports also name native nominal or predicate compositions.
        -- Only a fixed governing verbal projection with a typed modality
        -- selects this normative schema; other exports keep their own
        -- existing structural interpretation.
        unless node[1].getId == `VERB && localPredicateShape parts && !containsVersionedNode node do
          return node
        let (direct, ascribed) ← modalityTypes (sourceLocalModalityCandidates parts)
        unless direct || ascribed do return node
        let #[id] := unnamed | throwErrorAt node "expected one native predicate model"
        unless direct != ascribed do throwErrorAt id "expected one actual normative modality or ascription"
        let spec ← liftMacroM do
          let tree := mkIdentFrom id (owner.str "syntax")
          let frame : TSyntax `term := ⟨(mkIdentFrom id `CnLaw.Syntax.SourceNormativeFrame).raw⟩
          let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.normativeFrame
          let value ← `($derive $tree $(quote (namespaceName ++ owner ++ id.getId)) (by decide))
          `(articlePhraseExport| model $id:ident : $frame:term := $value:term)
        return node.setArg 4 (mkNullNode (exports.map fun old =>
          match (⟨old⟩ : TSyntax `articlePhraseExport) with
          | `(articlePhraseExport| model $key:ident) => if key.getId == id.getId then spec.raw else old
          | _ => old))
      let mut retainedRootHistory : Option (TSyntax `term) := none
      if !item[7].getArgs.isEmpty then
        let id : Ident := ⟨item[7][1]⟩
        let explicit := item[7][3].getArgs.back?.map (fun value => (⟨value⟩ : TSyntax `term))
        let type := item[7][2].getArgs.back?.map (fun ty => (⟨ty⟩ : TSyntax `term))
        let lines := children.getArgs.map fun c => (⟨c⟩ : TSyntax `articleIndentedLine)
        let versioned := lines.any (fun line => containsVersionedNode line.raw)
        -- A grammatical auxiliary may have an unrelated typed model.
        -- Reflect on the actual Lean payload type before choosing the
        -- root effect schema; the realized source still certifies uniqueness.
        let (typedModality, typedAscription) ← if explicit.isSome then pure (false, false)
          else modalityTypes (sourceConditionalModalityCandidates lines)
        let (type, value) ← liftMacroM do
          if let some value := explicit then
            return (type, value)
          -- A named derived root declares no expression. Only the explicit
          -- semantic relation markers select this relation schema; lexical
          -- spelling, identifier names and model expression shapes do not.
          -- The actual elaborated tree certifies uniqueness and typed slots.
          let mut hasRelationSlots := false
          for node in children.topDown do
            if let `(Lean.Parser.Term.structInstField| relationSlot := $_:term) :=
                (⟨node⟩ : TSyntax ``Lean.Parser.Term.structInstField) then
              hasRelationSlots := true
          if type.isSome then
            Macro.throwErrorAt id "a source-derived sentence model infers its type"
          let owner := item[2].getId
          let tree := mkIdentFrom id (owner.str "syntax")
          if hasRelationSlots then
            let reading := mkIdentFrom id (owner.str "reading")
            let window := mkIdentFrom id ((owner.str "reading").str "retainedWindow")
            let type ← `((Instant : Type) → CnLaw.TemporalValidity.EditionClock Instant →
              CnLaw.Objects.TemporalObjectRelation Instant CnLaw.Objects.ObjectId
                (Option CnLaw.Objects.ObjectId) CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId
                CnLaw.Objects.ObjectId CnLaw.LawSource.SourceText)
            let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.temporalRelation
            let value ← `($derive $tree $reading $window (by decide))
            return (some type, value)
          else if typedAscription || typedModality then
            if typedAscription && typedModality && !versioned then
              Macro.throwErrorAt id "competing direct and ascribed normative effects need an explicit interpretation"
            let frame := mkIdentFrom id `CnLaw.Syntax.SourceNormativeFrame
            let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.normativeFrame
            let value ← `($derive $tree $(quote (namespaceName ++ owner ++ id.getId)) (by decide))
            return (some ⟨frame.raw⟩, value)
          else if sourcePredicateShape lines then
            let frame := mkIdentFrom id `CnLaw.Syntax.SourcePredicateFrame
            let derive := mkIdentFrom id `CnLaw.Syntax.ClauseTree.predicateFrame
            let value ← `($derive $tree $(quote (namespaceName ++ owner ++ id.getId)) (by decide +kernel))
            return (some ⟨frame.raw⟩, value)
          else
            Macro.throwErrorAt id "a source-derived sentence model requires a grammatical predicate or semantic relation slots"
        if explicit.isNone && versioned && (typedAscription || typedModality) then
          retainedRootHistory := some (← liftMacroM
            `(({ conclusion := "", scopeNote := "", value := some $id })))
        let tag := mkIdentFrom item `S
        let root ← liftMacroM
          `(articleIndentedLine| | $tag:ident model $id:ident $[: $type:term]? := $value:term $lines:articleIndentedLine*)
        children := mkNullNode #[root.raw]
        rootModels := rootModels.insert item[2].getId
      if let some history := retainedRootHistory then
        items := items.push (Syntax.node item.getHeadInfo `CnLaw.Syntax.articleDeclaredSourceModel
          (item.getArgs.extract 0 6 ++ #[history.raw, item[6], children]))
      else
        items := items.push (Syntax.node item.getHeadInfo item.getKind (item.getArgs.extract 0 7 |>.push children))
    let stx := stx.setArg (stx.getArgs.size - 1) (mkNullNode items)
    let stx ← liftMacroM (normalizeConditionScopes stx)
    let (rules, functions, domains, effects, closedEffects) ← liftTermElabM do
      let mut functions : NameSet := {}
      let mut result : NameSet := {}
      let mut domains : NameMap QueryDomain := {}
      let mut known := {}
      let mut effects : NameSet := {}
      let mut closedEffects : NameMap (Std.HashMap (Nat × Name) (TSyntax `term)) := {}
      for item in stx.getArgs.back!.getArgs do
        let (keys, fns, types, updated) ← ruleBindings item known
        known := updated
        let (effectKeys, closedKeys) ← retainedConditionEffects item known
        for key in effectKeys.toList do effects := effects.insert key
        unless closedKeys.isEmpty do
          let owner := item[2].getId
          let previous := (closedEffects.get? owner).getD {}
          closedEffects := closedEffects.insert owner (closedKeys.toList.foldl (fun m (k,v) => m.insert k v) previous)
        for key in fns.toList do functions := functions.insert key
        for key in keys.toList do result := result.insert key
        for (key, d) in types.toList do domains := domains.insert key d
      pure (result, functions, domains, effects, closedEffects)
    liftMacroM (expandFormalizedArticle (← getCurrNamespace) functions rootModels rules effects closedEffects domains stx)

end CnLaw.Syntax
