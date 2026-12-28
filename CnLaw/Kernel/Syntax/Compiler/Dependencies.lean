import CnLaw.Kernel.Syntax.Compiler.Retained

namespace CnLaw.Syntax

open Lean

/-! Compiler implementation; the stable author-facing entry is `CnLaw.Syntax.Article`. -/

/-- A root family explicitly abstracts over the sentence's time type.
Only specialize the first binder. The generated composedFieldAt checks
the family in Lean, leaving clock and other arguments untouched. -/
private partial def timeFamilyType (ty : TSyntax `term) : Bool :=
  match ty with
  | `(($inner:term)) => timeFamilyType inner
  | `(($_:ident : Type) → $_:term) | `(Type → $_:term) => true
  | _ => false

def temporalRoot (word : NamedModelWord) : Bool :=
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
partial def readsSentenceNode (word : NamedModelWord) (stx : Syntax) : Bool :=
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
def scheduleModelNodes (words requested : Array NamedModelWord)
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
def schedulePrivateModels (mapping : Name) (words : Array NamedModelWord)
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
      output := output.push (← namedPayloadDeclaration id ty value
        (quote "AI: typed value of the named syntax node"))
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

structure QueryDomain where
  unary : Bool := false
  relational : Bool := false
  objects : Nat := 0
  reduction : Bool := false
  result : Expr

def promoteResults (selected : NameSet) (tree : Syntax) : MacroM Syntax :=
  tree.rewriteBottomUpM fun stx => do
    if let `(use_term $termName:ident as $name:ident => $body:term) := (⟨stx⟩ : TSyntax `term) then
      if selected.contains name.getId then
        return (← `(use_term $termName as $[$generatedOutput:generatedModelOutput]? $name => $body)).raw
    let `(model $name:ident $[: $ty:term]? := $value:term => $body:term) :=
        (⟨stx⟩ : TSyntax `term) | return stx
    unless selected.contains name.getId do return stx
    return (← `(model $[$generatedOutput:generatedModelOutput]? $name:ident $[: $ty:term]? := $value => $body)).raw

/-- A grammatical subject has either one lexical head or a native nominal
coordination. The latter preserves every actual member head without a
synthetic typed list or a fabricated singular subject. -/
private def subjectHeads? (line : TSyntax `articleIndentedLine) : Option (Array Ident) := do
  if let `(articleIndentedLine| | $_:ident $_:str . $rel:ident => $term:term) := line then
    guard (rel.getId == `nsubj)
    if let `(use_term $_:ident as $key:ident => $_:term) := term then return #[key]
    return #[← conditionWordName? term]
  let `(articleIndentedLine| | $tag:ident . $rel:ident $parts:articleIndentedLine* $[, $_:term]?) := line | none
  guard (tag.getId == `NOUN && rel.getId == `nsubj)
  let parts := parts.filter (fun member => !coordinationSeparator member)
  guard (!parts.isEmpty && (parts.toList.map directConjunct == false :: List.replicate (parts.size - 1) true))
  parts.mapM fun member => return (← nominalFields? member).1

def predicateArguments? (children : Array (TSyntax `articleIndentedLine)) :
    Option (Array Ident × TSyntax `articleIndentedLine) := do
  let #[agents] := children.filterMap subjectHeads? | none
  let #[predicate] := children.filter (fun c => localWord `VERB c ||
    (c.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase && c.raw[1].getId == `VERB)) | none
  return (agents, predicate)

/-- Project grammatical arguments before lowering the words. Only actual
subject, predicate and object heads participate. A qualified nominal
contributes its head, never every word in its subtree. -/
def grammaticalArguments (mapping : Name) (children : Array (TSyntax `articleIndentedLine)) :
    MacroM (Array (TSyntax `articleIndentedLine) × Option (TSyntax `ident)) := do
  let some (agents, predicate) := predicateArguments? children | return (children, none)
  let mut slots := agents.foldl (fun set agent => set.insert agent.getId) ({} : NameSet)
  let parts := if localWord `VERB predicate then #[predicate] else
    predicate.raw[6].getArgs.map fun n => (⟨n⟩ : TSyntax `articleIndentedLine)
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
  let subject := if let #[agent] := agents then some (mkIdentFrom agent (mapping ++ agent.getId)) else none
  return (result, subject)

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
def inferPhraseResult (functions : NameSet) (domains : NameMap QueryDomain) (deferred : Array NamedModelWord) (mapping : Name) (children : Array (TSyntax `articleIndentedLine)) (tree : Syntax) (words : Array NamedModelWord) :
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

def compileSentenceModel (mapping reading : TSyntax `ident) (words : Array NamedModelWord)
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
    commands := commands.push (← namedPayloadDeclaration bound nodeType nodeValue description)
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
partial def articleReads (seen : NameSet) (stx : Syntax) (inValue := false)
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
def shapeSelectors (mapping : Name) (item : Syntax) : MacroM NameSet := do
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
def ruleBindings (item : Syntax)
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

open Lean.Elab Lean.Elab.Term Lean.Meta in
/-- A retained native condition model declares an actual normative effect.
An arbitrary author function may consume condition-bearing descendants, but
is not itself an effect. Resolve types from the already inferred locals;
do not classify a function by the expression shape of its body. -/
def retainedConditionEffects (item : Syntax)
    (known : NameMap (AbstractMVarsResult × Syntax)) :
    TermElabM (NameSet × Std.HashMap (Nat × Name) (TSyntax `term)) := do
  let mapping := item[2].getId
  let mut effects : NameSet := {}
  let mut closedEffects : Std.HashMap (Nat × Name) (TSyntax `term) := {}
  for part in item.topDown do
    let ownsCondition := bindsCondition part
    -- A predicate coordination can receive an external subject requirement.
    -- Its closed source modality belongs to the actual governing phrase,
    -- independently of whether that phrase itself owns condition operands.
    let predicatePhrase := part.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
      [`S, `VERB].contains part[1].getId && !(phraseModels part).isEmpty
    let predicateGroup := predicatePhrase &&
      predicateCoordinationShape (part[6].getArgs.map fun child => ⟨child⟩)
    -- An explicitly projected single predicate can also carry a closed
    -- scope modality at its actual extent. Do not turn a condition rule's
    -- declared effect into an independent lexical modality.
    let singleProjection := predicatePhrase && !ownsCondition &&
      part[4].getArgs.any (fun spec => match (⟨spec⟩ : TSyntax `articlePhraseExport) with
        | `(articlePhraseExport| as $_:ident $[: $_:term]?) => true
        | _ => false) &&
      (if part[1].getId == `S then sourcePredicateShape (part[6].getArgs.map fun child => ⟨child⟩)
        else localPredicateShape (part[6].getArgs.map fun child => ⟨child⟩))
    let predicateScope := predicateGroup || singleProjection
    unless ownsCondition || predicateScope do continue
    for spec in part[4].getArgs do
      let `(articlePhraseExport| model $id:ident $[: $ty:term]? := $rhs:term) :=
        (⟨spec⟩ : TSyntax `articlePhraseExport) | continue
      let readDeps := fun term => (articleReads {} term true {} false true).toList.filter fun n =>
        known.contains (if n.isAtomic then mapping ++ n else n)
      let rhsDeps := readDeps rhs.raw
      let deps := match ty with | none => rhsDeps | some t => readDeps t.raw
      let rec infer : List Name → TermElabM (Bool × Bool)
        | [] => do
          let actual ← if ty.isNone then some <$> elabTerm rhs none else pure none
          let t ← match ty, actual with
            | some declared, _ => elabType declared
            | none, some value => inferType value
            | none, none => throwError "missing effect expression"
          let head ← withReducible (whnf (← instantiateMVars t))
          unless head.isConstOf `CnLaw.NKind do return (false, false)
          -- A declared NKind type alone does not establish a closed effect.
          -- Reject any known selected RHS dependency even when its spelling
          -- could independently resolve to a global. Reuse the inferred RHS
          -- when available rather than elaborating the same model a second time.
          if !rhsDeps.isEmpty || !deps.isEmpty then return (true, false)
          let closed ← observing? (withoutErrToSorry do
            let value ← match actual with
              | some value => pure value
              | none => elabTermAndSynthesize rhs (some (mkConst ``CnLaw.NKind))
            let value ← instantiateMVars value
            return !value.hasFVar && !value.hasMVar)
          return (true, closed == some true)
        | n :: rest => do
          let full := if n.isAtomic then mapping ++ n else n
          let some (t, _) := known.get? full | return (false, false)
          let (_, _, domain) ← openAbstractMVarsResult t
          withLocalDeclD n domain fun _ => infer rest
      if let some (true, closed) ← withoutModifyingState (observing? (withoutErrToSorry (infer deps))) then
        let key := mapping ++ id.getId
        if ownsCondition then effects := effects.insert key
        -- A closed NKind can be a rule's value without being a distinct
        -- grammatical modality. Only an actual group or explicitly
        -- projected single predicate extent receives the source scope payload.
        if closed && predicateScope then
          if let some pos := part[1].getPos? then
            closedEffects := closedEffects.insert (pos.byteIdx, key) rhs
  return (effects, closedEffects)

/-- Infer a rule's direct evidence query only when the typed consumer
    is unique. A query on the completed tree must remain downstream. -/
def inferEvidenceQueries (rules : NameSet) (domains : NameMap QueryDomain) (item : Syntax) : MacroM (Syntax × Array (TSyntax `command)) := do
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
def dependencyClosure (deps : NameMap NameSet) (seeds : NameSet) : NameSet := Id.run do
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
def sentenceRuleResults (rules : NameSet) (item : Syntax) : MacroM (Syntax × NameMap NameSet) := do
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
def inferPhraseFields (mapping : Name) (reads composed rules : NameSet) (stx : Syntax) :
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

end CnLaw.Syntax
