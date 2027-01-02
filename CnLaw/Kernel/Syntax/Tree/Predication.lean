import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Predication.Basic

/-! Bind a transitive predicate at its actual position. Coordination can
share an argument without transferring another conjunct's modal operator. -/
namespace CnLaw.Syntax.Static

variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure Predication (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Cursor s
  object : Cursor s
  modal : Option (Cursor s)
  distributed : List (Cursor s)

def Predication.modality (p : Predication s) : Option NKind :=
  p.modal.bind Cursor.modality

private def hasLocalModality (host : Cursor s) : Bool :=
  host.annotatedModal || (host.children.getD []).any Cursor.localAuxiliaryModal

/-- A normative operator and the parties on its own side of the clause
boundary. A statutory adjunct belongs to the issuing authority alone. -/
structure GoverningModal (s : Selected db key) where
  private mk ::
  operator : Cursor s
  principal : Option (Cursor s)
  basis : Option (Cursor s)

private def governingModal (clause : Cursor s) : Option (GoverningModal s) := do
  let g := clause.node.row.grammar
  guard (g.category == .S && g.dependency == some .ccomp && !g.adjunction)
  let matrix ← clause.parent?
  let m := matrix.node.row.grammar
  guard (m.category == .lex .VERB && !m.adjunction &&
    [none,some UD.DepRel.conj].contains m.dependency)
  let parts ← matrix.children
  let (head,body,basis) ← match parts with
    | [h,c] => some (h,c,none)
    | [a,h,c] => do
      let label := a.node.row.grammar
      guard (label.adjunction && label.dependency == some .obl)
      let (prep,law) ← a.adposition .obl
      guard (prep.binding.bind (·.meaning) == some (.legalBasis .sourceRequired))
      some (h,c,some law)
    | _ => none
  let h := head.node.row.grammar
  guard (body.id == clause.id && h.category == .lex .VERB && h.dependency.isNone &&
    !h.adjunction && head.node.children.isEmpty && head.normativeOperator)
  let host ← matrix.parent?
  let actors := (← host.children).filter (·.node.row.grammar.dependency == some .nsubj)
  guard (host.node.row.grammar.category == .S && actors.length ≤ 1)
  return ⟨head,actors.head?,basis⟩

def Predication.governor (p : Predication s) : Option (GoverningModal s) := do
  let clause ← p.subject.parent?
  let gov ← governingModal clause
  guard ((← p.modal).id == gov.operator.id)
  return gov

/-- A purpose or instrument has its own object. Only explicit subject
control permits treating its predicate as a predication of the host. -/
structure OpenComplement (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  preposition : Cursor s
  complement : Cursor s
  subject : Option (Cursor s)
  object : Cursor s
  distributed : List (Cursor s)
  obliques : List (Cursor s)

/-- A syntax candidate may narrow a genuinely shared verbal adjunct.
The original source and all participating occurrence identities stay fixed.
Other attachment alternatives need their own checked structural reader;
merely naming a candidate cannot select an unrelated predicate scope. -/
private def Selected.predicateAttachment (source : Selected db key)
    (request : Option Lean.Name) : Except Failure (Option (AttachmentChoice source)) := do
  let some name := request | return none
  let [choice] := (← source.attachments).filter (·.key == name) | throw .missingField
  let [[host]] := choice.groups | throw .wrongSource
  let [prior] := choice.prior | throw .wrongSource
  let h := host.node.row.grammar
  unless host.id == choice.host.id && h.adjunction && h.distribution == .distributive &&
      h.category == .lex .ADP && [some UD.DepRel.obl,some .advmod].contains h.dependency &&
      !host.node.children.isEmpty do throw .wrongSource
  -- An oblique theme is the predicate's object, not a choice of shared scope.
  if h.dependency == some .obl then
    let some (head,_) := host.adposition .obl | throw .wrongSource
    if head.binding.bind (·.meaning) == some (.participantRole .theme) then throw .wrongSource
  let some parent := host.parent? | throw .invalidTree
  let some parts := parent.children | throw .invalidTree
  unless [PhraseStructure.Cat.S,.lex .VERB].contains parent.node.row.grammar.category &&
      prior.node.row.grammar.category == .lex .VERB &&
      prior.node.row.grammar.dependency.isNone && !prior.node.row.grammar.adjunction &&
      host.id < prior.node.start && parts.any (·.id == prior.id) do throw .wrongSource
  let [actual] := parts.filter (fun part => part.node.row.grammar.category == .lex .VERB &&
    !part.node.row.grammar.adjunction && part.node.row.grammar.dependency.isNone) | throw .wrongSource
  unless actual.id == prior.id do throw .wrongSource
  if parent.node.row.grammar.category == .S then
    unless parts.all (fun part =>
      part.id == prior.id || part.id == host.id ||
      part.node.row.grammar.dependency == some .nsubj ||
      (part.node.children.isEmpty && part.node.row.grammar.category == .lex .PUNCT))
      do throw .wrongSource
  let some group := prior.coordination | throw .wrongSource
  let [member] := group.members.filter fun m =>
    m.node.start ≤ choice.target.node.start && choice.target.id ≤ m.id | throw .wrongSource
  unless choice.target.node.row.grammar.category == .lex .VERB &&
    choice.target.node.first == member.node.first && choice.target.node.stop == member.node.stop do
    throw .wrongSource
  -- An exact same-span verbal wrapper is transparent. A subordinate,
  -- adjunction or a different-width descendant is not the chosen member.
  let mut current := choice.target
  for _ in [choice.target.id:member.id] do
    if current.id == member.id then break
    let some host := current.parent? | throw .invalidTree
    let g := current.node.row.grammar
    unless g.category == .lex .VERB && !g.adjunction && g.dependency.isNone &&
      host.node.row.grammar.category == .lex .VERB && !host.node.row.grammar.adjunction &&
      host.node.children == [current.id] &&
      host.node.first == member.node.first && host.node.stop == member.node.stop do throw .wrongSource
    current := host
  unless current.id == member.id do throw .wrongSource
  return some choice

/-- A direct grammatical predicate projection is neither an adjunct nor
an arbitrary nominal/adjectival dependent. Its actual owner is checked
by predicatePath; this test only identifies competitors at that owner. -/
private def Cursor.governingPredicateProjection (c : Cursor s) : Bool :=
  let g := c.node.row.grammar
  [.lex .VERB,.lex .ADJ].contains g.category && !g.adjunction &&
    [none,some UD.DepRel.conj].contains g.dependency

/-- The typed lexical connective and its actual immediate source scope.
Sides are in source order, not temporal/causal order. No side is a
formal legal norm, verified historical event, or isolated Boolean.
For a leading subordinate/conjunct marker the entire branch is the right side. -/
structure ClauseLinkSource (s : Selected db key) where
  private mk ::
  marker : Cursor s
  scope : Cursor s
  left : List (Cursor s)
  right : List (Cursor s)
  linking : Clause.Linking
  /-- A leading contrast at a sentence root may refer to the authenticated
  preceding printed sentence instead of a local left subtree. Exactly
  one of the local left list and this prior selection is populated. -/
  preceding : Option (Σ priorKey : ProvisionId, Selected db priorKey) := none

private def Cursor.directClauseEndpoint (c : Cursor s) : Bool :=
  c.governingPredicateProjection ||
    (c.node.row.grammar.category == .S && !c.node.row.grammar.adjunction &&
      [none,some UD.DepRel.conj].contains c.node.row.grammar.dependency)

private def Cursor.lexicalClauseLink (c : Cursor s) : Option Clause.Linking := do
  guard (c.node.children.isEmpty &&
    [PhraseStructure.Cat.lex .CCONJ,.lex .ADP,.lex .SCONJ].contains c.node.row.grammar.category)
  let value ← c.binding
  guard (value.identity.isNone && value.referent.isNone)
  let .linking kind ← value.meaning | none
  return kind

/-- Read source order around one actual connective from its existing
parent column, never searching for a same-spelling word. Prefix markers in
a genuine conjunct or purpose adjunct use that geometric boundary,
not an arbitrary nearby sentence or a sibling's actor. An infix purpose's
preceding oblique is its goal description, not an assertion of achievement.
A leading root contrast may use only the verified adjacent printed sentence;
other unsupported cross-sentence or competing local links fail closed. -/
def Cursor.clauseLinkSource (marker : Cursor s) : Except Failure (ClauseLinkSource s) := do
  let g := marker.node.row.grammar
  unless marker.node.children.isEmpty && !g.adjunction do throw .wrongSource
  let some kind := marker.lexicalClauseLink | throw .missingEvidence
  unless [Clause.Linking.contrast,.result,.purpose,.unorderedAddition].contains kind do
    throw .wrongSource
  let some owner := marker.parent? | throw .invalidTree
  unless [.S,.lex .VERB].contains owner.node.row.grammar.category do throw .wrongSource
  let some children := owner.children | throw .invalidTree
  unless (children.filter (fun c => c.lexicalClauseLink.isSome)).map (·.id) == [marker.id] do
    throw .conflict
  let earlierParts := children.takeWhile (·.id != marker.id)
  let [actual] := (children.drop earlierParts.length).take 1 | throw .wrongSource
  unless actual.id == marker.id do throw .wrongSource
  let nonPunct := fun (c : Cursor s) => c.node.row.grammar.category != .lex .PUNCT
  let left := earlierParts.filter nonPunct
  let right := ((children.drop (earlierParts.length+1)).filter nonPunct)
  unless right.any Cursor.directClauseEndpoint do throw .wrongSource
  if !left.isEmpty then
    unless g.category == .lex .CCONJ && [none,some UD.DepRel.cc].contains g.dependency do
      throw .wrongSource
    if kind == .purpose then
      let [goal] := left | throw .conflict
      unless goal.node.row.grammar.dependency == some .obl &&
        [PhraseStructure.Cat.lex .NOUN,.lex .ADP,.lex .PROPN,.lex .PRON].contains
          goal.node.row.grammar.category do throw .wrongSource
    else
      unless left.any Cursor.directClauseEndpoint do throw .wrongSource
    return ⟨marker,owner,left,right,kind,none⟩
  if kind == .contrast && owner.parent?.isNone then
    unless owner.node.row.grammar.category == .S && !owner.node.row.grammar.adjunction &&
        g.category == .lex .CCONJ && [none,some UD.DepRel.cc].contains g.dependency &&
        earlierParts.isEmpty do throw .wrongSource
    let prior ← s.precedingSentence
    return ⟨marker,owner,[],right,kind,some prior⟩
  let relation := owner.node.row.grammar.dependency
  if kind == .purpose then
    unless [PhraseStructure.Cat.lex .ADP,.lex .SCONJ].contains g.category &&
        [none,some UD.DepRel.mark].contains g.dependency && relation == some .advcl do
      throw .wrongSource
  else unless kind == .unorderedAddition && g.category == .lex .CCONJ &&
    [none,some UD.DepRel.cc].contains g.dependency && relation == some .conj do throw .wrongSource
  let some scope := owner.parent? | throw .invalidTree
  unless [.S,.lex .VERB].contains scope.node.row.grammar.category do throw .wrongSource
  let some siblings := scope.children | throw .invalidTree
  let prior := (siblings.takeWhile (·.id != owner.id)).filter Cursor.directClauseEndpoint
  unless siblings.any (·.id == owner.id) && !prior.isEmpty do throw .wrongSource
  return ⟨marker,scope,prior,[owner],kind,none⟩

/-- A modified adjective projection may express an actual predicate with
its own oblique or object, unlike a lexical attributive adjective. A
malformed prospective complement still selects the checked path and
must not fall through as a nominal qualifier. -/
def Cursor.predicativeAdjectiveModifier (c : Cursor s) : Bool :=
  let g := c.node.row.grammar
  g.category == .lex .ADJ && g.adjunction && g.dependency == some .amod &&
    (c.children.getD []).any fun child =>
      let h := child.node.row.grammar
      h.category == .lex .ADP || [some UD.DepRel.obj,some .obl].contains h.dependency

/-- A lexical ADJ can be the actual predicate of a verbal projection with
its own object, or the unique adjective head of a real sentential
predicate projection. An adjectival qualifier or unattached adjective
is not a legal predicate. -/
def Cursor.predicativeLeaf (c : Cursor s) : Bool := Id.run do
  let grammar := c.node.row.grammar
  unless c.node.children.isEmpty do return false
  if grammar.category == .lex .VERB then return true
  unless grammar.category == .lex .ADJ && grammar.dependency.isNone && !grammar.adjunction do return false
  let some parent := c.parent? | return false
  let some parts := parent.children | return false
  let head := parent.node.row.grammar.category
  if head == .lex .VERB then
    unless (parent.role .obj).isSome do return false
  else if head == .lex .ADJ then
    if parent.predicativeAdjectiveModifier then
      let heads := parts.filter fun p => p.node.children.isEmpty &&
        p.node.row.grammar.category == .lex .ADJ &&
        p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction
      return heads.map (·.id) == [c.id]
    unless parent.governingPredicateProjection do return false
    -- Only transparent/actual adjective projections can reach an S.
    -- A nominal owner or a modifier-bearing adjectival attachment is not
    -- an independent predicate, even with an identical lexical head.
    let mut host := parent
    let mut reachedClause := false
    for _ in [parent.id:s.record.tree.index.nodes.size] do
      let some outer := host.parent? | return false
      if outer.node.row.grammar.category == .S then
        reachedClause := true
        break
      unless outer.node.row.grammar.category == .lex .ADJ && outer.governingPredicateProjection &&
          outer.node.children == [host.id] && outer.node.first == host.node.first && outer.node.stop == host.node.stop do return false
      host := outer
    unless reachedClause do return false
  else if head == .S then
    unless (parent.role .nsubj).isSome do return false
  else return false
  let heads := parts.filter fun p => p.node.children.isEmpty &&
    [.lex .VERB,.lex .ADJ].contains p.node.row.grammar.category &&
    p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction
  return heads.map (·.id) == [c.id]

private structure PredicatePathResult (s : Selected db key) where
  subject : Option (Cursor s)
  object : Option (Cursor s)
  modal : Option (Cursor s)
  distributed : List (Cursor s)
  controller : Option (Cursor s × Cursor s)
  obliques : List (Cursor s)
  roleNodes : List (Cursor s)

/-- Start at the named verbal leaf. Stop at the first clause. A local
object overrides an inherited one. An attachment or subordinate event
cannot borrow its host's participants. Multiple modal scopes require
a separate interpretation and are not silently collapsed. -/
private def eventBoundaryMeaning : SourceAtomicMeaning → Option PredicativeNominalContent
  | .predicativeContent .beforeEvent => some .beforeEvent
  | .predicativeContent .untilEvent => some .untilEvent
  | _ => none

-- State of the existing upward predicate walk. This is algorithmic
-- progress only, not an independently authored predicate model.
private structure PredicateWalkState (s : Selected db key) where
  current : Cursor s
  controlled : Option (Cursor s)
  object : Option (Cursor s)
  modal : Option (Cursor s)
  scopes : List (Cursor s)
  obliques : List (Cursor s)
  roleNodes : List (Cursor s)

/-- A finite clause retains its own participants and operator. Only an
explicitly distributive clausal prefix of the actual enclosing coordinated
sentence may apply to its members. The ordinary coordination parser owns
membership and modifier geometry, including the intervening punctuation.
Collective or unresolved material never becomes a per-clause premise. -/
def Cursor.inheritedDistributiveClauseScopes (clause verb : Cursor s)
    (attachment : Option (AttachmentChoice s)) : Except Failure (List (Cursor s)) := do
  let some host := clause.parent? | return []
  let label := clause.node.row.grammar
  let enclosing := host.node.row.grammar
  unless label.category == .S && !label.adjunction &&
      [none,some UD.DepRel.conj].contains label.dependency &&
      enclosing.category == .S && !enclosing.adjunction do return []
  let some parts := host.children | throw .invalidTree
  let branches := parts.filter fun part =>
    part.node.row.grammar.category == .S && !part.node.row.grammar.adjunction
  let shared := fun (part : Cursor s) =>
    let g := part.node.row.grammar
    g.adjunction && g.dependency == some .advcl && g.distribution == .distributive
  unless branches.length > 1 && parts.any shared do return []
  let some group := host.coordination | throw .wrongSource
  unless group.members.map (·.id) == branches.map (·.id) do throw .wrongSource
  let some applicable := group.modifiersFor clause | throw .wrongSource
  return applicable.filter fun scope => shared scope &&
    !attachment.any (fun choice => choice.host.id == scope.id &&
      !(choice.target.node.start ≤ verb.id && verb.id ≤ choice.target.id))

theorem Cursor.inheritedDistributiveClauseScopes_noParent (clause verb : Cursor s)
    (attachment : Option (AttachmentChoice s)) (root : clause.parent? = none) :
    clause.inheritedDistributiveClauseScopes verb attachment = .ok [] := by
  simp [Cursor.inheritedDistributiveClauseScopes,root] <;> rfl

/-- A checked enclosing non-sentence cannot contribute a distributive
clause prefix. This is the original reader's actual early exit. -/
theorem Cursor.inheritedDistributiveClauseScopes_verbalParent (clause verb host : Cursor s)
    (parent : clause.parent? = some host)
    (category : host.node.row.grammar.category = .lex .VERB) :
    clause.inheritedDistributiveClauseScopes verb none = .ok [] := by
  simp [Cursor.inheritedDistributiveClauseScopes,parent,category] <;> rfl

/-- The actual enclosing child roster has no shared distributive
clausal marker. The existing inherited-scope reader then returns none,
including when the enclosing sentence has several coordinated clauses. -/
theorem Cursor.inheritedDistributiveClauseScopes_noShared (clause verb host : Cursor s)
    (parts : List (Cursor s)) (parent : clause.parent? = some host)
    (children : host.children = some parts)
    (absent : (parts.any fun part =>
      let g := part.node.row.grammar
      g.adjunction && g.dependency == some .advcl && g.distribution == .distributive) = false) :
    clause.inheritedDistributiveClauseScopes verb none = .ok [] := by
  simp [Cursor.inheritedDistributiveClauseScopes,parent,children,absent] <;> rfl

theorem Cursor.inheritedDistributiveClauseScopes_threePlain
    (clause verb host left middle right : Cursor s)
    (parent : clause.parent? = some host)
    (children : host.children = some [left,middle,right])
    (leftPlain : left.node.row.grammar.adjunction = false)
    (middlePlain : middle.node.row.grammar.adjunction = false)
    (rightPlain : right.node.row.grammar.adjunction = false) :
    clause.inheritedDistributiveClauseScopes verb none = .ok [] :=
  clause.inheritedDistributiveClauseScopes_noShared verb host [left,middle,right] parent children
    (by simp [leftPlain,middlePlain,rightPlain])

-- Each original parent iteration is a single checked step. A completed
-- result stops the same walk; every conflict, failed role reader and
-- attachment check below is retained exactly once.
private def predicateWalkStep (verb : Cursor s) (boundary : Option (Cursor s))
    (retainObliques : Bool) (attachment : Option (AttachmentChoice s))
    (allowSubjectless : Bool) (state : PredicateWalkState s) :
    Except Failure (Sum (PredicateWalkState s) (PredicatePathResult s)) := do
    let current := state.current
    let mut controlled := state.controlled
    let mut object := state.object
    let mut modal := state.modal
    let mut scopes := state.scopes
    let mut obliques := state.obliques
    let mut roleNodes := state.roleNodes
    let g := current.node.row.grammar
    if g.dependency == some .xcomp then
      unless controlled.isNone && g.category == .lex .VERB && !g.adjunction && g.details.controlledSubjectFrom.isNone do
        throw .wrongSource
      let some phrase := current.parent? | throw .invalidTree
      let label := phrase.node.row.grammar
      unless label.adjunction && label.dependency == some .advcl do throw .wrongSource
      let some (prep,body) := phrase.adposition .xcomp | throw .wrongSource
      let some clause := phrase.parent? | throw .invalidTree
      unless body.id == current.id && clause.node.row.grammar.category == .S do throw .wrongSource
      let subject ← if g.details.controlledSubject then do
          let some actor := clause.role .nsubj | throw .missingEvidence
          pure (some actor)
        else pure none
      return .inr ⟨subject,object,modal,scopes.reverse,some (prep,body),obliques.reverse,roleNodes.reverse⟩
    unless current.governingPredicateProjection &&
        (g.category == .lex .VERB || verb.node.row.grammar.category == .lex .ADJ) do throw .wrongSource
    if current.annotatedModal then
      if modal.isSome then throw .conflict
      modal := some current
    let some parent := current.parent? | throw .invalidTree
    let some parts := parent.children | throw .invalidTree
    -- A subsequent conjunct may predicate something of the object
    -- just introduced by its sibling. Require an explicit local link.
    if let some name := g.details.controlledSubjectFrom then
      unless boundary.isNone && controlled.isNone && g.dependency == some .conj && !g.details.controlledSubject &&
          parent.node.row.grammar.category == .lex .VERB do throw .wrongSource
      let [prior] := parts.filter (fun p => p.id < current.node.start &&
        p.node.row.grammar.category == .lex .VERB && !p.node.row.grammar.adjunction &&
        p.node.row.grammar.dependency.isNone) | throw .conflict
      let some target := prior.role .obj | throw .missingField
      unless (← s.syntaxEndpoint name true).id == target.id do throw .wrongSource
      controlled := some target
    let atBoundary := boundary.any (·.id == parent.id)
    let actors := parts.filter (·.node.row.grammar.dependency == some .nsubj)
    let atClause := parent.node.row.grammar.category == .S && !atBoundary
    let governingHosts := parts.filter Cursor.governingPredicateProjection
    if atClause then
      if boundary.isSome then throw .wrongSource
      -- Consume direct clause-level arguments/modality only for the one
      -- actual governing predicate projection. Sibling predicates may
      -- not borrow the same argument by positional proximity.
      let sharedRoles := parts.any fun p =>
        let label := p.node.row.grammar
        let thematic := label.category == .lex .ADP && label.adjunction &&
          label.dependency == some .obl && (p.adposition .obl).any (fun (head,_) =>
            head.binding.bind (·.meaning) == some (.participantRole .theme))
        label.dependency == some .obj || p.localAuxiliaryModal || thematic ||
          (retainObliques && label.dependency == some .obl && label.distribution != .distributive)
      if sharedRoles || parent.annotatedModal then
        unless governingHosts.map (·.id) == [current.id] do throw .conflict
      if controlled.isNone && !actors.isEmpty && governingHosts.length > 1 then
        -- A clause subject can belong to an explicitly coordinated group,
        -- or to independent predicates that each have an actual local modal.
        -- Their local objects, operators and conditions remain independent.
        let anchor :: rest := governingHosts | throw .conflict
        let coordinated := anchor.node.row.grammar.dependency.isNone &&
          rest.all (·.node.row.grammar.dependency == some .conj)
        let independent := governingHosts.all hasLocalModality
        unless (coordinated || independent) &&
          governingHosts.any (·.id == current.id) do throw .conflict
      if parent.annotatedModal then
        if modal.isSome then throw .conflict
        modal := some parent
    else if !actors.isEmpty then
      -- A selected embedded verbal clause may express its own subject just
      -- as an S does. Only an actual finite/relative/conditional boundary
      -- owns this occurrence; an intermediate or controlled-open projection
      -- cannot acquire a subject from its host.
      let label := parent.node.row.grammar
      let verbalClause := label.category == .lex .VERB &&
        ((label.adjunction && [some UD.DepRel.acl,some .advcl,some .advmod].contains label.dependency) ||
          (!label.adjunction && label.dependency == some .ccomp))
      unless atBoundary && (label.category == .S || verbalClause) &&
          governingHosts.any (·.id == current.id) do throw .wrongSource
    let mut targets := parts.filter (·.node.row.grammar.dependency == some .obj)
    for part in parts do
      let label := part.node.row.grammar
      if label.category == .lex .ADP && label.adjunction && label.dependency == some .obl then
        if let some (head,complement) := part.adposition .obl then
          if (head.binding.bind (·.meaning)) == some (.participantRole .theme) then
            targets := complement :: targets
            continue
      if attachment.any (fun choice => choice.host.id == part.id &&
          !(choice.target.node.start ≤ verb.id && verb.id ≤ choice.target.id)) then continue
      -- Retain only actual local or explicitly distributed role nodes.
      -- Same-role untyped material may coexist, but equal typed values at
      -- distinct nodes must remain distinct occurrences.
      let hasPredicateMarker ← match label.dependency with
        | some role =>
          if [UD.DepRel.aux,.advmod].contains role then do
            let markers ← Cursor.roleMeaningsIn [part] role (fun m =>
              m.isPredicateMarker || m.isLinguisticModal)
            pure (!markers.isEmpty)
          else pure false
        | none => pure false
      let temporalClause ← if label.adjunction && label.dependency == some .advcl then do
        let markers ← Cursor.roleMeaningsIn (part.children.getD []) .mark SourceAtomicMeaning.isEventTimeRelation
        pure (((part.node.row.value.getD []).any fun value =>
          (value.meaning.bind eventBoundaryMeaning).isSome) || !markers.isEmpty)
      else pure false
      if hasPredicateMarker || temporalClause then
        -- An actual shared prefix belongs to the coordinated projection as a
        -- whole, not independently to every member. Keep the original host.
        if governingHosts.length > 1 then
          let first :: rest := governingHosts | throw .conflict
          unless first.node.row.grammar.dependency.isNone &&
              rest.all (·.node.row.grammar.dependency == some .conj) &&
              governingHosts.any (·.id == current.id) && part.id < first.node.start do throw .conflict
        roleNodes := part :: roleNodes
      else if label.dependency.any (fun role => [UD.DepRel.advmod,.amod,.obl].contains role) then
        let shared := governingHosts.length > 1
        if !shared || (label.adjunction && label.distribution == .distributive) then
          roleNodes := part :: roleNodes
      if retainObliques && label.dependency == some .obl then
        let shared := parts.any (fun p => p.governingPredicateProjection &&
          p.node.row.grammar.dependency == some .conj)
        unless !shared || label.distribution == .distributive do throw .conflict
        if label.adjunction then
          unless label.category == .lex .ADP && (part.adposition .obl).isSome do throw .wrongSource
        else
          unless [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains label.category do
            throw .wrongSource
        obliques := part :: obliques
        if !label.adjunction then continue
      if label.adjunction then
        if label.distribution == .distributive then scopes := part :: scopes
        else if label.dependency == some .advcl &&
            (part.node.row.input.isSome || part.node.row.group.isSome) then
          -- A marked local condition belongs to one actual predicate
          -- projection. Multiple sibling predicates need explicit distribution.
          unless governingHosts.map (·.id) == [current.id] do throw .conflict
          scopes := part :: scopes
        else if boundary.isSome then
          -- Local qualifying material is not shared across sibling predicates.
          if parts.any (fun p => p.governingPredicateProjection &&
              p.node.row.grammar.dependency == some .conj) then throw .conflict
          scopes := part :: scopes
      if part.localAuxiliaryModal then
        if modal.isSome then throw .conflict
        modal := some part
    match targets with
    | [] => pure ()
    | [target] =>
      if (atClause || atBoundary) && object.isSome then throw .conflict
      if object.isNone then object := some target
    | _ => throw .conflict
    if atClause then
      let subject ← match actors with
        | [actor] => pure (some actor)
        | [] => if allowSubjectless then pure none else throw .missingField
        | _ => throw .missingField
      if let some governor := governingModal parent then
        if modal.isSome then throw .conflict
        modal := some governor.operator
      let inherited ← parent.inheritedDistributiveClauseScopes verb attachment
      return .inr ⟨(if controlled.isSome then controlled else subject),object,modal,
        scopes.reverse ++ inherited,none,obliques.reverse,roleNodes.reverse⟩
    if atBoundary then
      if parts.any (·.node.row.grammar.dependency == some .csubj) then throw .wrongSource
      let subject ← match actors with
        | [] => pure none
        | [actor] => pure (some actor)
        | _ => throw .conflict
      return .inr ⟨subject,object,modal,scopes.reverse,none,obliques.reverse,roleNodes.reverse⟩
    return .inl ⟨parent,controlled,object,modal,scopes,obliques,roleNodes⟩

-- The original range `[verb.id : selected node count]` supplied one
-- parent step per index and never used the loop index. Retain that exact
-- number of available steps, stopping at the first checked result or
-- error; exhaustion still reports invalidTree.
private def predicateWalk (verb : Cursor s) (boundary : Option (Cursor s))
    (retainObliques : Bool) (attachment : Option (AttachmentChoice s))
    (allowSubjectless : Bool) (fuel : Nat) (state : PredicateWalkState s) :
    Except Failure (PredicatePathResult s) :=
  match fuel with
  | 0 => .error .invalidTree
  | n+1 => match predicateWalkStep verb boundary retainObliques attachment allowSubjectless state with
    | .error issue => .error issue
    | .ok (.inr result) => .ok result
    | .ok (.inl next) => predicateWalk verb boundary retainObliques attachment allowSubjectless n next
termination_by structural fuel

-- Proof discovery only: observe the coordinate sequence of the original
-- step, discarding its semantic result. This never participates in the
-- production reader or interprets a different grammar/model. A proof
-- tool must still prove every actual original step independently.
private def discoverPredicateSteps (verb : Cursor s) (retainObliques allowSubjectless : Bool)
    (fuel : Nat) (state : PredicateWalkState s) :
    Except Failure (List (Nat × Nat × List Nat × Bool)) :=
  match fuel with
  | 0 => .error .invalidTree
  | n+1 => do
    let next ← predicateWalkStep verb none retainObliques none allowSubjectless state
    let some parent := state.current.parent? | throw .invalidTree
    let some children := parent.children | throw .invalidTree
    let coordinates := (state.current.id,parent.id,children.map (·.id))
    match next with
    | .inr _ => return [(coordinates.1,coordinates.2.1,coordinates.2.2,true)]
    | .inl continuation =>
      let rest ← discoverPredicateSteps verb retainObliques allowSubjectless n continuation
      return (coordinates.1,coordinates.2.1,coordinates.2.2,false) :: rest
termination_by structural fuel

/-- Actual default walk geometry for proof discovery. No legal content
or proof is supplied by this coordinate-only hint. -/
def Cursor.predicateWalkDiscovery (verb : Cursor s) :
    Except Failure (List (Nat × Nat × List Nat × Bool)) := do
  unless verb.predicativeLeaf do throw .wrongSource
  discoverPredicateSteps verb true true (s.record.tree.index.nodes.size - verb.id)
    ⟨verb,none,none,none,[],[],[]⟩

/-- Coordinate-only proof discovery for the actual strict condition
subject walk (no retained obliques, no subjectless clause). It uses the
same step reader and exact mode as conditionSubject, not a relaxed walk. -/
def Cursor.conditionSubjectWalkDiscovery (verb : Cursor s) :
    Except Failure (List (Nat × Nat × List Nat × Bool)) := do
  unless verb.predicativeLeaf do throw .wrongSource
  discoverPredicateSteps verb false false (s.record.tree.index.nodes.size - verb.id)
    ⟨verb,none,none,none,[],[],[]⟩

-- One common terminal clause shape: the existing path reaches a
-- subjectless sentence with its one direct verbal body and a separate
-- punctuation leaf. Inner roles and modalities already bound by the
-- earlier steps are preserved, not reattached at this boundary.
theorem predicateWalkStep_subjectlessSentence (verb current parent punctuation : Cursor s)
    (controlled object modal : Option (Cursor s)) (scopes obliques roleNodes : List (Cursor s))
    (currentCategory : current.node.row.grammar.category = .lex .VERB)
    (currentDependency : current.node.row.grammar.dependency = none)
    (currentAdjunction : current.node.row.grammar.adjunction = false)
    (noController : current.node.row.grammar.details.controlledSubjectFrom = none)
    (noCurrentModal : current.annotatedModal = false)
    (parentFound : current.parent? = some parent)
    (parentCategory : parent.node.row.grammar.category = .S)
    (parentDependency : parent.node.row.grammar.dependency = none)
    (noParentModal : parent.annotatedModal = false)
    (children : parent.children = some [current,punctuation])
    (punctuationCategory : punctuation.node.row.grammar.category = .lex .PUNCT)
    (punctuationDependency : punctuation.node.row.grammar.dependency = none)
    (punctuationAdjunction : punctuation.node.row.grammar.adjunction = false)
    (noInherited : parent.inheritedDistributiveClauseScopes verb none = .ok []) :
    predicateWalkStep verb none true none true
      ⟨current,controlled,object,modal,scopes,obliques,roleNodes⟩ =
      .ok (.inr ⟨controlled,object,modal,scopes.reverse,none,obliques.reverse,roleNodes.reverse⟩) := by
  have preserved : (if controlled.isSome then controlled else none) = controlled := by
    cases controlled <;> rfl
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [predicateWalkStep,currentCategory,currentDependency,currentAdjunction,noController,
    noCurrentModal,parentFound,parentCategory,parentDependency,noParentModal,children,
    punctuationCategory,punctuationDependency,punctuationAdjunction,
    Cursor.governingPredicateProjection,Cursor.localAuxiliaryModal,governingModal,noInherited,
    List.forIn_cons,guard,bind,Except.bind,Option.bind,pureOk,preserved] <;> rfl

-- The initial step of an actual lexical predicate with a single
-- preposed adverb and direct object. Even this ordinary shape must
-- successfully run the original role reader on the actual adverb;
-- its source identity and original scope are retained.
theorem predicateWalkStep_initialObjectAndAdverb (verb parent marker target : Cursor s)
    (verbCategory : verb.node.row.grammar.category = .lex .VERB)
    (verbDependency : verb.node.row.grammar.dependency = none)
    (verbAdjunction : verb.node.row.grammar.adjunction = false)
    (noController : verb.node.row.grammar.details.controlledSubjectFrom = none)
    (noModal : verb.annotatedModal = false)
    (parentFound : verb.parent? = some parent)
    (parentCategory : parent.node.row.grammar.category = .lex .VERB)
    (children : parent.children = some [marker,verb,target])
    (markerCategory : marker.node.row.grammar.category = .lex .ADV)
    (markerDependency : marker.node.row.grammar.dependency = some .advmod)
    (markerAdjunction : marker.node.row.grammar.adjunction = false)
    (targetCategory : target.node.row.grammar.category = .lex .NOUN)
    (targetDependency : target.node.row.grammar.dependency = some .obj)
    (targetAdjunction : target.node.row.grammar.adjunction = false)
    (markers : List (Cursor s × SourcePayloadBinding))
    (roleRead : Cursor.roleMeaningsIn [marker] .advmod
      (fun meaning => meaning.isPredicateMarker || meaning.isLinguisticModal) = .ok markers) :
    predicateWalkStep verb none true none true ⟨verb,none,none,none,[],[],[]⟩ =
      .ok (.inl ⟨parent,none,some target,none,[],[],[marker]⟩) := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  cases markers <;>
    simp [predicateWalkStep,verbCategory,verbDependency,verbAdjunction,noController,noModal,
      parentFound,parentCategory,children,markerCategory,markerDependency,markerAdjunction,
      targetCategory,targetDependency,targetAdjunction,roleRead,Cursor.governingPredicateProjection,
      Cursor.localAuxiliaryModal,List.forIn_cons,pureOk,bind,Except.bind] <;> rfl

-- A projection step through an actual non-clausal owner with a prior
-- non-adjoined constituent, separate punctuation and its current direct
-- verbal projection. No new role or object can be introduced by these
-- three actual non-argument children; a local modal must still be unique.
theorem predicateWalkStep_rightProjection (verb left punctuation current parent : Cursor s)
    (controlled object modal : Option (Cursor s)) (scopes obliques roleNodes : List (Cursor s))
    (currentCategory : current.node.row.grammar.category = .lex .VERB)
    (currentDependency : current.node.row.grammar.dependency = none ∨
      current.node.row.grammar.dependency = some .conj)
    (currentAdjunction : current.node.row.grammar.adjunction = false)
    (noController : current.node.row.grammar.details.controlledSubjectFrom = none)
    (freshModal : current.annotatedModal = true → modal = none)
    (parentFound : current.parent? = some parent)
    (parentCategory : parent.node.row.grammar.category = .lex .VERB)
    (children : parent.children = some [left,punctuation,current])
    (leftDependency : left.node.row.grammar.dependency = none)
    (leftAdjunction : left.node.row.grammar.adjunction = false)
    (leftAuxiliary : left.localAuxiliaryModal = false)
    (punctuationCategory : punctuation.node.row.grammar.category = .lex .PUNCT)
    (punctuationDependency : punctuation.node.row.grammar.dependency = none)
    (punctuationAdjunction : punctuation.node.row.grammar.adjunction = false) :
    predicateWalkStep verb none true none true
      ⟨current,controlled,object,modal,scopes,obliques,roleNodes⟩ =
      .ok (.inl ⟨parent,controlled,object,(if current.annotatedModal then some current else modal),
        scopes,obliques,roleNodes⟩) := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  have currentAux : current.localAuxiliaryModal = false := by
    rcases currentDependency with dep | dep <;>
      simp [Cursor.localAuxiliaryModal,currentCategory,dep]
  have punctuationAux : punctuation.localAuxiliaryModal = false := by
    simp [Cursor.localAuxiliaryModal,punctuationCategory,punctuationDependency]
  rcases currentDependency with currentDep | currentDep <;>
    by_cases localModal : current.annotatedModal = true
  all_goals
    first
    | have absent := freshModal localModal
      simp [predicateWalkStep,currentCategory,currentDep,currentAdjunction,noController,localModal,absent,
        parentFound,parentCategory,children,leftDependency,leftAdjunction,leftAuxiliary,
        punctuationCategory,punctuationDependency,punctuationAdjunction,
        Cursor.governingPredicateProjection,currentAux,punctuationAux,List.forIn_cons,pureOk,
        bind,Except.bind] <;> rfl
    | have absent : current.annotatedModal = false := by simpa using localModal
      simp [predicateWalkStep,currentCategory,currentDep,currentAdjunction,noController,absent,
        parentFound,parentCategory,children,leftDependency,leftAdjunction,leftAuxiliary,
        punctuationCategory,punctuationDependency,punctuationAdjunction,
        Cursor.governingPredicateProjection,currentAux,punctuationAux,List.forIn_cons,pureOk,
        bind,Except.bind] <;> rfl

-- The strict condition path may pass through a simple verbal coordination
-- before reaching the clause containing its own subject. The actual
-- governing members and connective are required by the original walk.
theorem predicateWalkStep_conditionChoice (verb parent left connector right : Cursor s)
    (member : verb = left ∨ verb = right)
    (leftCategory : left.node.row.grammar.category = .lex .VERB)
    (leftDependency : left.node.row.grammar.dependency = none)
    (leftAdjunction : left.node.row.grammar.adjunction = false)
    (rightCategory : right.node.row.grammar.category = .lex .VERB)
    (rightDependency : right.node.row.grammar.dependency = some .conj)
    (rightAdjunction : right.node.row.grammar.adjunction = false)
    (connectorCategory : connector.node.row.grammar.category = .lex .CCONJ)
    (connectorDependency : connector.node.row.grammar.dependency = none ∨
      connector.node.row.grammar.dependency = some .cc)
    (connectorAdjunction : connector.node.row.grammar.adjunction = false)
    (noController : verb.node.row.grammar.details.controlledSubjectFrom = none)
    (noModal : verb.annotatedModal = false)
    (parentFound : verb.parent? = some parent)
    (parentCategory : parent.node.row.grammar.category = .lex .VERB)
    (children : parent.children = some [left,connector,right]) :
    predicateWalkStep verb none false none false ⟨verb,none,none,none,[],[],[]⟩ =
      .ok (.inl ⟨parent,none,none,none,[],[],[]⟩) := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  rcases member with h | h <;> subst verb
  all_goals
    rcases connectorDependency with dep | dep <;>
      simp [predicateWalkStep,leftCategory,leftDependency,leftAdjunction,rightCategory,
        rightDependency,rightAdjunction,connectorCategory,dep,connectorAdjunction,
        noController,noModal,parentFound,parentCategory,children,Cursor.governingPredicateProjection,
        Cursor.localAuxiliaryModal,List.forIn_cons,pureOk,bind,Except.bind] <;> rfl

-- The actual strict condition path stops at its own explicit-subject
-- finite sentence, with unique direct verbal projection and no
-- modal/controller. Inherited scope is separately checked, not assumed.
theorem predicateWalkStep_conditionSubjectClause (verb current parent actor : Cursor s)
    (currentCategory : current.node.row.grammar.category = .lex .VERB)
    (currentDependency : current.node.row.grammar.dependency = none)
    (currentAdjunction : current.node.row.grammar.adjunction = false)
    (noController : current.node.row.grammar.details.controlledSubjectFrom = none)
    (noCurrentModal : current.annotatedModal = false)
    (parentFound : current.parent? = some parent)
    (parentCategory : parent.node.row.grammar.category = .S)
    (parentDependency : parent.node.row.grammar.dependency = none ∨
      parent.node.row.grammar.dependency = some .conj)
    (noParentModal : parent.annotatedModal = false)
    (children : parent.children = some [actor,current])
    (actorCategory : actor.node.row.grammar.category = .lex .PROPN ∨
      actor.node.row.grammar.category = .lex .NOUN)
    (actorDependency : actor.node.row.grammar.dependency = some .nsubj)
    (actorAdjunction : actor.node.row.grammar.adjunction = false)
    (noInherited : parent.inheritedDistributiveClauseScopes verb none = .ok []) :
    predicateWalkStep verb none false none false
      ⟨current,none,none,none,[],[],[]⟩ =
      .ok (.inr ⟨some actor,none,none,[],none,[],[]⟩) := by
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  rcases parentDependency with dep | dep <;>
    rcases actorCategory with cat | cat <;>
      simp [predicateWalkStep,currentCategory,currentDependency,currentAdjunction,
        noController,noCurrentModal,parentFound,parentCategory,dep,noParentModal,children,
        cat,actorDependency,actorAdjunction,Cursor.governingPredicateProjection,
        Cursor.localAuxiliaryModal,governingModal,noInherited,List.forIn_cons,
        pureOk,bind,Except.bind] <;> rfl

-- Proof rules for the actual step sequence. Neither rule supplies a
-- transition; the premise is the checked original predicateWalkStep.
theorem predicateWalk_fromDone (verb : Cursor s) (boundary : Option (Cursor s))
    (retainObliques : Bool) (attachment : Option (AttachmentChoice s))
    (allowSubjectless : Bool) (fuel : Nat) (state : PredicateWalkState s)
    (result : PredicatePathResult s)
    (step : predicateWalkStep verb boundary retainObliques attachment allowSubjectless state =
      .ok (.inr result)) :
    predicateWalk verb boundary retainObliques attachment allowSubjectless (fuel+1) state =
      .ok result := by
  simp [predicateWalk,step]

theorem predicateWalk_fromNext (verb : Cursor s) (boundary : Option (Cursor s))
    (retainObliques : Bool) (attachment : Option (AttachmentChoice s))
    (allowSubjectless : Bool) (fuel : Nat) (state next : PredicateWalkState s)
    (result : PredicatePathResult s)
    (step : predicateWalkStep verb boundary retainObliques attachment allowSubjectless state =
      .ok (.inl next))
    (rest : predicateWalk verb boundary retainObliques attachment allowSubjectless fuel next =
      .ok result) :
    predicateWalk verb boundary retainObliques attachment allowSubjectless (fuel+1) state =
      .ok result := by
  simp [predicateWalk,step,rest]

private def predicatePath (verb : Cursor s)
    (boundary : Option (Cursor s) := none) (retainObliques : Bool := false)
    (attachment : Option (AttachmentChoice s) := none) (allowSubjectless : Bool := false) :
    Except Failure (PredicatePathResult s) := do
  unless verb.predicativeLeaf do throw .wrongSource
  predicateWalk verb boundary retainObliques attachment allowSubjectless
    (s.record.tree.index.nodes.size - verb.id) ⟨verb,none,none,none,[],[],[]⟩

/-- Resolve a condition predicate's own explicit actor. A higher clause
cannot supply a missing actor or pass through another normative operator. -/
def Cursor.conditionSubject (verb : Cursor s) : Except Failure (Cursor s) := do
  let p ← predicatePath verb
  unless p.modal.isNone && p.controller.isNone do throw .wrongSource
  let some actor := p.subject | throw .missingEvidence
  return actor

/-- A checked walk in the original strict condition mode supplies its
own explicit actor only after the original modal/controller checks. -/
theorem Cursor.conditionSubject_fromWalk (verb : Cursor s) (result : PredicatePathResult s)
    (actor : Cursor s) (leaf : verb.predicativeLeaf = true)
    (walk : predicateWalk verb none false none false (s.record.tree.index.nodes.size - verb.id)
      ⟨verb,none,none,none,[],[],[]⟩ = .ok result)
    (noModal : result.modal = none) (noController : result.controller = none)
    (subject : result.subject = some actor) :
    verb.conditionSubject = .ok actor := by
  simp [Cursor.conditionSubject,predicatePath,leaf,walk,noModal,noController,subject,
    bind,Except.bind] <;> rfl

/-- A checked lexical verb leaf satisfies the original predicate test. -/
theorem Cursor.predicativeLeaf_fromVerb (verb : Cursor s)
    (category : verb.node.row.grammar.category = .lex .VERB)
    (terminal : verb.node.children = []) : verb.predicativeLeaf = true := by
  simp [Cursor.predicativeLeaf,category,terminal]

/-- Proof-facing exact result of the ordinary condition-subject reader.
It carries no semantic payload or observation of a factual role. -/
structure CheckedConditionActor (s : Selected db key) where
  predicate : Cursor s
  actor : Cursor s
  actual : predicate.conditionSubject = .ok actor

/-- Assemble one checked walk using the original selected fuel, without
exposing the private walk result in a closed dependent fixture theorem. -/
def Cursor.checkedConditionActorFromWalk (verb : Cursor s)
    (result : PredicatePathResult s) (actor : Cursor s) (fuel size : Nat)
    (sizeExact : s.record.tree.index.nodes.size = size)
    (fuelExact : fuel = size - verb.id)
    (leaf : verb.predicativeLeaf = true)
    (walk : predicateWalk verb none false none false fuel
      ⟨verb,none,none,none,[],[],[]⟩ = .ok result)
    (noModal : result.modal = none) (noController : result.controller = none)
    (subject : result.subject = some actor) : CheckedConditionActor s := by
  have checked := walk
  rw [fuelExact,← sizeExact] at checked
  exact ⟨verb,actor,verb.conditionSubject_fromWalk result actor leaf checked noModal noController subject⟩

def Cursor.openComplement (verb : Cursor s) : Except Failure (OpenComplement s) := do
  let p ← predicatePath verb none true
  let some (prep,body) := p.controller | throw .wrongSource
  let some target := p.object | throw .missingField
  return ⟨verb,prep,body,p.subject,target,p.distributed,p.obliques⟩

/-- Lexical predicate geometry preserves absent participants and the exact
selected oblique occurrences. It does not invent a legal subject. -/
structure PredicateContent (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Option (Cursor s)
  object : Option (Cursor s)
  modal : Option (Cursor s)
  distributed : List (Cursor s)
  obliques : List (Cursor s)
  roleNodes : List (Cursor s)

/-- A requested alternative must be supported by this selected source.
Missing or unsupported keys do not fall back to the default. -/
def Cursor.predicateContentFor (verb : Cursor s) (choice : Option Lean.Name) :
    Except Failure (PredicateContent s) := do
  let scope ← s.predicateAttachment choice
  let p ← predicatePath verb none true scope true
  unless p.controller.isNone do throw .wrongSource
  return ⟨verb,p.subject,p.object,p.modal,p.distributed,p.obliques,p.roleNodes⟩

/-- The selected default content is precisely the original completed
predicate walk, with no controlled-open complement. The proof records
all original participants, modal, modifiers and role occurrences. -/
theorem Cursor.predicateContentFor_none_fromWalk (verb : Cursor s)
    (result : PredicatePathResult s) (leaf : verb.predicativeLeaf = true)
    (walk : predicateWalk verb none true none true (s.record.tree.index.nodes.size - verb.id)
      ⟨verb,none,none,none,[],[],[]⟩ = .ok result)
    (uncontrolled : result.controller = none) :
    ∃ frame, verb.predicateContentFor none = .ok frame ∧
      frame.predicate = verb ∧ frame.subject = result.subject ∧
      frame.object = result.object ∧ frame.modal = result.modal ∧
      frame.distributed = result.distributed ∧ frame.obliques = result.obliques ∧
      frame.roleNodes = result.roleNodes := by
  refine ⟨⟨verb,result.subject,result.object,result.modal,result.distributed,result.obliques,
    result.roleNodes⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [Cursor.predicateContentFor,Selected.predicateAttachment,predicatePath,leaf,
    walk,uncontrolled,pureOk,bind,Except.bind] <;> rfl

/-- Project a checked completed walk to public source coordinates before
exposing it to the proof caller. Private step/result expressions are
transported only on abstract parameters; all original participant, modal,
modifier and role positions remain exact. -/
theorem Cursor.predicateContentFor_none_projected
    {source : Cursor s} {result : PredicatePathResult s} {fuel : Nat}
    (walk : predicateWalk source none true none true fuel
      ⟨source,none,none,none,[],[],[]⟩ = .ok result)
    (target : Cursor s) (coordinate : source.id = target.id)
    (room : s.record.tree.index.nodes.size - target.id = fuel)
    (leaf : target.predicativeLeaf = true) (uncontrolled : result.controller = none)
    (subject object modal : Option Nat) (distributed obliques roles : List Nat)
    (subjectExact : result.subject.map (·.id) = subject)
    (objectExact : result.object.map (·.id) = object)
    (modalExact : result.modal.map (·.id) = modal)
    (distributedExact : result.distributed.map (·.id) = distributed)
    (obliquesExact : result.obliques.map (·.id) = obliques)
    (rolesExact : result.roleNodes.map (·.id) = roles) :
    ∃ frame, target.predicateContentFor none = .ok frame ∧
      frame.predicate = target ∧ frame.subject.map (·.id) = subject ∧
      frame.object.map (·.id) = object ∧ frame.modal.map (·.id) = modal ∧
      frame.distributed.map (·.id) = distributed ∧ frame.obliques.map (·.id) = obliques ∧
      frame.roleNodes.map (·.id) = roles := by
  have equal := source.eq_of_id target coordinate
  subst target
  rw [← room] at walk
  obtain ⟨frame,read,pred,sub,obj,modal',distributed',obliques',roles'⟩ :=
    source.predicateContentFor_none_fromWalk result leaf walk uncontrolled
  refine ⟨frame,read,pred,?_,?_,?_,?_,?_,?_⟩
  · rw [sub]; exact subjectExact
  · rw [obj]; exact objectExact
  · rw [modal']; exact modalExact
  · rw [distributed']; exact distributedExact
  · rw [obliques']; exact obliquesExact
  · rw [roles']; exact rolesExact

/-- A predicate uses the actual role nodes already selected by predicatePath. -/
def PredicateContent.roleMeanings (frame : PredicateContent s) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) : Except Failure (List (Cursor s × SourcePayloadBinding)) :=
  Cursor.roleMeaningsIn frame.roleNodes role accept

def PredicateContent.uniqueRoleMeaning (frame : PredicateContent s) (role : UD.DepRel)
    (accept : SourceAtomicMeaning → Bool) : Except Failure (Option (Cursor s × SourcePayloadBinding)) :=
  Cursor.uniqueRoleMeaningIn frame.roleNodes role accept

/-- An explicitly interpreted linguistic modal belongs to one actual
auxiliary source and one actual governing scope. It is not a legal
modality, a case observation, or a claim that its prejacent happened. -/
structure LinguisticModalSource (s : Selected db key) where
  private mk ::
  marker : Cursor s
  host : Cursor s
  force : ModalForce
  flavor : ModalFlavor

private def linguisticModalsFrom (nodes : List (Cursor s)) :
    Except Failure (List (LinguisticModalSource s)) := do
  let rows ← Cursor.roleMeaningsIn nodes .aux SourceAtomicMeaning.isLinguisticModal
  let mut sources : Std.TreeMap Nat (Cursor s × List SourcePayloadBinding) := {}
  for (marker,binding) in rows do
    let existing := (sources.get? marker.id).map Prod.snd |>.getD []
    sources := sources.insert marker.id (marker,binding :: existing)
  sources.toList.mapM fun (_,marker,bindings) => do
    let g := marker.node.row.grammar
    unless marker.node.children.isEmpty && !g.adjunction &&
      g.category == .lex .AUX && g.dependency == some .aux do throw .wrongSource
    let [force] := bindings.filterMap (fun v => v.meaning.bind SourceAtomicMeaning.linguisticForce?)
      | throw .conflict
    let [flavor] := bindings.filterMap (fun v => v.meaning.bind SourceAtomicMeaning.linguisticFlavor?)
      | throw .conflict
    let some host := marker.parent? | throw .wrongSource
    return ⟨marker,host,force,flavor⟩

def PredicateContent.linguisticModals (frame : PredicateContent s) :
    Except Failure (List (LinguisticModalSource s)) :=
  linguisticModalsFrom frame.roleNodes

/-- A genuine linguistic marker and its actual governing source geometry.
The host may be a coordinated projection; it does not assert independent
aspect facts for every member, or any absolute legal/event date. -/
structure PredicateSourceMarker (s : Selected db key) where
  marker : Cursor s
  host : Cursor s
  meaning : SourceAtomicMeaning

abbrev PredicateAspect (s : Selected db key) := PredicateSourceMarker s

/-- Validate the actual lexical source once for predicate and copular
constituents. A copied meaning or another host's marker is not evidence. -/
private def checkedSourceMarkers (rows : List (Cursor s × SourcePayloadBinding))
    (nominal : Bool := false) : Except Failure (List (PredicateSourceMarker s)) := do
  unless (rows.map (·.1.id)).eraseDups.length == rows.length do throw .conflict
  (rows.mergeSort fun a b => a.1.node.first ≤ b.1.node.first).mapM fun (marker,binding) => do
    let g := marker.node.row.grammar
    let some meaning := binding.meaning | throw .wrongSource
    let adverb := g.category == .lex .ADV && g.dependency == some .advmod
    let validRole := if nominal then
        match g.category with
        | .lex pos => meaning.acceptsNominalLexicalRole pos g.dependency
        | .S => false
      else if meaning.isLexicalModifier then !meaning.isNominalLexicalModifier && adverb
      else ([.lex .AUX,.lex .PART].contains g.category && g.dependency == some .aux) || adverb
    unless marker.node.children.isEmpty && !g.adjunction && validRole do
      throw .wrongSource
    let some host := marker.parent? | throw .wrongSource
    return ⟨marker,host,meaning⟩

/-- Use the same checked role path as every other predicate meaning. Multiple
markers remain distinct (e.g. a perfective and a perfect); consumers may
require a single marker but may not collapse a shared host to a member. -/
def PredicateContent.predicateMarkers (frame : PredicateContent s) :
    Except Failure (List (PredicateSourceMarker s)) := do
  let auxiliary ← frame.roleMeanings .aux SourceAtomicMeaning.isPredicateMarker
  let adverbs ← frame.roleMeanings .advmod SourceAtomicMeaning.isPredicateMarker
  checkedSourceMarkers (auxiliary ++ adverbs)

/-- The existing member selection owns a lexical characterization. A
collective/shared modifier cannot be reported as an independent property
of every member. Its actual source remains available in the selected tree.
No category membership or legal condition is inferred from its value. -/
def NominalSelection.lexicalModifiers (member : NominalSelection s) :
    Except Failure (List (PredicateSourceMarker s)) := do
  let nominalRows (nodes : List (Cursor s)) : Except Failure (List (Cursor s × SourcePayloadBinding)) := do
    let adjectives ← Cursor.roleMeaningsIn nodes .amod SourceAtomicMeaning.isLexicalModifier
    let nouns ← Cursor.roleMeaningsIn nodes .nmod SourceAtomicMeaning.isLexicalModifier
    return adjectives ++ nouns
  let shared ← nominalRows member.shared
  if !shared.isEmpty then
    unless !member.collective && shared.all (fun (marker,_) =>
      marker.node.row.grammar.distribution == .distributive) do throw .missingEvidence
  let localRows ← nominalRows member.dependents
  checkedSourceMarkers (shared ++ localRows) true

/-- Compatibility projection: lexical descriptions are not grammatical aspects. -/
def PredicateContent.aspects (frame : PredicateContent s) : Except Failure (List (PredicateAspect s)) := do
  return (← frame.predicateMarkers).filter (fun marker => marker.meaning.isAspect)

/-- Read only explicit lexical descriptions from the same checked role path. -/
def PredicateContent.lexicalModifiers (frame : PredicateContent s) :
    Except Failure (List (PredicateSourceMarker s)) := do
  return (← frame.predicateMarkers).filter (fun marker => marker.meaning.isLexicalModifier)

/-- A caller asking for a unique viewpoint receives the actual marker and
its value only when exactly one viewpoint was declared. For shared scope,
consult the same aspect record's host instead of inferring distribution. -/
def PredicateContent.viewpoint (frame : PredicateContent s) :
    Except Failure (Option (Cursor s × Aspect.ViewpointType)) := do
  let values := (← frame.aspects).filterMap fun aspect =>
    match aspect.meaning with | .viewpoint value => some (aspect.marker,value) | _ => none
  match values with
  | [] => return none
  | [value] => return some value
  | _ => throw .conflict

/-- A named owning predicate phrase identifies one actual lexical predicate.
The resolved source still supplies external arguments. Do not choose the
unmarked first member of a coordination, or descend into another clause. -/
def Cursor.owningPredicateContent (owner : Cursor s) :
    Except Failure (PredicateContent s) := do
  unless owner.governingPredicateProjection do throw .wrongSource
  let mut heads := []
  for index in [owner.node.start:owner.id+1] do
    let some leaf := Cursor.at? s index | throw .invalidTree
    if leaf.predicativeLeaf then
      let mut c := leaf
      let mut found := false
      for _ in [leaf.id:owner.id+1] do
        if c.id == owner.id then
          found := true
          break
        unless c.governingPredicateProjection do break
        let some parent := c.parent? | break
        c := parent
      if found then heads := heads ++ [leaf]
  let [head] := heads | throw (if heads.isEmpty then .missingField else .conflict)
  head.predicateContentFor none

/-- A grammatical copula associates an actual nominal predicate with its
explicit or syntactically shared subject. This is not automatically a
normative ascription: a legal modality requires its own typed source. -/
structure CopularPredication (s : Selected db key) where
  private mk ::
  clause : Cursor s
  subject : Option (Cursor s)
  copula : Cursor s
  nominal : Cursor s
  head : Cursor s

private def copularFailure : CopularLayoutFailure → Failure
  | .conflict => .conflict
  | .missingField => .missingField
  | .wrongSource => .wrongSource

private def copularSubject (parts : List (Cursor s)) :
    Except Failure (Option (Cursor s)) :=
  match CopularLayout.subjectFor (·.node.row.grammar.dependency) parts with
  | .ok subject => .ok subject
  | .error error => .error (copularFailure error)

/-- One selected copular constituent. Its complement and modifiers are
actual source occurrences; an absent subject remains absent. -/
structure CopularContent (s : Selected db key) where
  private mk ::
  clause : Cursor s
  layout : CopularLayout (Cursor s)

private def copularAt (clause : Cursor s) (inherited : Option (Cursor s)) :
    Except Failure (CopularContent s) := do
  unless [.S,.lex .VERB].contains clause.node.row.grammar.category do throw .wrongSource
  let some parts := clause.children | throw .invalidTree
  let layout ← match CopularLayout.fromChildren (fun c => some c.node.row.grammar.category)
      (·.node.row.grammar.dependency) (·.node.row.grammar.adjunction)
      (·.node.children.isEmpty) (fun a b => a.id == b.id) parts true with
    | .ok layout => pure layout
    | .error error => throw (copularFailure error)
  return ⟨clause,{layout with subject := layout.subject.orElse (fun _ => inherited)}⟩

/-- One actual copular scope. A parent subject is shared only through a
single explicit group of clauses; a member's own overt subject overrides
it. Direct selection of a clause does not infer an ancestor's actor. -/
def Cursor.copularContents (scope : Cursor s) :
    Except Failure (List (CopularContent s)) := do
  if (scope.role .cop).isSome then return [← copularAt scope none]
  unless scope.node.row.grammar.category == .S do throw .wrongSource
  let some parts := scope.children | throw .invalidTree
  let shared ← copularSubject parts
  let [host] := parts.filter (fun c => c.node.row.grammar.category == .S &&
    c.node.row.grammar.dependency.isNone && !c.node.row.grammar.adjunction) | throw .wrongSource
  unless parts.all (fun c => c.id == host.id || shared.any (·.id == c.id) ||
    c.node.row.grammar.category == .lex .PUNCT) do throw .wrongSource
  let some group := host.coordination | throw .wrongSource
  unless group.modifiers.isEmpty && group.members.all (fun c => c.node.row.grammar.category == .S) do throw .wrongSource
  group.members.mapM (fun member => copularAt member shared)

/-- A nominal copula can carry an explicit lexical focus without becoming
an event predicate. Only the already checked outer copular modifiers
supply this reading; a marker inside the complement belongs to its own
predicate, not the class relation. -/
def CopularContent.lexicalModifiers (frame : CopularContent s) :
    Except Failure (List (PredicateSourceMarker s)) := do
  let rows ← Cursor.roleMeaningsIn frame.layout.modifiers .advmod SourceAtomicMeaning.isLexicalModifier
  let markers ← checkedSourceMarkers rows
  unless markers.all (fun m => m.host.id == frame.clause.id) do throw .wrongSource
  return markers

/-- The previous class-oriented projection is deliberately nominal and
unmodified. A clausal/verbal/adjectival or qualified complement cannot
silently become a class endpoint. -/
def Cursor.copularPredications (scope : Cursor s) :
    Except Failure (List (CopularPredication s)) := do
  unless scope.node.row.grammar.category == .S do throw .wrongSource
  let contents ← scope.copularContents
  contents.mapM fun c => do
    let layout := c.layout
    unless layout.kind == .nominal && layout.modifiers.isEmpty do throw .wrongSource
    let head ← layout.complement.nominalHead
    return ⟨c.clause,layout.subject,layout.copula,layout.complement,head⟩

/-- The clausal complement retains its own predicate and subject.
For a verbal or adjectival complement, read the same actual owning
predicate of the copular clause rather than building a new frame.
Unsupported composed or ambiguous heads fail closed. -/
def CopularContent.predicateContent (c : CopularContent s) :
    Except Failure (PredicateContent s) := do
  match c.layout.kind with
  | .nominal => throw .wrongSource
  | .clausal => do
    let some parts := c.layout.complement.children | throw .invalidTree
    let [host] := parts.filter Cursor.governingPredicateProjection | throw .wrongSource
    host.owningPredicateContent
  | .verbal | .adjectival => do
    unless c.clause.node.row.grammar.category == .S do throw .wrongSource
    c.layout.complement.owningPredicateContent

/-- Convert an already-read transitive content to its stricter view;
no second predicate path is required by downstream evidence readers. -/
def PredicateContent.transitive (p : PredicateContent s) : Except Failure (Predication s) := do
  unless p.obliques.isEmpty do throw .wrongSource
  let some subject := p.subject | throw .missingEvidence
  let some target := p.object | throw .missingField
  return ⟨p.predicate,subject,target,p.modal,p.distributed⟩

/-- A direct verbal control relation has an actual governing predicate
and an actual explicitly controlled complement. Unlike adpositional
open complements, an intransitive controlled action requires no invented
adposition or object. -/
structure DirectControl (s : Selected db key) where
  private mk ::
  governor : Cursor s
  action : Cursor s
  subject : Cursor s
  modal : Option (Cursor s)

def PredicateContent.directControl (frame : PredicateContent s) : Except Failure (DirectControl s) := do
  let some subject := frame.subject | throw .missingEvidence
  let some host := frame.predicate.parent? | throw .wrongSource
  let some children := host.children | throw .invalidTree
  let [action] := children.filter (fun c => c.node.row.grammar.dependency == some .xcomp) | throw .missingField
  let [governor] := children.filter (fun c => c.node.row.grammar.category == .lex .VERB &&
    c.node.row.grammar.dependency.isNone && !c.node.row.grammar.adjunction) | throw .conflict
  unless governor.id == frame.predicate.id && governor.node.children.isEmpty && action.node.children.isEmpty &&
      action.node.row.grammar.category == .lex .VERB && !action.node.row.grammar.adjunction &&
      action.node.row.grammar.details.controlledSubject && action.node.row.grammar.details.controlledSubjectFrom.isNone &&
      frame.object.isNone do throw .wrongSource
  return ⟨governor,action,subject,frame.modal⟩

def Cursor.predicationFor (verb : Cursor s) (choice : Option Lean.Name) :
    Except Failure (Predication s) := do
  let scope ← s.predicateAttachment choice
  let p ← predicatePath verb none false scope
  let some subject := p.subject | throw .missingEvidence
  let some target := p.object | throw .missingField
  return ⟨verb,subject,target,p.modal,p.distributed⟩

def Cursor.predication (verb : Cursor s) : Except Failure (Predication s) :=
  verb.predicationFor none

@[simp] theorem Cursor.predicationFor_default (verb : Cursor s) :
    verb.predicationFor none = verb.predication := rfl

/-- Compile the independent predicate's actual shared subject and local
condition scopes. The lexical verb and modal must belong to this direct
governing phrase; a sibling cannot lend its condition or modality. -/
def Cursor.predicationAssessment (root verb : Cursor s) :
    Except ConditionError (CompiledCondition Facts ConditionAssessment) := do
  let .ok p := verb.predication | throw .invalidScope
  let some modal := p.modal | throw .invalidScope
  let some children := root.children | throw .invalidScope
  unless children.any (·.id == verb.id) && children.any (·.id == modal.id) do
    throw .invalidScope
  -- An attributive adjective modifies a nominal host. A marked input on
  -- that edge cannot stand for an adverbial premise of the verb.
  if root.node.row.grammar.category == .lex .VERB && children.any (fun c =>
      c.node.row.grammar.dependency == some .amod &&
      (c.node.row.input.isSome || c.node.row.group.isSome)) then throw .invalidScope
  let subject := p.subject
  let contains := root.node.start ≤ subject.node.start && subject.id ≤ root.id
  let disjoint := subject.id < root.node.start || root.id < subject.node.start
  unless contains || disjoint do throw .invalidScope
  let localPlan ← interpretAssessmentAt (s := s) root.id root.node root.located
  let shared ← if contains then pure none else
    interpretAssessmentAt (s := s) subject.id subject.node subject.located
  let plans := [shared, localPlan].filterMap (fun plan => plan)
  match plans with
  | [] => return ⟨fun _ => ⟨.established, [], []⟩, []⟩
  | [plan] => return plan
  | _ =>
    let some plan ← CompiledCondition.ofChildren ConditionAssessment.group (some .all) plans |
      throw .invalidScope
    unless plan.inputs.eraseDups.length == plan.inputs.length do throw .duplicateInput
    return plan

/-- A predicate in the content of an ascribed nominal norm. Holder and
explicit embedded actor remain distinct; no missing object or actor is invented. -/
structure AscribedAction (s : Selected db key) where
  private mk ::
  position : Position s
  predicate : Cursor s
  subject : Option (Cursor s)
  object : Option (Cursor s)
  modifiers : List (Cursor s)

/-- An ascription with an overt clausal subject assigns the content to the
actual possessor of the nominal duty/right. A csubj is not a grammatical
person or an independently observed actor. -/
private def Cursor.clausalAscription (root verb : Cursor s) :
    Except Failure (AscribedAction s) := do
  let some frame := root.frame | throw .wrongSource
  unless frame.subject.node.row.grammar.category == .S &&
      frame.subject.node.row.grammar.dependency == some .csubj &&
      frame.subject.node.start <= verb.id && verb.id <= frame.subject.id do
    throw .wrongSource
  let some carrier := frame.predicate.head | throw .missingField
  unless carrier.binding.bind (·.meaning) == some (.ascription .ascribes) &&
      !frame.predicate.annotatedModal &&
      !(frame.predicate.children.getD []).any Cursor.localAuxiliaryModal do throw .wrongSource
  let some [possessive,nominal] := frame.object.children | throw .wrongSource
  unless possessive.node.row.grammar.adjunction &&
      possessive.node.row.grammar.dependency == some .nmod &&
      nominal.node.row.grammar.category == .lex .NOUN &&
      nominal.node.row.grammar.dependency.isNone do throw .wrongSource
  let some [holder,particle] := possessive.children | throw .wrongSource
  unless holder.node.row.grammar.category == .lex .NOUN &&
      holder.node.row.grammar.dependency.isNone &&
      particle.node.row.grammar.category == .lex .PART &&
      particle.node.children.isEmpty do throw .wrongSource
  let head ← nominal.nominalHead
  let some kind := head.modality | throw .missingEvidence
  unless kind.isAscribablePosition do throw .wrongSource
  let some children := nominal.children | throw .invalidTree
  let modifiers := children.filter (·.id != head.id)
  unless modifiers.all (fun c => c.node.row.grammar.dependency == some .amod) do throw .wrongSource
  let p ← predicatePath verb (some frame.subject)
  unless p.modal.isNone && p.controller.isNone && p.subject.isNone do throw .wrongSource
  let position : Position s := ⟨holder,carrier,head,kind,modifiers,none⟩
  return ⟨position,verb,none,p.object,p.distributed⟩
/-- The norm's actual relative-clause modifier licenses the boundary, not
an arbitrary ancestor containing the same lexical action. -/
private def ascribedActionUsing (verb : Cursor s) (positions : List (Position s)) : Except Failure (AscribedAction s) := do
  let candidates := positions.flatMap fun position =>
    position.modifiers.filterMap fun modifier =>
      if modifier.node.row.grammar.dependency == some .acl && modifier.node.row.grammar.adjunction &&
          modifier.node.start ≤ verb.id && verb.id ≤ modifier.id then
        some (position,modifier) else none
  let [(position,boundary)] := candidates |
    throw (if candidates.isEmpty then .wrongSource else .conflict)
  unless position.holder.node.row.grammar.dependency == some .nsubj do throw .wrongSource
  let p ← predicatePath verb (some boundary)
  unless p.modal.isNone && p.controller.isNone do throw .wrongSource
  return ⟨position,verb,p.subject,p.object,p.distributed⟩

def Cursor.ascribedAction (root verb : Cursor s) : Except Failure (AscribedAction s) := do
  if root.frame.any (fun frame => frame.subject.node.row.grammar.dependency == some .csubj) then
    return ← root.clausalAscription verb
  let some positions := root.ascriptions | throw .wrongSource
  ascribedActionUsing verb positions

/-- Select the actual nominal occurrence before resolving shared content.
Distinct positions can distribute one lexical action, but neither a bare
kind nor a caller-defined position is authority to select it. -/
def Cursor.ascribedActionFor (root verb nominal : Cursor s) : Except Failure (AscribedAction s) := do
  if root.frame.any (fun frame => frame.subject.node.row.grammar.dependency == some .csubj) then
    let action ← root.ascribedAction verb
    unless action.position.nominal.id == nominal.id do throw .wrongSource
    return action
  let some positions := root.ascriptions | throw .wrongSource
  let [position] := positions.filter (fun p => p.nominal.id == nominal.id) | throw .conflict
  ascribedActionUsing verb [position]

/-- Select one actual matrix coordination branch, then use the same scoped
ascribed-action binder. An independent branch cannot lend its content. -/
def Cursor.ascribedActionAt (root branch verb : Cursor s) : Except Failure (AscribedAction s) := do
  let some positions := root.ascriptionsAt branch | throw .wrongSource
  ascribedActionUsing verb positions

/-- An explicit clausal object has a predicate of its own. Require that
exact predicate as part of the request, and never infer an actor for it.
This view exposes its content only when it is the sole complement. -/
def Cursor.reportedContent (verb inner : Cursor s) : Except Failure (Predication s)  := do
    let p ← predicatePath verb
    let some subject := p.subject | throw .missingEvidence
    if p.object.isSome then throw .conflict
    let some parent := verb.parent? | throw .wrongSource
    let some clause := parent.role .ccomp | throw .missingField
    let some head := clause.head | throw .missingEvidence
    unless clause.node.row.grammar.category == .S && head.id == inner.id &&
        head.node.row.grammar.category == .lex .VERB && head.node.children.isEmpty do
      throw .wrongSource
    let some target := clause.role .obj | throw .missingField
    return ⟨verb,subject,target,p.modal,p.distributed⟩

/-- A governed activity without a direct object. Its subject belongs to
the embedded clause, not to the authority governing that clause. -/
structure Activity (s : Selected db key) where
  private mk ::
  predicate : Cursor s
  subject : Cursor s
  modal : Cursor s
  distributed : List (Cursor s)

def Cursor.activity (verb : Cursor s) : Except Failure (Activity s)  := do
    let p ← predicatePath verb
    let some subject := p.subject | throw .missingEvidence
    if p.object.isSome then throw .wrongSource
    let some operator := p.modal | throw .missingField
    return ⟨verb,subject,operator,p.distributed⟩

/-- Read an explicit omitted direct object from an actual prior object
occurrence of a unique governing predicate in this selected sentence.
The source marker, not the spelling or closeness of a noun, selects it. -/
def Cursor.referencedObject (verb : Cursor s) : Except Failure (Cursor s) := do
  let g := verb.node.row.grammar
  let [reference] := g.details.argumentSources | throw .missingField
  unless verb.node.children.isEmpty && g.category == .lex .VERB && !g.adjunction &&
      reference.role == .obj && !reference.target.isAnonymous do throw .wrongSource
  let target := (← query s reference.target).cursor
  unless target.id < verb.node.start && target.node.stop ≤ verb.node.first &&
      target.node.row.grammar.dependency == some .obj do throw .wrongSource
  let some owner := target.parent? | throw .wrongSource
  let prior ← owner.owningPredicateContent
  unless prior.predicate.id < verb.id && prior.object.any (·.id == target.id) do throw .wrongSource
  let selected ← target.nominalSelections
  unless !selected.isEmpty do throw .missingEvidence
  return target

/-- Overt source geometry remains separate. An explicit omitted argument
can only supply the otherwise absent actual role, never replace an overt
object or select an unrelated occurrence. -/
def Cursor.sourceObjectWith (predicate : Cursor s) (overt : Option (Cursor s)) :
    Except Failure (Option (Cursor s)) := do
  if predicate.node.row.grammar.details.argumentSources.isEmpty then return overt
  unless overt.isNone do throw .conflict
  return some (← predicate.referencedObject)

def PredicateContent.sourceObject (frame : PredicateContent s) : Except Failure (Option (Cursor s)) :=
  frame.predicate.sourceObjectWith frame.object

/-- An externally set deadline is anchored to an actual governing predicate
and the actual controlled clause it governs. This is structural source
geometry, not proof that an order occurred or a date was lawfully set. -/
structure SpecifiedDeadline (s : Selected db key) where
  private mk ::
  governor : Cursor s
  content : Cursor s
  marker : Cursor s

def Cursor.specifiedDeadline (marker : Cursor s) : Except Failure (SpecifiedDeadline s) := do
  let g := marker.node.row.grammar
  let some (.specifiedBy governorName) := g.details.deadlineSource | throw .wrongSource
  unless marker.node.children.isEmpty && g.category == .lex .ADV &&
      g.dependency == some .advmod && !g.adjunction do throw .wrongSource
  let governor := (← query s governorName).cursor
  unless governor.id < marker.id && governor.node.stop ≤ marker.node.first do throw .wrongSource
  let some owner := governor.parent? | throw .wrongSource
  let frame ← owner.owningPredicateContent
  unless frame.predicate.id == governor.id do throw .wrongSource
  let some children := owner.children | throw .invalidTree
  let [content] := children.filter (·.node.row.grammar.dependency == some .xcomp) | throw .conflict
  -- A deadline of the whole governed content must be attached directly
  -- to that content. A modifier inside one conjunct cannot bind its siblings.
  unless marker.parent?.any (·.id == content.id) do throw .wrongSource
  return ⟨governor,content,marker⟩

/-- A later expiry expression references the same actual earlier deadline,
not a nearby time phrase with similar spelling. -/
structure ExpiredDeadline (s : Selected db key) where
  private mk ::
  marker : Cursor s
  source : SpecifiedDeadline s

/-- Resolve the same earlier expiry source exactly once. An externally
specified order retains its strict adverbial shape; a verbal temporal
modifier may instead refer to an actual period phrase. The latter is
checked by the existing period reader, not treated as an order date. -/
def Cursor.expiryEndpoint (marker : Cursor s) : Except Failure (ExpiredDeadline s ⊕ Cursor s) := do
  let g := marker.node.row.grammar
  let some (.expiredFrom deadlineName) := g.details.deadlineSource | throw .wrongSource
  unless marker.node.children.isEmpty && [.lex .ADV,.lex .VERB].contains g.category &&
      g.dependency == some .advmod && !g.adjunction do throw .wrongSource
  let prior ← s.syntaxEndpoint deadlineName
  unless prior.id < marker.id && prior.node.stop ≤ marker.node.first do throw .wrongSource
  match prior.node.row.grammar.details.deadlineSource with
  | some (.specifiedBy _) =>
    unless g.category == .lex .ADV do throw .wrongSource
    let source ← prior.specifiedDeadline
    unless source.content.id < marker.id do throw .wrongSource
    return .inl ⟨marker,source⟩
  | none =>
    unless prior.node.row.grammar.category == .lex .ADP &&
      prior.node.row.grammar.adjunction &&
      prior.node.row.grammar.dependency == some .obl do throw .wrongSource
    return .inr prior
  | _ => throw .wrongSource

def Cursor.expiredDeadline (marker : Cursor s) : Except Failure (ExpiredDeadline s) := do
  let .inl source ← marker.expiryEndpoint | throw .wrongSource
  return source

/-- A bound target retains its source occurrence. In particular, two
objects governed by one verb need not have the same evidence. -/
structure BoundTarget (s : Selected db key) (Frame : Type := Predication s) where
  private mk ::
  frame : Frame
  member : Cursor s
  head : Cursor s
  modifiers : List (Cursor s)
  nominalAttachments : List (Cursor s)
  hasCollectiveNominalAttachment : Bool
  thematic : Option (Cursor s × Cursor s × ArgumentStructure.ThetaRole) := none

private def localConditions (attachments : List (Cursor s)) : List (Cursor s) :=
  attachments.filter fun part =>
    let row := part.node.row
    row.grammar.adjunction && (row.input.isSome || row.group.isSome)

/-- The same target binding is available with or without a grammatical
subject. No subject is manufactured in the latter case. -/
class TargetFrame (s : Selected db key) (Frame : Type) where
  predicate : Frame → Cursor s
  subject : Frame → Option (Cursor s)
  object : Frame → Option (Cursor s)
  distributed : Frame → List (Cursor s)

instance : TargetFrame s (Predication s) where
  predicate := Predication.predicate
  subject := fun frame => some frame.subject
  object := fun frame => some frame.object
  distributed := Predication.distributed

instance : TargetFrame s (OpenComplement s) where
  predicate := OpenComplement.predicate
  subject := OpenComplement.subject
  object := fun frame => some frame.object
  distributed := OpenComplement.distributed

instance : TargetFrame s (PredicateContent s) where
  predicate := PredicateContent.predicate
  subject := PredicateContent.subject
  object := PredicateContent.object
  distributed := PredicateContent.distributed

/-- Distribute only explicitly marked modifiers. A shared qualification
belongs to the enclosing group unless the author marked distribution. -/
private def bindTargetObject {Frame : Type} [TargetFrame s Frame] (frame : Frame)
    (object : Cursor s) (thematic : Option (Cursor s × Cursor s × ArgumentStructure.ThetaRole))
    (choice : Option Lean.Name := none) : Except Failure (List (BoundTarget s Frame)) := do
  let distributed := (TargetFrame.distributed (s := s) frame).filter (fun scope =>
    !thematic.any (fun (attachment,_,_) => attachment.id == scope.id))
  let members ← object.nominalSelectionsFor choice
  return members.map fun selected =>
    ⟨frame,selected.member,selected.head,
      distributed ++ selected.shared ++ localConditions selected.dependents,
      selected.shared ++ selected.dependents,selected.collective,thematic⟩

private def bindTargets {Frame : Type} [TargetFrame s Frame] (frame : Frame)
    (choice : Option Lean.Name := none) : Except Failure (List (BoundTarget s Frame)) := do
  let some object := TargetFrame.object (s := s) frame | throw .missingField
  bindTargetObject frame object none choice

def Predication.targets (frame : Predication s) : Except Failure (List (BoundTarget s)) :=
  bindTargets frame

def PredicateContent.targets (frame : PredicateContent s) : Except Failure (List (BoundTarget s (PredicateContent s))) := do
  let some object ← frame.sourceObject | throw .missingField
  bindTargetObject frame object none

/-- Controlled purposes and instruments keep their own object and source scope. -/
def OpenComplement.targets (frame : OpenComplement s) : Except Failure (List (BoundTarget s (OpenComplement s))) :=
  bindTargets frame none

def Predication.targetsFor (frame : Predication s) (choice : Option Lean.Name) :
    Except Failure (List (BoundTarget s)) := bindTargets frame choice

def PredicateContent.targetsFor (frame : PredicateContent s) (choice : Option Lean.Name) :
    Except Failure (List (BoundTarget s (PredicateContent s))) := do
  let some object ← frame.sourceObject | throw .missingField
  bindTargetObject frame object none choice

/-- Select a participant introduced by an actual overt thematic marker.
It remains a thematic target; it is never relabeled as a direct object. -/
def PredicateContent.thematicTargets (frame : PredicateContent s)
    (role : ArgumentStructure.ThetaRole) : Except Failure (List (BoundTarget s (PredicateContent s))) := do
  let candidates := frame.obliques.filterMap fun scope => do
    let (marker,body) ← scope.adposition .obl
    guard (marker.binding.bind (·.meaning) == some (.participantRole role))
    return (scope,marker,body)
  let [(scope,marker,body)] := candidates | throw (if candidates.isEmpty then .missingField else .conflict)
  bindTargetObject frame body (some (scope,marker,role))

/-- A coordinated subject is not its first member. This projection
retains real occurrences, without assigning thematic agency. -/
def Predication.subjectMembers (frame : Predication s) : Except Failure (List (Cursor s)) := do
  if let some group := frame.subject.universalGroup.orElse (fun _ => frame.subject.projectedGroup) then
    unless group.modifiers.isEmpty do throw .missingEvidence
    return group.members
  return [frame.subject]

/-- A selected embedded lexical predicate, including an intransitive or
subjectless one. The caller must validate the attachment boundary. -/
structure EmbeddedPredication (s : Selected db key) where
  private mk ::
  clause : Cursor s
  predicate : Cursor s
  subject : Option (Cursor s)
  object : Option (Cursor s)
  modifiers : List (Cursor s)
  obliques : List (Cursor s)
  -- Retain the existing predicatePath role result, rather than
  -- rewalking the embedded source for a typed lexical projection.
  roleNodes : List (Cursor s) := []

def EmbeddedPredication.linguisticModals (frame : EmbeddedPredication s) :
    Except Failure (List (LinguisticModalSource s)) :=
  linguisticModalsFrom frame.roleNodes

private def embeddedAt (clause verb : Cursor s) : Except Failure (EmbeddedPredication s)  := do
    let p ← predicatePath verb (some clause) true
    unless p.modal.isNone && p.controller.isNone do throw .wrongSource
    return ⟨clause,verb,p.subject,p.object,p.distributed,p.obliques,p.roleNodes⟩

/-- Follow the actual predicate spine. Nested explicit coordinated heads
are expanded through their own layout, never by searching arbitrary
same-category descendants. Every returned leaf stays in its real local
clause, so predicatePath can bind the corresponding arguments. -/
private def Cursor.governingLeaves (projection : Cursor s) (fuel : Nat)
    (selected : Option Nat := none) : Except Failure (List (Cursor s)) := do
  match fuel with
  | 0 => throw .invalidTree
  | n+1 =>
    if projection.node.children.isEmpty then
      unless projection.predicativeLeaf && selected.all (· == projection.id) do throw .wrongSource
      return [projection]
    if let some group := projection.projectedGroup then
      unless group.modifiers.isEmpty do throw .missingEvidence
      match selected with
      | none =>
        let rows ← group.members.mapM (fun member => member.governingLeaves n none)
        return rows.flatten
      | some actual =>
        let [member] := group.members.filter (fun member =>
          member.node.start ≤ actual && actual ≤ member.id) | throw .wrongSource
        return ← member.governingLeaves n selected
    let some children := projection.children | throw .invalidTree
    let [head] := children.filter Cursor.governingPredicateProjection | throw .conflict
    head.governingLeaves n selected
termination_by structural fuel

-- Local evidence rules for the original selected governing-leaf walk.
-- These expose its successful branches without a second traversal or
-- admitting a same-name leaf from another source occurrence.
theorem Cursor.governingLeaves_terminal (leaf : Cursor s) (fuel : Nat)
    (terminal : leaf.node.children = []) (predicate : leaf.predicativeLeaf = true) :
    leaf.governingLeaves (fuel+1) (some leaf.id) = .ok [leaf] := by
  simp [Cursor.governingLeaves,terminal,predicate] <;> rfl

theorem Cursor.governingLeaves_selectedGroup (projection member leaf : Cursor s)
    (fuel : Nat) (group : Group s)
    (nonterminal : projection.node.children ≠ [])
    (found : projection.projectedGroup = some group)
    (unqualified : group.modifiers = [])
    (chosen : group.members.filter (fun member =>
      member.node.start ≤ leaf.id && leaf.id ≤ member.id) = [member])
    (next : member.governingLeaves fuel (some leaf.id) = .ok [leaf]) :
    projection.governingLeaves (fuel+1) (some leaf.id) = .ok [leaf] := by
  simp [Cursor.governingLeaves,nonterminal,found,unqualified,chosen,next] <;> rfl

theorem Cursor.governingLeaves_selectedHead (projection head leaf : Cursor s)
    (fuel : Nat) (parts : List (Cursor s))
    (nonterminal : projection.node.children ≠ [])
    (noGroup : projection.projectedGroup = none)
    (children : projection.children = some parts)
    (chosen : parts.filter Cursor.governingPredicateProjection = [head])
    (next : head.governingLeaves fuel (some leaf.id) = .ok [leaf]) :
    projection.governingLeaves (fuel+1) (some leaf.id) = .ok [leaf] := by
  simp [Cursor.governingLeaves,nonterminal,noGroup,children,chosen,next] <;> rfl

/-- The original governing-head filter for an actual adverb, verbal
head and direct nominal object. The head's own recursive leaf proof
must still come from the same source occurrence. -/
theorem Cursor.governingLeaves_adverbObject (projection marker head object leaf : Cursor s)
    (fuel : Nat) (nonterminal : projection.node.children ≠ [])
    (noGroup : projection.projectedGroup = none)
    (children : projection.children = some [marker,head,object])
    (markerCategory : marker.node.row.grammar.category = .lex .ADV)
    (headCategory : head.node.row.grammar.category = .lex .VERB)
    (headDependency : head.node.row.grammar.dependency = none)
    (headAdjunction : head.node.row.grammar.adjunction = false)
    (objectCategory : object.node.row.grammar.category = .lex .NOUN)
    (next : head.governingLeaves fuel (some leaf.id) = .ok [leaf]) :
    projection.governingLeaves (fuel+1) (some leaf.id) = .ok [leaf] := by
  have chosen : [marker,head,object].filter Cursor.governingPredicateProjection = [head] := by
    simp [Cursor.governingPredicateProjection,markerCategory,headCategory,headDependency,
      headAdjunction,objectCategory]
  exact projection.governingLeaves_selectedHead head leaf fuel [marker,head,object]
    nonterminal noGroup children chosen next

/-- A direct embedded clause has one governing predicate projection.
Independent subordinate clauses never donate their predicates. -/
private def embeddedMembers (clause : Cursor s) : Except Failure (List (Cursor s)) := do
  let some parts := clause.children | throw .invalidTree
  let hosts := parts.filter Cursor.governingPredicateProjection
  -- The actual whole-complement deadline has already been read as its
  -- own source scope; it is not a member of the coordinated predicate
  -- roster. Do not drop a local or unvalidated adverbial.
  let mut deadlines := []
  for part in parts do
    if let some (.specifiedBy _) := part.node.row.grammar.details.deadlineSource then
      let deadline ← part.specifiedDeadline
      unless deadline.content.id == clause.id do throw .wrongSource
      deadlines := deadlines ++ [part.id]
  unless deadlines.length ≤ 1 do throw .conflict
  let real := parts.filter fun part =>
    !deadlines.contains part.id && part.node.row.grammar.dependency != some .nsubj &&
    !(part.node.row.grammar.dependency == some .mark &&
      part.node.children.isEmpty && !part.node.row.grammar.adjunction &&
      [.lex .PART,.lex .SCONJ].contains part.node.row.grammar.category &&
      ((part.node.row.value.getD []).all fun value =>
        value.meaning.any SourceAtomicMeaning.isEventTimeRelation))
  let selected ← match hosts with
    | [host] => pure [host]
    | _ => do
      let some layout := Cursor.directLayout real Cursor.governingPredicateProjection | throw .wrongSource
      unless layout.shared.isEmpty do throw .wrongSource
      layout.members.mapM fun i => do
        let some member := real[i]? | throw .invalidTree
        return member
  return (← selected.mapM fun host => host.governingLeaves (host.id-host.node.start+1)).flatten


/-- A source figure and the actual scene predication in whose context
it is described. The nominal remains an independent figure; the ground
clause owns its own participant(s). No time, coordinate, legal modality,
or external event observation is generated. -/
structure ClausalNominalContext (s : Selected db key) where
  private mk ::
  figure : Cursor s
  attachment : Cursor s
  marker : Cursor s
  suffix : Cursor s
  ground : EmbeddedPredication s

def Cursor.clausalNominalContext (marker : Cursor s) :
    Except Failure (ClausalNominalContext s) := do
  let some attachment := marker.parent? | throw .wrongSource
  let some host := attachment.parent? | throw .wrongSource
  let some hostChildren := host.children | throw .invalidTree
  let some parts := attachment.children | throw .invalidTree
  let some clause := parts.head? | throw .missingField
  let some clauseChildren := clause.children | throw .invalidTree
  let category := fun (c : Cursor s) => some c.node.row.grammar.category
  let dep := fun (c : Cursor s) => c.node.row.grammar.dependency
  let unmarked := fun (c : Cursor s) => c.node.row.grammar.dependency.isNone &&
    !c.node.row.grammar.adjunction
  let adjunct := fun (c : Cursor s) => c.node.row.grammar.adjunction
  let terminal := fun (c : Cursor s) => c.node.children.isEmpty
  let some layout := ClausalNominalLayout.fromChildren? category dep unmarked adjunct terminal
    (fun (a b : Cursor s) => a.id == b.id) host attachment hostChildren parts clauseChildren
    | throw .wrongSource
  unless layout.postposition.id == marker.id && layout.suffix.node.row.value.isNone &&
      layout.suffix.node.row.grammar.references.isEmpty do throw .wrongSource
  let [payload] ← marker.semanticPayloads | throw .conflict
  unless payload.identity.isNone && payload.referent.isNone &&
      payload.meaning == some (.predicativeContent .underEventContext) do throw .wrongSource
  let [predicate] ← embeddedMembers layout.clause | throw .conflict
  let frame ← embeddedAt layout.clause predicate
  unless frame.subject.map Cursor.id == some layout.subject.id &&
      layout.predicate.node.start ≤ predicate.id && predicate.id ≤ layout.predicate.id do
    throw .wrongSource
  return ⟨layout.figure,attachment,marker,layout.suffix,frame⟩

/-- A source-bound lexical relation to a reference situation/temporal
phrase. These are event-time constraints, not values of the legal edition
clock or externally verified observations. The marked host can be shared. -/
structure EventTimeRelation (s : Selected db key) where
  governingScope : Cursor s
  reference : Cursor s
  marker : Cursor s
  relation : Tense.Connective.Relation
  referencePredicates : List (EmbeddedPredication s) := []
  /-- The reference expression may instead be an explicit discourse
  anaphor. Preserve the entire authenticated preceding sentence, without
  selecting one event, an absolute time, or a claim of continuous conduct. -/
  preceding : Option (Σ priorKey : ProvisionId, Selected db priorKey) := none

/-- Read one actual temporal pro-form attached to the specified source
clause. Both predicate and copular readers share the same source validation. -/
private def Cursor.temporalProform (oblique scope : Cursor s) :
    Except Failure (Option (EventTimeRelation s)) := do
  let meanings ← Cursor.roleMeaningsIn [oblique] .obl (fun meaning =>
    meaning.isEventTimeRelation || meaning == .referentConstraint .precedingSentence ||
      meaning == .referentConstraint .discoursePerspective)
  if meanings.isEmpty then return none
  unless oblique.node.children.isEmpty && !oblique.node.row.grammar.adjunction &&
      oblique.node.row.grammar.category == .lex .NOUN &&
      oblique.node.row.grammar.dependency == some .obl &&
      meanings.all (fun (marker,_) => marker.id == oblique.id) &&
      oblique.parent?.any (·.id == scope.id) &&
      scope.node.row.grammar.category == .S do throw .wrongSource
  let values ← oblique.semanticPayloads
  unless values.length == 2 && values.all (fun value =>
      value.identity.isNone && value.referent.isNone) do throw .wrongSource
  let some children := scope.children | throw .invalidTree
  let some first := children.find? (fun child => child.node.row.grammar.category != .lex .PUNCT)
    | throw .wrongSource
  unless first.id == oblique.id do throw .wrongSource
  if values.countP (fun value => value.meaning == some (.referentConstraint .precedingSentence)) == 1 then
    unless scope.parent?.isNone &&
        values.countP (fun value => value.meaning == some (.eventTimeRelation .since)) == 1 do
      throw .wrongSource
    let prior ← s.precedingSentence
    return some ⟨scope,oblique,oblique,.since,[],some prior⟩
  unless values.countP (fun value => value.meaning == some (.referentConstraint .discoursePerspective)) == 1 do
    throw .wrongSource
  let [relation] := values.filterMap (fun value => match value.meaning with
    | some (.eventTimeRelation relation) => some relation
    | _ => none) | throw .wrongSource
  unless relation == .before || relation == .after do throw .wrongSource
  -- The actual marker carries the unresolved perspective anchor. No source
  -- edition date, preceding event or timestamp is supplied by this reading.
  return some ⟨scope,oblique,oblique,relation,[],none⟩

/-- The matrix copular source may have a temporal pro-form restricting the
whole proposition, including a clausal complement. This does not add a
temporal modifier to the complement's independent inner predicates. -/
def CopularContent.relativeEventTimes (frame : CopularContent s) :
    Except Failure (List (EventTimeRelation s)) := do
  let scopes ← (frame.layout.modifiers.filter
    (·.node.row.grammar.dependency == some .obl)).mapM
    (fun marker => marker.temporalProform frame.clause)
  return scopes.filterMap id

/-- The actual predicate's existing oblique and embedded-clause paths supply
relative temporal markers, so an unrelated sibling never donates a time.
No dates or total ordering are constructed from the lexical relation. -/
def PredicateContent.relativeEventTimes (frame : PredicateContent s) :
    Except Failure (List (EventTimeRelation s)) := do
  let mut results := []
  for oblique in frame.obliques do
    let some owner := oblique.parent? | throw .wrongSource
    if let some temporal ← oblique.temporalProform owner then
      unless frame.predicate.node.start ≥ owner.node.start && frame.predicate.id < owner.id do
        throw .wrongSource
      results := results ++ [temporal]
      continue
    let direct ← Cursor.roleMeaningsIn (oblique.children.getD []) .case SourceAtomicMeaning.isEventTimeRelation
    unless direct.isEmpty do
      let [(marker,binding)] := direct | throw .conflict
      let (_,dependents) ← oblique.nominalWithDependents (· == .case)
      unless dependents.any (·.id == marker.id) do throw .wrongSource
      let some scope := oblique.parent? | throw .wrongSource
      let some (.eventTimeRelation relation) := binding.meaning | throw .wrongSource
      results := results ++ [⟨scope,oblique,marker,relation,[],none⟩]
  for clause in frame.roleNodes do
    let g := clause.node.row.grammar
    if g.adjunction && g.dependency == some .advcl then
      let direct ← Cursor.roleMeaningsIn (clause.children.getD []) .mark SourceAtomicMeaning.isEventTimeRelation
      unless direct.isEmpty do
        let [(marker,binding)] := direct | throw .conflict
        let some scope := clause.parent? | throw .wrongSource
        let some (.eventTimeRelation relation) := binding.meaning | throw .wrongSource
        let references ← (← embeddedMembers clause).mapM (embeddedAt clause)
        unless !references.isEmpty do throw .missingField
        results := results ++ [⟨scope,clause,marker,relation,references,none⟩]
  return results

/-- A positive source reference joins actual nominal occurrences. Equal
object identities do not equate different source members. -/
structure PositiveReferent (s : Selected db key) where
  private mk ::
  reference : Cursor s
  antecedent : Cursor s
  nominal : List (NominalSelection s)
  members : List (Cursor s × CnLaw.Objects.ObjectRef)

private def Cursor.enclosingFiniteClause (c : Cursor s) : Except Failure (Cursor s) := do
  let mut current := c
  for _ in [c.id:s.record.tree.index.nodes.size] do
    if current.node.row.grammar.category == .S then return current
    let some parent := current.parent? | throw .wrongSource
    current := parent
  throw .invalidTree

private def Cursor.withinReferentScope (antecedent reference : Cursor s) :
    Except Failure Bool := do
  let owner ← antecedent.enclosingFiniteClause
  let mut host ← reference.enclosingFiniteClause
  unless owner.node.start ≤ host.node.start && host.id ≤ owner.id do return false
  for _ in [host.id:owner.id+1] do
    if host.id == owner.id then return true
    if host.node.row.grammar.category == .S &&
        ![some UD.DepRel.acl,some .advcl,some .ccomp,some .xcomp,some .csubj].contains
          host.node.row.grammar.dependency then return false
    let some parent := host.parent? | throw .invalidTree
    host := parent
  return false

private def Cursor.sameDependencyAntecedent [DecidableEq E] (reference : Cursor s)
    (role : UD.DepRel) : Except Failure (Cursor s) := do
  let clause ← reference.enclosingFiniteClause
  let frames ← (← embeddedMembers clause).mapM (fun leaf => leaf.predicateContentFor none)
  let refers := fun (argument : Cursor s) => argument.node.start ≤ reference.id && reference.id ≤ argument.id
  let actual := frames.filter (fun p =>
    (p.subject.toList ++ p.object.toList ++ p.obliques).any refers)
  unless !actual.isEmpty do throw .missingField
  let targets ← actual.mapM fun p => do
    match role with
    | .nsubj => match p.subject with
      | some node => pure node
      | none => throw .missingField
    | .obj => match p.object with
      | some node => pure node
      | none => throw .missingField
    | .obl => do
      let [one] := p.obliques | throw .conflict
      if one.node.row.grammar.category == .lex .ADP then
        let some (_,body) := one.adposition .obl | throw .wrongSource
        pure body
      else pure one
    | _ => throw .wrongSource
  let [target] := (targets.map (·.id)).eraseDups | throw .conflict
  let some result := Cursor.at? s target | throw .invalidTree
  unless (← result.enclosingFiniteClause).id == clause.id do throw .wrongSource
  return result

/-- Exact source or actual grammatical argument, using the same selected
endpoint and nominal readers as attachments and predicate observations.
A later occurrence, an unrelated clause, an ambiguous endpoint, and a
pronoun with a competing identity do not supply a positive antecedent. -/
def Cursor.positiveReferent [DecidableEq E] (reference : Cursor s) :
    Except Failure (PositiveReferent s) := do
  unless reference.node.children.isEmpty &&
      reference.node.row.grammar.category == .lex .PRON do throw .wrongSource
  let values ← reference.semanticPayloads
  unless values.all (fun v => v.identity.isNone && v.referent.isNone) do throw .wrongSource
  let constraint ← reference.semanticMeaning fun meaning => match meaning with
    | .referentConstraint value => some value
    | _ => none
  let antecedent ← match constraint with
    | .sameFromDependency role => reference.sameDependencyAntecedent role
    | .sameFromSource target => s.syntaxEndpoint target
    | .distinctFromDependency _ | .complementFromSource _ | .currentInstrument | .precedingSentence | .discoursePerspective => throw .wrongSource
  unless antecedent.id < reference.node.start &&
      antecedent.node.stop ≤ reference.node.first &&
      [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains
        antecedent.node.row.grammar.category &&
      (← antecedent.withinReferentScope reference) do throw .wrongSource
  let nominal ← antecedent.nominalSelections
  unless !nominal.isEmpty do throw .missingEvidence
  let members ← nominal.mapM fun member => do
    let reference ← member.head.antecedentReference
    if reference == .unidentified then throw .missingEvidence
    return (member.head,reference)
  unless (members.map (·.1.id)).Nodup do throw .conflict
  return ⟨reference,antecedent,nominal,members⟩

/-- Keep each observation's source occurrence independent; same semantic
identity is not one observation and no group quantifier is inferred. -/
def PositiveReferent.observe (r : PositiveReferent s)
    (evidence : Cursor s → CnLaw.Objects.ObjectRef → FactStatus) :
    List (Cursor s × FactStatus) :=
  r.members.map fun (member,value) => (member,evidence member value)

/-- A genuinely nominalized verbal projection has no independently declared
grammatical actor. Its inner lexical action is not the surrounding nominal or
matrix action. Reuse the same embedded reader as relative and other clauses. -/
def Cursor.nominalizedPredications (clause : Cursor s) :
    Except Failure (List (EmbeddedPredication s)) := do
  let g := clause.node.row.grammar
  unless g.category == .lex .VERB && g.dependency.isNone && !g.adjunction do throw .wrongSource
  let some parent := clause.parent? | throw .wrongSource
  let pg := parent.node.row.grammar
  unless pg.category == .lex .NOUN && !pg.adjunction do throw .wrongSource
  let some [actual] := parent.children | throw .wrongSource
  unless actual.id == clause.id do throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- A grammatical infinitival marker belongs to the actual adverbial
clause. It is neither its actor nor an independently observed operand. -/
def Cursor.markedVerbalModifier (clause : Cursor s) :
    Except Failure (List (EmbeddedPredication s)) := do
  let g := clause.node.row.grammar
  unless g.adjunction && g.dependency == some .advcl &&
      [.S,.lex .VERB].contains g.category do throw .wrongSource
  let some marker := clause.role .mark | throw .wrongSource
  unless marker.node.children.isEmpty && !marker.node.row.grammar.adjunction &&
      [.lex .PART,.lex .SCONJ].contains marker.node.row.grammar.category &&
      marker.node.row.value.isNone do throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- Select the actual immediate clausal argument of the specified matrix
predicate, using the same embedded projection for either complement role.
The inner lexical predicate is not the whole clause's identity. -/
def Cursor.embeddedComplement (verb : Cursor s) (role : UD.DepRel) :
    Except Failure (List (EmbeddedPredication s)) := do
  unless role == .ccomp || role == .xcomp do throw .wrongSource
  let some parent := verb.parent? | throw .wrongSource
  let some clause := parent.role role | throw .missingField
  let g := clause.node.row.grammar
  unless !g.adjunction && [PhraseStructure.Cat.S,.lex .VERB].contains g.category do throw .wrongSource
  unless verb.node.children.isEmpty && verb.node.row.grammar.category == .lex .VERB do throw .wrongSource
  let some children := parent.children | throw .invalidTree
  unless (children.filter (fun c => c.node.row.grammar.category == .lex .VERB &&
      c.node.row.grammar.dependency.isNone && !c.node.row.grammar.adjunction)).any (·.id == verb.id) do
    throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

def EmbeddedPredication.sourceObject (frame : EmbeddedPredication s) :
    Except Failure (Option (Cursor s)) :=
  frame.predicate.sourceObjectWith frame.object

/-- Audit the actual omitted argument in its own predicate scope. An
ordinary direct verbal complement must be resolved through the existing
matrix/embedded reader rather than borrowing the matrix's roles. Only an
actual immediate ccomp/xcomp along the governing spine selects this route;
a failed matrix predicate is not a license to try another scope. -/
def Cursor.auditArgumentSource (verb : Cursor s) : Except Failure Unit := do
  let mut current := verb
  for _ in [verb.id:s.record.tree.index.nodes.size] do
    let g := current.node.row.grammar
    if let some role := g.dependency then
      if [UD.DepRel.ccomp,.xcomp].contains role then
        let some matrix := current.parent? | throw .invalidTree
        if !g.adjunction && matrix.node.row.grammar.category == .lex .VERB &&
            !matrix.node.row.grammar.adjunction then
          let governor ← matrix.owningPredicateContent
          let members ← governor.predicate.embeddedComplement role
          let [actual] := members.filter (·.predicate.id == verb.id) | throw .wrongSource
          unless actual.clause.id == current.id do throw .wrongSource
          discard <| actual.sourceObject
          return ()
        break
    unless current.governingPredicateProjection do break
    let some parent := current.parent? | break
    current := parent
  discard <| (← verb.predicateContentFor none).sourceObject

/-- An explicitly marked clausal purpose belongs to its matrix action(s).
The issuer and the embedded provider must never substitute for each other. -/
structure PurposeFrame (s : Selected db key) where
  private mk ::
  clause : Cursor s
  issuer : Cursor s
  governors : List (Cursor s)
  governingModality : Option (Cursor s)
  content : EmbeddedPredication s

/-- Reuse the actual predicate path on both sides of the ccomp boundary.
A shared complement is scoped to the selected verbal group, not another
matrix conjunct or an arbitrary embedded descendant. -/
def Cursor.purposeFrame (clause : Cursor s) : Except Failure (PurposeFrame s) := do
  let g := clause.node.row.grammar
  unless g.category == .S && g.dependency == some .ccomp && !g.adjunction do throw .wrongSource
  let some matrix := clause.parent? | throw .invalidTree
  let m := matrix.node.row.grammar
  unless m.category == .lex .VERB && !m.adjunction &&
      [none,some UD.DepRel.conj].contains m.dependency do throw .wrongSource
  let some [host,body] := matrix.children | throw .wrongSource
  unless body.id == clause.id && host.node.row.grammar.category == .lex .VERB &&
      host.node.row.grammar.dependency.isNone && !host.node.row.grammar.adjunction do throw .wrongSource
  let governors ← if let some group := host.projectedGroup then do
      unless group.modifiers.isEmpty && group.members.all (·.node.children.isEmpty) do
        throw .wrongSource
      pure group.members
    else if host.node.children.isEmpty then pure [host] else throw .wrongSource
  let sources ← governors.mapM fun verb => do
    let path ← predicatePath verb
    unless path.controller.isNone && path.object.isNone && path.distributed.isEmpty do
      throw .wrongSource
    let some issuer := path.subject | throw .missingEvidence
    return (issuer,path.modal)
  let some (issuer,governingModality) := sources.head? | throw .missingField
  unless sources.all (fun (actor,modal) => actor.id == issuer.id &&
      modal.map (·.id) == governingModality.map (·.id)) do throw .conflict
  -- Exactly one explicit purpose. A compatible matrix duty stays visible
  -- but cannot manufacture a purpose on an otherwise unmarked complement.
  let clausePurpose := clause.modality == some .purpose
  let matrixPurpose := governingModality.any (·.modality == some .purpose)
  unless clausePurpose != matrixPurpose do throw .wrongSource
  if clausePurpose then
    unless governingModality.all (fun m => m.modality == some .duty) do throw .wrongSource
  else unless clause.modality.isNone do throw .wrongSource
  let [verb] ← embeddedMembers clause | throw .conflict
  let content ← embeddedAt clause verb
  unless content.subject.isSome do throw .missingEvidence
  return ⟨clause,issuer,governors,governingModality,content⟩

/-- A direct verbal or sentential clausal complement has its own event.
A missing embedded actor stays missing. -/
def Cursor.clausalComplement (verb : Cursor s) : Except Failure (List (EmbeddedPredication s)) :=
  verb.embeddedComplement .ccomp

/-- An existential assertion has an actual clausal argument. The
embedded subject is the quantified source, not an observed person or a
matrix actor. A local legal force, if explicitly present, remains a
separate source occurrence. -/
structure ExistentialComplement (s : Selected db key) where
  private mk ::
  marker : Cursor s
  scope : Cursor s
  content : List (EmbeddedPredication s)
  modality : Option (Cursor s)

/-- Reuse the actual clausal complement projection. Only a lexical
existential operator with its own direct clausal argument qualifies;
mere possession, normative ascription, universal quantification and
a subjectless or competing clause cannot supply an existential witness. -/
def Cursor.existentialComplement (marker : Cursor s) : Except Failure (ExistentialComplement s) := do
  let g := marker.node.row.grammar
  unless marker.node.children.isEmpty && g.category == .lex .VERB &&
    g.dependency.isNone && !g.adjunction && !marker.annotatedModal do throw .wrongSource
  let values ← marker.semanticPayloads
  let [CnLaw.LegalModel.ScopeQuantifier.existential] := values.filterMap (fun value => match value.meaning with
    | some (.quantifier q) => some q
    | _ => none) | throw .wrongSource
  unless values.length == 1 do throw .conflict
  let some scope := marker.parent? | throw .wrongSource
  unless scope.node.row.grammar.category == .lex .VERB do throw .wrongSource
  let some children := scope.children | throw .invalidTree
  unless (children.filter Cursor.governingPredicateProjection).map (·.id) == [marker.id] &&
    !(children.any (·.node.row.grammar.dependency == some .obj)) do throw .wrongSource
  let content ← marker.clausalComplement
  unless !content.isEmpty && content.all (·.subject.isSome) do throw .missingEvidence
  let localModals := (if scope.annotatedModal then [scope] else []) ++
    children.filter Cursor.localAuxiliaryModal
  let modality ← match localModals with
    | [] => pure none
    | [modal] => pure (some modal)
    | _ => throw .conflict
  return ⟨marker,scope,content,modality⟩

/-- An explicitly typed oblique recipient is a separate source premise,
not the direct object and not an upper or sibling predicate's argument. -/
structure RecipientFrame (s : Selected db key) where
  private mk ::
  frame : Predication s
  scope : Cursor s
  recipients : Cursor s

def Cursor.recipientFrame (verb : Cursor s) : Except Failure (RecipientFrame s) := do
  let path ← predicatePath verb none true
  let some subject := path.subject | throw .missingEvidence
  let some target := path.object | throw .missingField
  unless path.controller.isNone do throw .wrongSource
  let [scope] := path.obliques | throw .missingField
  let some (prep,body) := scope.adposition .obl | throw .wrongSource
  unless prep.binding.bind (·.meaning) == some (.participantRole .recipient) do throw .wrongSource
  return ⟨⟨verb,subject,target,path.modal,path.distributed.filter (·.id != scope.id)⟩,scope,body⟩

/-- Select actual instrumental open complements of one governing clause.
Other adjuncts (including temporal complements) are not instruments.
An explicit different actor cannot borrow the host's subject. -/
def Predication.instrumentalComplements (frame : Predication s) :
    Except Failure (List (OpenComplement s)) := do
  let some clause := frame.subject.parent? | throw .invalidTree
  let some parts := clause.children | throw .invalidTree
  unless clause.node.row.grammar.category == .S do throw .wrongSource
  let governors := parts.filter fun part =>
    let g := part.node.row.grammar
    g.category == .lex .VERB && !g.adjunction &&
      [none,some UD.DepRel.conj].contains g.dependency
  let [governor] := governors | throw .missingEvidence
  unless governor.node.start ≤ frame.predicate.id && frame.predicate.id ≤ governor.id do throw .wrongSource
  let mut methods := []
  for scope in parts do
    let g := scope.node.row.grammar
    if !(g.adjunction && g.dependency == some .advcl && g.category == .lex .ADP) then continue
    let some (marker,body) := scope.adposition .xcomp | throw .wrongSource
    if marker.binding.bind (·.meaning) != some (.participantRole .instrument) then continue
    for verb in ← embeddedMembers body do
      let method ← verb.openComplement
      unless method.preposition.id == marker.id && method.complement.id == body.id &&
          method.subject.any (·.id == frame.subject.id) do throw .wrongSource
      methods := methods ++ [method]
  return methods

def Cursor.relativePredications (clause : Cursor s) : Except Failure (List (EmbeddedPredication s)) := do
  let g := clause.node.row.grammar
  -- An explicitly verbal lexical relative is itself the selected predicate.
  -- A missing expressed participant is not the host's participant.
  if g.dependency == some .acl && g.category == .lex .VERB && clause.node.children.isEmpty then
    return [⟨clause,clause,none,none,[],[],[]⟩]
  if clause.predicativeAdjectiveModifier then
    let some parts := clause.children | throw .invalidTree
    let [head] := parts.filter Cursor.governingPredicateProjection | throw .conflict
    unless head.predicativeLeaf do throw .wrongSource
    unless parts.all (fun part => part.id == head.id ||
        (part.node.row.grammar.dependency == some .obl &&
          (if part.node.row.grammar.adjunction then (part.adposition .obl).isSome
           else [.lex .NOUN,.lex .PROPN,.lex .PRON,.lex .NUM].contains part.node.row.grammar.category)) ||
        part.node.row.grammar.dependency == some .obj ||
        part.node.row.grammar.dependency == some .advmod) do throw .wrongSource
    let [frame] ← (← embeddedMembers clause).mapM (embeddedAt clause) | throw .conflict
    unless frame.subject.isNone && (frame.object.isSome || !frame.obliques.isEmpty) do throw .missingEvidence
    return [frame]
  unless g.adjunction && g.dependency == some .acl &&
      [PhraseStructure.Cat.S,.lex .VERB].contains g.category do throw .wrongSource
  -- A genuine coordination of complete relative clauses keeps each
  -- independent subject, predicate and local arguments under its own member.
  if let some group := clause.coordination then
    if group.members.all (·.node.row.grammar.category == .S) then
      unless group.modifiers.isEmpty do throw .missingEvidence
      let rows ← group.members.mapM fun member => do
        (← embeddedMembers member).mapM (embeddedAt member)
      return rows.flatten
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- A marked conditional modifier has its own predication boundaries.
It does not inherit either the governing or the content clause's subject. -/
def Cursor.adverbialPredications (clause : Cursor s) : Except Failure (List (EmbeddedPredication s)) := do
  let g := clause.node.row.grammar
  unless g.adjunction &&
      ((g.dependency == some .advcl && [PhraseStructure.Cat.S,.lex .VERB].contains g.category) ||
       (g.dependency == some .advmod && g.category == .lex .VERB)) do throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- A typed before/until boundary and the exact embedded source situation.
This is structural temporal content, not a factual event, clock value, or
a finding that a legal power continues. -/
structure EventBoundary (s : Selected db key) where
  private mk ::
  scope : Cursor s
  marker : Cursor s
  delimiters : List (Cursor s)
  reference : Cursor s
  content : PredicativeNominalContent
  predicates : List (EmbeddedPredication s)

/-- These projections are taken only from the actual predicatePath role nodes.
A finite boundary is typed on the clause; a verbal adpositional boundary is
typed on its actual case marker and uses the existing adposition reader.
Neither a lexical spelling nor a neighboring predicate supplies an actor. -/
def PredicateContent.eventBoundaries (frame : PredicateContent s) :
    Except Failure (List (EventBoundary s)) := do
  let mut result : List (EventBoundary s) := []
  for scope in frame.roleNodes do
    let grammar := scope.node.row.grammar
    if grammar.adjunction && grammar.dependency == some .advcl &&
        [PhraseStructure.Cat.S,.lex .VERB].contains grammar.category then
      let values := (scope.node.row.value.getD []).filterMap fun value =>
        value.meaning.bind eventBoundaryMeaning
      if values.isEmpty then continue
      let content ← scope.semanticMeaning eventBoundaryMeaning
      let some parts := scope.children | throw .invalidTree
      let markers := parts.filter (·.node.row.grammar.dependency == some .mark)
      let timeMarkers ← Cursor.roleMeaningsIn parts .mark SourceAtomicMeaning.isEventTimeRelation
      unless !markers.isEmpty && markers.all (fun marker =>
        marker.node.children.isEmpty && !marker.node.row.grammar.adjunction &&
        [.lex .ADP,.lex .PART,.lex .SCONJ].contains marker.node.row.grammar.category) &&
        timeMarkers.isEmpty do
        throw .wrongSource
      let predicates ← scope.adverbialPredications
      unless !predicates.isEmpty do throw .missingField
      result := result ++ [⟨scope,scope,markers,scope,content,predicates⟩]
    else if grammar.adjunction && grammar.dependency == some .advmod &&
        grammar.category == .lex .ADP then
      let some parts := scope.children | throw .invalidTree
      let markers ← Cursor.roleMeaningsIn parts .case (fun value => (eventBoundaryMeaning value).isSome)
      if markers.isEmpty then continue
      let [(marker,_)] := markers | throw .conflict
      let content ← marker.semanticMeaning eventBoundaryMeaning
      let some (head,body) := scope.adposition .xcomp | throw .wrongSource
      unless marker.node.children.isEmpty && !marker.node.row.grammar.adjunction &&
        marker.node.row.grammar.category == .lex .ADP &&
        parts.map (·.id) == [head.id,body.id,marker.id] do throw .wrongSource
      let predicates ← if body.node.children.isEmpty then do
          unless body.predicativeLeaf do throw .wrongSource
          pure [⟨body,body,none,none,[],[],[]⟩]
        else (← embeddedMembers body).mapM (embeddedAt body)
      unless !predicates.isEmpty do throw .missingField
      result := result ++ [⟨scope,marker,[head,marker],body,content,predicates⟩]
  unless (result.map (·.scope.id)).Nodup do throw .conflict
  return result

/-- A marked condition is one use of the shared actual adverbial geometry. -/
def Cursor.conditionalPredications (clause : Cursor s) : Except Failure (List (EmbeddedPredication s)) := do
  unless clause.node.row.input.isSome || clause.node.row.group.isSome do throw .wrongSource
  if clause.node.row.grammar.adjunction then return ← clause.adverbialPredications
  -- A marked bare predicate inside an actual logical group is its own
  -- local operand, not the grammatical subject or object of its parent.
  let some parent := clause.parent? | throw .wrongSource
  unless parent.node.row.group.isSome && clause.governingPredicateProjection &&
      clause.node.row.grammar.category == .lex .VERB && !clause.node.children.isEmpty &&
      clause.node.row.input.isSome do throw .wrongSource
  let [leaf] ← clause.governingLeaves (clause.id-clause.node.start+1) | throw .conflict
  return [← embeddedAt clause leaf]

/-- An independently marked adjunct and its predicate are siblings in one
explicit logical source group. The ordinary embedded predicate path must
confirm that this exact adjunct belongs to the unique governing head. -/
def Cursor.adjunctConditionPredicate (scope : Cursor s) : Except Failure (EmbeddedPredication s) := do
  let g := scope.node.row.grammar
  unless scope.node.row.input.isSome && g.category == .lex .ADP &&
      g.adjunction && g.dependency == some .obl do throw .wrongSource
  let some owner := scope.parent? | throw .wrongSource
  unless owner.governingPredicateProjection && owner.node.row.group.isSome do throw .wrongSource
  let some parts := owner.children | throw .invalidTree
  let [branch] := parts.filter Cursor.governingPredicateProjection | throw .conflict
  let [leaf] ← branch.governingLeaves (branch.id-branch.node.start+1) | throw .conflict
  let frame ← embeddedAt owner leaf
  unless frame.obliques.any (·.id == scope.id) do throw .wrongSource
  return frame

/-- The actual conditional constituent and its governing clause body.
The optional grammatical holder is read separately by the caller. -/
structure ConditionalBody (s : Selected db key) where
  private mk ::
  body : Cursor s
  condition : Cursor s

def Cursor.conditionalBody (root : Cursor s) : Option (ConditionalBody s) := do
  guard (root.node.row.grammar.category == .S)
  let parts ← root.children
  let [body] := parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
    p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction) | none
  let children ← body.children
  let [condition] := children.filter (fun p => p.node.row.grammar.category == .S &&
    p.node.row.grammar.link == some .conditional) | none
  return ⟨body,condition⟩

/-- Assemble the original conditional-body read from checked child rosters.
Both filters must select exactly one member; arbitrary remaining children
are permitted, without assuming a fixed punctuation or clause layout. -/
theorem Cursor.conditionalBody_fromComponents (root body condition : Cursor s)
    (parts children : List (Cursor s))
    (category : root.node.row.grammar.category = .S)
    (rootParts : root.children = some parts)
    (bodyPart : parts.filter (fun p => p.node.row.grammar.category == .lex .VERB &&
      p.node.row.grammar.dependency.isNone && !p.node.row.grammar.adjunction) = [body])
    (bodyParts : body.children = some children)
    (conditionPart : children.filter (fun p => p.node.row.grammar.category == .S &&
      p.node.row.grammar.link == some .conditional) = [condition]) :
    ∃ scope, root.conditionalBody = some scope ∧ scope.body = body ∧ scope.condition = condition := by
  refine ⟨⟨body,condition⟩,?_,rfl,rfl⟩
  simp [Cursor.conditionalBody,category,rootParts,bodyPart,bodyParts,conditionPart,
    guard,bind,Option.bind] <;> rfl

/-- A conditional result uses the same actual predicate spine, including
independent local modalities in coordinated result predicates. The
condition may not donate a predicate or a quantity to a result. -/
structure ConditionalResult (s : Selected db key) where
  private mk ::
  scope : ConditionalBody s
  content : PredicateContent s

def Cursor.conditionalResult (root verb : Cursor s) : Except Failure (ConditionalResult s) := do
  let some scope := root.conditionalBody | throw .wrongSource
  let some parts := scope.body.children | throw .invalidTree
  let [result] := parts.filter (fun part => part.id != scope.condition.id &&
    part.governingPredicateProjection) | throw .conflict
  let [actual] ← result.governingLeaves (result.id-result.node.start+1) (some verb.id) | throw .wrongSource
  unless actual.id == verb.id do throw .wrongSource
  return ⟨scope,← verb.predicateContentFor none⟩

/-- Combine the already proven exact conditional body, selected leaf
and predicate content of the original readers. The full actual group
and conditional containment gates remain unchanged. -/
theorem Cursor.conditionalResult_fromComponents (root verb projection : Cursor s)
    (scope : ConditionalBody s) (parts : List (Cursor s)) (content : PredicateContent s)
    (conditional : root.conditionalBody = some scope)
    (bodyParts : scope.body.children = some parts)
    (selectedProjection : parts.filter (fun part => part.id != scope.condition.id &&
      part.governingPredicateProjection) = [projection])
    (selectedLeaf : projection.governingLeaves (projection.id-projection.node.start+1)
      (some verb.id) = .ok [verb])
    (predication : verb.predicateContentFor none = .ok content) :
    ∃ result, root.conditionalResult verb = .ok result ∧
      result.scope = scope ∧ result.content = content := by
  refine ⟨⟨scope,content⟩,?_,rfl,rfl⟩
  simp [Cursor.conditionalResult,conditional,bodyParts,selectedProjection,selectedLeaf,
    predication,bind,Except.bind] <;> rfl

/-- Proof of the common conditional-body layout with one punctuation
and one direct result projection. The original selected governing leaf
and full predicate content are independently required. -/
theorem Cursor.conditionalResult_fromBodyResult (root verb projection punctuation : Cursor s)
    (scope : ConditionalBody s) (content : PredicateContent s)
    (conditional : root.conditionalBody = some scope)
    (bodyParts : scope.body.children = some [scope.condition,punctuation,projection])
    (punctuationCategory : punctuation.node.row.grammar.category = .lex .PUNCT)
    (projectionCategory : projection.node.row.grammar.category = .lex .VERB)
    (projectionDependency : projection.node.row.grammar.dependency = none)
    (projectionAdjunction : projection.node.row.grammar.adjunction = false)
    (different : projection.id ≠ scope.condition.id)
    (selectedLeaf : projection.governingLeaves (projection.id-projection.node.start+1)
      (some verb.id) = .ok [verb])
    (predication : verb.predicateContentFor none = .ok content) :
    ∃ result, root.conditionalResult verb = .ok result ∧
      result.scope = scope ∧ result.content = content := by
  have selectedProjection : [scope.condition,punctuation,projection].filter (fun part =>
      part.id != scope.condition.id && part.governingPredicateProjection) = [projection] := by
    simp [Cursor.governingPredicateProjection,punctuationCategory,projectionCategory,
      projectionDependency,projectionAdjunction,different]
  exact root.conditionalResult_fromComponents verb projection scope [scope.condition,punctuation,projection]
    content conditional bodyParts selectedProjection selectedLeaf predication

/-- Read one actual direct verbal constituent of an explicitly conditional
clause. No upper actor or another independent predicate enters this local
projection; the enclosing normative reader checks the common actor. -/
def Cursor.directConditionalContent (branch : Cursor s) :
    Except Failure (PredicateContent s) := do
  let some clause := branch.parent? | throw .wrongSource
  unless clause.node.row.grammar.category == .S &&
      clause.node.row.grammar.link == some .conditional &&
      branch.governingPredicateProjection && !branch.node.children.isEmpty do throw .wrongSource
  let [leaf] ← branch.governingLeaves (branch.id-branch.node.start+1) | throw .conflict
  let frame ← embeddedAt branch leaf
  return ⟨frame.predicate,frame.subject,frame.object,none,frame.modifiers,frame.obliques,frame.roleNodes⟩

/-- A real clausal complement of an adposition, not an arbitrary
descendant bearing matching text or an inferred subject. -/
def Cursor.clausalModifierPredications (scope : Cursor s) : Except Failure (List (EmbeddedPredication s)) := do
  let g := scope.node.row.grammar
  unless g.adjunction && g.dependency == some .advmod &&
      g.category == .lex .ADP do throw .wrongSource
  let some (prep,clause) := scope.adposition .advcl | throw .wrongSource
  -- This is a clausal adpositional modifier, not a claim that every
  -- such modifier is a teleological legal purpose.
  unless prep.node.children.isEmpty && clause.node.row.grammar.category == .S do throw .wrongSource
  (← embeddedMembers clause).mapM (embeddedAt clause)

/-- An observation is about a modifier at a particular action and object.
It cannot establish another conjunct by sharing only the modifier. -/
def BoundTarget.evaluate {Frame : Type} [TargetFrame s Frame] (t : BoundTarget s Frame) (subject : Organization.FactStatus)
    (observe : Cursor s → Cursor s → Cursor s → Organization.FactStatus) :
    Organization.FactStatus :=
  subject.and (Organization.FactStatus.all
    (t.modifiers.map fun m => observe m (TargetFrame.predicate (s := s) t.frame) t.member))

/-- The subject and every distributed observation must be established
for this very predicate and member. No closed-world assumption is used. -/
theorem BoundTarget.evaluate_established_iff {Frame : Type} [TargetFrame s Frame] (t : BoundTarget s Frame)
    (subject : Organization.FactStatus)
    (observe : Cursor s → Cursor s → Cursor s → Organization.FactStatus) :
    t.evaluate subject observe = .established ↔
      subject = .established ∧
        ∀ m ∈ t.modifiers, observe m (TargetFrame.predicate (s := s) t.frame) t.member = .established := by
  simp [evaluate, Organization.FactStatus.and_eq_established_iff,
    Organization.FactStatus.all_eq_established_iff]

end CnLaw.Syntax.Static
