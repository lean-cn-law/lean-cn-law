import CnLaw.Kernel.Syntax.Compiler.Closed
import CnLaw.Kernel.Syntax.Artifact.Wire

namespace CnLaw.Syntax.Static.Direct
open Lean
abbrev Term := TSyntax `term
abbrev Result := Except String
-- Constructor provenance is transient until it is indexed in the sentence.
abbrev Cell := TimedRow Label Bindings

private structure PreparedCell where
  timed : TimedRow Label Bindings
  constructors : List (Name × Name) := []

structure LoweredProgram where
  rows : List (TimedRow Label Bindings)
  constructorOrigins : List ConstructorOrigin := []
abbrev Pos := LawSource.ArticlePosition
abbrev Numbers := List (Interval × ArticleId)

structure Domain where
  instrument : String
  size : Nat
  ordinal : Name → Option Nat
  symbols : Closed.Context
  readings : NameMap Readings := {}
  inlineAt : Std.HashMap Nat ReadingDeclaration := {}

private def bad {α : Type} (stx : Lean.Syntax) (msg : String) : Result α :=
  .error s!"at byte {stx.getPos?.map (·.byteIdx)}: {msg}"

private def position (s : StrLit) : Result Pos := do
  let some p := LawSource.ArticlePosition.parse? s.getString | bad s "invalid structural address"
  return p

private def ord (d : Domain) (s : Term) : Result Nat := do
  if s.raw.isIdent then
    let some i := d.ordinal s.raw.getId | bad s "unregistered edition"
    if i >= d.size then bad s "out of domain"
    return i
  unless s.raw.isOfKind `Lean.Parser.Term.dotIdent && s.raw[1].isIdent do
    bad s "expected registered edition"
  let some n := d.ordinal s.raw[1].getId | bad s "unknown edition"
  unless n < d.size do bad s "out of domain"
  return n

private def bounds (d : Domain) (first last : Option Term) : Result Interval := do
  let a := (← first.mapM (ord d)).getD 0
  let b := (← last.mapM (ord d)).getD (d.size - 1)
  unless a ≤ b && b < d.size do throw "invalid source window"
  return ⟨a,b⟩

private def nodeWindow (d : Domain) (w : TSyntax `articleNodeWindow) : Result Interval := do
  match w with
  | `(articleNodeWindow| retained_from $lo:term through $hi:term) => bounds d (some lo) (some hi)
  | `(articleNodeWindow| retained_from $lo:term) => bounds d (some lo) none
  | `(articleNodeWindow| through $hi:term) => bounds d none (some hi)
  | _ => bad w "invalid node window"

/-- A closed request for an actual registered time range. An absent last
ordinal means the registered contiguous suffix, not an invented future date. -/
structure ReadingWindowRequest where
  first : Nat
  last : Option Nat
  deriving DecidableEq

structure InlineReadingContext where
  term : Name
  edition : Nat
  deriving DecidableEq

/-- Only author data. These requests do not purport to be legally effective
until the trusted edition lookup supplies the exact registered windows. -/
inductive InlineReadingAlternatives where
  | classification (alternatives : List ReadingAlternative)
  | conditionGrouping (alternatives : List (ReadingAlternative (SupportedReadingProgram GroupingReadingSpec)))
  | eventDeadline (alternatives : List (ReadingAlternative (SupportedReadingProgram DeadlineReadingSpec)))
  deriving DecidableEq

inductive InlineContextRequest where
  | registered (context : InlineReadingContext)
  | deadlinePolicy (context : DeadlinePeriodPolicy)
  deriving DecidableEq

structure InlineReadingsSpec where
  alternatives : InlineReadingAlternatives
  preferred : Option Name
  window : ReadingWindowRequest
  context : Option InlineContextRequest
  deriving DecidableEq

private def literalReadingObject (s : Term) : Result ReadingObjectSpec := do
  let `(⟨$name:term, ⟨$identity:str⟩⟩) := s | bad s "expected a literal term and object identity"
  return ⟨← Closed.nameLit name, Objects.ObjectId.ofString identity.getString⟩

private def literalReadingProgram (s : Term) : Result ClassificationReadingSpec := do
  match s with
  | `(.classification $concept:term) => return .classification (← literalReadingObject concept)
  | `(.refinement $concept:term $qualification:term) =>
    return .refinement (← literalReadingObject concept) (← literalReadingObject qualification)
  | `(.designation $subject:term ⟨$property:str⟩ $concepts:term) =>
    return .designation (← literalReadingObject subject) (Objects.ObjectId.ofString property.getString)
      (← Closed.items literalReadingObject concepts)
  | _ => bad s "expected a closed reading program"

private def literalReadingAlternativeWith {Program : Type} (readProgram : Term → Result Program)
    (s : Term) : Result (ReadingAlternative Program) := do
  let `({ $fields:structInstField,* }) := s | bad s "expected a reading record"
  let mut seen : NameSet := {}
  let mut key : Option Name := none
  let mut program : Option Program := none
  for field in fields.getElems do
    let `(Lean.Parser.Term.structInstField| $n:ident := $v:term) := field | bad field "invalid reading field"
    if seen.contains n.getId then bad n "duplicate reading field"
    seen := seen.insert n.getId
    match n.getId with
    | `key => key := some (← Closed.nameLit v)
    | `program => program := some (← readProgram v)
    | _ => bad n "unknown reading field"
  let some k := key | bad s "missing reading key"
  let some p := program | bad s "missing reading program"
  return ⟨k,p⟩

private def literalReadingMethod (s : Term) : Result CnLaw.Interpretation.Method :=
  match s with
  | `(.literal) => .ok .literal
  | `(.systematic) => .ok .systematic
  | `(.purposive) => .ok .purposive
  | `(.historical) => .ok .historical
  | `(.constitutional) => .ok .constitutional
  | `(.custom $label:str) => .ok (.custom label.getString)
  | _ => bad s "expected a closed interpretation method"

-- The initial source program family carries explicitly hypothetical support.
-- A later authenticated documentary basis must use the same support type
-- and its own verification, not an asserted doctrinal title.
private def literalGroupingProgram (s : Term) :
    Result (SupportedReadingProgram GroupingReadingSpec) := do
  let `(.grouping $target:term $op:term $methods:term $title:str $scope:str) := s |
    bad s "expected a closed grouping reading"
  let operation ← match op with
    | `(.all) => pure ConditionGrouping.all
    | `(.any) => pure ConditionGrouping.any
    | _ => bad op "expected conjunction or disjunction"
  return ⟨⟨← Closed.nameLit target,operation⟩,← Closed.items literalReadingMethod methods,
    { kind := .doctrinalOpinion, sourceTitle := title.getString, scopeNote := scope.getString },.unverified⟩

private def literalDocumentExcerpt (s : Term) : Result (String × String) := do
  let `(($locus:str,$excerpt:str)) := s | bad s "expected a documentary locus and excerpt"
  return (locus.getString,excerpt.getString)

private def literalDocumentPin (s : Term) : Result DocumentaryPin := do
  let `(⟨$url:str,$date:num,$excerpts:term⟩) := s |
    bad s "expected a documentary reference"
  return ⟨url.getString,date.getNat,← Closed.items literalDocumentExcerpt excerpts⟩

private def literalDeadlineProgram (s : Term) :
    Result (SupportedReadingProgram DeadlineReadingSpec) := do
  let `(.deadline $target:term $anchor:term $methods:term $kind:term $title:str $support:term) := s |
    bad s "expected a closed event-deadline reading"
  let anchor ← match anchor with
    | `(.opening) => pure CnLaw.Syntax.NodeCompetition.PriorKnowledgeAnchor.opening
    | `(.openingNotice) => pure CnLaw.Syntax.NodeCompetition.PriorKnowledgeAnchor.openingNotice
    | _ => bad anchor "unknown prior-knowledge anchor"
  let (basis,status) ← match kind with
    | `(.unverified) => pure (CnLaw.Interpretation.AuthorityKind.doctrinalOpinion,
        CnLaw.Interpretation.CandidateStatus.unverified)
    | `(.counterfactual) => pure (CnLaw.Interpretation.AuthorityKind.counterfactualOrDraft,
        CnLaw.Interpretation.CandidateStatus.counterfactual)
    | _ => bad kind "document reference does not establish authority"
  return ⟨⟨← Closed.nameLit target,anchor,← literalDocumentPin support⟩,
    ← Closed.items literalReadingMethod methods,{kind := basis,sourceTitle := title.getString},status⟩

private def literalDeadlinePolicy (start holiday calendar : Term) :
    Result DeadlinePeriodPolicy := do
  let startRule ← match start with
    | `(.excludeStartDay) => pure CnLaw.TimePeriod.StartRule.excludeStartDay
    | `(.includeStartDay) => pure CnLaw.TimePeriod.StartRule.includeStartDay
    | _ => bad start "unknown period-start rule"
  let holidayPolicy ← match holiday with
    | `(.rolloverToNextWorkday) => pure CnLaw.TimePeriod.HolidayPolicy.rolloverToNextWorkday
    | `(.noRollover) => pure CnLaw.TimePeriod.HolidayPolicy.noRollover
    | _ => bad holiday "unknown holiday rule"
  return ⟨startRule,holidayPolicy,← literalDocumentPin calendar⟩

private def literalInlineAlternatives (s : Term) : Result InlineReadingAlternatives := do
  match Closed.items (literalReadingAlternativeWith literalReadingProgram) s with
  | .ok roster => return .classification roster
  | .error _ =>
    match Closed.items (literalReadingAlternativeWith literalGroupingProgram) s with
    | .ok roster => return .conditionGrouping roster
    | .error _ => return .eventDeadline (← Closed.items
        (literalReadingAlternativeWith literalDeadlineProgram) s)

private def readingWindowRequest (d : Domain) (s : Term) : Result ReadingWindowRequest := do
  match s with
  | `(.retainedFrom $first:term) => return ⟨← ord d first,none⟩
  | `(.retainedThrough $first:term $last:term) =>
    let lo ← ord d first
    let hi ← ord d last
    unless lo ≤ hi do bad s "invalid reading window order"
    return ⟨lo,some hi⟩
  | _ => bad s "expected a registered reading window"

private def inlineReadingContext (d : Domain) (s : Term) : Result (Option InlineContextRequest) := do
  match s with
  | `(none) => return none
  | `(some { $fields:structInstField,* }) =>
    let mut seen : NameSet := {}
    let mut term : Option Name := none
    let mut edition : Option Nat := none
    for field in fields.getElems do
      let `(Lean.Parser.Term.structInstField| $n:ident := $v:term) := field | bad field "invalid context field"
      if seen.contains n.getId then bad n "duplicate context field"
      seen := seen.insert n.getId
      match n.getId with
      | `term => term := some (← Closed.nameLit v)
      | `edition => edition := some (← ord d v)
      | _ => bad n "unknown context field"
    let some t := term | bad s "missing context term"
    let some e := edition | bad s "missing context edition"
    return some (.registered ⟨t,e⟩)
  | `(some (.periodPolicy $start:term $holiday:term $calendar:term)) =>
    return some (.deadlinePolicy (← literalDeadlinePolicy start holiday calendar))
  | _ => bad s "expected an optional typed context"

def inlineReadingsSpec (d : Domain) (s : Term) : Result InlineReadingsSpec := do
  let `({ $fields:structInstField,* }) := s | bad s "expected inline readings"
  let mut seen : NameSet := {}
  let mut alternatives : Option InlineReadingAlternatives := none
  let mut preferred : Option Name := none
  let mut window : Option ReadingWindowRequest := none
  let mut context : Option InlineContextRequest := none
  for field in fields.getElems do
    let `(Lean.Parser.Term.structInstField| $n:ident := $v:term) := field | bad field "invalid readings field"
    if seen.contains n.getId then bad n "duplicate readings field"
    seen := seen.insert n.getId
    match n.getId with
    | `alternatives => alternatives := some (← literalInlineAlternatives v)
    | `preferred => preferred ← Closed.optName v
    | `window => window := some (← readingWindowRequest d v)
    | `context => context ← inlineReadingContext d v
    | _ => bad n "unknown readings field"
  let some alts := alternatives | bad s "missing alternatives"
  let some range := window | bad s "missing reading window"
  return ⟨alts,preferred,range,context⟩

/-- Parse the closed requests collected during the existing module walk.
The position is compiler-local and never enters the article or its wire. -/
def inlineReadingSpecs (d : Domain) (requests : Array Term) :
    Result (Array (Nat × InlineReadingsSpec)) :=
  requests.mapM fun v => do
    let some pos := v.raw.getPos? | bad v "missing interpretation source position"
    return (pos.byteIdx, ← inlineReadingsSpec d v)

/-- The two lookup functions are supplied by the registered edition domain,
never by an authored expression. A context receives its own selected
reference and exact singleton window. The result is the existing Readings
value attached to the source node, not a parallel form of interpretation. -/
def InlineReadingsSpec.materialize (spec : InlineReadingsSpec) (instrument : String)
    (readingWindow : ReadingWindowRequest → Option CnLaw.TemporalValidity.RecordedWindow)
    (editionContext : Nat → Option (CnLaw.Edition.Reference × CnLaw.TemporalValidity.RecordedWindow)) :
    Result ReadingDeclaration := do
  let some window := readingWindow spec.window | throw "unverified reading window"
  let registered : Result (Option ReadingContextSpec) := spec.context.mapM fun context => do
    let .registered request := context | throw "wrong reading context family"
    let some (ref,window) := editionContext request.edition | throw "unverified reading context"
    unless ref.instrument == instrument do throw "reading context instrument mismatch"
    return ⟨request.term,ref,window⟩
  let result : ReadingDeclaration ← match spec.alternatives with
    | .classification alternatives =>
      pure (.classification ⟨alternatives,spec.preferred,window,← registered⟩)
    | .conditionGrouping alternatives =>
      pure (.conditionGrouping ⟨alternatives,spec.preferred,window,← registered⟩)
    | .eventDeadline alternatives => do
      let some (.deadlinePolicy policy) := spec.context | throw "missing common period policy"
      pure (.eventDeadline ⟨alternatives,spec.preferred,window,some policy⟩)
  unless result.valid do throw "invalid source readings"
  return result

private def localCandidate (s : Term) : Result LocalSyntaxCandidate := do
  let `({ $fs:structInstField,* }) := s | bad s "expected attachment record"
  let mut seen : NameSet := {}
  let mut target : Option Name := none
  let mut reason : Option String := none
  let mut key := none
  let mut modifiers := []
  let mut refs := []
  for field in fs.getElems do
    let `(Lean.Parser.Term.structInstField| $n:ident := $v:term) := field | bad field "invalid attachment"
    if seen.contains n.getId then bad n "duplicate attachment"
    seen := seen.insert n.getId
    match n.getId with
    | `target => target := some (← Closed.nameLit v)
    | `reason =>
      match v with
      | `($txt:str) => reason := some txt.getString
      | `($a:str ++ $b:str) => reason := some (a.getString ++ b.getString)
      | _ => bad v "expected literal reason"
    | `key => key ← Closed.optName v
    | `modifiers => modifiers ← Closed.items (Closed.items Closed.nameLit) v
    | `fromTargets => refs ← Closed.items Closed.nameLit v
    | _ => bad n "unknown attachment field"
  let some t := target | bad s "missing attachment target"
  let some r := reason | bad s "missing reason"
  return ⟨key,modifiers,refs,t,r⟩

private def argumentSource (s : Term) : Result ArgumentSource := do
  let `({ $fields:structInstField,* }) := s | bad s "expected a named argument reference"
  let mut seen : NameSet := {}
  let mut role : Option UD.DepRel := none
  let mut target : Option Name := none
  for field in fields.getElems do
    let `(Lean.Parser.Term.structInstField| $n:ident := $v:term) := field | bad field "invalid argument reference"
    if seen.contains n.getId then bad n "duplicate argument reference field"
    seen := seen.insert n.getId
    match n.getId with
    | `role =>
      let `(.obj) := v | bad v "only explicit omitted object sources are supported"
      role := some .obj
    | `target => target := some (← Closed.nameLit v)
    | _ => bad n "unknown argument reference field"
  let some r := role | bad s "missing argument reference role"
  let some t := target | bad s "missing argument reference endpoint"
  if t.isAnonymous then bad s "anonymous argument reference endpoint"
  return ⟨r,t⟩

private def deadlineSource (s : Term) : Result DeadlineSource := do
  let result ← match s with
    | `(.specifiedBy $n:term) => pure (DeadlineSource.specifiedBy (← Closed.nameLit n))
    | `(.expiredFrom $n:term) => pure (DeadlineSource.expiredFrom (← Closed.nameLit n))
    | _ => bad s "expected a closed deadline source reference"
  let name := match result with
    | .specifiedBy name | .expiredFrom name => name
  if name.isAnonymous then bad s "anonymous deadline reference"
  return result

private def qualifier (s : Term) : Result LegalModel.ReviewScopeFacet := do
  let `(⟨$k:str, $v:str⟩) := s | bad s "expected literal facet"
  return ⟨k.getString,v.getString⟩

private def scopePair (s : Term) : Result (String × String) := do
  let `(($k:str, $v:str)) := s | bad s "expected scope pair"
  return (k.getString,v.getString)

private def slotValue (s : Term) : Result SourceRelationSlot := do
  match s with
  | `(.identity) => return .identity
  | `(.participant ⟨$k:str⟩) => return .participant (Objects.ObjectId.ofString k.getString)
  | `(.attribute ⟨$k:str⟩) => return .attribute (Objects.ObjectId.ofString k.getString)
  | _ => bad s "unknown relation slot"

private def distribution (s : Term) : Result AdjunctDistribution := do
  match s with
  | `(.distributive) => return .distributive
  | `(.collective) => return .collective
  | `(.unresolved) => return .unresolved
  | _ => bad s "unknown distribution"

inductive Change where
  | position (p : Pos)
  | grammar (category : PhraseStructure.Cat) (dep : Option UD.DepRel) (adjunction : Bool)

def Change.apply (g : Label) : Change → Label
  | .position p => { g with address := some p }
  | .grammar c d a => { g with category := c, dependency := d, adjunction := a }

structure Fields where
  names : Array Name := #[]
  exports : Array Name := #[]
  references : Array Link := #[]
  facets : List LegalModel.ReviewScopeFacet := []
  slot : Option SourceRelationSlot := none
  readings : List ReferentReading := []
  details : Attachment := {}
  address : Option (Option Pos) := none
  segments : Array (Name × List String) := #[]
  expected : Array (Name × Projection) := #[]
  overrides : Array (Interval × Change) := #[]
  implicitInput : Bool := false
  values : Array SourcePayloadBinding := #[]
  constructors : Array (Name × Name) := #[]
  input : Option Name := none
  distribution : Option AdjunctDistribution := none

private def addSyntaxRef (f : Fields) (name : Name) : Fields :=
  { f with details.syntaxRefs := (f.details.syntaxRefs ++ [name]).eraseDups }

/-- Only the native structural name declares a syntax endpoint. A named
semantic model remains a typed field, not an attachment alias. -/
private def namedSyntaxField (f : Fields) (owner name : Name) : Fields :=
  addSyntaxRef { f with names := f.names.push (owner ++ name) } name

def bound (d : Domain) (f : Fields) (key : Name) (ty : Option Term) (value : Term) :
    Result Fields := do
  let next := { f with names := f.names.push key }
  match Closed.field d.symbols key (ty.map (·.raw)) (some value.raw) with
  | .error msg => bad value s!"{key}: {msg}"
  | .ok (.atom b) => return {next with values := f.values.push b}
  | .ok (.enumeration b ctor) =>
    return {next with values := f.values.push b, constructors := f.constructors.push (key,ctor)}
  | .ok (.link l) => return {next with references := f.references.push l}
  | .ok (.distribution m) =>
    if f.distribution.isSome then bad value "duplicate modifier distribution"
    return {next with distribution := some m}
  | .ok .label => bad value "expected model value"

private def category (tag : Ident) : Result PhraseStructure.Cat :=
  match nativeCategory? tag.getId with
  | some category => .ok category
  | none => bad tag "unknown UPOS"


private def link (v : Term) : Result Link := do
  match v with
  | `((.term ($method:ident (α := ObjectId)))) =>
    if method.getId.getString! != "holds" then bad method "expected quantifier application"
    return .quantifiedObjects method.getId.getPrefix
  | `(.term $id:ident) => return .term id.getId
  | `(.temporalConcept $id:ident) => return .temporalConcept id.getId
  | `(.termAtType $id:ident) => return .termAtType id.getId
  | _ => bad v "expected a typed source link"

private def exportName (owner key : Name) : Name :=
  if key.getRoot == `_root_ then key.replacePrefix `_root_ .anonymous else owner ++ key

private def annotations (domain : Domain) (owner : Name) (f : Fields) (note : Term) : Result Fields := do
  let `({ $fields:structInstField,* }) := note | bad note "expected a source annotation"
  let mut result := f
  let mut seen : NameSet := {}
  for field in fields.getElems do
    let `(Lean.Parser.Term.structInstField| $key:ident := $v:term) := field |
      bad field "expected a named source annotation"
    if seen.contains key.getId then bad key "duplicate source annotation"
    seen := seen.insert key.getId
    match key.getId with
    | `adjunctDistribution =>
      if result.distribution.isSome then bad key "duplicate modifier distribution"
      result := { result with distribution := some (← distribution v) }
    | `value => result := { result with references := result.references.push (← link v) }
    | `inheritInterpretations =>
      let `($target:ident) := v | bad v "expected named descendant"
      let target := if target.getId.isAtomic then owner ++ target.getId else target.getId
      result := { result with references := result.references.push (.inherited target) }
    | `interpretations =>
      let roster ← if v.raw.isIdent then do
          let some r := domain.readings.find? v.raw.getId | bad v "unknown interpretation"
          pure (ReadingDeclaration.classification r)
        else do
          let some pos := v.raw.getPos? | bad v "missing interpretation source position"
          let some r := domain.inlineAt[pos.byteIdx]? | bad v "unverified inline reading"
          pure r
      unless roster.valid do bad v "invalid readings"
      result := { result with references := result.references.push (.alternatives roster) }
    | `referentReadings => result := {result with readings := ← Closed.items Closed.referentReading v}
    | `scopeFacets => result := {result with facets := ← Closed.items qualifier v}
    | `relationSlot => result := {result with slot := some (← slotValue v)}
    | `syntaxRef =>
      if let some name := ← Closed.optName v then result := addSyntaxRef result name
    | `syntaxCandidates => result := {result with details.syntaxCandidates := ← Closed.items localCandidate v}
    | `confirmedApposition => result := {result with details.confirmedApposition := some (← Closed.apposition v)}
    | `pairedWith => result := {result with details.pairedWith := ← Closed.optName v}
    | `controlledSubjectFrom => result := {result with details.controlledSubjectFrom := ← Closed.optName v}
    | `argumentSources => result := {result with details.argumentSources := ← Closed.items argumentSource v}
    | `deadlineSource => result := {result with details.deadlineSource := some (← deadlineSource v)}
    | `controlledSubject =>
      let b ← match v with
        | `(true) => pure true
        | `(false) => pure false
        | _ => bad v "expected literal control flag"
      result := {result with details.controlledSubject := b}
    | `scope => result := {result with details.scope := ← Closed.items scopePair v}
    | `description | `explanation =>
      match v with
      | `($_:str) | `(spelling ++ $_:str) => pure ()
      | _ => bad v "unsupported review syntax"
    | _ => bad key "unsupported semantic annotation"
  return result

private partial def payload (domain : Domain) (owner : Name) (f : Fields) (body : Term) : Result Fields := do
  match body with
  | `(model $id:ident $[: $ty:term]? := $value:term $[=> $rest:term]?) =>
    let fields ← bound domain f (owner ++ id.getId) ty value
    match rest with
    | some note => payload domain owner fields note
    | none => pure fields
  | `(use_term $target:ident as $id:ident $[=> $rest:term]?) =>
    let fields := { f with names := f.names.push (owner ++ id.getId), references := f.references.push (.exported target.getId) }
    match rest with
    | some note => payload domain owner fields note
    | none => pure fields
  | `(use_term $target:ident $[=> $rest:term]?) =>
    let fields := { f with references := f.references.push (.exported target.getId) }
    match rest with
    | some note => payload domain owner fields note
    | none => pure fields
  | _ => annotations domain owner f body

private def row (tag : Ident) (marks : Array Ident) (shape : Shape) (f : Fields)
    (group : Option ConditionGrouping := none) (wrappedClause : Bool := false) : Result (Row Label Bindings) := do
  let pos ← category tag
  let (exceptionMarks, syntaxMarks) := marks.partition (fun m => [`exception,`independent].contains m.getId)
  let wrappedException := wrappedClause && exceptionMarks[0]?.any (·.getId == `exception)
  if !exceptionMarks.isEmpty && ((tag.getId != `S && !wrappedException) || exceptionMarks.size != 1) then
    bad tag "one scope role requires one actual clause"
  let edge : Use := match (exceptionMarks[0]? : Option Ident) with
    | none => .premise
    | some m => if m.getId == `exception then .exception else .independent
  let (links, roleMarks) := syntaxMarks.partition fun m => [`conditional,`purpose,`contrast].contains m.getId
  if links.size > 1 then bad tag "multiple governing relations"
  let linking : Option Clause.Linking ← match (links[0]? : Option Ident) with
    | some m =>
      match m.getId with
      | `conditional => pure (some .conditional)
      | `purpose => pure (some .purpose)
      | `contrast => pure (some .contrast)
      | _ => bad m "unsupported clause link"
    | none => pure none
  let (modes, ordinary) := roleMarks.partition fun m => [`not,`all,`any].contains m.getId
  let negated := modes[0]?.any (·.getId == `not)
  let ops := if negated then modes.extract 1 modes.size else modes
  if ops.size > 1 || ops.any (·.getId == `not) then bad tag "invalid logical group"
  let op := ops[0]?.map fun m => if m.getId == `any then ConditionGrouping.any else .all
  if op.isSome && group.isSome && op != group then bad tag "conflicting logical groups"
  let group := op.orElse (fun _ => group) |>.orElse fun _ => if negated then some .all else none
  let (kinds, deps) := ordinary.partition fun m => [`projection,`adjunction].contains m.getId
  if kinds.size > 1 || deps.size > 1 then bad tag "ambiguous dependency or attachment"
  let relation ← deps[0]?.mapM Closed.dependency
  let attachment := kinds[0]?.any (·.getId == `adjunction)
  let aspects := f.values.filter fun payload => payload.meaning.any SourceAtomicMeaning.isAspect
  unless aspects.isEmpty do
    let .token _ := shape | bad tag "aspect requires an actual lexical occurrence"
    unless aspects.size == 1 && !attachment &&
      (([.lex .AUX,.lex .PART].contains pos && relation == some .aux) ||
        (pos == .lex .ADV && relation == some .advmod)) do bad tag "invalid aspect marker role"
  let lexicalModifiers := f.values.filter fun payload => payload.meaning.any SourceAtomicMeaning.isLexicalModifier
  unless lexicalModifiers.isEmpty do
    let .token _ := shape | bad tag "lexical modifier requires an actual lexical occurrence"
    let nominal := lexicalModifiers.any fun payload => payload.meaning.any SourceAtomicMeaning.isNominalLexicalModifier
    let quality := lexicalModifiers.any fun payload => payload.meaning.any SourceAtomicMeaning.isPredicativeDurationQuality
    let correct := if nominal then
        match pos with
        | .lex tag => lexicalModifiers.all (fun payload =>
            payload.meaning.any (fun m => m.acceptsNominalLexicalRole tag relation))
        | .S => false
      else (pos == .lex .ADV && relation == some .advmod) ||
        (quality && pos == .lex .ADJ && relation.isNone)
    unless lexicalModifiers.size == 1 && aspects.isEmpty && !attachment && correct do
      bad tag "invalid lexical modifier role"
  let orientations := f.values.filterMap fun payload => match payload.meaning with
    | some (.orientation value) => some value
    | _ => none
  unless orientations.isEmpty do
    let .token _ := shape | bad tag "invalid relation orientation source"
    unless orientations.size == 1 && !attachment &&
        (pos == .lex .ADV || (pos == .lex .NOUN && relation == some .obl)) do
      bad tag "invalid relation orientation source"
  let scenes := f.values.filter (fun payload => payload.meaning == some (.predicativeContent .underEventContext))
  unless scenes.isEmpty do
    let .token _ := shape | bad tag "invalid clausal nominal context marker"
    let #[scene] := scenes | bad tag "invalid clausal nominal context marker"
    unless f.values.size == 1 && scene.identity.isNone && scene.referent.isNone &&
        !attachment && pos == .lex .ADP && relation == some .case do
      bad tag "invalid clausal nominal context marker"
  let degreeRoles := f.values.filterMap fun payload => match payload.meaning with
    | some (.operation value) => if value.isDegreeRole then some value else none
    | _ => none
  unless degreeRoles.isEmpty do
    let .token _ := shape | bad tag "degree role requires an actual lexical occurrence"
    let #[degree] := degreeRoles | bad tag "competing degree roles"
    let correct := match degree with
      | .upperExtremum | .lowerExtremum =>
          (pos == .lex .ADV && relation == some .advmod) ||
          (pos == .lex .ADJ && relation == some .amod)
      | .comparisonDomain =>
          [.lex .NOUN,.lex .PROPN,.lex .PRON].contains pos && relation == some .obl
      | .comparisonScale =>
          [.lex .NOUN,.lex .PROPN].contains pos && relation == some .nsubj
      | .cohortMember => pos == .lex .PART && relation == some .case
      | .partitivePortion => pos == .lex .DET && relation == some .det
      | _ => false
    unless !attachment && correct do bad tag "invalid degree source role"
  let linguisticForces := f.values.filterMap (fun payload => payload.meaning.bind SourceAtomicMeaning.linguisticForce?)
  let linguisticFlavors := f.values.filterMap (fun payload => payload.meaning.bind SourceAtomicMeaning.linguisticFlavor?)
  unless linguisticForces.isEmpty && linguisticFlavors.isEmpty do
    let .token _ := shape | bad tag "linguistic modality requires an actual lexical occurrence"
    unless linguisticForces.size == 1 && linguisticFlavors.size == 1 && !attachment &&
      pos == .lex .AUX && relation == some .aux do bad tag "invalid linguistic modality source"
  let domains := f.values.filter (fun payload => payload.meaning == some (.operation .unspecifiedDomain))
  unless domains.isEmpty do
    let .token _ := shape | bad tag "invalid unspecified domain source"
    let #[domain] := domains | bad tag "invalid unspecified domain source"
    unless f.values.size == 1 && !attachment &&
      pos == .lex .NOUN && relation == some .obl do bad tag "invalid unspecified domain source"
    unless domain.identity.isNone && domain.referent.isNone do bad tag "invalid unspecified domain source"
  let eventTimes := f.values.filter fun payload => payload.meaning.any SourceAtomicMeaning.isEventTimeRelation
  let discourse := f.values.filter fun payload => payload.meaning == some (.referentConstraint .precedingSentence)
  let perspective := f.values.filter fun payload => payload.meaning == some (.referentConstraint .discoursePerspective)
  unless perspective.isEmpty do
    unless perspective.size == 1 && discourse.isEmpty && eventTimes.size == 1 && f.values.size == 2 &&
        f.values.all (fun value => value.identity.isNone && value.referent.isNone) &&
        eventTimes.all (fun value => value.meaning == some (.eventTimeRelation .before) ||
          value.meaning == some (.eventTimeRelation .after)) &&
        !attachment && pos == .lex .NOUN && relation == some .obl do
      bad tag "invalid discourse-perspective temporal source"
  unless discourse.isEmpty do
    unless discourse.size == 1 && eventTimes.size == 1 && f.values.size == 2 &&
        f.values.all (fun value => value.identity.isNone && value.referent.isNone) &&
        eventTimes.all (fun value => value.meaning == some (.eventTimeRelation .since)) &&
        !attachment && pos == .lex .NOUN && relation == some .obl do
      bad tag "invalid preceding-sentence temporal source"
  unless eventTimes.isEmpty do
    let .token _ := shape | bad tag "relative event time requires an actual lexical connective"
    unless eventTimes.size == 1 && !attachment &&
      (((discourse.size == 1 || perspective.size == 1) && pos == .lex .NOUN && relation == some .obl) ||
       (discourse.isEmpty && perspective.isEmpty && (([.lex .ADP,.lex .PART].contains pos && relation == some .case) ||
        ([.lex .SCONJ,.lex .PART].contains pos && relation == some .mark)))) do
      bad tag "invalid relative event time marker role"
  if let some (.not _) := group then bad tag "invalid nested negation"
  let op := if negated then group.map ConditionGrouping.not else group
  unless f.details.argumentSources.isEmpty do
    let .token _ := shape | bad tag "an omitted argument refers from its actual lexical predicate"
    unless pos == .lex .VERB && !attachment && f.details.argumentSources.length == 1 &&
        f.details.argumentSources.all (fun source => source.role == .obj && !source.target.isAnonymous) do
      bad tag "invalid omitted argument source"
  if let some deadline := f.details.deadlineSource then
    let .token _ := shape | bad tag "deadline source marker must be lexical"
    unless !attachment && relation == some .advmod &&
      (pos == .lex .ADV || (pos == .lex .VERB &&
        match deadline with | .expiredFrom _ => true | _ => false)) do
      bad tag "deadline source marker requires an actual adverbial role"
  let label : Label := ⟨pos,relation,attachment,f.distribution.getD .unresolved,
      f.references.toList,f.facets,f.slot,f.readings,f.details,linking,
      f.address.join,f.segments.toList,f.expected.toList⟩
  return ⟨shape,label,f.names.toList,if f.values.isEmpty then none else some f.values.toList,
    f.input,op,edge,f.exports.toList⟩

private def timed (domain : Domain) (data : Row Label Bindings)
    (window : Option (TSyntax `articleNodeWindow)) (f : Fields := {})
    (constructors : List (Name × Name) := []) : Result PreparedCell := do
  let variants := f.overrides.toList.map fun (w,c) => (w,c.apply data.grammar)
  return ⟨⟨data,← window.mapM (nodeWindow domain),variants,!variants.isEmpty && f.address.isSome⟩,
    constructors⟩

private def positions (domain : Domain) (f : Fields) (addr : TSyntax `articleSourceParagraph) :
    Result Fields := do
  if f.address.isSome then bad addr "duplicate source address"
  let checked (txt : StrLit) : Result (Option Pos) := do
    return some (← position txt)
  if let `(articleSourceParagraph| $txt:str) := addr then
    return { f with address := some (← checked txt) }
  unless addr.raw.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows do
    bad addr "missing printed address"
  let mut parts := #[(addr.raw[0], addr.raw[1])]
  for part in addr.raw[2].getArgs do
    unless part[1].getArgs.isEmpty do bad part "expected a relative position"
    parts := parts.push (part[2], part[3])
  let mut overrides := f.overrides
  for (txt,w) in parts do
    let `(articleSourceWindow| retained_from $lo:term $[through $hi:term]?) :=
        (⟨w⟩ : TSyntax `articleSourceWindow) | bad w "invalid source window"
    let interval ← bounds domain (some lo) hi
    let p ← position ⟨txt⟩
    overrides := overrides.push (interval, .position p)
  return { f with overrides, address := some none }

private def projection (ty : Term) : Result Projection := do
  match ty with
  | `(SourceMeasuredNominal) => return (Projection.measure)
  | `((PropertyAttribution ObjectId ObjectId)) => return (Projection.property)
  | `((List SourceNominalFrame)) => return (Projection.nominalList)
  | _ => bad ty "unknown typed structural projection"

private def specField (domain : Domain) (owner : Name) (f : Fields) (spec : TSyntax `articlePhraseExport) :
    Result Fields := do
  match spec with
  | `(articlePhraseExport| as $id:ident : $ty:term) =>
    let key := owner ++ id.getId
    let expected := (key, ← projection ty)
    let named := namedSyntaxField f owner id.getId
    return { named with expected := f.expected.push expected }
  | `(articlePhraseExport| as $id:ident) =>
    return namedSyntaxField f owner id.getId
  | `(articlePhraseExport| model $id:ident) =>
    return { f with names := f.names.push (owner ++ id.getId) }
  | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $v:term) =>
    bound domain f (owner ++ id.getId) ty v
  | `(articlePhraseExport| condition) =>
    if f.input.isSome || f.implicitInput then bad spec "duplicate condition input"
    return { f with implicitInput := true }
  | `(articlePhraseExport| condition $id:ident) =>
    if f.input.isSome || f.implicitInput then bad spec "duplicate condition input"
    return { f with input := some (owner ++ id.getId) }
  | `(articlePhraseExport| use_term $id:ident) =>
    return { f with references := f.references.push (.exported id.getId) }
  | `(articlePhraseExport| export_term $id:ident) =>
    return { f with exports := f.exports.push (exportName owner id.getId) }
  | `(articlePhraseExport| export_term $id:ident [$pieces:str,*]) =>
    let name := exportName owner id.getId
    let parts := pieces.getElems.map (·.getString)
    if parts.isEmpty || parts.any String.isEmpty then bad id "empty term segment"
    let entry := (name, parts.toList)
    return { f with exports := f.exports.push name, segments := f.segments.push entry }
  | `(articlePhraseExport| source $addr:articleSourceParagraph) => positions domain f addr
  | `(articlePhraseExport| category $tag:ident $[. $marks:ident]* $window:articleNodeWindow) =>
    let (kinds, roles) := marks.partition fun m => [`projection,`adjunction].contains m.getId
    if kinds.size > 1 || roles.size > 1 then bad tag "ambiguous category override"
    let cat ← category tag
    let att := kinds[0]?.any (·.getId == `adjunction)
    let dep ← roles[0]?.mapM Closed.dependency
    let period ← nodeWindow domain window
    return { f with overrides := f.overrides.push (period,.grammar cat dep att) }
  | _ => bad spec "unsupported static phrase attribute"

/-- Read the same normalized direct roles that select condition inputs.
This does not infer a legal relation from a token or from spelling. -/
private def conditionChildMarks (child : TSyntax `articleIndentedLine) : List Name :=
  if child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
    child.raw[2].getArgs.toList.map (fun mark => mark[1].getId)
  else
    (child.raw[3].getArgs.filter (·.isIdent)).toList.map (·.getId)

private def conditionChildExplicit (child : TSyntax `articleIndentedLine) : Bool :=
  match child with
  | `(articleIndentedLine| | $_:ident $[. $_:ident]* $[$_:articleNodeWindow]? $specs:articlePhraseExport*
      $[($_name:ident := $_model:term)]? $_children:articleIndentedLine* $[, $_note:term]?) =>
    specs.any (fun spec => spec.raw[0].getAtomVal == "condition")
  | _ => false

private def conditionHead (child : TSyntax `articleIndentedLine) : Bool :=
  (conditionChildMarks child).all (fun role =>
    [`projection,`all,`any,`not].contains role)

/-- An explicit coordinator is a link between actual constituents,
never a leading or trailing marker. The checked evidence operation is
still erased only at lexicalCoordinator, not inferred from spelling. -/
private def checkConditionLinks (children : Array (TSyntax `articleIndentedLine)) : Result Unit := do
  for (child,i) in children.toList.zipIdx do
    if (conditionLink? child).isSome then
      unless conditionLinkHasOperands children i do
        bad child "misplaced condition coordinator"

/-- Propagate an explicit observation to eligible heads only. A named
compound owns its own observation; grouped alternatives keep their own
source inputs. Never manufacture an input from punctuation or spelling. -/
private def observedChild (parent : Name) (child : TSyntax `articleIndentedLine)
    (explicitCondition : Bool) : Bool :=
  let tag := child.raw[1].getId
  -- A predicate can project a complete subordinate clause. The clause's
  -- subject remains a role, while its predicate supplies the observation.
  -- In an explicitly observed verbal branch only, an immediate adverbial
  -- leaf qualifies this act. Manner phrases outside the condition are content.
  if parent == `VERB && tag == `ADV then
    explicitCondition && !child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
      (conditionChildMarks child).contains `advmod
  else if parent == `VERB && tag != `VERB && tag != `S then false
  else if [`PUNCT,`CCONJ,`SCONJ,`PART,`ADP,`AUX,`DET].contains tag then false
  else if child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
    (conditionChildMarks child).all (fun role => [`conj,`projection,`all,`any,`not].contains role)
  else
    (conditionChildMarks child).all (fun role => [`conj,`amod,`advmod].contains role)

/-- Validate actual ordinal coverage once, without selecting each edition.
The final member is a conjunct precisely while one historical first
member exists. Overlap, missing coverage and source-order drift reject. -/
private def checkRetainedNominalLinks (domain : Domain) (source : Syntax) : Result Unit := do
  let some links := retainedNominalLinks? source | return ()
  let intervals ← links.branches.mapM (nodeWindow domain)
  let final ← nodeWindow domain links.finalWindow
  let first :: rest := intervals | bad source "missing retained nominal branch"
  unless first.first == final.first do bad source "retained nominal link window mismatch"
  let mut previous := first
  for current in rest do
    unless current.first == previous.last + 1 do
      bad source "retained nominal link windows overlap or leave a gap"
    previous := current
  unless previous.last == final.last do bad source "retained nominal link window mismatch"

private partial def emit (domain : Domain) (owner : Name) (raw : TSyntax `articleIndentedLine)
    (out : Array PreparedCell) (observe : Bool) (namedParent := false) : Result (Array PreparedCell) := do
  let line : TSyntax `articleIndentedLine := ⟨inferCollectedDependencies raw.raw⟩
  let leaf (tag : Ident) (text : StrLit) (dep : Option Ident) (f : Fields)
      (window : Option (TSyntax `articleNodeWindow) := none) := do
    let f := if observe && f.names.size == 1 then {f with input := f.names[0]?} else f
    let shape := Shape.token text.getString
    return out.push (← timed domain (← row tag dep.toArray shape f) window {} f.constructors.toList)
  match lexicalCoordinator line with
  | `(articleIndentedLine| | $tag:ident $text:str [] $[$w:articleNodeWindow]? $[, $note:term]?) =>
    if !namedParent && [`NOUN, `PROPN, `VERB, `ADJ, `NUM].contains tag.getId then
      bad line "a material token cannot inherit a grammar-only relation as its model"
    let f : Fields := {references := #[(.parent 0)]}
    let fields ← match note with
      | some n => annotations domain owner f n
      | none => pure f
    leaf tag text none fields w
  | `(articleIndentedLine| | $tag:ident $text:str $[$w:articleNodeWindow]? use_term $id:ident $[, $note:term]?) =>
    let f : Fields := {references := #[(.exported id.getId)]}
    let fields ← match note with
      | some n => annotations domain owner f n
      | none => pure f
    leaf tag text none fields w
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]?) => leaf tag text d {}
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $[$window:articleNodeWindow]? as $id:ident $[, $note:term]?) =>
    let f := namedSyntaxField {} owner id.getId
    let fields ← match note with
      | some n => annotations domain owner f n
      | none => pure f
    leaf tag text d fields window
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $window:articleNodeWindow $[=> $body:term]?) =>
    let fields ← match body with
      | some note => payload domain owner {} note
      | none => pure {}
    leaf tag text d fields (some window)
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? , $note:term) =>
    leaf tag text d (← annotations domain owner {} note)
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $[export_term $id:ident]? => $body:term) =>
    if observe then
      match body with
      | `(model $_:ident $[: $_:term]? := $_:term $[=> $_:term]?)
      | `(use_term $_:ident as $_:ident $[=> $_:term]?)
      | `(use_term $_:ident $[=> $_:term]?)
      | `({ $_:structInstField,* }) => pure ()
      | _ => bad body "expected a single typed condition predicate"
    leaf tag text d (← payload domain owner { exports := id.toArray.map (fun n => exportName owner n.getId) } body)
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $specs:articlePhraseExport* $children:articleIndentedLine* $[, $note:term]?) =>
    checkRetainedNominalLinks domain line.raw
    let mut f ← specs.foldlM (fun acc spec => specField domain owner acc spec) {}
    if let some n := note then f ← annotations domain owner f n
    let groups := children.filterMap conditionLink?
    if groups.any (fun g => some g != groups[0]?) then bad line "mixed condition links"
    unless groups.isEmpty do checkConditionLinks children
    let observed := (observe || f.implicitInput) && f.input.isNone
    -- Bare negation governs the implicit conjunction of all eligible
    -- children, exactly as explicit `.not .all` does.
    let grouped := !groups.isEmpty || marks.any (fun m => [`all,`any,`not].contains m.getId)
    if observed && f.names.isEmpty then
      -- A lexical verbal object is not a valid predicate operand of an
      -- observed sentential condition. A nominalized verb belongs in its
      -- own real nominal projection, not silently discarded here.
      if tag.getId == `S then
        for child in children do
          if child.raw[1].getId == `VERB &&
              !child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase &&
              (conditionChildMarks child).contains `obj then
            bad child "expected a predicate head or conjunct in the condition"
      if !grouped && [`S,`VERB].contains tag.getId then
        let heads := children.filter (fun c => c.raw[1].getId == `VERB && conditionHead c)
        if heads.size > 1 && !(heads.all conditionChildExplicit) then
          bad line "ambiguous condition predicates require a grouping"
      if !grouped && f.implicitInput && tag.getId == `ADP then
        let heads := children.filter (fun c =>
          [`NOUN,`PROPN,`PRON].contains c.raw[1].getId && conditionHead c)
        if heads.size > 1 && !(heads.all conditionChildExplicit) then
          bad line "condition must name a unique operand within this scope"
    if observed && !grouped && f.names.size == 1 then f := { f with input := f.names[0]? }
    let below := (observed || grouped) && f.input.isNone
    let rows ← children.foldlM (fun acc child =>
      emit domain owner child acc (below && observedChild tag.getId child f.implicitInput) (!f.names.isEmpty || !f.exports.isEmpty)) out
    let op := if below && !grouped then some ConditionGrouping.all else groups[0]?
    -- A circumposition can delimit an entire exception. Its scope edge
    -- belongs on the wrapper so that it blocks the external premise.
    let wrapped := tag.getId == `ADP && marks.any (·.getId == `adjunction) &&
      (children.filter (·.raw[1].getId == `S)).size == 1 &&
      children.all (fun c => [`ADP,`S,`PART,`PUNCT].contains c.raw[1].getId)
    let branch ← row tag marks (.branch children.size) f op wrapped
    return rows.push (← timed domain branch window f f.constructors.toList)
  | _ => bad line "unsupported static tree node"

/-- Emit one data plan with sparse local changes. The source owner and its
root names are supplied after resolving the article address. -/
def program (domain : Domain) (owner : Name) (fields : Fields)
    (children : Array (TSyntax `articleIndentedLine)) : Result LoweredProgram := do
  let rows ← children.foldlM (fun acc child =>
    emit domain owner ⟨normalizeArticleReviewOrder child.raw⟩ acc false) #[]
  let root ← row (mkIdent `S) #[] (.branch children.size) { fields with names := #[owner] ++ fields.names }
  let all := (rows.push (← timed domain root none {} fields.constructors.toList)).toList
  let origins := all.zipIdx.flatMap fun (cell,i) =>
    cell.constructors.map fun (field,ctor) => (⟨i,field,ctor⟩ : ConstructorOrigin)
  return ⟨all.map (·.timed),origins⟩

private def period (domain : Domain) (lo : Term) (hi : Option Term) : Result Interval :=
  bounds domain (some lo) hi

private def window (domain : Domain) (w : Syntax) : Result Interval := do
  let `(articleSourceWindow| retained_from $lo:term $[through $hi:term]?) :=
    (⟨w⟩ : TSyntax `articleSourceWindow) | bad w "invalid source window"
  period domain lo hi

private def numbering (domain : Domain) (scope : Interval) (root : TSyntax `articleRootSource) : Result Numbers := do
  let n ← articleIdValue ⟨root.raw[0]⟩
  if !root.raw.isOfKind `CnLaw.Syntax.articleRootSourceWindows then return [(scope,n)]
  let w ← window domain root.raw[1]
  let mut rows := #[ (w,n) ]
  for line in root.raw[2].getArgs do
    let n ← articleIdValue ⟨line[1]⟩
    let w ← window domain line[2]
    rows := rows.push ((w,n))
  return rows.toList

private def paths (domain : Domain) (scope : Interval) (number : Option (TSyntax `articleSourceNumber))
    (addr : Syntax) : Result (List (Interval × Pos)) := do
  let p ← position ⟨addr[0]⟩
  if !addr.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows then return [(scope,p)]
  let w ← window domain addr[1]
  let mut rows := #[ (w,p) ]
  for line in addr[2].getArgs do
    if let some n := line[1].getArgs[0]? then
      let some declared := number | bad n "expected an inherited number"
      if (← articleIdValue ⟨n⟩) != (← articleIdValue declared) then
        bad n "number changes belong to the article"
    let p ← position ⟨line[2]⟩
    let w ← window domain line[3]
    rows := rows.push ((w,p))
  return rows.toList

private def lowerItem (domain : Domain) (articleScope : Interval) (root : Option Numbers)
    (item : TSyntax `articleSentenceSpec) : Result (Sentence Label Bindings) := do
  let s := item.raw
  let owner := s[2].getId
  let explicit := s.isOfKind `CnLaw.Syntax.articleSourceAddressInForce ||
    s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel
  let review := s.isOfKind `CnLaw.Syntax.articleDeclaredSourceModel ||
    s.isOfKind `CnLaw.Syntax.articleInheritedSourceModel
  let pos := if explicit then 5 else 4
  let number : Option (TSyntax `articleSourceNumber) := if explicit then some ⟨s[4]⟩ else none
  let numbers ← match number, root with
    | some n, none =>
      let printed ← articleIdValue n
      pure [(articleScope,printed)]
    | none, some values => pure values
    | _, _ => bad s "expected exactly one source numbering declaration"
  let scopeNode := s[pos + (if review then 2 else 1)]
  let (scope, inserted) ← match (scopeNode.getArgs[0]?.map (fun w => (⟨w⟩ : TSyntax `articleEditionScope))) with
    | none => pure (articleScope, false)
    | some w =>
      match w with
      | `(articleEditionScope| inserted_from $lo:term $[through $hi:term]?) => pure (← period domain lo hi, true)
      | `(articleEditionScope| retained_from $lo:term $[through $hi:term]?) => pure (← period domain lo hi, false)
      | _ => bad w "invalid sentence window"
  let addresses ← paths domain scope number s[pos]
  let mut fields : Fields := {}
  let mut conclusion : Option String := none
  let mut note : Option String := none
  if review then
    let `(({ $annotations:structInstField,* })) := (⟨s[pos+1]⟩ : Term) |
      bad s[pos+1] "expected static root metadata"
    let mut seen : NameSet := {}
    for field in annotations.getElems do
      let `(Lean.Parser.Term.structInstField| $key:ident := $v:term) := field |
        bad field "expected named field"
      if seen.contains key.getId then bad key "duplicate root annotation"
      seen := seen.insert key.getId
      let `($strVal:str) := v | bad v "expected literal root text"
      match key.getId with
      | `conclusion => conclusion := some strVal.getString
      | `scopeNote => note := some strVal.getString
      | _ => bad key "unsupported semantic root field"
  else if explicit && !s[7].getArgs.isEmpty then
    let m := s[7]
    let key := owner ++ m[1].getId
    let ty := m[2].getArgs[1]?.map (fun t => (⟨t⟩ : Term))
    if let some v := m[3].getArgs[1]? then
      fields ← bound domain fields key ty ⟨v⟩
    else
      if ty.isSome then bad m "typed model requires a value"
      fields := {fields with names := #[key]}
  let plan ← program domain owner fields (s.getArgs.back!.getArgs.map fun c => ⟨c⟩)
  return ⟨owner,numbers,addresses,scope,inserted,plan.rows,conclusion,note,plan.constructorOrigins⟩

def article (domain : Domain) (cmd : Lean.Syntax) (ns : Name) : Result Artifact.ArticleData := do
  let `(formalized_article $name:ident retained_from $first:term $[through $last:term]?
       $[source $root:articleRootSource]? where $items:articleSentenceSpec*) := cmd |
    bad cmd "expected a registered article domain"
  if domain.instrument.isEmpty then bad cmd "missing instrument or namespace"
  let scope ← period domain first last
  let numbers ← root.mapM (numbering domain scope)
  let sentences ← items.mapM (lowerItem domain scope numbers)
  return ⟨domain.instrument,name.getId,scope,sentences.toList,ns⟩

end CnLaw.Syntax.Static.Direct
