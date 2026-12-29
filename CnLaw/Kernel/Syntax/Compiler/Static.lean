import CnLaw.Kernel.Syntax.Compiler.Address
import CnLaw.Kernel.Syntax.Tree.Data
import CnLaw.Kernel.Syntax.Source.Program

namespace CnLaw.LegalModel

/-- Identity of a position whose kind is supplied by its syntactic governor. -/
structure PositionId where
  key : String

end CnLaw.LegalModel

/-! One lowering to data, using the existing article grammar. Semantic
declarations are typechecked at their occurrence. No generated readers. -/
namespace CnLaw.Syntax.Static
open Lean

/-- Only registered payload types can enter the static semantic table. -/
class Encode (α : Type) where
  encode : Lean.Name → α → SourcePayloadBinding

instance (priority := low) [ClauseTree.SourceAtomicValue α] : Encode α where
  encode key value := ⟨some key, none, none, some (ClauseTree.SourceAtomicValue.meaning value)⟩

instance : Encode Objects.ObjectId where
  encode key value := ⟨some key, some value, none, none⟩

instance : Encode Objects.ObjectRef where
  encode key value := ⟨some key, none, some value, none⟩

instance : Encode LegalModel.PositionId where
  encode key position :=
    let id := Objects.ObjectId.ofString position.key
    ⟨some key, some id, some (.object id), none⟩

instance : Encode LegalModel.NamedNormativePosition where
  encode key value := ⟨some key, some value.identity, some (.object value.identity), some (.modality value.kind)⟩

instance : Encode (LegalModel.TemporalConcept Objects.ObjectId) where
  encode key value := ⟨some key, some value.id, none, none⟩

namespace Lower
abbrev Term := TSyntax `term

structure Fields where
  names : Array Name := #[]
  exports : Array Name := #[]
  references : Array Term := #[]
  facets : Option Term := none
  slot : Option Term := none
  readings : Option Term := none
  details : Array (TSyntax ``Lean.Parser.Term.structInstField) := #[]
  address : Option Term := none
  segments : Array Term := #[]
  expected : Array Term := #[]
  overrides : Array (Term × Term) := #[]
  implicitInput : Bool := false
  values : Array Term := #[]
  input : Option Name := none
  distribution : Option Term := none

def bound (f : Fields) (key : Name) (ty : Option Term) (value : Term) :
    MacroM Fields := do
  if let some written := ty then
    let head ← match written with
      | `(($id:ident)) | `($id:ident) => pure (some id)
      | _ => pure none
    if let some t := head then
      let resolved ← Macro.resolveGlobalName t.getId
      if resolved == [(`CnLaw.Syntax.AdjunctDistribution, [])] then
        if f.distribution.isSome then Macro.throwErrorAt written "duplicate modifier distribution"
        return {f with names := f.names.push key, distribution := some value}
      let makeAlias (target : Ident) (view : Term) := do
        let edge ← `(Link.alias $(quote key) $(quote target.getId) $view)
        return { f with names := f.names.push key, references := f.references.push edge }
      if resolved == [(`CnLaw.Objects.ObjectId, [])] then
        if let `($id:ident) := value then
          if !id.getId.getPrefix.isAnonymous && (← Macro.resolveGlobalName id.getId).isEmpty then
            return ← makeAlias id (← `(AliasView.identity))
      if resolved == [(`CnLaw.Objects.ObjectRef, [])] then
        match value with
        | `((.object $id:ident)) =>
          if (← Macro.resolveGlobalName id.getId).isEmpty then
            return ← makeAlias id (← `(AliasView.specific))
        | `((.category $system:ident $id:ident)) =>
          if (← Macro.resolveGlobalName id.getId).isEmpty &&
              (← Macro.resolveGlobalName system.getId).isEmpty then
            return ← makeAlias id (← `(AliasView.category $(quote system.getId)))
        | _ => pure ()
  if ty.isNone && value.raw.isIdent then
    let target := value.raw.getId
    unless (← Macro.resolveGlobalName target).any (·.2.isEmpty) do
      let edge ← if target.getPrefix.isAnonymous then
        `(Link.descendant $(quote key) $(quote (key.getPrefix ++ target)))
      else `(Link.alias $(quote key) $(quote target))
      return { f with names := f.names.push key, references := f.references.push edge }
  let v ← match ty with
    | some t => `(($value : $t))
    | none => pure value
  return { f with names := f.names.push key, values := f.values.push (← `(Encode.encode $(quote key) $v)) }

private def link (v : Term) : MacroM Term := do
  match v with
  | `((.term ($method:ident (α := ObjectId)))) =>
    if method.getId.getString! != "holds" then Macro.throwErrorAt method "expected quantifier application"
    `(Link.quantifiedObjects $(quote method.getId.getPrefix))
  | `(.term $id:ident) => `(Link.term $(quote id.getId))
  | `(.temporalConcept $id:ident) => `(Link.temporalConcept $(quote id.getId))
  | `(.termAtType $id:ident) => `(Link.termAtType $(quote id.getId))
  | _ => Macro.throwErrorAt v "expected a typed source link"

private def exportName (owner key : Name) : Name :=
  if key.getRoot == `_root_ then key.replacePrefix `_root_ .anonymous else owner ++ key

private def annotations (owner : Name) (f : Fields) (note : Term) : MacroM Fields := do
  let `({ $fields:structInstField,* }) := note | Macro.throwErrorAt note "expected a source annotation"
  let mut result := f
  let mut seen : NameSet := {}
  for field in fields.getElems do
    let `(Lean.Parser.Term.structInstField| $key:ident := $v:term) := field |
      Macro.throwErrorAt field "expected a named source annotation"
    if seen.contains key.getId then Macro.throwErrorAt key "duplicate source annotation"
    seen := seen.insert key.getId
    match key.getId with
    | `adjunctDistribution =>
      if result.distribution.isSome then Macro.throwErrorAt key "duplicate modifier distribution"
      result := { result with distribution := some v }
    | `value => result := { result with references := result.references.push (← link v) }
    | `inheritInterpretations =>
      let `($target:ident) := v | Macro.throwErrorAt v "expected the named descendant"
      let target := if target.getId.isAtomic then owner ++ target.getId else target.getId
      result := { result with references := result.references.push (← `(Link.inherited $(quote target))) }
    | `interpretations =>
      let entry ← `(Link.alternatives $v)
      result := { result with references := result.references.push entry }
    | `referentReadings => result := { result with readings := some v }
    | `scopeFacets => result := { result with facets := some v }
    | `relationSlot => result := { result with slot := some v }
    | `syntaxRef | `syntaxCandidates | `confirmedApposition | `pairedWith | `controlledSubject | `controlledSubjectFrom | `scope =>
      result := { result with details := result.details.push field }
    | `description | `explanation => pure ()
    | _ => Macro.throwErrorAt key "unsupported semantic annotation in static source"
  return result

private partial def payload (owner : Name) (f : Fields) (body : Term) : MacroM Fields := do
  match body with
  | `(model $id:ident $[: $ty:term]? := $value:term => $rest:term) =>
    payload owner (← bound f (owner ++ id.getId) ty value) rest
  | `(use_term $target:ident as $id:ident => $rest:term) =>
    payload owner { f with names := f.names.push (owner ++ id.getId), references := f.references.push (← `(Link.exported $(quote target.getId))) } rest
  | `(use_term $target:ident => $rest:term) =>
    payload owner { f with references := f.references.push (← `(Link.exported $(quote target.getId))) } rest
  | _ => annotations owner f body

private def row (tag : Ident) (marks : Array Ident) (shape : Term) (f : Fields)
    (group : Option ConditionGrouping := none) (wrappedClause : Bool := false) : MacroM Term := do
  let pos ← if tag.getId == `S then `(PhraseStructure.Cat.S)
    else `(PhraseStructure.Cat.lex $(mkIdentFrom tag (`UD.UPOS ++ tag.getId)))
  let (exceptionMarks, syntaxMarks) := marks.partition (fun m => [`exception,`independent].contains m.getId)
  let wrappedException := wrappedClause && exceptionMarks[0]?.any (·.getId == `exception)
  if !exceptionMarks.isEmpty && ((tag.getId != `S && !wrappedException) || exceptionMarks.size != 1) then
    Macro.throwErrorAt tag "one scope role requires one actual clause"
  let edge ← match (exceptionMarks[0]? : Option Ident) with
    | none => `(Use.premise)
    | some m => if m.getId == `exception then `(Use.exception) else `(Use.independent)
  let (links, roleMarks) := syntaxMarks.partition fun m => [`conditional,`purpose,`contrast].contains m.getId
  if links.size > 1 then Macro.throwErrorAt tag "multiple governing relations"
  let linking ← match (links[0]? : Option Ident) with
    | some m => `(some $(mkIdentFrom m (`Clause.Linking ++ m.getId)))
    | none => `(none)
  let (modes, ordinary) := roleMarks.partition fun m => [`not,`all,`any].contains m.getId
  let negated := modes[0]?.any (·.getId == `not)
  let ops := if negated then modes.extract 1 modes.size else modes
  if ops.size > 1 || ops.any (·.getId == `not) then Macro.throwErrorAt tag "invalid logical group"
  let op := ops[0]?.map fun m => if m.getId == `any then ConditionGrouping.any else .all
  if op.isSome && group.isSome && op != group then Macro.throwErrorAt tag "conflicting logical groups"
  let group := op.orElse (fun _ => group) |>.orElse fun _ => if negated then some .all else none
  let (kinds, deps) := ordinary.partition fun m => [`projection,`adjunction].contains m.getId
  if kinds.size > 1 || deps.size > 1 then Macro.throwErrorAt tag "ambiguous dependency or attachment"
  let relation ← match (deps[0]? : Option Ident) with
    | some rel => `(some $(mkIdentFrom rel (`UD.DepRel ++ rel.getId)))
    | none => `(none)
  let attachment ← if kinds[0]?.any (·.getId == `adjunction) then `(true) else `(false)
  let distribution ← match f.distribution with
    | some v => pure v
    | none => `(.unresolved)
  let vs := f.values
  let values ← if vs.isEmpty then `(none) else `(some [$vs,*])
  let operation ← match group with
    | some .all => `(some .all)
    | some .any => `(some .any)
    | some (.not _) => Macro.throwErrorAt tag "negation must bind an explicit condition group"
    | none => `(none)
  let operation ← if negated then `(Option.map ConditionGrouping.not $operation) else pure operation
  let facets ← match f.facets with
    | some v => pure v
    | none => `([])
  let slot ← match f.slot with
    | some v => `(some $v)
    | none => `(none)
  let readings ← match f.readings with
    | some v => pure v
    | none => `([])
  let details := f.details
  let metadata ← if details.isEmpty then `(({} : Attachment)) else `(({ $details:structInstField,* } : Attachment))
  let address ← match f.address with
    | some a => pure a
    | none => `(none)
  let segments := f.segments
  let expected := f.expected
  let links := f.references
  `(Row.mk $shape (Label.mk $pos $relation $attachment $distribution
      [$links,*] $facets $slot $readings $metadata $linking $address [$segments,*] [$expected,*])
      $(quote f.names.toList) $values $(quote f.input) $operation $edge $(quote f.exports.toList))

private def windowTerm (domain : Term) (window : Option (TSyntax `articleNodeWindow)) :
    MacroM Term := do
  let bounds ← match window with
    | none => `(none)
    | some w =>
      match w with
      | `(articleNodeWindow| retained_from $first:term through $last:term) =>
        `(some (Interval.ofBounds $domain (some $first) (some $last)))
      | `(articleNodeWindow| retained_from $first:term) =>
        `(some (Interval.ofBounds $domain (some $first) none))
      | `(articleNodeWindow| through $last:term) =>
        `(some (Interval.ofBounds $domain none (some $last)))
      | _ => Macro.throwErrorAt w "invalid temporal selection"
  pure bounds

private def timed (domain data : Term) (window : Option (TSyntax `articleNodeWindow))
    (f : Fields := {}) : MacroM Term := do
  let bounds ← windowTerm domain window
  if f.overrides.isEmpty then return ← `(TimedRow.mk $data $bounds [] false)
  let base := mkIdent (← MonadQuotation.addMacroScope `baseRow)
  let variants ← f.overrides.mapM fun (period, update) =>
    `(($period, ($update : Label → Label) ($base:ident).grammar))
  let required := f.address.isSome
  `(let $base : Row Label Bindings := $data
    TimedRow.mk $base $bounds [$variants,*] $(quote required))

private def positions (domain : Term) (f : Fields) (addr : TSyntax `articleSourceParagraph) :
    MacroM Fields := do
  if f.address.isSome then Macro.throwErrorAt addr "duplicate source address"
  let checked (txt : StrLit) := do
    let position ← positionTerm txt
    `(some $position)
  if let `(articleSourceParagraph| $txt:str) := addr then
    return { f with address := some (← checked txt) }
  unless addr.raw.isOfKind `CnLaw.Syntax.articleSourceParagraphWindows do
    Macro.throwErrorAt addr "missing printed address"
  let mut parts := #[(addr.raw[0], addr.raw[1])]
  for part in addr.raw[2].getArgs do
    unless part[1].getArgs.isEmpty do Macro.throwErrorAt part "expected a relative position"
    parts := parts.push (part[2], part[3])
  let mut overrides := f.overrides
  for (txt,w) in parts do
    let `(articleSourceWindow| retained_from $lo:term $[through $hi:term]?) :=
        (⟨w⟩ : TSyntax `articleSourceWindow) | Macro.throwErrorAt w "invalid source window"
    let last ← match hi with
      | some endKey => `(some $endKey)
      | none => `(none)
    let interval ← `(Interval.ofBounds $domain (some $lo) $last)
    let a ← checked ⟨txt⟩
    let update ← `(fun g : Label => { g with address := $a })
    overrides := overrides.push (interval, update)
  return { f with overrides, address := some (← `(none)) }

private def projection (ty : Term) : MacroM Term := do
  match ty with
  | `(SourceMeasuredNominal) => `(Projection.measure)
  | `((PropertyAttribution ObjectId ObjectId)) => `(Projection.property)
  | `((List SourceNominalFrame)) => `(Projection.nominalList)
  | _ => Macro.throwErrorAt ty "unknown typed structural projection"

private def specField (domain : Term) (owner : Name) (f : Fields) (spec : TSyntax `articlePhraseExport) :
    MacroM Fields := do
  match spec with
  | `(articlePhraseExport| as $id:ident : $ty:term) =>
    let key := owner ++ id.getId
    let expected ← `(($(quote key), $(← projection ty)))
    return { f with names := f.names.push key, expected := f.expected.push expected }
  | `(articlePhraseExport| as $id:ident) | `(articlePhraseExport| model $id:ident) =>
    return { f with names := f.names.push (owner ++ id.getId) }
  | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $v:term) =>
    bound f (owner ++ id.getId) ty v
  | `(articlePhraseExport| condition) =>
    if f.input.isSome || f.implicitInput then Macro.throwErrorAt spec "duplicate condition input"
    return { f with implicitInput := true }
  | `(articlePhraseExport| condition $id:ident) =>
    if f.input.isSome || f.implicitInput then Macro.throwErrorAt spec "duplicate condition input"
    return { f with input := some (owner ++ id.getId) }
  | `(articlePhraseExport| use_term $id:ident) =>
    return { f with references := f.references.push (← `(Link.exported $(quote id.getId))) }
  | `(articlePhraseExport| export_term $id:ident) =>
    return { f with exports := f.exports.push (exportName owner id.getId) }
  | `(articlePhraseExport| export_term $id:ident [$pieces:str,*]) =>
    let name := exportName owner id.getId
    let parts := pieces.getElems.map (·.getString)
    if parts.isEmpty || parts.any String.isEmpty then Macro.throwErrorAt id "empty term segment"
    let entry ← `(($(quote name), $(quote parts.toList)))
    return { f with exports := f.exports.push name, segments := f.segments.push entry }
  | `(articlePhraseExport| source $addr:articleSourceParagraph) => positions domain f addr
  | `(articlePhraseExport| category $tag:ident $[. $marks:ident]* $window:articleNodeWindow) =>
    let (kinds, roles) := marks.partition fun m => [`projection,`adjunction].contains m.getId
    if kinds.size > 1 || roles.size > 1 then Macro.throwErrorAt tag "ambiguous category override"
    let cat ← if tag.getId == `S then `(PhraseStructure.Cat.S)
      else `(PhraseStructure.Cat.lex $(mkIdentFrom tag (`UD.UPOS ++ tag.getId)))
    let att ← if kinds[0]?.any (·.getId == `adjunction) then `(true) else `(false)
    let dep ← match (roles[0]? : Option Ident) with
      | none => `(none)
      | some r => `(some $(mkIdentFrom r (`UD.DepRel ++ r.getId)))
    let update ← `(fun g : Label => {g with category := $cat, dependency := $dep, adjunction := $att})
    let bounds ← windowTerm domain (some window)
    return { f with overrides := f.overrides.push ((← `(Option.getD $bounds (Interval.mk 1 0))), update) }
  | _ => Macro.throwErrorAt spec "unsupported static phrase attribute"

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
      child.raw[3].getArgs.any (fun r => r.isIdent && r.getId == `advmod)
  else if parent == `VERB && tag != `VERB && tag != `S then false
  else if [`PUNCT,`CCONJ,`SCONJ,`PART,`ADP,`AUX,`DET].contains tag then false
  else if child.raw.isOfKind `CnLaw.Syntax.articleIndentedPhrase then
    child.raw[2].getArgs.all (fun mark => [`conj,`projection,`all,`any,`not].contains mark[1].getId)
  else
    let roles := child.raw[3].getArgs.filter (·.isIdent)
    roles.all (fun r => [`conj,`amod,`advmod].contains r.getId)

private partial def emit (domain : Term) (owner : Name) (raw : TSyntax `articleIndentedLine)
    (out : Array Term) (observe : Bool) (namedParent := false) : MacroM (Array Term) := do
  let line : TSyntax `articleIndentedLine := ⟨inferCollectedDependencies raw.raw⟩
  let leaf (tag : Ident) (text : StrLit) (dep : Option Ident) (f : Fields)
      (window : Option (TSyntax `articleNodeWindow) := none) := do
    let f := if observe && f.names.size == 1 then {f with input := f.names[0]?} else f
    let shape ← `(Shape.token $text)
    return out.push (← timed domain (← row tag dep.toArray shape f) window)
  match lexicalCoordinator line with
  | `(articleIndentedLine| | $tag:ident $text:str [] $[$w:articleNodeWindow]? $[, $note:term]?) =>
    if !namedParent && [`NOUN, `PROPN, `VERB, `ADJ, `NUM].contains tag.getId then
      Macro.throwErrorAt line "a material token cannot inherit a grammar-only relation as its model"
    let f : Fields := {references := #[(← `(Link.parent 0))]}
    let fields ← match note with
      | some n => annotations owner f n
      | none => pure f
    leaf tag text none fields w
  | `(articleIndentedLine| | $tag:ident $text:str $[$w:articleNodeWindow]? use_term $id:ident $[, $note:term]?) =>
    let f : Fields := {references := #[(← `(Link.exported $(quote id.getId)))]}
    let fields ← match note with
      | some n => annotations owner f n
      | none => pure f
    leaf tag text none fields w
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]?) => leaf tag text d {}
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $[$window:articleNodeWindow]? as $id:ident $[, $note:term]?) =>
    let f : Fields := { names := #[owner ++ id.getId] }
    let fields ← match note with
      | some n => annotations owner f n
      | none => pure f
    leaf tag text d fields window
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $window:articleNodeWindow $[=> $body:term]?) =>
    let fields ← match body with
      | some note => payload owner {} note
      | none => pure {}
    leaf tag text d fields (some window)
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? , $note:term) =>
    leaf tag text d (← annotations owner {} note)
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $[export_term $id:ident]? => $body:term) =>
    if observe then
      match body with
      | `(model $_:ident $[: $_:term]? := $_:term => $_:term)
      | `(use_term $_:ident as $_:ident => $_:term)
      | `(use_term $_:ident => $_:term)
      | `({ $_:structInstField,* }) => pure ()
      | _ => Macro.throwErrorAt body "expected a single typed condition predicate"
    leaf tag text d (← payload owner { exports := id.toArray.map (fun n => exportName owner n.getId) } body)
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $specs:articlePhraseExport* $children:articleIndentedLine* $[, $note:term]?) =>
    let mut f ← specs.foldlM (fun acc spec => specField domain owner acc spec) {}
    if let some n := note then f ← annotations owner f n
    let groups := children.filterMap conditionLink?
    if groups.any (fun g => some g != groups[0]?) then Macro.throwErrorAt line "mixed condition links"
    let observed := (observe || f.implicitInput) && f.input.isNone
    -- Bare negation governs the implicit conjunction of all eligible
    -- children, exactly as explicit `.not .all` does.
    let grouped := !groups.isEmpty || marks.any (fun m => [`all,`any,`not].contains m.getId)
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
    let branch ← row tag marks (← `(Shape.branch $(quote children.size))) f op wrapped
    return rows.push (← timed domain branch window f)
  | _ => Macro.throwErrorAt line "unsupported static tree node"

/-- Emit one data plan with sparse local changes. The source owner and its
root names are supplied after resolving the article address. -/
def program (domain : Term) (owner : Name) (fields : Fields)
    (children : Array (TSyntax `articleIndentedLine)) : MacroM Term := do
  let rows ← children.foldlM (fun acc child =>
    emit domain owner ⟨normalizeArticleReviewOrder child.raw⟩ acc false) #[]
  let root ← row (mkIdent `S) #[] (← `(Shape.branch $(quote children.size))) { fields with names := #[owner] ++ fields.names }
  let all := rows.push (← timed domain root none)
  `(([$all,*] : List (TimedRow Label Bindings)))

end Lower
end CnLaw.Syntax.Static
