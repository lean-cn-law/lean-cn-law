import CnLaw.Kernel.Syntax.Compiler.Grammar
import CnLaw.Kernel.Syntax.Tree.Static
import CnLaw.Kernel.Syntax.Source.Changes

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

instance : Encode LegalModel.NamedNormativePosition where
  encode key value := ⟨some key, some value.identity, some (.object value.identity), some (.modality value.kind)⟩

instance : Encode (LegalModel.TemporalConcept Objects.ObjectId) where
  encode key value := ⟨some key, some value.id, none, none⟩

namespace Lower
abbrev Term := TSyntax `term

private structure Fields where
  names : Array Name := #[]
  exports : Array Name := #[]
  references : Array Term := #[]
  facets : Option Term := none
  slot : Option Term := none
  readings : Option Term := none
  values : Array Term := #[]
  input : Option Name := none
  distribution : Option Term := none

private def bound (f : Fields) (key : Name) (ty : Option Term) (value : Term) :
    MacroM Fields := do
  let v ← match ty with
    | some t => `(($value : $t))
    | none => pure value
  return { f with names := f.names.push key, values := f.values.push (← `(Encode.encode $(quote key) $v)) }

private def link (v : Term) : MacroM Term := do
  match v with
  | `(.term $id:ident) => `(Link.term $(quote id.getId))
  | `(.temporalConcept $id:ident) => `(Link.temporalConcept $(quote id.getId))
  | `(.termAtType $id:ident) => `(Link.termAtType $(quote id.getId))
  | _ => Macro.throwErrorAt v "expected a typed source link"

private def annotations (f : Fields) (note : Term) : MacroM Fields := do
  let `({ $fields:structInstField,* }) := note | Macro.throwErrorAt note "expected a source annotation"
  let mut result := f
  let mut seen : NameSet := {}
  for field in fields.getElems do
    let `(Lean.Parser.Term.structInstField| $key:ident := $v:term) := field |
      Macro.throwErrorAt field "expected a named source annotation"
    if seen.contains key.getId then Macro.throwErrorAt key "duplicate source annotation"
    seen := seen.insert key.getId
    match key.getId with
    | `adjunctDistribution => result := { result with distribution := some v }
    | `value => result := { result with references := result.references.push (← link v) }
    | `referentReadings => result := { result with readings := some v }
    | `scopeFacets => result := { result with facets := some v }
    | `relationSlot => result := { result with slot := some v }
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
  | _ => annotations f body

private def row (tag : Ident) (marks : Array Ident) (shape : Term) (f : Fields)
    (group : Option ConditionGrouping := none) : MacroM Term := do
  let pos ← if tag.getId == `S then `(PhraseStructure.Cat.S)
    else `(PhraseStructure.Cat.lex $(mkIdentFrom tag (`UD.UPOS ++ tag.getId)))
  let (exceptionMarks, syntaxMarks) := marks.partition (·.getId == `exception)
  if !exceptionMarks.isEmpty && (tag.getId != `S || exceptionMarks.size != 1) then
    Macro.throwErrorAt tag "exception requires one actual clause"
  let edge ← if exceptionMarks.isEmpty then `(Use.premise) else `(Use.exception)
  let (kinds, deps) := syntaxMarks.partition fun m => [`projection,`adjunction].contains m.getId
  if kinds.size > 1 || deps.size > 1 then Macro.throwErrorAt tag "ambiguous dependency or attachment"
  let relation ← match (deps[0]? : Option Ident) with
    | some rel => `(some $(mkIdentFrom rel (`UD.DepRel ++ rel.getId)))
    | none => `(none)
  let attachment ← if kinds[0]?.any (·.getId == `adjunction) then `(.adjunction) else `(.projection)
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
  let facets ← match f.facets with
    | some v => pure v
    | none => `([])
  let slot ← match f.slot with
    | some v => `(some $v)
    | none => `(none)
  let readings ← match f.readings with
    | some v => pure v
    | none => `([])
  let links := f.references
  `(Row.mk $shape (Label.mk $pos $relation $attachment $distribution
      [$links,*] $facets $slot $readings)
      $(quote f.names.toList) $values $(quote f.input) $operation $edge $(quote f.exports.toList))

private def timed (domain data : Term) (window : Option (TSyntax `articleNodeWindow)) :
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
  `(TimedRow.mk $data $bounds [])

private partial def emit (domain : Term) (owner : Name) (raw : TSyntax `articleIndentedLine)
    (out : Array Term) : MacroM (Array Term) := do
  let line : TSyntax `articleIndentedLine := ⟨inferCollectedDependencies raw.raw⟩
  let leaf (tag : Ident) (text : StrLit) (dep : Option Ident) (f : Fields)
      (window : Option (TSyntax `articleNodeWindow) := none) := do
    let shape ← `(Shape.token $text)
    return out.push (← timed domain (← row tag dep.toArray shape f) window)
  match lexicalCoordinator line with
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]?) => leaf tag text d {}
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $[$window:articleNodeWindow]? as $id:ident $[, $note:term]?) =>
    let f : Fields := { names := #[owner ++ id.getId] }
    let fields ← match note with
      | some n => annotations f n
      | none => pure f
    leaf tag text d fields window
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $window:articleNodeWindow $[=> $body:term]?) =>
    let fields ← match body with
      | some note => payload owner {} note
      | none => pure {}
    leaf tag text d fields (some window)
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? , $note:term) =>
    leaf tag text d (← annotations {} note)
  | `(articleIndentedLine| | $tag:ident $text:str $[. $d:ident]? $[export_term $id:ident]? => $body:term) =>
    leaf tag text d (← payload owner { exports := id.toArray.map (fun n => owner ++ n.getId) } body)
  | `(articleIndentedLine| | $tag:ident $[. $marks:ident]* $[$window:articleNodeWindow]? $specs:articlePhraseExport* $children:articleIndentedLine* $[, $note:term]?) =>
    let mut f : Fields := {}
    for spec in specs do
      match spec with
      | `(articlePhraseExport| as $id:ident) | `(articlePhraseExport| model $id:ident) =>
        f := { f with names := f.names.push (owner ++ id.getId) }
      | `(articlePhraseExport| model $id:ident $[: $ty:term]? := $v:term) =>
        f ← bound f (owner ++ id.getId) ty v
      | `(articlePhraseExport| condition $id:ident) =>
        if f.input.isSome then Macro.throwErrorAt spec "duplicate condition input"
        f := { f with input := some (owner ++ id.getId) }
      | `(articlePhraseExport| export_term $id:ident) =>
        f := { f with exports := f.exports.push (owner ++ id.getId) }
      | _ => Macro.throwErrorAt spec "unsupported static phrase attribute"
    if let some n := note then f ← annotations f n
    let groups := children.filterMap conditionLink?
    if groups.any (fun g => some g != groups[0]?) then Macro.throwErrorAt line "mixed condition links"
    let rows ← children.foldlM (fun acc child => emit domain owner child acc) out
    let branch ← row tag marks (← `(Shape.branch $(quote children.size))) f groups[0]?
    return rows.push (← timed domain branch window)
  | _ => Macro.throwErrorAt line "unsupported static tree node"

/-- Emit one data plan with sparse local changes. The source owner and its
root names are supplied after resolving the article address. -/
def sentence (domain : Term) (owner : Name) (aliases : Array Name)
    (children : Array (TSyntax `articleIndentedLine)) : MacroM Term := do
  let rows ← children.foldlM (fun acc child =>
    emit domain owner ⟨normalizeArticleReviewOrder child.raw⟩ acc) #[]
  let root ← row (mkIdent `S) #[] (← `(Shape.branch $(quote children.size))) { names := #[owner] ++ aliases }
  let all := rows.push (← timed domain root none)
  `(changes $domain ([$all,*] : List (TimedRow Label Bindings)))

end Lower
end CnLaw.Syntax.Static
