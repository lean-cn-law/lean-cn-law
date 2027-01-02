import CnLaw.Kernel.Syntax.Compiler.Projection
import CnLaw.Kernel.Syntax.Source.Aliases
import Lean.Elab.Term

namespace CnLaw.Syntax.Static.Lower
open Lean Lean.Elab Lean.Meta

initialize staticArticleTag : Lean.TagAttribute ←
  Lean.registerTagAttribute `static_article "Static authored article with registered edition ordinals"
    (fun _ => throwError "static_article is emitted only by formalized_article")

/-- Only closed constants already in the trusted environment can contribute
a roster. No author-supplied expression is elaborated or evaluated here. -/
private partial def literalName (e : Expr) : MetaM Name := do
  let v ← whnf e
  if v.isConstOf ``Lean.Name.anonymous then return .anonymous
  if v.isAppOfArity ``Lean.Name.str 2 then
    let .lit (.strVal s) ← whnf v.appArg! | throwError "expected a literal name component"
    return .str (← literalName v.appFn!.appArg!) s
  if v.isAppOfArity ``Lean.Name.num 2 then
    let .lit (.natVal n) ← whnf v.appArg! | throwError "expected a literal name component"
    return .num (← literalName v.appFn!.appArg!) n
  throwError "expected a closed name"

private def literalNat (e : Expr) : MetaM Nat := do
  let .lit (.natVal n) ← whnf e | throwError "expected a closed ordinal"
  return n

open CnLaw.TemporalValidity

-- Only project values of already typechecked constants, never author syntax.
-- Check constructor arity and finally check the whole reconstructed term
-- against its original declaration, including indices and proof fields.
private def fieldsOf (e : Expr) (ctor : Name) (arity : Nat) : MetaM (Array Expr) := do
  let v ← whnf e
  unless v.isAppOfArity ctor arity do throwError "expected constructor {ctor}"
  return v.getAppArgs

private def literalOption {α : Type} (read : Expr → MetaM α) (e : Expr) : MetaM (Option α) := do
  let v ← whnf e
  if v.isAppOfArity ``Option.none 1 then return none
  unless v.isAppOfArity ``Option.some 2 do throwError "expected a closed option"
  some <$> read v.appArg!

private partial def literalList {α : Type} (read : Expr → MetaM α) (e : Expr)
    (remaining : Option Nat := none) : MetaM (List α) := do
  let v ← whnf e
  if v.isAppOfArity ``List.nil 1 then return []
  unless v.isAppOfArity ``List.cons 3 do throwError "expected a closed list"
  if remaining == some 0 then throwError "closed list exceeds its decoding bound"
  return (← read v.appFn!.appArg!) ::
    (← literalList read v.appArg! (remaining.map (· - 1)))

private def literalByte (e : Expr) : MetaM UInt8 := do
  let n ← literalNat (mkApp (mkConst ``UInt8.toNat) e)
  unless n < 256 do throwError "invalid closed byte"
  return UInt8.ofNat n

/-- Trusted closed String values may be constructed by the registered source
catalog's string append. Read only their actual UTF-8 constructor bytes,
with a resource bound and strict reconstruction; no VM evaluation or
arbitrary annotation expression is admitted. -/
private def literalString (e : Expr) : MetaM String := do
  let v ← whnf e
  if let .lit (.strVal s) := v then return s
  let string ← fieldsOf v ``String.ofByteArray 2
  let bytes ← fieldsOf string[0]! ``ByteArray.mk 1
  let array ← fieldsOf bytes[0]! ``Array.mk 2
  let decoded ← literalList literalByte array[1]! (some 65536)
  let some value := String.fromUTF8? ⟨decoded.toArray⟩ | throwError "invalid UTF-8 in closed string"
  unless ← isDefEq e (.lit (.strVal value)) do throwError "closed string changed during projection"
  return value

private def literalArticle (e : Expr) : MetaM ArticleId := do
  let a ← fieldsOf e ``ArticleId.mk 2
  let number ← literalNat a[0]!
  let ext ← whnf a[1]!
  if ext.isConstOf ``ArticleExtension.plain then return .ordinary number
  if ext.isAppOfArity ``ArticleExtension.inserted 2 then
    let n ← literalNat ext.appFn!.appArg!
    if h : 0 < n then return .inserted number n h
  if ext.isAppOfArity ``ArticleExtension.dotted 2 then
    let d ← literalString ext.appFn!.appArg!
    if h : validDottedArticleLabel d = true then return .dotted number d h
  throwError "invalid provision identity"

private def literalScope (e : Expr) : MetaM ValidityScope := do
  let v ← whnf e
  if v.isAppOfArity ``ValidityScope.corpus 1 then return .corpus (← literalString v.appArg!)
  let a ← fieldsOf v ``ValidityScope.provision 3
  return .provision (← literalString a[0]!) (← literalArticle a[1]!) (← literalList literalNat a[2]!)

private def boundary (basis : String) (e : Expr) : MetaM (LegalBoundary basis) := do
  let v ← whnf e
  if v.isAppOfArity ``LegalBoundary.date 2 then return .date (← literalNat v.appArg!)
  let a ← fieldsOf v ``LegalBoundary.timed 4
  let p ← whnf a[3]!
  let precision : SubdayPrecision ←
    if p.isConstOf ``SubdayPrecision.hour then pure .hour
    else if p.isConstOf ``SubdayPrecision.minute then pure .minute
    else if p.isConstOf ``SubdayPrecision.second then pure .second
    else if p.isConstOf ``SubdayPrecision.fractionalSecond then pure .fractionalSecond
    else throwError "unrecognized time precision"
  return .timed (← literalNat a[1]!) (← literalNat a[2]!) precision

private def literalEnd (basis : String) (e : Expr) : MetaM (LegalBoundary basis × EndReason) := do
  let a ← fieldsOf e ``Prod.mk 4
  let r ← whnf a[3]!
  let reason : EndReason ←
    if r.isConstOf ``EndReason.superseded then pure .superseded
    else if r.isConstOf ``EndReason.repealed then pure .repealed
    else if r.isConstOf ``EndReason.expired then pure .expired
    else throwError "unrecognized end reason"
  return (← boundary basis a[2]!, reason)

private def literalWindow (e : Expr) : MetaM RecordedWindow := do
  let a ← fieldsOf e ``RecordedWindow.mk 2
  let basis ← literalString a[0]!
  let w ← fieldsOf a[1]! ``ProvisionWindow.mk 4
  return ⟨basis, ⟨← literalScope w[1]!, ← boundary basis w[2]!, ← literalOption (literalEnd basis) w[3]!⟩⟩

private def literalObject (e : Expr) : MetaM Objects.ObjectId := do
  return Objects.ObjectId.ofString (← literalString (mkApp (mkConst ``Objects.ObjectId.key) e))

private def readingObject (e : Expr) : MetaM ReadingObjectSpec := do
  let a ← fieldsOf e ``ReadingObjectSpec.mk 2
  return ⟨← literalName a[0]!, ← literalObject a[1]!⟩

private def readingProgram (e : Expr) : MetaM ClassificationReadingSpec := do
  let v ← whnf e
  if v.isAppOfArity ``ClassificationReadingSpec.classification 1 then
    return .classification (← readingObject v.appArg!)
  if v.isAppOfArity ``ClassificationReadingSpec.refinement 2 then
    return .refinement (← readingObject v.appFn!.appArg!) (← readingObject v.appArg!)
  let a ← fieldsOf v ``ClassificationReadingSpec.designation 3
  return .designation (← readingObject a[0]!) (← literalObject a[1]!) (← literalList readingObject a[2]!)

private def readingAlternative (e : Expr) : MetaM ReadingAlternative := do
  let a ← fieldsOf e ``ReadingAlternative.mk 3
  unless a[0]!.isConstOf ``ClassificationReadingSpec do throwError "wrong reading program family"
  return ⟨← literalName a[1]!, ← readingProgram a[2]!⟩

private def readingContext (e : Expr) : MetaM ReadingContextSpec := do
  let a ← fieldsOf e ``ReadingContextSpec.mk 3
  let ref ← fieldsOf a[1]! ``Edition.Reference.mk 2
  return ⟨← literalName a[0]!, ⟨← literalString ref[0]!, ← literalString ref[1]!⟩, ← literalWindow a[2]!⟩

private def rosterFor (e : Expr) : MetaM Readings := do
  let a ← fieldsOf e ``Readings.mk 6
  unless a[0]!.isConstOf ``ClassificationReadingSpec && a[1]!.isConstOf ``ReadingContextSpec do
    throwError "wrong reading roster family"
  let r : Readings := ⟨← literalList readingAlternative a[2]!, ← literalOption literalName a[3]!,
    ← literalWindow a[4]!, ← literalOption readingContext a[5]!⟩
  unless r.valid do throwError "invalid source readings"
  unless ← isDefEq e (toExpr r) do throwError "source readings changed during projection"
  return r

def classificationReadingsType (ty : Expr) : Bool :=
  ty.isAppOfArity ``Readings 2 && ty.appFn!.appArg!.isConstOf ``ClassificationReadingSpec &&
    ty.appArg!.isConstOf ``ReadingContextSpec

/-- A host can prebind a trusted imported constant under an authorized
source spelling. No evaluation of annotation terms or VM declarations. -/
def importedReadings (decl : Name) : MetaM Readings := do
  let ci ← getConstInfo decl
  unless ci.levelParams.isEmpty && classificationReadingsType ci.type do
    throwError "expected a typed Readings constant: {decl}"
  rosterFor (mkConst decl)

private def onlyGlobals (resolved : List (Name × List String)) : List Name :=
  resolved.filterMap fun (n,fields) => if fields.isEmpty then some n else none

/-- Register only nullary constructors of a marked model type, and only
if the existing Encode instance is definitionally an identity binding for
*every* local key. No constant evaluation, tactics, or authored macros. -/
private def closedEnum (ty : Name) (ctors : List Name) :
    Term.TermElabM (NameMap Closed.EnumValue) := do
  let mut members : NameMap Closed.EnumValue := {}
  for ctor in ctors do
    let c ← getConstInfoCtor ctor
    if c.numFields != 0 || c.numParams != 0 then return {}
    let id ← withLocalDeclD `key (mkConst ``Lean.Name) fun key => do
      let e ← mkAppM ``Encode.encode #[key,mkConst ctor]
      let ident ← whnf (← mkAppM ``SourcePayloadBinding.identity #[e])
      unless ident.isAppOfArity ``Option.some 2 do throwError "expected closed identity for {ty}"
      let .lit (.strVal s) ← whnf (mkApp (mkConst ``Objects.ObjectId.key) ident.appArg!) |
        throwError "expected literal identity for {ty}"
      let obj := Objects.ObjectId.ofString s
      let canonical ← mkAppM ``Encode.encode #[key,toExpr obj]
      unless ← isDefEq e canonical do throwError "enum {ty} carries more than a closed identity"
      return obj
    members := members.insert (Name.mkSimple ctor.getString!) ⟨ctor,id⟩
  return members

/-- Trusted module boundary only. Anonymous or projected terms cannot be
evaluated as expressions. References still require the source registry. -/
def moduleContext (cmd : Lean.Syntax) : Term.TermElabM (Closed.Context × NameMap Readings × Array Direct.Term) := do
  let env ← getEnv
  let opts ← getOptions
  let ns ← getCurrNamespace
  let opened ← getOpenDecls
  let resolve := fun n => onlyGlobals (ResolveName.resolveGlobalName env opts ns opened n)
  let mut knownEnums : NameMap (NameMap Closed.EnumValue) := {}
  -- Cache all outcomes, including ambiguity, only inside this command's scope.
  let mut globals : NameMap (List Name) := {}
  let mut extra : NameMap Objects.ObjectId := {}
  let mut rosters : NameMap Readings := {}
  let mut requests := #[]
  for stx in cmd.topDown do
    if let `(Lean.Parser.Term.structInstField| $n:ident := $v:term) := stx then
      if n.getId == `interpretations && !v.raw.isIdent then requests := requests.push v
    unless stx.isIdent do continue
    let id := stx.getId
    if globals.contains id then continue
    let candidates := resolve id
    globals := globals.insert id candidates
    let [n] := candidates | continue
    let some ci := env.find? n | continue
    if let .inductInfo info := ci then
      if !knownEnums.contains n && info.numParams == 0 && info.numIndices == 0 &&
          LegalModel.modelTag.hasTag env n then
        knownEnums := knownEnums.insert n (← closedEnum n info.ctors)
      continue
    unless ci.levelParams.isEmpty do continue
    if classificationReadingsType ci.type then
      rosters := rosters.insert id (← importedReadings n)
    else if ci.type.isConst && (← whnf ci.type).isConstOf ``CnLaw.Objects.ObjectId then
      let .lit (.strVal key) ← whnf (mkApp (mkConst ``CnLaw.Objects.ObjectId.key) (mkConst n)) |
        throwErrorAt stx "expected registered literal identity"
      extra := extra.insert n (Objects.ObjectId.ofString key)
  let lookup := fun n => match globals.find? n with
    | some candidates => candidates
    | none => resolve n
  let symbols : Name → Name → List Closed.Symbol := fun k n =>
    match lookup n with
    | [] => [Closed.Symbol.occurrence]
    | [resolved] =>
      match extra.find? resolved with
      | some obj => [.constant `CnLaw.Objects.ObjectId (Encode.encode k obj)]
      | none => Closed.constant k resolved
    | _ => []
  let enumerated := fun n ctor => (knownEnums.find? n).bind (·.find? ctor)
  return (⟨lookup,symbols,enumerated⟩,rosters,requests)

/-- Hand-declared boolean domains in synthetic fixtures still use their
own registered order. No edition ordering is inferred from a spelling. -/
def finiteDomain (ordinals : Expr) : MetaM (Nat × (Name → Option Nat)) := do
  let ty ← inferType ordinals
  unless ty.isAppOfArity ``CnLaw.Edition.EditionOrdinals 1 && ty.appArg!.isConstOf ``Bool do
    throwError "missing registered edition aliases"
  let size ← literalNat (← mkAppM ``CnLaw.Edition.EditionOrdinals.size #[ordinals])
  let mut table : NameMap Nat := {}
  for n in [``Bool.false,``Bool.true] do
    let o ← whnf (← mkAppM ``CnLaw.Edition.EditionOrdinals.ordinal? #[ordinals,mkConst n])
    if o.isAppOfArity ``Option.some 2 then
      table := table.insert (Name.mkSimple n.getString!) (← literalNat o.appArg!)
  return (size,fun n => table.find? n)

/-- Only a registered lookup can supply an interval. Suffixes stop at the
first gap. Explicit ranges must be contiguous and completely evidenced. -/
private def registeredWindow? {E T : Type} [DecidableEq E] [Hashable E]
    [DecidableEq T] [LT T] [DecidableRel ((· < ·) : T → T → Prop)]
    (lookup : Edition.PreparedWindowLookup E T) (first : Nat) (last : Option Nat) :
    Option RecordedWindow := do
  let rows := lookup.family.registered
  let start ← rows[first]?
  let editions ← match last with
    | none => pure (lookup.recordedFrom start.1)
    | some stop => do
      guard (first ≤ stop && stop < rows.length)
      pure (((rows.drop first).take (stop - first + 1)).map Prod.fst)
  let window ← lookup.retainedWindow? editions
  lookup.clock.recordedWindow? window

private def registeredReference? {E T : Type} [DecidableEq E] [Hashable E]
    (lookup : Edition.PreparedWindowLookup E T) (index : Nat) : Option Edition.Reference := do
  let row ← lookup.family.registered[index]?
  lookup.referenceFor? row.1

private def literalReference (e : Expr) : MetaM Edition.Reference := do
  let fields ← fieldsOf e ``Edition.Reference.mk 2
  return ⟨← literalString fields[0]!, ← literalString fields[1]!⟩

private def readWindow (lookup : Expr) (first : Nat) (last : Option Nat) : MetaM RecordedWindow := do
  let e ← mkAppM ``registeredWindow? #[lookup, toExpr first, toExpr last]
  let some w ← literalOption literalWindow e | throwError "missing contiguous source evidence"
  unless ← isDefEq e (toExpr (some w)) do throwError "source interval changed during projection"
  return w

private def bindInline (prepared : Name) (domain : Direct.Domain) (requests : Array Direct.Term) :
    MetaM Direct.Domain := do
  let lookup := mkConst prepared
  let specs ← match Direct.inlineReadingSpecs domain requests with
    | .ok result => pure result
    | .error msg => throwError "{msg}"
  let mut table := domain.inlineAt
  for (pos,spec) in specs do
    if table.contains pos then throwError "duplicate interpretation source position"
    let w ← readWindow lookup spec.window.first spec.window.last
    let registered := spec.context.bind fun request => match request with
      | .registered context => some context
      | .deadlinePolicy _ => none
    let context ← registered.mapM fun c => do
      let ref ← mkAppM ``registeredReference? #[lookup, toExpr c.edition]
      let some r ← literalOption literalReference ref | throwError "unregistered context"
      unless ← isDefEq ref (toExpr (some r)) do throwError "context reference changed during projection"
      return (r, ← readWindow lookup c.edition (some c.edition))
    match spec.materialize domain.instrument
        (fun req => if req = spec.window then some w else none)
        (fun i => if registered.map (·.edition) == some i then context else none) with
    | .error message => throwError "{message}"
    | .ok roster => table := table.insert pos roster
  return {domain with inlineAt := table}

/-- Official declaration projection. Only pre-existing registered domain
constants and the compiler's own literals reach the Lean kernel. -/
def articleData (stx : Lean.Syntax) : Term.TermElabM (Artifact.ArticleData × Expr) := do
  let id := mkIdentFrom stx[1] (Name.mkSimple "articleOrdinals")
  let ordName ← resolveGlobalConstNoOverload id.raw
  let ordinals := mkConst ordName
  let ns ← getCurrNamespace
  let (symbols,readings,requests) ← moduleContext stx
  let domain ← match (CnLaw.Edition.sourceAliasIndex.getState (← getEnv)).find? ordName with
    | some entries =>
      let d : Direct.Domain := ⟨entries.instrument,entries.size,entries.spellings.find?,symbols,readings,{}⟩
      if requests.isEmpty then pure d else bindInline entries.prepared d requests
    | none =>
      unless requests.isEmpty do throwErrorAt stx "inline interpretations require registered evidence"
      let (size,ordinal) ← finiteDomain ordinals
      let prepared := mkIdentFrom stx[1] (Name.mkSimple "articlePreparedWindows")
      let law ← Term.elabTerm (← `(($prepared).family.instrument)) (some (mkConst ``String))
      let .lit (.strVal inst) ← whnf law | throwError "unresolved instrument"
      let d : Direct.Domain := ⟨inst,size,ordinal,symbols,readings,{}⟩
      pure d
  let data ← match Direct.article domain stx ns with
    | .error e => throwErrorAt stx "{e}"
    | .ok result => pure result
  return (data, ordinals)

/-- Reify exactly the data accepted by the shared command and batch reader. -/
def articleExpr (stx : Lean.Syntax) : Term.TermElabM Expr := do
  let (data,ordinals) ← articleData stx
  projectArticle data ordinals

end CnLaw.Syntax.Static.Lower
