import CnLaw.Kernel.Entity.Organization.Reference
import CnLaw.Kernel.Syntax.Compiler.Address
import CnLaw.Kernel.Syntax.Tree.Data
import CnLaw.Kernel.Syntax.Source.Program
import CnLaw.Kernel.Entity.ObjectId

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

end CnLaw.Syntax.Static

/- Only author model *data*. No user macro expansion, command elaboration,
evaluation, term elaboration or dynamic typeclass lookup. -/
namespace CnLaw.Syntax.Static.Closed
open Lean

/-- The closed source annotations are read by both lowering and the
spelling advisory. Parsing a declared reading never certifies its
actual reference or selected endpoint. -/
abbrev AnnotationTerm := TSyntax `term
abbrev AnnotationResult := Except String

private def annotationBad {α : Type} (stx : Lean.Syntax) (msg : String) : AnnotationResult α :=
  .error s!"at byte {stx.getPos?.map (·.byteIdx)}: {msg}"

def nameLit (s : AnnotationTerm) : AnnotationResult Name := do
  unless s.raw.isOfKind `Lean.Parser.Term.quotedName do annotationBad s "expected literal name"
  let some n := s.raw[0].isNameLit? | annotationBad s "expected name"
  if n.isAnonymous then annotationBad s "empty reference"
  return n

def optName (s : AnnotationTerm) : AnnotationResult (Option Name) := do
  match s with
  | `(some $n:term) => return some (← nameLit n)
  | `(none) => return none
  | _ => annotationBad s "expected optional name"

def items {α : Type} (read : AnnotationTerm → AnnotationResult α) (s : AnnotationTerm) : AnnotationResult (List α) := do
  let `([$vs:term,*]) := s | annotationBad s "expected closed list"
  vs.getElems.toList.mapM read


def referentReading (s : AnnotationTerm) : AnnotationResult ReferentReading := do
  let `(⟨$k:term, $ts:term, $reason:str⟩) := s | annotationBad s "expected a referent reading"
  return ⟨← optName k, ← items nameLit ts, reason.getString⟩

def apposition (s : AnnotationTerm) : AnnotationResult ConfirmedApposition := do
  let `(some { supplement := $ref:term, reading := $kind:term }) := s | annotationBad s "invalid apposition"
  match kind with
  | `(.specifies) => return ⟨← nameLit ref, .specifies⟩
  | `(.identifies) => return ⟨← nameLit ref, .identifies⟩
  | _ => annotationBad kind "invalid apposition reading"

/-- A link is a deferred, NOT certified, occurrence. Only the existing
registry may discharge it for a particular selection and provenance. -/
inductive Field where
  | atom (binding : SourcePayloadBinding)
  | enumeration (binding : SourcePayloadBinding) (ctor : Name)
  | link (edge : Link)
  | distribution (mode : AdjunctDistribution)
  | label
  deriving DecidableEq

/-- A name in the trusted input environment. The dictionary is constructed
by the driver, never from a spelling asserted to exist by an author. -/
inductive Symbol where
  | constant (typeName : Name) (binding : SourcePayloadBinding)
  | occurrence

/-- A checked nullary constructor and its canonical encoded identity. -/
structure EnumValue where
  ctor : Name
  identity : Objects.ObjectId

structure Context where
  types : Name → List Name
  symbols : Name → Name → List Symbol
  enumerated : Name → Name → Option EnumValue := fun _ _ => none

private def single {α} (xs : List α) : Except String α :=
  match xs with
  | [one] => .ok one
  | [] => .error "unregistered name"
  | _ => .error "ambiguous name"

private def valueOf {α : Type} [Encode α] (k : Name) (v : α) : Field := .atom (Encode.encode k v)

private def scalar (k t : Name) (arg : Lean.Syntax) : Option Field := do
  guard (arg.isOfKind `Lean.Parser.Term.dotIdent && arg.getNumArgs == 2 && arg[1].isIdent)
  let ctor := arg[1].getId
  let t := if t == `CnLaw.Syntax.LexicalPredicateModifier then `CnLaw.Syntax.LexicalModifier else t
  match t, ctor with
  | `ArgumentStructure.ThetaRole, `patient => some (valueOf k (.patient : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `experiencer => some (valueOf k (.experiencer : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `stimulus => some (valueOf k (.stimulus : ArgumentStructure.ThetaRole))
  | `Aspect.ViewpointType, `imperfective => some (valueOf k (.imperfective : Aspect.ViewpointType))
  | `Aspect.ViewpointType, `perfective => some (valueOf k (.perfective : Aspect.ViewpointType))
  | `Aspect.ViewpointType, `perfect => some (valueOf k (.perfect : Aspect.ViewpointType))
  | `Aspect.ViewpointType, `prospective => some (valueOf k (.prospective : Aspect.ViewpointType))
  | `Aspect.Phasal, `cessation => some (valueOf k (.cessation : Aspect.Phasal))
  | `Aspect.Phasal, `inception => some (valueOf k (.inception : Aspect.Phasal))
  | `Aspect.Phasal, `continuation => some (valueOf k (.continuation : Aspect.Phasal))
  | `CnLaw.Syntax.LexicalModifier, `gradualChange => some (valueOf k (.gradualChange : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `stagedChange => some (valueOf k (.stagedChange : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `persistentProgression => some (valueOf k (.persistentProgression : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `extendedDuration => some (valueOf k (.extendedDuration : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `eventualCulmination => some (valueOf k (.eventualCulmination : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `furtherProgression => some (valueOf k (.furtherProgression : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `approximateExtent => some (valueOf k (.approximateExtent : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `markedDegree => some (valueOf k (.markedDegree : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `increasedRate => some (valueOf k (.increasedRate : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `autonomousDetermination => some (valueOf k (.autonomousDetermination : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `closeAssociation => some (valueOf k (.closeAssociation : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `principalFocus => some (valueOf k (.principalFocus : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `transformativeCharacter => some (valueOf k (.transformativeCharacter : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `evaluativeGreatness => some (valueOf k (.evaluativeGreatness : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `broadScope => some (valueOf k (.broadScope : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `sacredCharacter => some (valueOf k (.sacredCharacter : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `continuingRelevance => some (valueOf k (.continuingRelevance : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `additiveFocus => some (valueOf k (.additiveFocus : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `parallelApplication => some (valueOf k (.parallelApplication : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `unifiedDirection => some (valueOf k (.unifiedDirection : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `grassrootsCharacter => some (valueOf k (.grassrootsCharacter : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `massCharacter => some (valueOf k (.massCharacter : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `selfGovernanceCharacter => some (valueOf k (.selfGovernanceCharacter : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `localCharacter => some (valueOf k (.localCharacter : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `substantiveFocus => some (valueOf k (.substantiveFocus : LexicalModifier))
  | `CnLaw.Syntax.LexicalModifier, `coerciveExecution => some (valueOf k (.coerciveExecution : LexicalModifier))
  | `ModalForce, `necessity => some (valueOf k (.necessity : ModalForce))
  | `ModalForce, `weakNecessity => some (valueOf k (.weakNecessity : ModalForce))
  | `ModalForce, `possibility => some (valueOf k (.possibility : ModalForce))
  | `ModalFlavor, `epistemic => some (valueOf k (.epistemic : ModalFlavor))
  | `ModalFlavor, `deontic => some (valueOf k (.deontic : ModalFlavor))
  | `ModalFlavor, `bouletic => some (valueOf k (.bouletic : ModalFlavor))
  | `ModalFlavor, `circumstantial => some (valueOf k (.circumstantial : ModalFlavor))
  | `Tense.Connective.Relation, `before => some (valueOf k (.before : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `after => some (valueOf k (.after : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `asSoonAs => some (valueOf k (.asSoonAs : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `when_ => some (valueOf k (.when_ : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `whenever => some (valueOf k (.whenever : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `while_ => some (valueOf k (.while_ : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `asLongAs => some (valueOf k (.asLongAs : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `until_ => some (valueOf k (.until_ : Tense.Connective.Relation))
  | `Tense.Connective.Relation, `since => some (valueOf k (.since : Tense.Connective.Relation))
  | `Clause.Linking, `succession => some (valueOf k (.succession : Clause.Linking))
  | `Clause.Linking, `relativeTime => some (valueOf k (.relativeTime : Clause.Linking))
  | `Clause.Linking, `conditional => some (valueOf k (.conditional : Clause.Linking))
  | `Clause.Linking, `result => some (valueOf k (.result : Clause.Linking))
  | `Clause.Linking, `purpose => some (valueOf k (.purpose : Clause.Linking))
  | `Clause.Linking, `possibleConsequence => some (valueOf k (.possibleConsequence : Clause.Linking))
  | `Clause.Linking, `sameEventAddition => some (valueOf k (.sameEventAddition : Clause.Linking))
  | `Clause.Linking, `elaboration => some (valueOf k (.elaboration : Clause.Linking))
  | `Clause.Linking, `contrast => some (valueOf k (.contrast : Clause.Linking))
  | `Clause.Linking, `rejection => some (valueOf k (.rejection : Clause.Linking))
  | `Clause.Linking, `suggestion => some (valueOf k (.suggestion : Clause.Linking))
  | `Clause.Linking, `realManner => some (valueOf k (.realManner : Clause.Linking))
  | `Clause.Linking, `hypotheticalManner => some (valueOf k (.hypotheticalManner : Clause.Linking))
  | `CnLaw.Interpretation.AppositionReading, `exemplifies => some (valueOf k (.exemplifies : CnLaw.Interpretation.AppositionReading))
  | `CnLaw.Syntax.RelationClaims.Orientation, `directed => some (valueOf k (.directed : CnLaw.Syntax.RelationClaims.Orientation))
  | `CnLaw.Syntax.RelationClaims.Direction, `oneWay => some (valueOf k (.oneWay : CnLaw.Syntax.RelationClaims.Direction))
  | `CnLaw.Syntax.RelationClaims.Direction, `mutual => some (valueOf k (.mutual : CnLaw.Syntax.RelationClaims.Direction))
  | `CnLaw.VotingThreshold.DenominatorBase, `presentEligible => some (valueOf k (.presentEligible : CnLaw.VotingThreshold.DenominatorBase))
  | `CnLaw.Interpretation.EnumerationExtent, `exhaustive => some (valueOf k (.exhaustive : CnLaw.Interpretation.EnumerationExtent))
  | `ArgumentStructure.ThetaRole, `agent => some (valueOf k (.agent : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `goal => some (valueOf k (.goal : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `instrument => some (valueOf k (.instrument : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `recipient => some (valueOf k (.recipient : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `source => some (valueOf k (.source : ArgumentStructure.ThetaRole))
  | `ArgumentStructure.ThetaRole, `theme => some (valueOf k (.theme : ArgumentStructure.ThetaRole))
  | `Clause.Linking, `cause => some (valueOf k (.cause : Clause.Linking))
  | `Clause.Linking, `disjunction => some (valueOf k (.disjunction : Clause.Linking))
  | `Clause.Linking, `unorderedAddition => some (valueOf k (.unorderedAddition : Clause.Linking))
  | `CnLaw.Interpretation.AppositionReading, `identifies => some (valueOf k (.identifies : CnLaw.Interpretation.AppositionReading))
  | `CnLaw.Interpretation.AppositionReading, `specifies => some (valueOf k (.specifies : CnLaw.Interpretation.AppositionReading))
  | `CnLaw.Interpretation.EnumerationExtent, `nonExhaustive => some (valueOf k (.nonExhaustive : CnLaw.Interpretation.EnumerationExtent))
  | `CnLaw.LegalModel.ScopeQuantifier, `existential => some (valueOf k (.existential : CnLaw.LegalModel.ScopeQuantifier))
  | `CnLaw.LegalModel.ScopeQuantifier, `universal => some (valueOf k (.universal : CnLaw.LegalModel.ScopeQuantifier))
  | `CnLaw.NKind, `definition => some (valueOf k (.definition : CnLaw.NKind))
  | `CnLaw.NKind, `duty => some (valueOf k (.duty : CnLaw.NKind))
  | `CnLaw.NKind, `effect => some (valueOf k (.effect : CnLaw.NKind))
  | `CnLaw.NKind, `exemption => some (valueOf k (.exemption : CnLaw.NKind))
  | `CnLaw.NKind, `other => some (valueOf k (.other : CnLaw.NKind))
  | `CnLaw.NKind, `penalty => some (valueOf k (.penalty : CnLaw.NKind))
  | `CnLaw.NKind, `permission => some (valueOf k (.permission : CnLaw.NKind))
  | `CnLaw.NKind, `power => some (valueOf k (.power : CnLaw.NKind))
  | `CnLaw.NKind, `procedure => some (valueOf k (.procedure : CnLaw.NKind))
  | `CnLaw.NKind, `prohibition => some (valueOf k (.prohibition : CnLaw.NKind))
  | `CnLaw.NKind, `purpose => some (valueOf k (.purpose : CnLaw.NKind))
  | `CnLaw.NKind, `right => some (valueOf k (.right : CnLaw.NKind))
  | `CnLaw.NormativeAscription, `ascribes => some (valueOf k (.ascribes : CnLaw.NormativeAscription))
  | `CnLaw.NormativeBasis, `sourceRequired => some (valueOf k (.sourceRequired : CnLaw.NormativeBasis))
  | `CnLaw.PredicativeNominalContent, `beforeEvent => some (valueOf k (.beforeEvent : CnLaw.PredicativeNominalContent))
  | `CnLaw.PredicativeNominalContent, `conduct => some (valueOf k (.conduct : CnLaw.PredicativeNominalContent))
  | `CnLaw.PredicativeNominalContent, `duringEvent => some (valueOf k (.duringEvent : CnLaw.PredicativeNominalContent))
  | `CnLaw.PredicativeNominalContent, `untilEvent => some (valueOf k (.untilEvent : CnLaw.PredicativeNominalContent))
  | `CnLaw.PredicativeNominalContent, `underEventContext => some (valueOf k (.underEventContext : CnLaw.PredicativeNominalContent))
  | `CnLaw.Quantitative.Comparison, `eq => some (valueOf k (.eq : CnLaw.Quantitative.Comparison))
  | `CnLaw.Quantitative.Comparison, `ge => some (valueOf k (.ge : CnLaw.Quantitative.Comparison))
  | `CnLaw.Quantitative.Comparison, `gt => some (valueOf k (.gt : CnLaw.Quantitative.Comparison))
  | `CnLaw.Quantitative.Comparison, `le => some (valueOf k (.le : CnLaw.Quantitative.Comparison))
  | `CnLaw.Quantitative.Comparison, `lt => some (valueOf k (.lt : CnLaw.Quantitative.Comparison))
  | `CnLaw.Quantitative.IndefiniteCardinality, `unspecified => some (valueOf k (.unspecified : CnLaw.Quantitative.IndefiniteCardinality))
  | `CnLaw.Quantitative.Unit, `calendarDay => some (valueOf k (.calendarDay : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `calendarMonth => some (valueOf k (.calendarMonth : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `calendarYear => some (valueOf k (.calendarYear : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `calendarCentury => some (valueOf k (.calendarCentury : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `completedYear => some (valueOf k (.completedYear : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `count => some (valueOf k (.count : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `workingDay => some (valueOf k (.workingDay : CnLaw.Quantitative.Unit))
  | `CnLaw.Quantitative.Unit, `yuan => some (valueOf k (.yuan : CnLaw.Quantitative.Unit))
  | `CnLaw.Syntax.RelationClaims.Orientation, `symmetric => some (valueOf k (.symmetric : CnLaw.Syntax.RelationClaims.Orientation))
  | `CnLaw.Syntax.SourceOperation, `attribution => some (valueOf k (.attribution : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `booleanComplement => some (valueOf k (.booleanComplement : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `conjunction => some (valueOf k (.conjunction : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `disjunction => some (valueOf k (.disjunction : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `exactOfficeHolders => some (valueOf k (.exactOfficeHolders : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `inProvision => some (valueOf k (.inProvision : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `negation => some (valueOf k (.negation : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `sameObject => some (valueOf k (.sameObject : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `upperExtremum => some (valueOf k (.upperExtremum : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `lowerExtremum => some (valueOf k (.lowerExtremum : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `comparisonDomain => some (valueOf k (.comparisonDomain : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `comparisonScale => some (valueOf k (.comparisonScale : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `cohortMember => some (valueOf k (.cohortMember : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `partitivePortion => some (valueOf k (.partitivePortion : CnLaw.Syntax.SourceOperation))
  | `CnLaw.Syntax.SourceOperation, `unspecifiedDomain => some (valueOf k (.unspecifiedDomain : CnLaw.Syntax.SourceOperation))
  | `CnLaw.VotingThreshold.DenominatorBase, `totalEligible => some (valueOf k (.totalEligible : CnLaw.VotingThreshold.DenominatorBase))
  | `CnLaw.VotingThreshold.RatioTokenRole, `division => some (valueOf k (.division : CnLaw.VotingThreshold.RatioTokenRole))
  | `CnLaw.VotingThreshold.RatioTokenRole, `proportionHead => some (valueOf k (.proportionHead : CnLaw.VotingThreshold.RatioTokenRole))
  | `CnLaw.VotingThreshold.ThresholdKind, `ge => some (valueOf k (.ge : CnLaw.VotingThreshold.ThresholdKind))
  | `CnLaw.VotingThreshold.ThresholdKind, `gt => some (valueOf k (.gt : CnLaw.VotingThreshold.ThresholdKind))
  | _, _ => none

private def exactKind (s : Lean.Syntax) : Option CnLaw.NKind :=
  match s with
  | `(.duty) => some .duty
  | `(.prohibition) => some .prohibition
  | `(.permission) => some .permission
  | `(.power) => some .power
  | `(.right) => some .right
  | `(.exemption) => some .exemption
  | `(.definition) => some .definition
  | `(.penalty) => some .penalty
  | `(.effect) => some .effect
  | `(.procedure) => some .procedure
  | `(.purpose) => some .purpose
  | `(.other) => some .other
  | _ => none

private def objectValue (ctx : Context) (k : Name) (arg : Lean.Syntax) :
    Except String Field := do
  let obj := Objects.ObjectId.ofString
  match arg with
  | `((.organizationType ⟨$a:str⟩)) =>
    return valueOf k (Objects.ObjectRef.organizationType ⟨a.getString⟩)
  | `((.object ⟨$a:str⟩)) =>
    return valueOf k (Objects.ObjectRef.object (obj a.getString))
  | `((.category ⟨$a:str⟩ ⟨$b:str⟩)) =>
    return valueOf k (Objects.ObjectRef.category (obj a.getString) (obj b.getString))
  | `((.object $a:ident)) =>
    let .occurrence ← single (ctx.symbols k a.getId) | throw "expected a source identity"
    return .link (.alias k a.getId .specific)
  | `((.category $a:ident ⟨$b:str⟩)) =>
    let .occurrence ← single (ctx.symbols k a.getId) | throw "expected a classification system"
    return .link (.alias k a.getId (.categoryDeclaration (obj b.getString)))
  | `((.category $a:ident $b:ident)) =>
    let .occurrence ← single (ctx.symbols k a.getId) | throw "expected a classification system"
    let .occurrence ← single (ctx.symbols k b.getId) | throw "expected a category occurrence"
    return .link (.alias k b.getId (.category a.getId))
  | _ => throw "invalid closed object reference"

def dependency (tag : Ident) : Except String UD.DepRel :=
  match nativeDependency? tag.getId with
  | some relation => .ok relation
  | none => throw "unknown DepRel"

private def depTerm (s : Lean.Syntax) : Except String UD.DepRel := do
  unless s.isOfKind `Lean.Parser.Term.dotIdent && s[1].isIdent do throw "expected dependency"
  dependency ⟨s[1]⟩

private def criterionUnit (s : Lean.Syntax) : Except String Quantitative.Unit := do
  match s with
  | `(.calendarDay) => return .calendarDay
  | `(.calendarMonth) => return .calendarMonth
  | `(.calendarYear) => return .calendarYear
  | `(.calendarCentury) => return .calendarCentury
  | `(.completedYear) => return .completedYear
  | `(.count) => return .count
  | `(.workingDay) => return .workingDay
  | `(.yuan) => return .yuan
  | _ => throw "unknown unit"

private def criterion (arg : Lean.Syntax) : Except String Quantitative.QuantityCriterion := do
  match arg with
  | `((.exact ⟨$cmp:term, $n:num, $unit:term, ⟨$a:str, $b:str⟩⟩)) =>
    let op : Quantitative.Comparison ← match cmp with
      | `(.gt) => pure .gt
      | `(.ge) => pure .ge
      | `(.eq) => pure .eq
      | `(.lt) => pure .lt
      | `(.le) => pure .le
      | _ => throw "invalid numeric comparison"
    return .exact ⟨op,n.getNat,← criterionUnit unit.raw,⟨a.getString,b.getString⟩⟩
  | `((.qualitative $unit:term ⟨$a:str, $b:str⟩)) =>
    return .qualitative (← criterionUnit unit.raw) ⟨a.getString,b.getString⟩
  | _ => throw "unsupported criterion, unit or basis"

private def referent (arg : Lean.Syntax) : Except String ReferentConstraint := do
  match arg with
  | `((.sameFromDependency $rel:term)) => return .sameFromDependency (← depTerm rel.raw)
  | `((.distinctFromDependency $rel:term)) => return .distinctFromDependency (← depTerm rel.raw)
  | `((.sameFromSource $n:term)) =>
    unless n.raw.isOfKind `Lean.Parser.Term.quotedName do throw "expected a name literal"
    let some ref := n.raw[0].isNameLit? | throw "expected a literal occurrence name"
    if ref.isAnonymous then throw "empty occurrence name"
    return .sameFromSource ref
  | `((.complementFromSource $n:term)) =>
    unless n.raw.isOfKind `Lean.Parser.Term.quotedName do throw "expected a name literal"
    let some ref := n.raw[0].isNameLit? | throw "expected a literal occurrence name"
    if ref.isAnonymous then throw "empty occurrence name"
    return .complementFromSource ref
  | `(.currentInstrument) => return .currentInstrument
  | `(.precedingSentence) => return .precedingSentence
  | `(.discoursePerspective) => return .discoursePerspective
  | _ => throw "unsupported referent constraint"

private def resolveType (ctx : Context) (ty : Lean.Syntax) : Except String Name := do
  match ty with
  | `(($id:ident)) | `($id:ident) => single (ctx.types id.getId)
  | `($id:ident true true) =>
    let t ← single (ctx.types id.getId)
    unless t == `CnLaw.NumericComparison do throw "unsupported indexed type"
    return `CnLaw.Quantitative.Comparison
  | _ => throw "expected a registered closed type"

private def readValue (ctx : Context) (k : Name) (decl : Option Name)
    (arg : Lean.Syntax) : Except String Field := do
  if arg.isIdent then
    let id := arg.getId
    match ← single (ctx.symbols k id) with
    | .constant t b =>
      if decl.any (· != t) then throw "wrong constant type"
      unless b.declaration == some k do throw "constant at wrong occurrence"
      return .atom b
    | .occurrence =>
      if decl == some `CnLaw.Objects.ObjectId && !id.getPrefix.isAnonymous then
        return .link (.alias k id .identity)
      if decl.isSome then throw "not a value of the declared type"
      if id.getPrefix.isAnonymous then return .link (.descendant k (k.getPrefix ++ id))
      return .link (.alias k id)
  let some t := decl | throw "untyped closed value"
  if let some scalarField := scalar k t arg then return scalarField
  if arg.isOfKind `Lean.Parser.Term.dotIdent && arg[1].isIdent then
    if let some v := ctx.enumerated t arg[1].getId then
      return .enumeration (Encode.encode k v.identity) v.ctor
  match t with
  | `CnLaw.Syntax.SourceOperation =>
    let `((.attribution (some $arity:num))) := arg | throw "unsupported operation"
    return valueOf k (SourceOperation.attribution (some arity.getNat))
  | `CnLaw.VotingThreshold.RatioThreshold =>
    let `(⟨$n:num, $d:num, $kind:term⟩) := arg | throw "expected threshold literals"
    let comparison : VotingThreshold.ThresholdKind ← match kind with
      | `(.ge) => pure .ge
      | `(.gt) => pure .gt
      | _ => throw "invalid lower threshold"
    return valueOf k (VotingThreshold.RatioThreshold.mk n.getNat d.getNat comparison)
  | `CnLaw.LegalModel.RelationalNormEffect =>
    let `(⟨$m:term, $dist:term⟩) := arg | throw "expected modality and distribution"
    let some kind := exactKind m.raw | throw "invalid modality"
    let quantifier : Option LegalModel.ScopeQuantifier ← match dist with
      | `(none) => pure none
      | `(some .universal) => pure (some .universal)
      | `(some .existential) => pure (some .existential)
      | _ => throw "unsupported quantifier"
    return valueOf k (LegalModel.RelationalNormEffect.mk kind quantifier)
  | `CnLaw.Objects.ObjectId =>
    let `(⟨$txt:str⟩) := arg | throw "expected literal identity"
    return valueOf k (Objects.ObjectId.ofString txt.getString)
  | `CnLaw.LegalModel.PositionId =>
    let `(⟨$txt:str⟩) := arg | throw "expected literal position"
    return valueOf k (LegalModel.PositionId.mk txt.getString)
  | `Nat =>
    let some n := arg.isNatLit? | throw "expected natural literal"
    return valueOf k n
  | `CnLaw.Quantitative.OrdinalIndex =>
    let `(⟨$number:num⟩) := arg | throw "expected literal ordinal index"
    if number.getNat == 0 then throw "ordinal index must be positive"
    return valueOf k (⟨number.getNat⟩ : CnLaw.Quantitative.OrdinalIndex)
  | `CnLaw.Objects.ObjectRef => objectValue ctx k arg
  | `CnLaw.LegalModel.SimpleNormEffect =>
    let `(⟨$modality:term⟩) := arg | throw "expected a simple modality"
    let some kind := exactKind modality.raw | throw "invalid modality"
    return valueOf k (LegalModel.SimpleNormEffect.mk kind)
  | `CnLaw.LegalModel.NamedNormativePosition =>
    let `({ identity := ⟨$txt:str⟩, kind := $modality:term }) := arg |
      throw "expected precisely identity and kind"
    let some kind := exactKind modality.raw | throw "invalid position kind"
    return valueOf k ({ identity := Objects.ObjectId.ofString txt.getString, kind } :
      LegalModel.NamedNormativePosition)
  | `CnLaw.LawSource.LawIdentity =>
    let value : CnLaw.LawSource.LawIdentity ← match arg with
      | `((.registered $id:str)) =>
        if id.getString.trimAscii.isEmpty then throw "empty registered law key"
        else pure (.registered id.getString)
      | `((.pending $key:str $title:str)) =>
        if key.getString.trimAscii.isEmpty || title.getString.trimAscii.isEmpty then
          throw "empty pending law identity"
        else pure (.pending key.getString title.getString)
      | _ => throw "expected literal instrument identity"
    return valueOf k value
  | `CnLaw.Syntax.ReferentConstraint => return valueOf k (← referent arg)
  | `CnLaw.Quantitative.QuantityCriterion => return valueOf k (← criterion arg)
  | `CnLaw.NormativeTrigger =>
    let `((.authorizedExercise $modality:term)) := arg | throw "invalid normative trigger"
    let some kind := exactKind modality.raw | throw "invalid consequent"
    return valueOf k (CnLaw.NormativeTrigger.authorizedExercise kind)
  | `CnLaw.Syntax.AdjunctDistribution =>
    match arg with
    | `(.distributive) => return .distribution .distributive
    | `(.collective) => return .distribution .collective
    | `(.unresolved) => return .distribution .unresolved
    | _ => throw "invalid distribution"
  | _ => throw "unsupported type or constructor"

def field (ctx : Context) (k : Name) (ty v : Option Lean.Syntax) :
    Except String Field := do
  if k.isAnonymous then throw "missing model key"
  let some arg := v | do
    if ty.isSome then throw "typed declaration without a value"
    return .label
  if ty.isNone then
    if let `(($inner:term : $annotation:term)) := arg then
      return ← readValue ctx k (some (← resolveType ctx annotation.raw)) inner.raw
  readValue ctx k (← ty.mapM (resolveType ctx)) arg

def constant (k : Name) : Name → List Symbol
  | `CnLaw.Objects.RelationClaims.Category.organizationRef => [.constant `CnLaw.Objects.ObjectRef (Encode.encode k CnLaw.Objects.RelationClaims.Category.organizationRef)]
  | `CnLaw.Objects.RelationClaims.Category.personRef => [.constant `CnLaw.Objects.ObjectRef (Encode.encode k CnLaw.Objects.RelationClaims.Category.personRef)]
  | `CnLaw.Objects.RelationClaims.Category.socialClassRef => [.constant `CnLaw.Objects.ObjectRef (Encode.encode k CnLaw.Objects.RelationClaims.Category.socialClassRef)]
  | `CnLaw.NKind.definition => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.definition)]
  | `CnLaw.NKind.duty => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.duty)]
  | `CnLaw.NKind.effect => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.effect)]
  | `CnLaw.NKind.exemption => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.exemption)]
  | `CnLaw.NKind.other => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.other)]
  | `CnLaw.NKind.penalty => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.penalty)]
  | `CnLaw.NKind.permission => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.permission)]
  | `CnLaw.NKind.power => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.power)]
  | `CnLaw.NKind.procedure => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.procedure)]
  | `CnLaw.NKind.prohibition => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.prohibition)]
  | `CnLaw.NKind.purpose => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.purpose)]
  | `CnLaw.NKind.right => [.constant `CnLaw.NKind (Encode.encode k CnLaw.NKind.right)]
  | `Bool.false => [.constant `Bool (Encode.encode k false)]
  | `CnLaw.VotingThreshold.strictHalf => [.constant `CnLaw.VotingThreshold.RatioThreshold (Encode.encode k CnLaw.VotingThreshold.strictHalf)]
  | `Bool.true => [.constant `Bool (Encode.encode k true)]
  | _ => []


end CnLaw.Syntax.Static.Closed
