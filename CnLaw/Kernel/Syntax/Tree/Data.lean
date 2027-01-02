import CnLaw.Kernel.Normative.Conditions
import CnLaw.Kernel.Syntax.Model.SourcePayload
import CnLaw.Kernel.Syntax.Tree.Coordination.Basic
import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic
import Linglib.Semantics.ClauseLinking.Basic

/-! Typed static grammar and legal payload. Evaluation and evidence
are deliberately outside the author import boundary. -/
-- The prior-knowledge anchor is one closed static interpretation choice.
-- Its calculation lives in the existing deadline proof module, not here.
namespace CnLaw.Syntax.NodeCompetition
inductive PriorKnowledgeAnchor where
  | opening
  | openingNotice
  deriving DecidableEq, BEq
end CnLaw.Syntax.NodeCompetition

namespace CnLaw.Syntax

/-- A non-default attachment. An empty modifier list refers to the host
constituent; a modifier with several references joins those source pieces. -/
structure LocalSyntaxCandidate where
  key : Option Lean.Name := none
  modifiers : List (List Lean.Name) := []
  /-- One current attachment target for each modifier group, in the same order.
  When modifiers is empty, supply one current target for the host. -/
  fromTargets : List Lean.Name := []
  target : Lean.Name
  reason : String
  deriving Repr

/-- A confirmed specification of this actual nominal occurrence by
a syntactically displaced appositive. Unlike LocalSyntaxCandidate this
is the selected source relation, not a hypothetical attachment. -/
structure ConfirmedApposition where
  supplement : Lean.Name
  reading : CnLaw.Interpretation.AppositionReading
  deriving Repr

namespace Static

deriving instance DecidableEq for LegalModel.ReviewScopeFacet

/-- Closed interpretation data. The existing temporal classification
interpreter, not the author, supplies its judgment. -/
structure ReadingObjectSpec where
  term : Lean.Name
  identity : CnLaw.Objects.ObjectId
  deriving DecidableEq

inductive ClassificationReadingSpec where
  | classification (concept : ReadingObjectSpec)
  | refinement (concept refinement : ReadingObjectSpec)
  | designation (subject : ReadingObjectSpec) (property : CnLaw.Objects.ObjectId)
      (concepts : List ReadingObjectSpec)
  deriving DecidableEq

/-- Legal alternatives are identified independently of any evaluator
or legal argument offered in support of one of them. -/
structure ReadingAlternative (Program : Type := ClassificationReadingSpec) where
  key : Lean.Name
  program : Program
  deriving DecidableEq

/-- Exact registered context reference; no source quotation is copied. -/
structure ReadingContextSpec where
  term : Lean.Name
  edition : CnLaw.Edition.Reference
  window : CnLaw.TemporalValidity.RecordedWindow
  deriving DecidableEq

structure Readings (Program : Type := ClassificationReadingSpec)
    (Context : Type := ReadingContextSpec) where
  alternatives : List (ReadingAlternative Program)
  preferred : Option Lean.Name
  window : CnLaw.TemporalValidity.RecordedWindow
  context : Option Context := none
  deriving DecidableEq

def Readings.keys {Program Context : Type} (r : Readings Program Context) : List Lean.Name :=
  r.alternatives.map (·.key)

def Readings.validWith {Program Context : Type} (r : Readings Program Context)
    (validProgram : Program → Bool) (validContext : Context → Bool) : Bool :=
  r.keys.length ≥ 2 && r.keys.all (!·.isAnonymous) && r.keys.Nodup &&
    r.preferred.all (r.keys.contains ·) && r.window.validInterval &&
    r.context.all validContext &&
    r.alternatives.all (fun a => validProgram a.program)

def Readings.valid (r : Readings) : Bool :=
  r.validWith (fun program => match program with
    | .designation .. => r.context.isSome
    | _ => true)
    (fun context => context.window.validInterval && !context.term.isAnonymous)

/-- The condition interpretation changes only the operator at one named
source group. Its actual operands come from the selected source tree. -/
structure GroupingReadingSpec where
  target : Lean.Name
  operation : ConditionGrouping
  deriving DecidableEq

/-- Interpretive support is independent of the program's result. A document
description is metadata, never a source authenticity proof. -/
structure SupportedReadingProgram (Program : Type) where
  program : Program
  methods : List CnLaw.Interpretation.Method
  basis : CnLaw.Interpretation.AuthorityBasis
  status : CnLaw.Interpretation.CandidateStatus
  deriving DecidableEq

abbrev GroupingReadings := Readings (SupportedReadingProgram GroupingReadingSpec)

def GroupingReadingSpec.valid (p : GroupingReadingSpec) : Bool :=
  !p.target.isAnonymous && [ConditionGrouping.all,.any].contains p.operation

/-- This phase admits only doctrinal hypotheses. Neither a declared method
nor a successful opposition proof makes such a reading current. -/
def GroupingReadings.valid (r : GroupingReadings) : Bool :=
  r.preferred.isNone && r.context.isNone &&
    r.validWith (fun a => a.program.valid && !a.methods.isEmpty && a.methods.Nodup &&
      a.basis.kind == .doctrinalOpinion && !a.basis.sourceTitle.isEmpty &&
      a.status == .unverified) (fun _ => true) &&
    (r.alternatives.map (·.program.program.target)).eraseDups.length == 1 &&
    (r.alternatives.map (·.program.program.operation)).Nodup

/-- Documentary support is an independently checkable reference, never an
assertion that the source is authoritative or currently in force. -/
structure DocumentaryPin where
  url : String
  published : Nat
  excerpts : List (String × String)
  deriving DecidableEq

def DocumentaryPin.valid (p : DocumentaryPin) : Bool :=
  p.url.startsWith "https://" && p.published > 0 &&
    !p.excerpts.isEmpty && (p.excerpts.map (·.1)).Nodup &&
    p.excerpts.all (fun (locus,excerpt) => !locus.isEmpty && !excerpt.isEmpty)

structure DeadlineReadingSpec where
  target : Lean.Name
  priorAnchor : CnLaw.Syntax.NodeCompetition.PriorKnowledgeAnchor
  support : DocumentaryPin
  deriving DecidableEq

/-- A common, explicitly sourced period policy applies to the complete
deadline roster, not independently to individual anchor alternatives. -/
structure DeadlinePeriodPolicy where
  startRule : CnLaw.TimePeriod.StartRule
  holidayPolicy : CnLaw.TimePeriod.HolidayPolicy
  basis : DocumentaryPin
  deriving DecidableEq

abbrev DeadlineReadings :=
  Readings (SupportedReadingProgram DeadlineReadingSpec) DeadlinePeriodPolicy

def DeadlineReadings.valid (r : DeadlineReadings) : Bool :=
  r.preferred.isNone && r.context.isSome &&
    r.validWith (fun a => !a.program.target.isAnonymous && a.program.support.valid &&
      !a.methods.isEmpty && a.methods.Nodup && !a.basis.sourceTitle.isEmpty &&
      a.basis.effectiveDate.isNone && a.basis.endDate.isNone &&
      ((a.status == .unverified && a.basis.kind == .doctrinalOpinion) ||
       (a.status == .counterfactual && a.basis.kind == .counterfactualOrDraft)))
      (fun policy => policy.basis.valid) &&
    (r.alternatives.map (·.program.program.target)).eraseDups.length == 1 &&
    (r.alternatives.map (·.program.program.priorAnchor)).Nodup

/-- One source declaration, with one canonical roster of a single typed
program family. Additional families extend this sum, not the classifier. -/
inductive ReadingDeclaration where
  | classification (roster : Readings ClassificationReadingSpec)
  | conditionGrouping (roster : GroupingReadings)
  | eventDeadline (roster : DeadlineReadings)
  deriving DecidableEq

def ReadingDeclaration.valid : ReadingDeclaration → Bool
  | .classification r => r.valid
  | .conditionGrouping r => GroupingReadings.valid r
  | .eventDeadline r => DeadlineReadings.valid r


/-- The same identity may be used as a specific referent, or as
a category within an expressly identified classification system. -/
inductive AliasView where
  | unchanged | identity | specific | category (system : Lean.Name)
  /-- A category's own literal key is declared in the source-referenced
  system (`Link.alias.target`). This is not a membership judgment. -/
  | categoryDeclaration (key : CnLaw.Objects.ObjectId)
  deriving DecidableEq

/-- The declared use is retained even when several references happen to
resolve to the same legal identity. -/
inductive Link where
  | alternatives (roster : ReadingDeclaration)
  | descendant (localKey target : Lean.Name)
  | alias (localKey target : Lean.Name) (view : AliasView := .unchanged)
  | exported (target : Lean.Name)
  | term (target : Lean.Name)
  | temporalConcept (target : Lean.Name)
  | termAtType (target : Lean.Name)
  | parent (levels : Nat)
  | inherited (target : Lean.Name)
  | quantifiedObjects (target : Lean.Name)
  deriving DecidableEq

/-- An explicit reading is local to the occurrence. The default has
no key. Parties and categories remain distinct source arguments. -/
structure ReferentReading where
  key : Option Lean.Name
  targets : List Lean.Name
  reason : String
  deriving DecidableEq

deriving instance DecidableEq for LocalSyntaxCandidate
deriving instance DecidableEq for ConfirmedApposition

/-- A genuinely omitted grammatical argument is an explicit reference to
an actual earlier source occurrence. It is not a fabricated lexical node. -/
structure ArgumentSource where
  role : UD.DepRel
  target : Lean.Name
  deriving DecidableEq

/-- A deadline set by a source predicate and a later source expression
referring to its expiry. Neither marker supplies a calendar value. -/
inductive DeadlineSource where
  | specifiedBy (governor : Lean.Name)
  | expiredFrom (deadline : Lean.Name)
  deriving DecidableEq

/-- Optional attachment facts are independent of a review rendering. -/
structure Attachment where
  /-- Explicit structural names on this actual occurrence, not semantic model fields. -/
  syntaxRefs : List Lean.Name := []
  syntaxCandidates : List LocalSyntaxCandidate := []
  confirmedApposition : Option ConfirmedApposition := none
  pairedWith : Option Lean.Name := none
  controlledSubject : Bool := false
  controlledSubjectFrom : Option Lean.Name := none
  argumentSources : List ArgumentSource := []
  deadlineSource : Option DeadlineSource := none
  scope : List (String × String) := []
  deriving DecidableEq

inductive Projection where
  | property | measure | nominalList
  deriving DecidableEq

structure Label where
  category : PhraseStructure.Cat
  dependency : Option UD.DepRel := none
  adjunction : Bool := false
  distribution : AdjunctDistribution := .unresolved
  references : List Link := []
  facets : List LegalModel.ReviewScopeFacet := []
  slot : Option SourceRelationSlot := none
  readings : List ReferentReading := []
  details : Attachment := {}
  link : Option Clause.Linking := none
  address : Option LawSource.ArticlePosition := none
  segments : List (Lean.Name × List String) := []
  expected : List (Lean.Name × Projection) := []
  deriving DecidableEq

abbrev Bindings := List SourcePayloadBinding

end Static
end CnLaw.Syntax
