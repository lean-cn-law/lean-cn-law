import CnLaw.Kernel.Syntax.Model.SourcePayload
import Linglib.Syntax.Tree.Cat.Basic
import Linglib.Data.UD.DepRel.Basic
import Linglib.Semantics.ClauseLinking.Basic

/-! Typed static grammar and legal payload. Evaluation and evidence
are deliberately outside the author import boundary. -/
namespace CnLaw.Syntax

/-- Whether a modifier of a whole coordination also applies to each conjunct.
Unresolved or collective attachment does not justify per-conjunct propagation. -/
inductive AdjunctDistribution where
  | distributive | collective | unresolved
  deriving DecidableEq, Repr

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
structure ReadingAlternative where
  key : Lean.Name
  program : ClassificationReadingSpec
  deriving DecidableEq

/-- Exact registered context reference; no source quotation is copied. -/
structure ReadingContextSpec where
  term : Lean.Name
  edition : CnLaw.Edition.Reference
  window : CnLaw.TemporalValidity.RecordedWindow
  deriving DecidableEq

structure Readings where
  alternatives : List ReadingAlternative
  preferred : Option Lean.Name
  window : CnLaw.TemporalValidity.RecordedWindow
  context : Option ReadingContextSpec := none
  deriving DecidableEq

def Readings.keys (r : Readings) : List Lean.Name :=
  r.alternatives.map (·.key)

def Readings.valid (r : Readings) : Bool :=
  r.keys.length ≥ 2 && r.keys.all (!·.isAnonymous) && r.keys.Nodup &&
    r.preferred.all (r.keys.contains ·) && r.window.validInterval &&
    r.context.all (fun context => context.window.validInterval && !context.term.isAnonymous) &&
    r.alternatives.all (fun a => match a.program with
      | .designation .. => r.context.isSome
      | _ => true)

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
  | alternatives (roster : Readings)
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

/-- Optional attachment facts are independent of a review rendering. -/
structure Attachment where
  syntaxRef : Option Lean.Name := none
  syntaxCandidates : List LocalSyntaxCandidate := []
  confirmedApposition : Option ConfirmedApposition := none
  pairedWith : Option Lean.Name := none
  controlledSubject : Bool := false
  controlledSubjectFrom : Option Lean.Name := none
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
