import Linglib.Semantics.ClauseLinking.Basic
import Linglib.Data.UD.UPOS.Basic
import Linglib.Semantics.Aspect.Viewpoint.Types
import Linglib.Semantics.Aspect.Phasal.Defs
import Linglib.Semantics.Tense.Connective.Types
import Linglib.Semantics.Modality.ForceFlavor.Types
import CnLaw.Kernel.Syntax.Reference.PredicativeReference
import CnLaw.Kernel.Normative.Effect.Types
import CnLaw.Kernel.Quantitative.QuantityCriteria
import Linglib.Semantics.ArgumentStructure.EntailmentProfile.ThetaRole.Basic

import CnLaw.Kernel.Quantitative.VotingThreshold
import CnLaw.Kernel.Logic.Quantifier
import CnLaw.Kernel.Interpretation.Model.SourceData

namespace CnLaw.Syntax
open CnLaw.LegalModel

/-- A legal relation's identity, participant role or attribute is a
semantic annotation of its actual source node. These keys are independent
of linguistic dependencies: a grammatical subject need not be an actor. -/
inductive SourceRelationSlot where
  | identity
  | participant (role : CnLaw.Objects.ObjectId)
  | attribute (key : CnLaw.Objects.ObjectId)
  deriving DecidableEq, BEq

namespace RelationClaims
/-- The reference role is separate from the direction in which observations
may be recorded. Symmetry is an interpretation, never a lexical default. -/
inductive Orientation where
  | directed | symmetric
  deriving DecidableEq, BEq

/-- Alternative directions describe observations of the same proposition.
A missing direction is not a negative fact, and conflicting answers stay unknown. -/
def Orientation.observation (orientation : Orientation)
    (direct reverse : CnLaw.Organization.FactStatus) : CnLaw.Organization.FactStatus :=
  if orientation == .directed then direct else
  match direct, reverse with
  | .undetermined, other | other, .undetermined => other
  | a, b => if a == b then a else .undetermined
/-- Required performance in two directions is not symmetric observation of
one proposition. Each direction has independent factual evidence. -/
inductive Direction where
  | oneWay | mutual
  deriving DecidableEq, BEq, Repr

end RelationClaims

/-- Declarative operators have no curried arguments or author callbacks.
The arity, if specified, counts property operands, excluding the subject. -/
inductive SourceOperation where
  | conjunction | disjunction | negation | booleanComplement
  | attribution (arity : Option Nat := none)
  | inProvision | sameObject | exactOfficeHolders
  -- Extremal order is not a numerical threshold or a unique winner.
  | upperExtremum | lowerExtremum | comparisonDomain | comparisonScale
  -- A member of a cohort is not a proportional portion of a whole.
  | cohortMember | partitivePortion
  /-- A source restricts the assertion to a domain whose actual identity
  or boundary it does not supply. Not numerical extent, universal scope,
  or an observation that the restriction is satisfied. -/
  | unspecifiedDomain
  deriving DecidableEq, BEq

def SourceOperation.isExtremum : SourceOperation → Bool
  | .upperExtremum | .lowerExtremum => true
  | _ => false

def SourceOperation.isDegreeRole : SourceOperation → Bool
  | .upperExtremum | .lowerExtremum | .comparisonDomain | .comparisonScale => true
  | .cohortMember | .partitivePortion => true
  | _ => false

/-- A lexical description of progression, duration, extent, rate,
qualitative manner, focus or nominal characterization. These distinctions are explicitly interpreted at the source. They do
not specify a numerical threshold, absolute date, legal modality, or fact
about a concrete event. In particular, persistent progression does not
assert that every instant is observed or uninterrupted. -/
inductive LexicalModifier where
  | gradualChange | stagedChange | persistentProgression | extendedDuration
  | eventualCulmination | furtherProgression | approximateExtent | markedDegree | increasedRate
  | autonomousDetermination | closeAssociation | principalFocus
  | transformativeCharacter | evaluativeGreatness | broadScope | sacredCharacter
  | continuingRelevance | additiveFocus | parallelApplication | unifiedDirection | substantiveFocus
  /-- Coercive execution describes the manner of an actual act, not its legal authority. -/
  | coerciveExecution
  | grassrootsCharacter | massCharacter | selfGovernanceCharacter | localCharacter
  deriving DecidableEq, BEq

/-- Former predicate-only name remains the same type. -/
abbrev LexicalPredicateModifier := LexicalModifier

/-- A nominal characterization is not an event manner, numerical degree,
actual membership, verified fact or independently enacted modality. -/
def LexicalModifier.isNominal : LexicalModifier → Bool
  | .transformativeCharacter | .evaluativeGreatness | .broadScope | .sacredCharacter
  | .grassrootsCharacter | .massCharacter | .selfGovernanceCharacter | .localCharacter => true
  | _ => false

/-- A typed nominal description has its actual lexical modification
role. The noun modifiers here are not broad permissions to attach any
adjectival quality to arbitrary nouns. The source carries no conclusion
about rank, membership, powers or a named place. -/
def LexicalModifier.acceptsNominalRole (m : LexicalModifier)
    (pos : UD.UPOS) (role : Option UD.DepRel) : Bool :=
  (m.isNominal && pos == .ADJ && role == some .amod) ||
    ((m == .grassrootsCharacter || m == .selfGovernanceCharacter) &&
      pos == .NOUN && role == some .nmod)

/-- A value of a recognized, independent legal semantic type. This is
not an ObjectId or a grammatical role; the source binding carries the
actual typed value without relying on a declaration's spelling. -/
inductive SourceAtomicMeaning where
  | operation (value : SourceOperation)
  | simpleEffect (value : CnLaw.NKind)
  | linking (value : Clause.Linking)
  | orientation (value : RelationClaims.Orientation)
  | relationDirection (value : RelationClaims.Direction)
  | boolean (value : Bool)
  | quantifier (value : ScopeQuantifier)
  | quantity (value : CnLaw.Quantitative.QuantityCriterion)
  | quantityMagnitude (value : Nat)
  | indefiniteCardinality (value : CnLaw.Quantitative.IndefiniteCardinality)
  | quantityUnit (value : CnLaw.Quantitative.Unit)
  | relationalEffect (kind : CnLaw.NKind) (distribution : Option ScopeQuantifier)
  | modality (value : CnLaw.NKind)
  | ascription (value : CnLaw.NormativeAscription)
  | legalBasis (value : CnLaw.NormativeBasis)
  | normativeTrigger (value : CnLaw.NormativeTrigger)
  -- The lexical predication determines its understood participant role;
  -- a grammatical subject is not automatically the agent.
  | participantRole (value : ArgumentStructure.ThetaRole)
  | enumerationExtent (value : CnLaw.Interpretation.EnumerationExtent)
  | appositionReading (value : CnLaw.Interpretation.AppositionReading)
  | predicativeContent (value : CnLaw.PredicativeNominalContent)
  | referentConstraint (value : ReferentConstraint)
  | numericComparison (value : CnLaw.NumericComparison true true)
  | ratioRole (value : CnLaw.VotingThreshold.RatioTokenRole)
  | ratioFraction (value : CnLaw.VotingThreshold.RatioFraction)
  | ratioBoundary (value : CnLaw.VotingThreshold.ThresholdKind)
  | ratioThreshold (value : CnLaw.VotingThreshold.RatioThreshold)
  | denominatorBase (value : CnLaw.VotingThreshold.DenominatorBase)
  /-- Event viewpoint and phase are interpretations of the actual linguistic source,
  not absolute event times, edition commencement, legal modality or verified facts. -/
  | viewpoint (value : Aspect.ViewpointType)
  | phase (value : Aspect.Phasal)
  | lexicalModifier (value : LexicalModifier)
  /-- Lexical relative event time; not an absolute date or a legal commencement. -/
  | eventTimeRelation (value : Tense.Connective.Relation)
  /-- An instrument named by the source, not a selected edition, provision,
  finding of registration, or finding of legal applicability. -/
  | lawIdentity (value : CnLaw.LawSource.LawIdentity)
  /-- A position in an indexed domain, not a quantitative magnitude. -/
  | ordinalIndex (value : Nat)

  -- Linguistic force/flavor describe the modal expression; neither
  -- independently assigns a Hohfeldian legal position to a holder.
  | linguisticModalForce (value : ModalForce)
  | linguisticModalFlavor (value : ModalFlavor)
  deriving DecidableEq, BEq

def SourceAtomicMeaning.isAspect : SourceAtomicMeaning → Bool
  | .viewpoint _ | .phase _ => true
  | _ => false

def SourceAtomicMeaning.isLexicalModifier : SourceAtomicMeaning → Bool
  | .lexicalModifier _ => true
  | _ => false

/-- A long-duration quality can also be the actual lexical adjectival
predicate, rather than an event modifier. This does not establish time. -/
def SourceAtomicMeaning.isPredicativeDurationQuality : SourceAtomicMeaning → Bool
  | .lexicalModifier .extendedDuration => true
  | _ => false

def SourceAtomicMeaning.isNominalLexicalModifier : SourceAtomicMeaning → Bool
  | .lexicalModifier m => m.isNominal
  | _ => false

def SourceAtomicMeaning.acceptsNominalLexicalRole (m : SourceAtomicMeaning)
    (pos : UD.UPOS) (role : Option UD.DepRel) : Bool :=
  match m with
  | .lexicalModifier value => value.acceptsNominalRole pos role
  | _ => false

/-- Source markers of one governing predicate, including distinct lexical
and grammatical aspect meanings. -/
def SourceAtomicMeaning.isPredicateMarker (m : SourceAtomicMeaning) : Bool :=
  m.isAspect || m.isLexicalModifier

def SourceAtomicMeaning.linguisticForce? : SourceAtomicMeaning → Option ModalForce
  | .linguisticModalForce value => some value
  | _ => none

def SourceAtomicMeaning.linguisticFlavor? : SourceAtomicMeaning → Option ModalFlavor
  | .linguisticModalFlavor value => some value
  | _ => none

def SourceAtomicMeaning.isLinguisticModal (value : SourceAtomicMeaning) : Bool :=
  value.linguisticForce?.isSome || value.linguisticFlavor?.isSome

def SourceAtomicMeaning.isEventTimeRelation : SourceAtomicMeaning → Bool
  | .eventTimeRelation _ => true
  | _ => false

/-- A relational norm can carry its actual quantifier without erasing its
independent legal interpretation or duplicating a semantic source node. -/
def SourceAtomicMeaning.quantifier? : SourceAtomicMeaning → Option ScopeQuantifier
  | .quantifier value => some value
  | .relationalEffect _ distribution => distribution
  | _ => none

/-- An actual typed source model can carry a stable legal object identity
or an independently typed referent, including a category. An unbound name
or arbitrary object key never manufactures either kind of referent. -/
structure SourcePayloadBinding where
  declaration : Option Lean.Name
  identity : Option CnLaw.Objects.ObjectId
  referent : Option CnLaw.Objects.ObjectRef
  meaning : Option SourceAtomicMeaning := none
  deriving DecidableEq, BEq

namespace ClauseTree

/-- Only an actual typed identity-bearing payload can provide an ObjectId.
Time-dependent concepts expose their stable identity, without treating
their currently selected interpretation as the identity. -/
class SourceObjectIdentity (Payload : Type) where
  identity : Payload → CnLaw.Objects.ObjectId

instance : SourceObjectIdentity CnLaw.Objects.ObjectId where
  identity := id

instance : SourceObjectIdentity (TemporalConcept CnLaw.Objects.ObjectId) where
  identity := TemporalConcept.id

instance : SourceObjectIdentity NamedNormativePosition where
  identity := NamedNormativePosition.identity

/-- Only a payload of the actual reference type supplies this
interpretation; there is deliberately no generic ObjectId conversion. -/
class SourceObjectReference (Payload : Type) where
  reference : Payload → CnLaw.Objects.ObjectRef

instance : SourceObjectReference CnLaw.Objects.ObjectRef where
  reference := id

instance : SourceObjectReference NamedNormativePosition where
  reference position := .object position.identity

/-- Project an independently typed semantic value through the same source
payload registration as object identity and reference. No lexical default
or arbitrary coercion supplies a semantic interpretation. -/
class SourceAtomicValue (Payload : Type) where
  meaning : Payload → SourceAtomicMeaning

instance : SourceAtomicValue Bool where
  meaning := .boolean

instance : SourceAtomicValue Clause.Linking where
  meaning := .linking

instance : SourceAtomicValue Aspect.ViewpointType where
  meaning := .viewpoint

instance : SourceAtomicValue Aspect.Phasal where
  meaning := .phase

instance : SourceAtomicValue LexicalModifier where
  meaning := .lexicalModifier

instance : SourceAtomicValue Tense.Connective.Relation where
  meaning := .eventTimeRelation

instance : SourceAtomicValue CnLaw.LawSource.LawIdentity where
  meaning := .lawIdentity

instance : SourceAtomicValue ModalForce where
  meaning := .linguisticModalForce

instance : SourceAtomicValue ModalFlavor where
  meaning := .linguisticModalFlavor

instance : SourceAtomicValue RelationClaims.Orientation where
  meaning := .orientation
instance : SourceAtomicValue RelationClaims.Direction where
  meaning := .relationDirection

instance : SourceAtomicValue SimpleNormEffect where
  meaning effect := .simpleEffect effect.kind

instance : SourceAtomicValue SourceOperation where
  meaning := .operation

instance : SourceAtomicValue ScopeQuantifier where
  meaning := .quantifier

instance : SourceAtomicValue CnLaw.Quantitative.QuantityCriterion where
  meaning := .quantity

instance : SourceAtomicValue Nat where
  meaning := .quantityMagnitude

instance : SourceAtomicValue CnLaw.Quantitative.IndefiniteCardinality where
  meaning := .indefiniteCardinality

instance : SourceAtomicValue CnLaw.Quantitative.OrdinalIndex where
  meaning index := .ordinalIndex index.value

instance : SourceAtomicValue CnLaw.Quantitative.Unit where
  meaning := .quantityUnit

instance : SourceAtomicValue RelationalNormEffect where
  meaning effect := .relationalEffect effect.kind effect.distribution

instance : SourceAtomicValue CnLaw.NKind where
  meaning := .modality

instance : SourceAtomicValue NamedNormativePosition where
  meaning position := .modality position.kind

instance : SourceAtomicValue CnLaw.NormativeAscription where
  meaning := .ascription

instance : SourceAtomicValue CnLaw.NormativeBasis where
  meaning := .legalBasis

instance : SourceAtomicValue CnLaw.NormativeTrigger where
  meaning := .normativeTrigger

instance : SourceAtomicValue ArgumentStructure.ThetaRole where
  meaning := .participantRole

instance : SourceAtomicValue CnLaw.Interpretation.EnumerationExtent where
  meaning := .enumerationExtent

instance : SourceAtomicValue CnLaw.Interpretation.AppositionReading where
  meaning := .appositionReading

instance : SourceAtomicValue CnLaw.PredicativeNominalContent where
  meaning := .predicativeContent

instance : SourceAtomicValue ReferentConstraint where
  meaning := .referentConstraint

/-- Preserve the actual numerical relation independently of its operands. -/
instance : SourceAtomicValue (CnLaw.NumericComparison true true) where
  meaning := .numericComparison

instance : SourceAtomicValue CnLaw.VotingThreshold.RatioTokenRole where
  meaning := .ratioRole

instance : SourceAtomicValue CnLaw.VotingThreshold.RatioFraction where
  meaning := .ratioFraction

instance : SourceAtomicValue CnLaw.VotingThreshold.ThresholdKind where
  meaning := .ratioBoundary

instance : SourceAtomicValue CnLaw.VotingThreshold.RatioThreshold where
  meaning := .ratioThreshold

instance : SourceAtomicValue CnLaw.VotingThreshold.DenominatorBase where
  meaning := .denominatorBase

end ClauseTree
end CnLaw.Syntax
