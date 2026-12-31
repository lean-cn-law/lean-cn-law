import Lean.Elab.Deriving.ToExpr
import CnLaw.Kernel.Syntax.Compiler.Static

namespace CnLaw.Syntax.Static
open Lean

/- Reification only. No syntax or meaning decisions. In particular, no
decoder, reflected VM result or foreign constant enters a proof. -/
instance : ToExpr Objects.ObjectId where
  toTypeExpr := mkConst ``CnLaw.Objects.ObjectId
  toExpr id := mkApp (mkConst ``CnLaw.Objects.ObjectId.ofString) (toExpr id.key)

/-- Use constructor proofs checked again by Lean for the concrete literal. -/
instance : ToExpr ArticleId where
  toTypeExpr := mkConst ``CnLaw.ArticleId
  toExpr id :=
    match id.extension with
    | .plain => mkApp (mkConst ``CnLaw.ArticleId.ordinary) (toExpr id.base)
    | .inserted n _ =>
      mkApp3 (mkConst ``CnLaw.ArticleId.inserted) (toExpr id.base) (toExpr n)
        (mkApp (mkConst ``Nat.zero_lt_succ) (toExpr (n-1)))
    | .dotted label _ =>
      mkApp3 (mkConst ``CnLaw.ArticleId.dotted) (toExpr id.base) (toExpr label)
        (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))

deriving instance ToExpr for CnLaw.NumericComparison
deriving instance ToExpr for UD.UPOS
deriving instance ToExpr for UD.DepRel
deriving instance ToExpr for PhraseStructure.Cat
deriving instance ToExpr for Clause.Linking
deriving instance ToExpr for Aspect.ViewpointType
deriving instance ToExpr for Aspect.Phasal
deriving instance ToExpr for CnLaw.Syntax.LexicalModifier
deriving instance ToExpr for Tense.Connective.Relation
deriving instance ToExpr for ModalForce
deriving instance ToExpr for ModalFlavor
deriving instance ToExpr for ArgumentStructure.ThetaRole
deriving instance ToExpr for CnLaw.Interpretation.EnumerationExtent
deriving instance ToExpr for CnLaw.Interpretation.AppositionReading
deriving instance ToExpr for CnLaw.LegalModel.ReviewScopeFacet
deriving instance ToExpr for CnLaw.LegalModel.ScopeQuantifier
deriving instance ToExpr for CnLaw.Objects.ObjectRef
deriving instance ToExpr for CnLaw.NKind
deriving instance ToExpr for CnLaw.NormativeAscription
deriving instance ToExpr for CnLaw.NormativeBasis
deriving instance ToExpr for CnLaw.NormativeTrigger
deriving instance ToExpr for CnLaw.PredicativeNominalContent
deriving instance ToExpr for CnLaw.Quantitative.Unit
deriving instance ToExpr for CnLaw.Quantitative.Basis
deriving instance ToExpr for CnLaw.Quantitative.Bound
deriving instance ToExpr for CnLaw.Quantitative.IndefiniteCardinality
deriving instance ToExpr for CnLaw.Quantitative.QuantityCriterion
deriving instance ToExpr for CnLaw.VotingThreshold.RatioTokenRole
deriving instance ToExpr for CnLaw.VotingThreshold.RatioFraction
deriving instance ToExpr for CnLaw.VotingThreshold.RatioThreshold
deriving instance ToExpr for CnLaw.VotingThreshold.DenominatorBase
deriving instance ToExpr for CnLaw.Syntax.ReferentConstraint
deriving instance ToExpr for CnLaw.Syntax.SourceRelationSlot
deriving instance ToExpr for CnLaw.Syntax.RelationClaims.Orientation
deriving instance ToExpr for CnLaw.Syntax.RelationClaims.Direction
deriving instance ToExpr for CnLaw.Syntax.SourceOperation
deriving instance ToExpr for CnLaw.LawSource.LawIdentity
deriving instance ToExpr for CnLaw.Syntax.SourceAtomicMeaning
deriving instance ToExpr for CnLaw.Syntax.SourcePayloadBinding
deriving instance ToExpr for CnLaw.LawSource.ArticlePosition
deriving instance ToExpr for CnLaw.Syntax.AdjunctDistribution
deriving instance ToExpr for CnLaw.Syntax.LocalSyntaxCandidate
deriving instance ToExpr for CnLaw.Syntax.ConfirmedApposition
deriving instance ToExpr for CnLaw.Edition.Reference
deriving instance ToExpr for CnLaw.TemporalValidity.EndReason
deriving instance ToExpr for CnLaw.TemporalValidity.ValidityScope
deriving instance ToExpr for CnLaw.TemporalValidity.ProvisionWindow
deriving instance ToExpr for CnLaw.TemporalValidity.SubdayPrecision
deriving instance ToExpr for CnLaw.TemporalValidity.LegalBoundary
deriving instance ToExpr for CnLaw.TemporalValidity.RecordedWindow
deriving instance ToExpr for CnLaw.Syntax.Static.ReadingObjectSpec
deriving instance ToExpr for CnLaw.Syntax.Static.ClassificationReadingSpec
deriving instance ToExpr for CnLaw.Syntax.Static.ReadingAlternative
deriving instance ToExpr for CnLaw.Syntax.Static.ReadingContextSpec
deriving instance ToExpr for CnLaw.Syntax.Static.Readings
deriving instance ToExpr for CnLaw.Syntax.Static.AliasView
deriving instance ToExpr for CnLaw.Syntax.Static.Link
deriving instance ToExpr for CnLaw.Syntax.Static.ReferentReading
deriving instance ToExpr for CnLaw.Syntax.Static.Attachment
deriving instance ToExpr for CnLaw.Syntax.Static.Projection
deriving instance ToExpr for CnLaw.Syntax.Static.Label
deriving instance ToExpr for CnLaw.Syntax.ConditionGrouping
deriving instance ToExpr for CnLaw.Syntax.Static.Shape
deriving instance ToExpr for CnLaw.Syntax.Static.Use
deriving instance ToExpr for CnLaw.Syntax.Static.Interval
deriving instance ToExpr for CnLaw.Syntax.Static.Row
deriving instance ToExpr for CnLaw.Syntax.Static.TimedRow
deriving instance ToExpr for CnLaw.Syntax.Static.ConstructorOrigin
deriving instance ToExpr for CnLaw.Syntax.Static.Sentence

deriving instance ToExpr for Artifact.ArticleData

/-- Use the same reconstruction as packet import. The registered domain is
a constant expression, never a second generated table. -/
def projectArticle (data : Artifact.ArticleData) (ordinals : Expr) : MetaM Expr :=
  Lean.Meta.mkAppM ``Artifact.ArticleData.toArticle #[toExpr data, ordinals]

end CnLaw.Syntax.Static
