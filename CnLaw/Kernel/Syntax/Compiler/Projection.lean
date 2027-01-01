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

instance (priority := 1100) compactIdentityBindingToExpr : ToExpr SourcePayloadBinding where
  toTypeExpr := instToExprSourcePayloadBinding.toTypeExpr
  toExpr value :=
    match value with
    | ⟨some declaration, some identity, none, none⟩ =>
      mkApp2 (mkConst ``Artifact.literalIdentityBinding) (toExpr declaration) (toExpr identity)
    | _ => instToExprSourcePayloadBinding.toExpr value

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
deriving instance ToExpr for CnLaw.Interpretation.Method
deriving instance ToExpr for CnLaw.Interpretation.AuthorityKind
deriving instance ToExpr for CnLaw.Interpretation.AuthorityBasis
deriving instance ToExpr for CnLaw.Interpretation.CandidateStatus
deriving instance ToExpr for CnLaw.Syntax.ConditionGrouping
deriving instance ToExpr for CnLaw.TimePeriod.StartRule
deriving instance ToExpr for CnLaw.TimePeriod.HolidayPolicy
deriving instance ToExpr for CnLaw.Syntax.NodeCompetition.PriorKnowledgeAnchor
deriving instance ToExpr for CnLaw.Syntax.Static.DocumentaryPin
deriving instance ToExpr for CnLaw.Syntax.Static.DeadlineReadingSpec
deriving instance ToExpr for CnLaw.Syntax.Static.DeadlinePeriodPolicy
deriving instance ToExpr for CnLaw.Syntax.Static.GroupingReadingSpec
deriving instance ToExpr for CnLaw.Syntax.Static.SupportedReadingProgram
deriving instance ToExpr for CnLaw.Syntax.Static.ReadingDeclaration
deriving instance ToExpr for CnLaw.Syntax.Static.AliasView
deriving instance ToExpr for CnLaw.Syntax.Static.Link
deriving instance ToExpr for CnLaw.Syntax.Static.ReferentReading
deriving instance ToExpr for CnLaw.Syntax.Static.ArgumentSource
deriving instance ToExpr for CnLaw.Syntax.Static.DeadlineSource
deriving instance ToExpr for CnLaw.Syntax.Static.Attachment

instance (priority := 1100) compactAttachmentToExpr : ToExpr Attachment where
  toTypeExpr := instToExprAttachment.toTypeExpr
  toExpr value :=
    if value = Artifact.literalAttachment then mkConst ``Artifact.literalAttachment
    else instToExprAttachment.toExpr value

deriving instance ToExpr for CnLaw.Syntax.Static.Projection
deriving instance ToExpr for CnLaw.Syntax.Static.Label

instance (priority := 1100) compactLabelToExpr : ToExpr Label where
  toTypeExpr := instToExprLabel.toTypeExpr
  toExpr value :=
    if value = Artifact.literalLabel value.category value.dependency value.adjunction value.distribution then
      mkApp4 (mkConst ``Artifact.literalLabel) (toExpr value.category) (toExpr value.dependency)
        (toExpr value.adjunction) (toExpr value.distribution)
    else instToExprLabel.toExpr value

deriving instance ToExpr for CnLaw.Syntax.Static.Shape
deriving instance ToExpr for CnLaw.Syntax.Static.Use
deriving instance ToExpr for CnLaw.Syntax.Static.Interval
deriving instance ToExpr for CnLaw.Syntax.Static.Row

/-- Match every actual row constructor field. Only the four fields
supplied to the compact constructor may differ from their defaults. -/
private def compactRowFields (row : Row G V) : Bool :=
  match row with
  | @Row.mk _ _ _ _ _ _ input group usage exports =>
    input.isNone && group.isNone && decide (usage = .premise) && exports.isEmpty

instance (priority := 1100) compactRowToExpr {G V : Type} [ToExpr G] [ToExpr V] :
    ToExpr (Row G V) where
  toTypeExpr := (instToExprRow : ToExpr (Row G V)).toTypeExpr
  toExpr row :=
    if compactRowFields row then
      mkAppN (mkConst ``Artifact.literalRow) #[toTypeExpr G,toTypeExpr V,
        toExpr row.shape,toExpr row.grammar,toExpr row.names,toExpr row.value]
    else (instToExprRow : ToExpr (Row G V)).toExpr row

deriving instance ToExpr for CnLaw.Syntax.Static.TimedRow

instance (priority := 1100) compactTimedRowToExpr {G V : Type} [ToExpr G] [ToExpr V] :
    ToExpr (TimedRow G V) where
  toTypeExpr := (instToExprTimedRow : ToExpr (TimedRow G V)).toTypeExpr
  toExpr timed :=
    match timed with
    | @TimedRow.mk _ _ row window labels requireLabel =>
      if window.isNone && labels.isEmpty && !requireLabel then
        if compactRowFields row then
          if row.names.isEmpty && row.value.isNone then
            mkAppN (mkConst ``Artifact.literalBareTimedRow) #[toTypeExpr G,toTypeExpr V,
              toExpr row.shape,toExpr row.grammar]
          else mkAppN (mkConst ``Artifact.literalTimedRow) #[toTypeExpr G,toTypeExpr V,
            toExpr row.shape,toExpr row.grammar,toExpr row.names,toExpr row.value]
        else mkAppN (mkConst ``Artifact.literalTimed) #[toTypeExpr G,toTypeExpr V,toExpr row]
      else (instToExprTimedRow : ToExpr (TimedRow G V)).toExpr timed

/-- Reify only the long row sequences in groups of the shared typed
constructor. The trailing 0–3 cells use the ordinary List reifier. -/
private def compactTimedRowsExpr {G V : Type} [ToExpr G] [ToExpr V] :
    List (TimedRow G V) → Expr
  | a :: b :: c :: d :: tail =>
    mkAppN (mkConst ``Artifact.literalList4) #[toTypeExpr (TimedRow G V),
      toExpr a, toExpr b, toExpr c, toExpr d, compactTimedRowsExpr tail]
  | tail => toExpr tail

instance (priority := 1100) compactTimedRowsToExpr {G V : Type} [ToExpr G] [ToExpr V] :
    ToExpr (List (TimedRow G V)) where
  toTypeExpr := mkApp (mkConst ``List [.zero]) (toTypeExpr (TimedRow G V))
  toExpr := compactTimedRowsExpr

deriving instance ToExpr for CnLaw.Syntax.Static.ConstructorOrigin
deriving instance ToExpr for CnLaw.Syntax.Static.Sentence

deriving instance ToExpr for Artifact.ArticleData

/-- Use the same reconstruction as packet import. The registered domain is
a constant expression, never a second generated table. -/
def projectArticle (data : Artifact.ArticleData) (ordinals : Expr) : MetaM Expr :=
  Lean.Meta.mkAppM ``Artifact.ArticleData.toArticle #[toExpr data, ordinals]

end CnLaw.Syntax.Static
