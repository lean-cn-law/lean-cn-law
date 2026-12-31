import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Kernel.Source.LawSource

/-! Generated compatibility data for the retired current-edition personnel
interface. Address and row order are emitted from the actual selection;
there is no copied historical program or per-version generated model. -/
namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel
open CnLaw CnLaw.Objects

structure Selection where
  source : LawSource.SourceText
  addresses : List LawSource.ArticlePosition
  rows : List (List Personnel.Power)
  deriving DecidableEq

structure RemovalSelection where
  source : LawSource.SourceText
  actor : ObjectId
  mode : NKind
  action : Personnel.Action
  addresses : List LawSource.ArticlePosition
  rows : List (List Personnel.Power)
  deriving DecidableEq
end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel
