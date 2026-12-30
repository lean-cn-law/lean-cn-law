import CnLaw.Kernel.Temporal.Edition
import CnLaw.Kernel.Source.Basic

namespace CnLaw.Syntax.Static.Corpus
open CnLaw

/-- Independent printed sentence data, never supplied by an author model. -/
structure CorpusRow where
  paragraph : Nat
  sentence : Nat
  quotation : String

/-- Independent compressed corpus adapter. Physical provision lookup is separate
from the edition family and the logical authored owner identity. -/
structure CorpusData (E : Type) where
  editions : List E
  documents : List ArticleId
  metadata : E → Option (Edition.Reference × String × String)
  rows : ArticleId → Option (List (List E × List CorpusRow))

end CnLaw.Syntax.Static.Corpus
