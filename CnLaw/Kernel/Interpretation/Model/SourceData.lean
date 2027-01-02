import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Interpretation.Core

/-! Closed source-facing interpretation identities and review metadata.
Selection, legal applicability and proof queries remain in Model. -/
namespace CnLaw.LegalModel

/-- 一个连续原文片段及其类型化解释。说明不属于引文。 -/
structure ReviewScopeFacet where
  label : String
  description : String
  deriving BEq

/-- 时变概念沿用通用解释；不另设一份含义文本、定义模板或法律判据。 -/
abbrev ConceptReading := CnLaw.Interpretation.Reading LawSource.SourceText

/-- 同一个概念保留稳定的身份，含义直接由既有解释对象提供。 -/
structure TemporalConcept (Key : Type) where
  id : Key
  readings : List ConceptReading

end CnLaw.LegalModel
