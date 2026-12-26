import Lean.Data.Json
import CnLawNormVerify.Adapter

namespace CnLawNormVerify.CheckedAspect
open CnLaw CnLaw.LegalModel

/-- The mapping must independently enumerate exactly the values selected
from this edition. No new reading, source or legal model is registered. -/
structure Aspect {α : Type} (sentence : LegalModel α) (β : Type) where
  select : α → List β
  mapping : EnumerationMapping ⟨sentence.reading, select sentence.expected⟩
  compare : EnumerationMapping ⟨sentence.reading, select sentence.expected⟩ →
    EnumerationProjection ⟨sentence.reading, select sentence.expected⟩

def regressions {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : Snapshot) : List Bool :=
  aspect.mapping.sourceTermsPresent ::
    enumerationProjectionRegressions _ (aspect.compare aspect.mapping) snapshot

def checkedEvidence {α β : Type} [DecidableEq β] (model : LegalModel α)
    (aspect : Aspect model β) (snapshot : Snapshot) : List RecordEvidence :=
  if aspect.mapping.sourceTermsPresent then enumerationEvidence _ (aspect.compare aspect.mapping) snapshot else []

open Lean in
def describe {α β : Type} {model : LegalModel α} (name : String)
    (aspect : Aspect model β) : Json :=
  Json.mkObj [("kind", toJson "checked_aspect"), ("declaration", toJson name),
    ("quotation", toJson model.quotation), ("terms", toJson aspect.mapping.terms)]

end CnLawNormVerify.CheckedAspect
