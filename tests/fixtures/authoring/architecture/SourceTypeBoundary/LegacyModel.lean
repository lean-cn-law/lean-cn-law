import CnLaw.Kernel.Interpretation.Model

open CnLaw CnLaw.LegalModel

-- Old import alone retains the moved type, projections, and original proof API.
example (key : Nat) : (TemporalConcept.mk key []).id = key := rfl
example (concept : TemporalConcept Nat) (day : TemporalValidity.Day) :
    concept.meaningAt (fun _ => none) day = [] := by
  simp [TemporalConcept.meaningAt, TemporalConcept.readingsAt, sourceInForce]

example (edge : TemporalFactRelation Nat Nat Nat Nat Nat) :
    edge.asProperty.toRelation = edge :=
  TemporalFactRelation.asProperty_toRelation edge

example {Value : Type} [DecidableEq Value] (values : List Value) :
    agreedValue? values = (match values.eraseDups with | [value] => some value | _ => none) :=
  agreedValue_eq_eraseDups values

#guard ({ label := "fixture", description := "exact" } : ReviewScopeFacet).description == "exact"
#check SourceComponent
#check Versioned.fromEditions
#check HistoricalQuotationProjection.witnessAt?
#check EnumerationMapping.rebind
