import CnLaw.Kernel.Interpretation.Authority.DefaultSelection
import CnLaw.Kernel.Source.InterpretiveCitation

/-! # Selection from an exact citation

The catalogue locates source declarations. This adapter rechecks authority at
the query date; a cached catalogue verification is not a case judgment. -/

namespace CnLaw.InterpretiveAuthority

/-- The caller supplies the exact target and the evidence of case-specific
coverage. The readings are formalizations of the instrument's own wording,
not alternatives for the citing provision. -/
def AuthoritativeTermCitation.assessFor (citation : AuthoritativeTermCitation)
    (target : ExactInterpretiveTarget) (readings : List ReadingValue)
    (policy : CompetencePolicy)
    (covers : InterpretiveAuthorization → Nat → Context → Prop)
    (day : Nat) (context : Context)
    (coverage : Coverage (covers citation.instrument.expected day context)) :
    SourceAssessment (ApplicableSource policy covers day context ReadingValue) ReadingValue :=
  if citation.originMatches &&
      citation.target.matches target.source target.firstToken target.tokenCount then
    (SourceReadings.mk citation.instrument.expected readings).assess policy covers day context coverage
  else .outsideOrNonbinding

/-- Query the same citation at a caller-supplied instant. Only day-precision
source records are projected to a legal day; scope still sees the instant. -/
def AuthoritativeTermCitation.assessForAt {Instant Context ReadingValue : Type}
    (citation : AuthoritativeTermCitation) (target : ExactInterpretiveTarget)
    (readings : List ReadingValue) (policy : CompetencePolicy)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (instant : Instant)
    (covers : InterpretiveAuthorization → Instant → Context → Prop) (context : Context)
    (coverage : Coverage (covers citation.instrument.expected instant context)) :=
  citation.assessFor target readings policy (fun auth _ ctx => covers auth instant ctx)
    (clock.legalDay instant) context coverage

end CnLaw.InterpretiveAuthority
