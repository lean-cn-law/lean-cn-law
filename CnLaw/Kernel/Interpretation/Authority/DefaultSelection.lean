import CnLaw.Kernel.Interpretation.Authority.Core

/-! ## Scoped default selection -/

namespace CnLaw.InterpretiveAuthority

open CnLaw.Interpretation

/-- AI: One source, with its alternative formalizations kept together.
These readings do not certify the source or decide its legal scope. -/
structure SourceReadings (ReadingValue : Type) where
  authorization : InterpretiveAuthorization
  readings : List ReadingValue

/-- AI: For a fixed question, case and date, accept a source only with both
authority verification and caller-provided proof of exact linkage and scope.
Question and case are carried together in Context. -/
structure ApplicableSource (policy : CompetencePolicy)
    (covers : InterpretiveAuthorization → Nat → Context → Prop)
    (day : Nat) (context : Context) (ReadingValue : Type) where
  source : SourceReadings ReadingValue
  binding : bindingForConclusion policy source.authorization day = true
  coverage : covers source.authorization day context

/-- AI: Unknown coverage is neither affirmative coverage nor a known exclusion. -/
inductive Coverage (covers : Prop) where
  | established (proof : covers)
  | excluded (proof : ¬ covers)
  | unknown

inductive SourceAssessment (Applicable ReadingValue : Type) where
  | outsideOrNonbinding
  | pending (source : SourceReadings ReadingValue)
  | applicable (source : Applicable)

/-- AI: A known temporal exclusion or a binding-authority rejection cannot
override a default. Unknown authority or exact coverage requires review. -/
def SourceReadings.assess (source : SourceReadings ReadingValue) (policy : CompetencePolicy)
    (covers : InterpretiveAuthorization → Nat → Context → Prop) (day : Nat) (context : Context)
    (coverage : Coverage (covers source.authorization day context)) :
    SourceAssessment (ApplicableSource policy covers day context ReadingValue) ReadingValue :=
  let a := source.authorization
  if day < a.publication.effectiveOn || !a.basis.activeOn day then .outsideOrNonbinding
  else
    match coverage with
    | .excluded _ => .outsideOrNonbinding
    | included =>
      if verified : bindingForConclusion policy a day = true then
        match included with
        | .established proof => .applicable ⟨source, verified, proof⟩
        | .excluded _ => .outsideOrNonbinding
        | .unknown => .pending source
      else
        if authorize policy a day == .pendingVerification then .pending source
        else .outsideOrNonbinding

/-- AI: An automatic decision is separate from any explicit comparative choice.
Authoritative refers to verified sources, not their formalizations. -/
inductive DefaultSelection (LocalDecision Source ReadingValue : Type) where
  | localDecision (decision : LocalDecision)
  | fromSource (source : Source) (reading : ReadingValue)
  | unresolvedSourceText (source : Source)
  | unresolvedSources (first second : Source) (rest : List Source)
  | pendingAuthorityOrCoverage (first : SourceReadings ReadingValue) (rest : List (SourceReadings ReadingValue))

/-- AI: No ranking among sources or among one source's readings is inferred.
The caller supplies the source inventory and the question-specific coverage. -/
def selectDefault (localDecision : LocalDecision)
    (assessments : List (SourceAssessment (ApplicableSource policy covers day context ReadingValue) ReadingValue)) :
    DefaultSelection LocalDecision (ApplicableSource policy covers day context ReadingValue) ReadingValue :=
  match assessments.filterMap (fun assessment => match assessment with
    | .pending source => some source
    | _ => none) with
  | first :: rest => .pendingAuthorityOrCoverage first rest
  | [] =>
    match assessments.filterMap (fun assessment => match assessment with
      | .applicable source => some source
      | _ => none) with
    | [] => .localDecision localDecision
    | [source] =>
      match source.source.readings with
      | [reading] => .fromSource source reading
      | _ => .unresolvedSourceText source
    | first :: second :: rest => .unresolvedSources first second rest

/-- AI: Select one explicitly named model for comparison only. Neither the
membership nor the outcome of this lookup changes the automatic default. -/
def selectForComparison [DecidableEq Key] (key : Key) (models : List (Key × ReadingValue)) : Option ReadingValue :=
  match models.filter (fun model => model.1 = key) with
  | [(_, reading)] => some reading
  | _ => none

/-- A calendar is needed only to evaluate a day-precision source. Coverage
can still use the exact query instant, even within the same legal day. -/
def SourceReadings.assessAt {Instant Context ReadingValue : Type}
    (source : SourceReadings ReadingValue) (policy : CompetencePolicy)
    (clock : CnLaw.TemporalValidity.EditionClock Instant) (instant : Instant)
    (covers : InterpretiveAuthorization → Instant → Context → Prop) (context : Context)
    (coverage : Coverage (covers source.authorization instant context)) :=
  source.assess policy (fun auth _ ctx => covers auth instant ctx) (clock.legalDay instant) context coverage

end CnLaw.InterpretiveAuthority
