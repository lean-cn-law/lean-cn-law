import CnLaw.Kernel.Normative.Effect

open CnLaw CnLaw.LegalModel CnLaw.Organization

-- Reexport keeps the entire original query layer, not just the moved records.
example : (SimpleNormEffect.mk .duty).kind = .duty := rfl
example : (RelationalNormEffect.mk .right (some .existential)).distribution =
    some .existential := rfl
example (id : Objects.ObjectId) : (NamedNormativePosition.mk id .power).identity = id := rfl

example (domain : List Nat) (member body : Nat → FactStatus) :
    ScopeQuantifier.universal.observe domain false member body ≠ .established :=
  ScopeQuantifier.observe_incomplete_universal domain member body

example (clock : TemporalValidity.EditionClock Nat) (source : LawSource.SourceText)
    (instant : Nat) : sourceEvidenceAt (fun _ => none) clock source instant = false := by
  simp [sourceEvidenceAt, sourceInForceAt]

#check ContextualClassification
#check TemporalRelation.uniqueTruthAt_eq_eraseDups
#check candidateAtRetainedSource?
