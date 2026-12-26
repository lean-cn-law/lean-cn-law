import CnLaw.Kernel.Interpretation.Model

/-! AI: Resolve typed references at explicitly evidenced source editions. -/
namespace CnLaw.LegalModel
open LawSource TemporalValidity

/-- Reuse a candidate at an independently verified retained source. Do not
    carry it across laws, positions or changes in wording. Interpretive context
    beyond the quoted provision must still be checked by the caller. -/
def candidateAtRetainedSource? (inForce : SourceText → C → Prop) (source : SourceText)
    (model : LegalModel (CnLaw.Interpretation.Candidate C)) :
    Option (LegalModel (CnLaw.Interpretation.Candidate C)) := do
  let original := model.reading.source
  let target := source.provision
  if original.provision.law != target.law ||
      original.provision.article != target.article ||
      original.provision.paragraph != target.paragraph ||
      original.quotation != source.quotation then none
  else
    let candidate := model.expected
    some ⟨{ model.reading with source := source },
      { candidate with
        id := if source = original then candidate.id else candidate.id ++ "@" ++ target.edition
        provisionId := target.referenceKey
        methods := model.reading.methods
        applies := fun c => inForce source c ∧ candidate.applies c
        holds := fun c => inForce source c ∧ candidate.holds c }⟩

/-- AI: Require a cited, already modeled reading in the same source edition. -/
def RequiredEditionContext.admittedBy (context : RequiredEditionContext)
    (models : List (LegalModel Model)) (source : SourceText) : Bool :=
  context.admittedIn source (models.map (·.reading.source))

/-- AI: Admit the required text in the source's own edition only if the history
  has one exact retained counterpart. A same-number amendment is not enough. -/
def RequiredEditionContext.admittedByRetained (context : RequiredEditionContext)
    (models : List (LegalModel Model)) (source : SourceText) : Bool :=
  let original := context.source
  let found := models.filter fun model =>
    let retained := model.reading.source
    retained.provision.law == original.provision.law &&
      retained.provision.law == source.provision.law &&
      retained.provision.edition == source.provision.edition &&
      retained.provision.article == original.provision.article &&
      retained.provision.paragraph == original.provision.paragraph &&
      retained.quotation == original.quotation
  match found with
  | [_] => models.any (fun model => model.reading.source == original)
  | _ => false

/-- AI: One named field and its actual typed projection. -/
structure ClauseField (Model Value : Type) where
  name : Lean.Name
  select : Model → Value

/-- AI: The spelling and the projection come from the same declaration. -/
macro "clause_field " field:ident : term =>
  `(ClauseField.mk ``$field $field)

/-- AI: Pinning can point across instruments. Following amendments requires a separate
evidenced policy; it is not the default for any of these references. -/
inductive FieldVersionPolicy where
  | sameEdition
  | fixed (target : SourceText)

/-- AI: Keep both source anchors with a typed value; reuse does not import the
target's conclusion, displace the citing reading, or determine the law in force. -/
structure ClauseFieldUse (Value : Type) where
  citing : SourceText
  target : SourceText
  field : Lean.Name
  policy : FieldVersionPolicy
  value : Value

/-- AI: The target model history is supplied explicitly. Missing or conflicting exact
candidates stay unresolved; never substitute a newer/older edition. -/
def ClauseField.resolve? (field : ClauseField Model Value) (citing : SourceText)
    (policy : FieldVersionPolicy) (targets : List (LegalModel Model)) :
    Option (ClauseFieldUse Value) := do
  let .registered citingLaw := citing.provision.law | none
  let [target] := targets.filter (fun m =>
    let source := m.reading.source
    match policy with
    | .sameEdition => source.provision.law == .registered citingLaw &&
        source.provision.edition == citing.provision.edition
    | .fixed expected => source == expected) | none
  let .registered _ := target.provision.law | none
  if citing.quotation.isEmpty || target.quotation.isEmpty then none
  else some ⟨citing, target.reading.source, field.name, policy, field.select target.expected⟩

end CnLaw.LegalModel
