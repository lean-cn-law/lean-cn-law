import CnLaw.Kernel.Syntax.Query.Evidence

namespace CnLaw.Syntax
open CnLaw.Organization
open CnLaw.Objects (ObjectId)

private theorem filter_apposition_empty (extras : List SourceNominalAttachment)
    (allScoped : ∀ edge ∈ extras, edge.appositionScope.isSome = true) :
    extras.filter (·.appositionScope.isNone) = [] := by
  induction extras with
  | nil => rfl
  | cons edge rest ih =>
    have h := allScoped edge (by simp)
    have none : edge.appositionScope.isNone = false := by
      cases hScope : edge.appositionScope <;> simp [hScope] at h ⊢
    simp [none, ih (fun item member => allScoped item (List.mem_cons_of_mem _ member))]

/-- Additional explicitly scoped appositive edges, including their own
modifiers, do not alter ordinary grammatical qualification. -/
theorem SourceNominalFrame.ordinaryAttachments_append_apposition (frame : SourceNominalFrame)
    (extras : List SourceNominalAttachment)
    (allScoped : ∀ edge ∈ extras, edge.appositionScope.isSome = true) :
    ({frame with attachments := frame.attachments ++ extras} : SourceNominalFrame).ordinaryAttachments =
      frame.ordinaryAttachments := by
  simp only [ordinaryAttachments, List.filter_append, filter_apposition_empty extras allScoped, List.append_nil]

/-- The normal legal qualification observations cannot be fed from
an independently scoped appositive, even if its value names the same object. -/
theorem SourceNominalFrame.nominalStatus_append_apposition (frame : SourceNominalFrame)
    (extras : List SourceNominalAttachment)
    (allScoped : ∀ edge ∈ extras, edge.appositionScope.isSome = true)
    (observe : ObjectId → ObjectId → FactStatus) :
    Observation.nominalStatus {frame with attachments := frame.attachments ++ extras} observe =
      Observation.nominalStatus frame observe := by
  unfold Observation.nominalStatus SourceNominalFrame.directQualifications SourceNominalFrame.qualifications
  rw [ordinaryAttachments_append_apposition frame extras allScoped]
end CnLaw.Syntax
