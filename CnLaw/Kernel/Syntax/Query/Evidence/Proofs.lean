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

/-- The lightweight single-head query is exactly the existing structural
projection, with no independent recursive search. -/
theorem ClauseTree.nominalHeadSourceBinding_eq_of_unique
    (node : ClauseTree Component) (member : SourceNominalMember)
    (nominal : node.value.cat.isNominalConstituent = true)
    (resolved : node.nominalMembersWithAttachments = some [member]) :
    node.nominalHeadSourceBinding? = member.headBinding := by
  simp [ClauseTree.nominalHeadSourceBinding?, nominal, resolved, guard]

/-- Every projected dependent belongs to a real edge governed by the same
source head and binding, with exactly the requested relation. -/
theorem SourceNominalMember.dependentAddresses_sound
    (member : SourceNominalMember) (role : UD.DepRel) (path : GornAddress)
    (present : path ∈ member.dependentAddresses role) :
    ∃ edge ∈ member.attachments, edge.role = role ∧ edge.governedSource = member.headSource ∧
      (edge.governed == member.headBinding) = true ∧ edge.attachment = path := by
  simp only [SourceNominalMember.dependentAddresses, List.mem_eraseDups, List.mem_filterMap] at present
  obtain ⟨edge, inEdges, chosen⟩ := present
  split at chosen
  next valid =>
    simp only [Bool.and_eq_true, beq_iff_eq] at valid

    exact ⟨edge, inEdges, valid.1.1, valid.1.2,
      valid.2, Option.some.inj chosen⟩
  next invalid => simp at chosen

end CnLaw.Syntax
