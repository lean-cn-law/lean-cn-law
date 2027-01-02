import CnLaw.Kernel.Syntax.Query.SourceQueries

namespace CnLaw.Syntax

/-- The subject list is supplied by the unique actual subject argument,
not by a search for equal object identities. -/
theorem SourcePredicateFrame.subjectBindings_of_unique
    (frame : SourcePredicateFrame) (subject : SourceArgumentBinding)
    (unique : frame.arguments.filter (fun arg => [.nsubj, .csubj].contains arg.role) = [subject])
    (nonempty : subject.bindings ≠ []) :
    frame.subjectBindings? = some subject.bindings := by
  unfold subjectBindings?
  rw [unique]
  simp [nonempty, guard]

/-- The legacy single-subject projection cannot silently choose a
participant from a plural subject. -/
theorem SourcePredicateFrame.subjectBinding_none_of_plural
    (frame : SourcePredicateFrame) (first second : SourceBinding (Option Objects.ObjectId))
    (remaining : List (SourceBinding (Option Objects.ObjectId)))
    (plural : frame.subjectBindings? = some (first :: second :: remaining)) :
    frame.subjectBinding? = none := by
  simp [subjectBinding?, plural]

/-- Single-subject and plural-subject queries select the same occurrence
when precisely one subject binding is resolved. -/
theorem SourcePredicateFrame.subjectBinding_eq_some_iff
    (frame : SourcePredicateFrame) (binding : SourceBinding (Option Objects.ObjectId)) :
    frame.subjectBinding? = some binding ↔ frame.subjectBindings? = some [binding] := by
  unfold subjectBinding?
  cases found : frame.subjectBindings? with
  | none => simp
  | some members =>
    cases members with
    | nil => simp
    | cons first rest =>
      cases rest with
      | nil => simp
      | cons second rest => simp

/-- Any returned observation is the observation of a selected actual
member, not a binding invented in a separate parser. -/
theorem SourcePredicateFrame.observeMembers_sound
    (frame : SourcePredicateFrame) (selector : NormativeMemberSelector)
    (observe : SourceBinding (Option Objects.ObjectId) → Value) (reports : List Value)
    (resolved : frame.observeMembers? selector observe = some reports)
    (report : Value) (present : report ∈ reports) :
    ∃ members binding, frame.membersFor? selector = some members ∧
      binding ∈ members ∧ observe binding = report := by
  unfold observeMembers? at resolved
  cases found : frame.membersFor? selector with
  | none => simp [found] at resolved
  | some members =>
    simp only [found, Option.map_some, Option.some.injEq] at resolved
    rw [← resolved] at present
    obtain ⟨binding, inMembers, equality⟩ := List.mem_map.mp present
    exact ⟨members, binding, rfl, inMembers, equality⟩

/-- A typed modality at a shared predicate extent is not the independently
interpreted modality of its lexical member. Changing the enclosing group
binding cannot turn an otherwise unmodalized member into its own norm. -/
theorem SourcePredicateFrame.modalityBinding_ignores_scoped
    (frame : SourcePredicateFrame) (group : List (SourceBinding CnLaw.NKind)) :
    ({ frame with scopedModalities := group }).modalityBinding? = frame.modalityBinding? := by
  rfl

theorem SourcePredicateFrame.modality_ignores_scoped
    (frame : SourcePredicateFrame) (group : List (SourceBinding CnLaw.NKind)) :
    ({ frame with scopedModalities := group }).modality? = frame.modality? := by
  rw [SourcePredicateFrame.modality?, SourcePredicateFrame.modalityBinding_ignores_scoped]
  rfl

/-- The local modality resolver returns a value exactly when there is one
actual typed modality binding. Absent and conflicting bindings are not
interchangeable in a source group. -/
theorem SourcePredicateFrame.modalityBinding_eq_some_iff
    (frame : SourcePredicateFrame) (binding : SourceBinding CnLaw.NKind) :
    frame.modalityBinding? = some binding ↔ frame.modalityBindings = [binding] := by
  cases found : frame.modalityBindings with
  | nil => simp [SourcePredicateFrame.modalityBinding?, found]
  | cons head tail =>
    cases tail <;> simp [SourcePredicateFrame.modalityBinding?, found]

theorem SourcePredicateFrame.modalityBindings_ignores_scoped
    (frame : SourcePredicateFrame) (group : List (SourceBinding CnLaw.NKind)) :
    ({frame with scopedModalities := group}).modalityBindings = frame.modalityBindings := by rfl

end CnLaw.Syntax
