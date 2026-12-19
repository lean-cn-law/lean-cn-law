namespace Safe17
open Ground17 Space17 Anchor17 Ticket
open CnLaw.Semantics.PropertyOvercharge AdjustmentReading
-- The independent checklist records required conditions and exact ban rows.
def guard (b : List (Rule Ticket)) (vs : List (Veto Ticket)) :=
  if unified ∈ close b ∧ (lock.all (fun v => vs.any (fun u =>
      decide (u.trigger = v.trigger ∧ u.targets = v.targets)))) = true then
    some (generate slot [false,true] vs b) else none

theorem rejectMix (b : List (Rule Ticket)) (vs : List (Veto Ticket))
    (out : List (List Ticket)) (ready : guard b vs = some out)
    (a c : AdjustmentReading) (m : [left a,right c] ∈ out) : a = c := by
  unfold guard at ready
  split at ready
  · rename_i h
    obtain rfl := Option.some.inj ready
    have ban := ((exactSpace _ _ _ _ _).mp m).2.2
    have incl : ∀ v ∈ lock, v ∈ vs := by
      intro v t
      obtain ⟨u,n,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 v t)
      obtain ⟨e1,e2⟩ := of_decide_eq_true d
      have eq : u = v := by cases u; cases v; simp only at e1 e2; subst_vars; rfl
      exact eq ▸ n
    have cert := (closeIff _ _).mp h.1
    cases a <;> cases c
    · rfl
    · exact False.elim (ban ⟨⟨unified,[left strict,right existingTerm]⟩,
        incl _ (by simp [lock]),cert,by simp⟩)
    · exact False.elim (ban ⟨⟨unified,[left existingTerm,right strict]⟩,
        incl _ (by simp [lock]),cert,by simp⟩)
    · rfl
  · contradiction

theorem missingIsNotEmpty :
    guard table lock = some panels ∧
    guard table lock.tail = none ∧
    guard (table.filter (fun r => r.src != 2)) lock = none ∧
    guard (table.filter (fun r => r.src ≤ 2)) lock = some [] := by decide
-- Approval of the checklist still cannot certify the exhaustiveness of the source register.
theorem lostAlternative :
    guard (table.filter (fun r => r.src ≤ 4)) lock =
      some [[left strict,right strict]] ∧
    [left existingTerm,right existingTerm] ∈ panels := by decide
end Safe17

#print axioms Safe17.rejectMix
#print axioms Safe17.missingIsNotEmpty
#print axioms Safe17.lostAlternative
