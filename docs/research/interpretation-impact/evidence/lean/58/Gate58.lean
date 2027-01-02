import ScopeKey58
namespace Gate58
open Scope58 ScopeKey58 Decode58 Local58
variable {U F H : Type} [DecidableEq U] [DecidableEq F] [DecidableEq H]

-- Require a nonempty output and an independent license for each marked row.
-- That license is a parameter. This guard never confers legal authority.
def gate (d : List (Word U F H)) (t : List U) (target : List (Row F (Tagged H)))
    (license : Row F (Tagged H) → Bool) : Option (List F) :=
  if !target.isEmpty && target.all license && verify d t target then some (small target) else none

theorem gateIff (d : List (Word U F H)) (t : List U) (target : List (Row F (Tagged H)))
    (license : Row F (Tagged H) → Bool) (k : List F) :
    gate d t target license = some k ↔
      target ≠ [] ∧ (∀ r ∈ target, license r = true) ∧ (∃ p, Valid d t p) ∧
      (∀ p, Valid d t p → compile (mark 0 p) = target) ∧ small target = k := by
  have ne : (!target.isEmpty) = true ↔ target ≠ [] := by cases target <;> simp
  unfold gate
  split <;> rename_i h
  · simp only [Bool.and_eq_true, ne, List.all_eq_true, verifyIff] at h
    exact ⟨fun e => ⟨h.1.1,h.1.2,h.2.1,h.2.2, Option.some.inj e⟩,
      fun e => congrArg some e.2.2.2.2⟩
  · simp only [Bool.and_eq_true, ne, List.all_eq_true, verifyIff] at h
    exact ⟨(fun e => nomatch e), fun e => (h ⟨⟨e.1,e.2.1⟩,e.2.2.1,e.2.2.2.1⟩).elim⟩

theorem certified (d : List (Word U F H)) (t : List U) (target : List (Row F (Tagged H)))
    (license : Row F (Tagged H) → Bool) {k : List F} (ok : gate d t target license = some k) :
    (∃ p, Valid d t p) ∧ target ≠ [] ∧ (∀ r ∈ target, license r = true) ∧
      (∀ p, Valid d t p → ∀ u, run u target = interpret u (mark 0 p)) ∧
      (∀ kept : List F, (∀ p, Valid d t p →
        Depends kept (fun w => interpret w (mark 0 p))) ↔ k ⊆ kept) := by
  obtain ⟨ne,granted,ex,all,eq⟩ := (gateIff d t target license k).mp ok
  have check := (verifyIff d t target).mpr ⟨ex,all⟩
  have ret := returns.mpr ⟨target,check,eq⟩
  exact ⟨ex,ne,granted,(preserve d t target check).2,(textMinimum ret).2⟩

theorem unsupported {d : List (Word U F H)} {t : List U} {rs : List (Row F (Tagged H))}
    {ok : Row F (Tagged H) → Bool} (gap :
       rs = [] ∨ (∃ r ∈ rs, ok r = false) ∨ (¬ ∃ p, Valid d t p) ∨
       (∃ p, Valid d t p ∧ compile (mark 0 p) ≠ rs)) :
    gate d t rs ok = none := by
  cases h : gate d t rs ok with
  | none => rfl
  | some k =>
    obtain ⟨ne,g,ex,all,_⟩ := (gateIff d t rs ok k).mp h
    exfalso
    rcases gap with same|⟨r,m,f⟩|bad|⟨p,hp,diff⟩
    · exact ne same
    · exact Bool.false_ne_true (f.symm.trans (g r m))
    · exact bad ex
    · exact diff (all p hp)
end Gate58
#print axioms Gate58.gateIff
#print axioms Gate58.certified
#print axioms Gate58.unsupported
