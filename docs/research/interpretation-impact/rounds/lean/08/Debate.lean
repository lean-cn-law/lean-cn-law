namespace Debate
open EventTime CnLaw.Semantics.PropertyRenewal

-- Only fully observed times, one fixed duty and one fixed agreed-zero input.
abbrev Rule := Int → Phase → Bool
def agrees (f h : Rule) := ∀ g p, allowed g p → f g p = h g p
def anchored (f : Rule) := ∀ g p, allowed g p →
  (0 < g → f g p = true) ∧ (g < 0 ∨ p = .after → f g p = false)
def order (p : Phase) : Nat := p.ctorIdx
def earlier (g : Int) (p : Phase) (h : Int) (q : Phase) :=
  h < g ∨ (g = h ∧ order p ≤ order q)
def monotone (f : Rule) := ∀ g p h q, allowed g p → allowed h q →
  earlier g p h q → f h q = true → f g p = true

def cut (a e : Bool) : Rule := fun g p =>
  if 0 < g then true else if g < 0 then false else
  match p with
  | .before => a
  | .atExpiry => e
  | _ => false
def asEv (b : Bool) := if b then Evidence.yes else Evidence.no
def agreesUpstream (f : Rule) := ∃ wide : Bool, ∀ g p, allowed g p →
  asEv (f g p) = (if wide then (answer g p .agreedZero).2 else (answer g p .agreedZero).1)

theorem upstream (g : Int) (p : Phase) (ok : allowed g p) :
    answer g p .agreedZero = (asEv (cut true false g p),asEv (cut true true g p)) ∧
    earlierDateOnly g p .agreedZero = asEv (cut false false g p) := by
  have hn := (sameZone g p).mpr ok
  have eq (a e : Bool) : cut a e g p = cut a e (norm g) p := by
    unfold cut norm
    by_cases h : 0 < g <;> by_cases k : g < 0 <;> by_cases t : g < 90 <;> by_cases z : g = 0 <;>
      simp [h,k,t,z] <;> omega
  have ed : earlierDateOnly g p .agreedZero = earlierDateOnly (norm g) p .agreedZero := by
    have pos : 0 < norm g ↔ 0 < g := by
      unfold norm
      split <;> first | omega | split <;> first | omega | split <;> omega
    unfold earlierDateOnly
    simp only [pos]
    rw [show refusalNotice (row (norm g) p .agreedZero) = refusalNotice (row g p .agreedZero)
          from congrArg Prod.fst (answersEq _ _ _)]
  rw [← answersEq,eq,eq true true,ed,eq false false]
  have range : norm g ∈ ([-1,0,1,90] : List Int) := by
    by_cases h : g < 0 <;> by_cases e : g = 0 <;> by_cases k : g < 90 <;>
      simp [norm,h,e,k] <;> omega
  revert hn
  generalize norm g = d at *
  simp only [List.mem_cons,List.not_mem_nil,or_false] at range
  rcases range with rfl|rfl|rfl|rfl <;> cases p <;> decide

theorem cutAnchored (a e : Bool) : anchored (cut a e) := by
  intro g p ok
  constructor
  · intro h
    simp [cut,h]
  · rintro (neg|rfl)
    · simp [cut,neg,show ¬0 < g by omega]
    · change g ≤ 0 at ok
      simp [cut,show ¬0 < g by omega]

theorem reconstruct (f : Rule) (a : anchored f) :
    agrees f (cut (f 0 .before) (f 0 .atExpiry)) := by
  intro g p ok
  by_cases pos : 0 < g
  · exact ((a g p ok).1 pos).trans (((cutAnchored _ _ g p ok).1 pos).symm)
  by_cases neg : g < 0
  · exact ((a g p ok).2 (.inl neg)).trans (((cutAnchored _ _ g p ok).2 (.inl neg)).symm)
  have z : g = 0 := by omega
  subst g
  cases p with
  | before | atExpiry => rfl
  | after => exact (a _ _ ok).2 (.inr rfl)
  | unknown => exact False.elim ok

theorem identify (a e b d : Bool) : agrees (cut a e) (cut b d) ↔ a = b ∧ e = d := by
  refine ⟨fun h => ⟨h 0 .before (by decide),h 0 .atExpiry (by decide)⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  exact fun _ _ _ => rfl

theorem orderTest (f : Rule) (a : anchored f) :
    monotone f ↔ (f 0 .atExpiry = true → f 0 .before = true) := by
  refine ⟨fun h => h 0 .before 0 .atExpiry (by decide) (by decide) (Or.inr ⟨rfl,by decide⟩),?_⟩
  intro endpoint g p h q u v ord yes
  by_cases pos : 0 < g
  · exact (a _ _ u).1 pos
  have nonneg : 0 ≤ h := by
    apply Classical.byContradiction
    intro ng
    exact Bool.false_ne_true (((a _ _ v).2 (.inl (by omega))).symm.trans yes)
  unfold earlier at ord
  have le : h ≤ g := by omega
  have hz : h = 0 := by omega
  have gz : g = 0 := by omega
  subst g
  subst h
  have bad := (a 0 .after (by decide)).2 (.inr rfl)
  cases q <;> cases p <;> simp [order,allowed,bad] at u v ord yes ⊢ <;> first | exact yes | exact endpoint yes | contradiction

theorem oldCriterion (f : Rule) (a : anchored f) :
    agreesUpstream f ↔ f 0 .before = true := by
  constructor
  · rintro ⟨b,h⟩
    have yes := h 0 .before (by decide)
    cases b <;> cases e : f 0 .before <;> first | rfl | (rw [e] at yes; contradiction)
  · intro h
    refine ⟨f 0 .atExpiry,?_⟩
    intro g p ok
    rw [reconstruct f a g p ok,h,(upstream g p ok).1]
    cases f 0 .atExpiry <;> rfl

theorem enlarged (f : Rule) (a : anchored f) (mono : monotone f) :
    agreesUpstream f ∨ agrees f (cut false false) := by
  cases e : f 0 .before with
  | true => exact .inl ((oldCriterion _ a).mpr e)
  | false =>
    have no : f 0 .atExpiry = false := by
      cases z : f 0 .atExpiry with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (e.symm.trans ((orderTest f a).mp mono z)))
    have eq := reconstruct f a
    rw [e,no] at eq
    exact .inr eq

theorem excluded :
    anchored (cut false true) ∧ ¬monotone (cut false true) ∧
    monotone (cut false false) ∧ ¬agreesUpstream (cut false false) := by
  rw [orderTest _ (cutAnchored false true),orderTest _ (cutAnchored false false),
    oldCriterion _ (cutAnchored false false)]
  exact ⟨cutAnchored _ _,by decide,by decide,by decide⟩
end Debate

#print axioms Debate.upstream
#print axioms Debate.cutAnchored
#print axioms Debate.reconstruct
#print axioms Debate.identify
#print axioms Debate.orderTest
#print axioms Debate.oldCriterion
#print axioms Debate.enlarged
#print axioms Debate.excluded
