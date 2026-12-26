import Scope58
import Reduct58
namespace ScopeKey58
open Scope58 Decode58 Local58 Reduct58
variable {U F H : Type}

def footprint (q : List (Row F H)) : List F :=
  q.flatMap fun r => r.2.map Prod.fst

theorem atRow (r : Row F H) (u v : Env F)
    (same : ∀ a ∈ r.2, u a.1 = v a.1) : active u r = active v r := by
  have eq (l : List (F × Bool)) (h : ∀ a ∈ l, u a.1 = v a.1) :
      l.all (fun e => u e.1 == e.2) = l.all (fun e => v e.1 == e.2) := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.all_cons,List.all_cons,h a List.mem_cons_self,
          ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))]
  unfold active
  rw [eq r.2 same]

theorem covers (q : List (Row F H)) : Depends (footprint q) (fun u => run u q) := by
  intro u v same
  induction q with
  | nil => rfl
  | cons r rs ih =>
    have h := atRow r u v fun a ma => same _ (List.mem_flatMap.mpr
      ⟨r,List.mem_cons_self,List.mem_map.mpr ⟨_,ma,rfl⟩⟩)
    have rest := ih (fun a ha => same a (by
      simp only [footprint,List.flatMap_cons,List.mem_append]
      exact .inr ha))
    dsimp only [run] at rest ⊢
    rw [List.filterMap_cons,List.filterMap_cons,h,rest]

variable [DecidableEq U] [DecidableEq F] [DecidableEq H]
def small (r : List (Row F H)) := reduce (fun w => run w r) (footprint r)
def infer (d : List (Word U F H)) (t : List U) : Option (List F) :=
  match read d t with
  | [] => none
  | h::r => if (h::r).all (fun q => decide (q = h)) then some (small h) else none

theorem returns {d : List (Word U F H)} {t : List U} {kept : List F} :
    infer d t = some kept ↔ ∃ z, verify d t z = true ∧ small z = kept := by
  unfold infer verify
  cases h : read d t with
  | nil => simp
  | cons a l =>
    constructor
    · simp only
      split
      · intro e
        rename_i q
        exact ⟨a,by simpa using q,Option.some.inj e⟩
      · intro c
        cases c
    · rintro ⟨z,pass,eq⟩
      have all : (a::l).all (fun q => decide (q = z)) = true := (Bool.and_eq_true_iff.mp pass).2
      have same := of_decide_eq_true (List.all_eq_true.mp all a List.mem_cons_self)
      subst z
      simp [all,eq]

-- The conclusion concerns all licensed decodings simultaneously. Sorted or
-- unordered sets of legal consequences are a different target.
theorem textMinimum {d : List (Word U F H)} {t : List U} {minimal : List F}
    (ok : infer d t = some minimal) :
    (∃ p, Valid d t p) ∧ ∀ kept : List F,
     (∀ p, Valid d t p → Depends kept (fun w => interpret w (mark 0 p))) ↔
       minimal ⊆ kept := by
  obtain ⟨z,pass,rfl⟩ := returns.mp ok
  obtain ⟨ex,exactRun⟩ := preserve d t z pass
  refine ⟨ex,fun kept => ?_⟩
  have crit : Depends kept (fun w => run w z) ↔ small z ⊆ kept :=
    minimum _ _ (covers z) kept
  rw [← crit]
  constructor
  · intro test u v eq
    obtain ⟨p,hp⟩ := ex
    change run u z = run v z
    rw [exactRun p hp u,exactRun p hp v]
    exact test p hp u v eq
  · intro test p hp u v eq
    change interpret u (mark 0 p) = interpret v (mark 0 p)
    rw [← exactRun p hp u,← exactRun p hp v]
    exact test u v eq

-- The stronger check asks for identical auditable rows. Merely agreeing
-- as an unlabelled Boolean function is insufficient to identify the duty.
theorem changedLabel {d : List (Word U F H)} {t : List U}
    {a b : List (Row F (Tagged H))} (ha : verify d t a = true) (ne : a ≠ b) :
    verify d t b = false := by
  rw [Bool.eq_false_iff]
  intro pass
  obtain ⟨⟨p,h⟩,stable⟩ := (verifyIff d t a).mp ha
  exact ne ((stable p h).symm.trans (((verifyIff d t b).mp pass).2 p h))
end ScopeKey58
#print axioms ScopeKey58.atRow
#print axioms ScopeKey58.covers
#print axioms ScopeKey58.returns
#print axioms ScopeKey58.textMinimum
#print axioms ScopeKey58.changedLabel
