import Reduct58
namespace Flex58
open Reduct58 Local58 Decide58
variable {F V : Type} [DecidableEq F]

-- V need not have decidable equality. Instead, observations have a proven
-- comparison procedure. Infinite answer functions are allowed.
def hit (xs : List F) (cmp : Env F → Env F → Bool) (a : F) :=
  (tables xs).any fun u => !(cmp (setAt a false u) (setAt a true u))

def key (xs : List F) (cmp : Env F → Env F → Bool) :=
  xs.eraseDups.filter (hit xs.eraseDups cmp)

variable (val : Env F → V) (cmp : Env F → Env F → Bool)
  (eq : ∀ u v, cmp u v = true ↔ val u = val v)
include eq

theorem hitIff (xs : List F) (dep : Depends xs val) (a : F) :
    hit xs cmp a = true ↔ Pivotal val a := by
  simp only [hit,List.any_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨u,_,no⟩
    exact ⟨u,fun h => Bool.false_ne_true (no.symm.trans ((eq _ _).mpr h))⟩
  · rintro ⟨u,diff⟩
    obtain ⟨v,m,e⟩ := Decide58.covers xs u
    have common (b : Bool) : val (setAt a b u) = val (setAt a b v) := by
      apply dep
      intro c mc
      simp [setAt,e c mc]
    refine ⟨v,m,?_⟩
    rw [Bool.eq_false_iff]
    exact fun wrong => diff ((common false).trans (((eq _ _).mp wrong).trans (common true).symm))

theorem least (xs : List F) (dep : Depends xs val) (ks : List F) :
    Depends ks val ↔ key xs cmp ⊆ ks := by
  have t : Depends xs.eraseDups val :=
    fun u v h => dep u v (fun a m => h a (by simpa using m))
  rw [necessarySufficient val xs.eraseDups ks t]
  constructor
  · intro h a ma
    obtain ⟨i,p⟩ := List.mem_filter.mp ma
    exact h a i ((hitIff val cmp eq _ t a).mp p)
  · intro incl a i p
    exact incl (List.mem_filter.mpr ⟨i,(hitIff val cmp eq _ t a).mpr p⟩)

theorem evidence (xs : List F) (dep : Depends xs val) (a : F) :
    a ∈ key xs cmp ↔ a ∈ xs ∧ Pivotal val a := by
  have t : Depends xs.eraseDups val :=
    fun u v h => dep u v (fun k m => h k (by simpa using m))
  rw [key,List.mem_filter,hitIff val cmp eq _ t]
  simp
end Flex58
#print axioms Flex58.hitIff
#print axioms Flex58.least
#print axioms Flex58.evidence
