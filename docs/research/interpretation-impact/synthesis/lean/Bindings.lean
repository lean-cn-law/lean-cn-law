import Procure
import Grid
import Family
import Ground

/- Single-root failure can be checked without enumerating all fault subsets.
   Closure across graphs, epistemic soundness and procurement are kept
   separate until the final theorem. -/
namespace S5Bindings
open S5 S5Source
variable {W E I : Type} (D : List W) (roots : List I) (dep : I → E → Bool)
  (allow : E → W → Bool) (C : List E) (x : W)

def objector (e : E) := e ∈ C ∧ allow e x = false
theorem oneRoot :
    x ∉ (book D roots 1 dep allow).live C ↔
      x ∉ D ∨ ((∃ e, objector allow C x e) ∧
        ∀ i ∈ roots, ∃ e, objector allow C x e ∧ dep i e = false) := by
  classical
  have eq (e : E) : e ∈ violations allow C x ↔ objector allow C x e := by
    simp [violations,objector]
  rw [may_iff]
  constructor
  · intro n
    by_cases q : x ∈ D
    · right
      constructor
      · apply Classical.byContradiction
        intro no
        exact n ⟨q,[],List.nil_subset _,by simp,fun e m => (no ⟨e,(eq e).mp m⟩).elim⟩
      · intro i mi
        apply Classical.byContradiction
        intro no
        apply n
        refine ⟨q,[i],?_,by simp,?_⟩
        · intro a m
          have u : a = i := by simpa using m
          exact u.symm ▸ mi
        · intro e m
          refine ⟨i,List.mem_cons_self,?_⟩
          cases k : dep i e with
          | true => exact k
          | false => exact (no ⟨e,(eq e).mp m,k⟩).elim
    · exact .inl q
  · rintro (v|⟨⟨e,k⟩,s⟩) ⟨q,t,sub,l,h⟩
    · contradiction
    cases t with
    | nil =>
      obtain ⟨_,u,_⟩ := h e ((eq e).mpr k)
      contradiction
    | cons i t =>
      have ab : t = [] := by simpa using l
      subst t
      obtain ⟨z,m,a⟩ := s i (sub List.mem_cons_self)
      obtain ⟨b,j,p⟩ := h z ((eq z).mpr m)
      have t : b = i := by simpa using j
      subst b
      simp [a] at p

-- Scope, addresses, primitive sources and allowed rules are external
-- inputs. A known-live pruned menu is a lower-cost proof of one policy.
open S4Front S5Procure S5Ground S4Tree
variable {H A : Type} (b : Book S4Front.W E H) (p : E → Nat)
    (r : Rules I A) (real : S4Front.W → Prop)
    (ok : H → I → Prop) (key : E → A) (truth : S4Front.W → A → Prop)
theorem acceptance
    (ext : r.Licence b.model (chosen C) real ok key truth)
    {t : List E} (selected : b.prepare C p bad = some t) :
    (∀ x, real x → shortcut x = S3Port.run S4Four.port (valid x)) ∧
    b.live C ≠ [] ∧ b.best C p bad t ∧
    (Core (b.live C) → wins read actual (fun _ => 1) menu (b.live t) 2) := by
  obtain ⟨f,g,_⟩ := b.release _ _ _ _ selected
  refine ⟨fun x h => (upstream x).mp ?_,(b.nonempty C).mpr f.1,g,
    fun k => support_to_tree _ _ _ k selected⟩
  exact r.external b.model (chosen C) real ok key truth _ ext f x h

-- Include the price of independently verifying the premise once.
-- This combines two disjoint ledgers with fixed, additive prices.
theorem oneShot (A B Z : Nat) (learn : A + B = Z) (cost : Nat) :
    cost + A < Z ↔ cost < B := by omega

-- Reuse is conditional on the same certificate remaining valid, no
-- feedback between procurement runs and a uniform per-run saving.
theorem amortized (m A B cost : Nat) : cost + m * A < m * (A+B) ↔ cost < m * B := by
  rw [Nat.mul_add]
  omega

end S5Bindings
