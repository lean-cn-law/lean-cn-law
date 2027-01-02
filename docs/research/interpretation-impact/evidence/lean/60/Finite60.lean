import Residual60
namespace Finite60
open Residual60 Missing60
variable {W O A K V : Type}

theorem size (cat : List K) : (selections cat).length = 2 ^ cat.length := by
  induction cat with
  | nil => rfl
  | cons k ks ih =>
    rw [selections,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem badPair {real : W → Prop} {obs : W → O} {ans : W → A}
    {test : K → W → V} {ks : List K} (h : ¬Safe real obs ans test ks) :
    ∃ x y, real x ∧ real y ∧ obs x = obs y ∧ (∀ k ∈ ks, test k x = test k y) ∧ ans x ≠ ans y := by
  apply Classical.byContradiction
  intro u
  exact h (fun x y p q o e => Classical.byContradiction (fun d => u ⟨x,y,p,q,o,e,d⟩))

-- Noncomputable witness existence. This does not decide the feasibility of an external interpretation.
theorem choosePairs (real : W → Prop) (obs : W → O) (ans : W → A)
    (test : K → W → V) (plans : List (List K)) :
    ∃ xs : List W, (∀ x ∈ xs, real x) ∧ xs.length ≤ 2 * plans.length ∧
      ∀ ks ∈ plans, Sufficient xs (enrich obs test ks) ans → Safe real obs ans test ks := by
  induction plans with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons ks tail ih =>
    obtain ⟨xs,sub,bound,cov⟩ := ih
    by_cases h : Safe real obs ans test ks
    · refine ⟨xs,sub,by simp only [List.length_cons]; omega,?_⟩
      intro q m ok
      rcases List.mem_cons.mp m with rfl|u
      · exact h
      · exact cov q u ok
    · obtain ⟨x,y,hx,hy,e,l,d⟩ := badPair h
      refine ⟨x::y::xs,?_,by simp only [List.length_cons]; omega,?_⟩
      · intro t mt
        rcases List.mem_cons.mp mt with rfl|g
        · exact hx
        rcases List.mem_cons.mp g with rfl|u
        · exact hy
        · exact sub _ u
      · intro q m ok
        rcases List.mem_cons.mp m with rfl|u
        · exact False.elim (d (ok x (by simp) y (by simp) ((enrich_eq _ _ _ _ _).mpr ⟨e,l⟩)))
        · exact cov q u (fun a ha b hb => ok a (by simp [ha]) b (by simp [hb]))

theorem finiteWitness (real : W → Prop) (obs : W → O) (ans : W → A)
    (test : K → W → V) (cat : List K) :
    ∃ xs : List W, (∀ x ∈ xs, real x) ∧ xs.length ≤ 2 * 2 ^ cat.length ∧
      Reduces real xs obs ans test cat := by
  obtain ⟨xs,sub,n,cov⟩ := choosePairs real obs ans test (selections cat)
  rw [size] at n
  exact ⟨xs,sub,n,(transfer _ _ _ _ _ _).mp fun ks m => cov ks ((mem_selections _ _).mpr m)⟩

-- CEGIS with an actual oracle. Each retained pair rules out at least the submitted plan.
def Survives (obs : W → O) (ans : W → A) (test : K → W → V)
    (xs : List W) (plans : List (List K)) :=
  ∀ ks ∈ plans, Sufficient xs (enrich obs test ks) ans

inductive Trace (real : W → Prop) (obs : W → O) (ans : W → A)
    (test : K → W → V) (cat : List K) : List W → List (List K) → Prop where
  | stop (xs) : Trace real obs ans test cat xs []
  | next {xs q tail x y} (m : List.Sublist q cat)
      (ok : Sufficient xs (enrich obs test q) ans)
      (rx : real x) (ry : real y)
      (same : enrich obs test q x = enrich obs test q y) (d : ans x ≠ ans y)
      (rest : Trace real obs ans test cat (x::y::xs) tail) :
      Trace real obs ans test cat xs (q::tail)

theorem progress {real : W → Prop} {obs : W → O} {ans : W → A} {test : K → W → V}
    {cat : List K} {xs : List W} {qs : List (List K)}
    (tr : Trace real obs ans test cat xs qs) :
    qs.Nodup ∧ qs ⊆ selections cat ∧ Survives obs ans test xs qs := by
  induction tr with
  | stop xs => exact ⟨by simp,by simp,by simp [Survives]⟩
  | @next xs q tail x y m ok _ _ same d _ ih =>
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_,?_⟩
    · intro p
      exact d (ih.2.2 q p x (by simp) y (by simp) same)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|z'
      · exact (mem_selections _ _).mpr m
      · exact ih.2.1 z'
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|z'
      · exact ok
      · exact fun a ha b hb => ih.2.2 _ z' a (by simp [ha]) b (by simp [hb])

theorem bound {real : W → Prop} {obs : W → O} {ans : W → A} {test : K → W → V}
    {cat : List K} {xs : List W} {qs : List (List K)}
    (tr : Trace real obs ans test cat xs qs) : qs.length ≤ 2 ^ cat.length := by
  rw [← size]
  exact List.Nodup.length_le_of_subset (progress tr).1 (progress tr).2.1
end Finite60

#print axioms Finite60.size
#print axioms Finite60.badPair
#print axioms Finite60.choosePairs
#print axioms Finite60.finiteWitness
#print axioms Finite60.progress
#print axioms Finite60.bound
