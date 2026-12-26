import Cut

namespace Repair
open Discover
variable {W K V F Y : Type}
variable (ws : List W) (key : W → K) (target : W → Y) (field : W → F → V)

def enough (s : List F) := sameOn ws (fun x => (key x,observe field s x)) target

-- A complement must separate every conflict in the original key, and only those.
theorem hit_iff (s : List F) :
    enough ws key target field s ↔
      ∀ p, Valid ws key target p → observe field s p.1 ≠ observe field s p.2 := by
  constructor
  · intro h p e eq
    exact e.2.2.2 (h _ e.1 _ e.2.1 (Prod.ext e.2.2.1 eq))
  · intro h x hx y hy k
    exact Classical.byContradiction fun ne =>
      h (x,y) ⟨hx,hy,congrArg Prod.fst k,ne⟩ (congrArg Prod.snd k)

theorem monotone {s t : List F} (sub : ∀ i ∈ s, i ∈ t)
    (h : enough ws key target field s) : enough ws key target field t := by
  rw [hit_iff] at h ⊢
  intro p v eq
  exact h p v ((Cut.agree field _ _ _).mpr
    (fun i hi => (Cut.agree field _ _ _).mp eq i (sub i hi)))

theorem full_menu (fs : List F) : fs ∈ menus fs := by
  induction fs with
  | nil => simp [menus]
  | cons a xs ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨xs,ih,rfl⟩))

-- If all allowed additions fail, the indistinguishable pair survives every selection.
theorem blocked (fs : List F) :
    (¬ enough ws key target field fs) ↔
    ∃ p, Valid ws key target p ∧ ∀ s ∈ menus fs, observe field s p.1 = observe field s p.2 := by
  rw [hit_iff]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Classical.not_forall.mp h
    have v : Valid ws key target p := Classical.byContradiction (fun n => hp (fun e => (n e).elim))
    have same := Classical.byContradiction (p := observe field fs p.1 = observe field fs p.2)
      (fun ne => hp (fun _ => ne))
    exact ⟨p,v,fun s hs => (Cut.agree field s _ _).mpr
      (fun i hi => (Cut.agree field fs _ _).mp same i (only_declared hs i hi))⟩
  · rintro ⟨p,hp,h⟩ a
    apply a p hp
    exact h fs (full_menu fs)

section
variable [DecidableEq K] [DecidableEq Y] [DecidableEq V]

def candidates (fs : List F) :=
  let edges := pairs ws key target
  (menus fs).filter fun s => edges.all fun p =>
    decide (observe field s p.1 ≠ observe field s p.2)

theorem candidates_iff (fs s : List F) :
    s ∈ candidates ws key target field fs ↔
      s ∈ menus fs ∧ enough ws key target field s := by
  simp only [candidates,List.mem_filter,List.all_eq_true,decide_eq_true_eq,
    pairs_spec,hit_iff]

def cheapest (fs : List F) (price : List F → Nat) :=
  let plans := candidates ws key target field fs
  plans.filter fun s => plans.all fun t => decide (price s ≤ price t)

theorem optimum (fs s : List F) (price : List F → Nat) :
    s ∈ cheapest ws key target field fs price ↔
      s ∈ menus fs ∧ enough ws key target field s ∧
        ∀ t ∈ menus fs, enough ws key target field t → price s ≤ price t := by
  simp only [cheapest,List.mem_filter,List.all_eq_true,decide_eq_true_eq,
    candidates_iff,and_imp,and_assoc]

-- An optimizer exists precisely when the entire catalogue suffices.
theorem exists_iff (fs : List F) (price : List F → Nat) :
    (∃ s, s ∈ cheapest ws key target field fs price) ↔ enough ws key target field fs := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨m,safe,_⟩ := (optimum ws key target field fs s price).mp h
    exact monotone ws key target field (only_declared m) safe
  · intro h
    have mem : fs ∈ candidates ws key target field fs :=
      (candidates_iff ..).mpr ⟨full_menu fs,h⟩
    cases e : best price (candidates ws key target field fs) with
    | none =>
      rw [(best_none ..).mp e] at mem
      contradiction
    | some s =>
      obtain ⟨hs,le⟩ := best_min _ _ _ e
      refine ⟨s,(optimum ..).mpr ?_⟩
      obtain ⟨m,g⟩ := (candidates_iff ..).mp hs
      exact ⟨m,g,fun t mt good => le t ((candidates_iff ..).mpr ⟨mt,good⟩)⟩

-- Sufficient for output equality does not force any chosen implementation to be right.
theorem cannot_infer_correctness :
    enough [true,false] id id (fun (_ _ : Bool) => false) [] ∧
    ∀ x ∈ [true,false], (!x) ≠ id x := by
  constructor
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · intro x _
    cases x <;> decide
end

-- Evidence of a local loss can be reconstructed without trusting a global consistency claim.
theorem local_omission {x y : W} (tx : target x ≠ target y)
    (a b c : W → Y) (locked : a x = a y)
    (hx : a x = b x ∧ b x = c x) (hy : a y = b y ∧ b y = c y) :
    (a x ≠ target x ∧ b x ≠ target x ∧ c x ≠ target x) ∨
    (a y ≠ target y ∧ b y ≠ target y ∧ c y ≠ target y) := by
  by_cases hit : a x = target x
  · have ne : a y ≠ target y := fun eq => tx (hit.symm.trans (locked.trans eq))
    exact Or.inr ⟨ne,fun h => ne (hy.1.trans h),fun h => ne (hy.1.trans (hy.2.trans h))⟩
  · exact Or.inl ⟨hit,fun h => hit (hx.1.trans h),fun h => hit (hx.1.trans (hx.2.trans h))⟩
end Repair

#print axioms Repair.hit_iff
#print axioms Repair.monotone
#print axioms Repair.full_menu
#print axioms Repair.blocked
#print axioms Repair.candidates_iff
#print axioms Repair.optimum
#print axioms Repair.exists_iff
#print axioms Repair.cannot_infer_correctness
#print axioms Repair.local_omission
