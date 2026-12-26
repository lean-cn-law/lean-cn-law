import Parentage
/- A fixed observation can hide a common cause, and independent
   single-cause tests cannot model losses that occur only jointly. -/
namespace S6.Break
open File S5Envelope

def distinct (I : Type) : File I := ⟨Eq,Ne⟩
theorem sound (I : Type) : (distinct I).OK :=
  (distinct I).feasible.mp ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩,fun _ _ h => h,fun _ _ a => a⟩

theorem member {I : Type} {x y : I} (p : (distinct I).Path x y) : x = y :=
  (distinct I).included (r:=Eq) ⟨⟨Eq.refl,Eq.symm,Eq.trans⟩,fun _ _ h => h,
    fun _ _ h => h⟩ p

theorem paid (I : Type) : (distinct I).Each Eq (fun _ => True) (@Eq I) := by
  intro j
  refine ⟨fun i => j = i,⟨fun _ _ h p => p.trans (member h),?_⟩,?_⟩
  · intro i l d u v
    exact d (u.symm.trans v)
  · intro e _ y
    exact ⟨e,rfl,y⟩

-- The two traces are identical on the observed Boolean nodes.
-- A hidden common parent can disable both apparently separate claims.
def trace (hidden : Bool) : Trail (Option Bool) Bool (Option Bool) :=
  ⟨some, fun n m => hidden = true ∧ n ≠ none ∧ m = none, Eq⟩

theorem visible (i j : Bool) :
    (trace false).parent (some i) (some j) ↔ (trace true).parent (some i) (some j) := by
  simp [trace]

theorem clear {e : Bool} {n} (p : (trace false).At e n) : n = some e := by
  cases p with
  | start => rfl
  | up _ h => exact (Bool.noConfusion h.1)

theorem licensed :
    (trace false).Warrant (distinct Bool) Eq (fun _ => True) := by
  apply ((trace false).parents ..).mpr
  intro j
  cases j with
  | none =>
    refine ⟨fun _ => False,⟨fun _ _ _ a => a,fun _ _ _ a => a.elim⟩,?_⟩
    rintro e _ ⟨n,p,o⟩
    have r : n = none := o
    have c := (clear p).symm.trans r
    contradiction
  | some i =>
    obtain ⟨z,a,u⟩ := paid Bool i
    refine ⟨z,a,?_⟩
    rintro e k ⟨n,p,o⟩
    have r : n = some i := o
    exact u e k (Option.some.inj (r.symm.trans (clear p)))

theorem common (e : Bool) : (trace true).lost none e :=
  ⟨none,.up (n:=some e) .start ⟨rfl,by simp,rfl⟩,rfl⟩

theorem notLicensed :
    ¬(trace true).Warrant (distinct Bool) Eq (fun _ => True) := by
  intro h
  obtain ⟨z,a,u⟩ := ((trace true).parents ..).mp h none
  obtain ⟨i,rfl,pi⟩ := u false trivial (common false)
  obtain ⟨j,rfl,pj⟩ := u true trivial (common true)
  exact a.2 false true (by change false ≠ true; decide) pi pj

theorem cannotLearn :
    ¬∃ choose : (Bool → Bool → Prop) → Prop, ∀ h,
      choose (fun i j => (trace h).parent (some i) (some j)) ↔
        (trace h).Warrant (distinct Bool) Eq (fun _ => True) := by
  rintro ⟨choose,p⟩
  apply notLicensed
  apply (p true).mp
  have eq : (fun i j => (trace false).parent (some i) (some j)) =
      (fun i j => (trace true).parent (some i) (some j)) :=
    funext fun i => funext fun j => propext (visible i j)
  rw [← eq]
  exact (p false).mpr licensed

def rejects {I : Type} (_ : I) (x : Bool) := x = false
theorem strictGuard :
    (((distinct Bool).allGraphs 1 Eq).observe (fun _ => True) rejects).Release
      (fun _ => True) (· = false) ∧
    ((outside (trace true).lost 1).observe (fun _ => True) rejects).May (fun _ => True) true := by
  refine ⟨⟨?_,?_⟩,((trace true).blackbox _ none (fun e _ => common e)
    1 (by decide) (fun _ => True) rejects true).mpr trivial⟩
  · refine ⟨false,?_⟩
    apply ((distinct Bool).obstruction ..).mpr
    apply ((distinct Bool).one ..).mpr
    exact ⟨trivial,sound _,fun _ => False,⟨fun _ _ _ a => a,fun _ _ _ a => a.elim⟩,
      fun _ _ u => (u rfl).elim⟩
  · intro w q
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,z,m,k⟩ := ((distinct Bool).one  Eq (fun _ => True) rejects
      (fun _ => True) w).mp (((distinct Bool).obstruction ..).mp q)
    obtain ⟨_,rfl,u⟩ := k false trivial no
    obtain ⟨_,rfl,v⟩ := k true trivial no
    exact m.2 false true (by change false ≠ true; decide) u v

-- Two failures jointly disable a third, otherwise resilient record.
-- Every isolated loss equals its model. Actual loss is not their union.
def surge (k : Nat) : Profile (Fin 3) (Fin k → Option (Fin 3)) :=
  ⟨fun _ => True, fun mask e =>
    (outside (@Eq (Fin 3)) k).intact mask e ∧
    ¬(e = 2 ∧ (∃ i, mask i = some 0) ∧ ∃ i, mask i = some 1)⟩

theorem marginal : (surge 1) = outside (@Eq (Fin 3)) 1 := by
  have x : ∀ (mask : Fin 1 → Option (Fin 3)) (e : Fin 3),
      ¬(e = 2 ∧ (∃ i, mask i = some 0) ∧ ∃ i, mask i = some 1) := by
    rintro mask e ⟨_,⟨i,a⟩,⟨j,c⟩⟩
    rw [Subsingleton.elim i j] at a
    exact (by decide : (0:Fin 3) ≠ 1) (Option.some.inj (a.symm.trans c))
  simp only [surge,x,not_false_eq_true,and_true]
  rfl

theorem interaction :
    (surge 1).Predicts ((distinct (Fin 3)).reduced 1 Eq) (fun _ => True) ∧
    ¬(surge 2).Predicts ((distinct (Fin 3)).reduced 2 Eq) (fun _ => True) := by
  constructor
  · rw [marginal]
    exact ((distinct (Fin 3)).allBudgets Eq (fun _ => True) Eq (sound _)).mp (paid _) 1
  · intro h
    let mask : Fin 2 → Option (Fin 3) := fun i => if i = 0 then some 0 else some 1
    have dead : ∀ e, ¬(surge 2).intact mask e := by
      intro e live
      by_cases a : e = 0
      · exact live.1 ⟨0,0,rfl,a.symm⟩
      by_cases d : e = 1
      · exact live.1 ⟨1,1,rfl,d.symm⟩
      exact live.2 ⟨by omega,⟨0,rfl⟩,⟨1,rfl⟩⟩
    obtain ⟨f,⟨_,p⟩,v⟩ := (Profile.tight (surge 2) ((distinct (Fin 3)).reduced 2 Eq) (fun _ => True)
      (((distinct (Fin 3)).legal 2 Eq).mpr (sound _))).mpr h mask trivial
    have all : ∀ i, ∃ c, f i c := by
      intro i
      have u : Hit Eq f i := Classical.byContradiction fun no => dead i (v i trivial no)
      obtain ⟨j,c,hj,r⟩ := u
      exact ⟨c,hj.symm ▸ r⟩
    obtain ⟨a,u⟩ := all 0
    obtain ⟨d,r⟩ := all 1
    obtain ⟨g,w⟩ := all 2
    have h01 : a ≠ d := fun z => p.2.2 0 1 a (by change (0:Fin 3) ≠ 1; decide) u (z.symm ▸ r)
    have h02 : a ≠ g := fun z => p.2.2 0 2 a (by change (0:Fin 3) ≠ 2; decide) u (z.symm ▸ w)
    have h12 : d ≠ g := fun z => p.2.2 1 2 d (by change (1:Fin 3) ≠ 2; decide) r (z.symm ▸ w)
    omega
end S6.Break
