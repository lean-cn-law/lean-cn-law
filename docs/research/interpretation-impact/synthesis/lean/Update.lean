import Cost

namespace S1Delta
open S1Cost
variable {A I R S : Type}

def changed (g h : A → Bool) (p : List A) : Prop :=
  ∃ a ∈ p, g a ≠ h a

-- Equality of the residual list is equivalent to equality on its exact support.
-- Order and duplicate occurrences are fixed by p, so no injectivity assumption.
theorem gap_iff (g h : A → Bool) (p : List A) :
    gap g p = gap h p ↔ ∀ a ∈ p, g a = h a := by
  constructor
  · intro eq a ha
    have e : (g a = false ↔ h a = false) := by
      have m : (a ∈ gap g p ↔ a ∈ gap h p) := by rw [eq]
      simpa only [mem_gap, ha, true_and] using m
    cases hg : g a <;> cases hh : h a <;> simp_all
  · intro eq
    exact List.filter_congr (fun a ha => congrArg Bool.not (eq a ha))

theorem gap_changed (g h : A → Bool) (p : List A) :
    gap g p ≠ gap h p ↔ changed g h p := by
  classical
  simp [ne_eq,gap_iff,changed]

-- i identifies a plan in an unchanged catalogue. Permission may include
-- version, provenance, independent evidence and the right to reuse a record.
def residual (plans : I → List A) (g : A → Bool) (i : I) := gap g (plans i)

theorem least (plans : I → List A) (g h : A → Bool)
    (allow redo : I → Prop) :
    U2147.Safe allow (residual plans g) (residual plans h) redo ↔
      ∀ i, (¬ allow i ∨ changed g h (plans i)) → redo i := by
  classical
  rw [U2147.least]
  apply forall_congr'
  intro i
  rw [← gap_changed]
  simp only [U2147.Need, residual]
  by_cases a : allow i <;> simp [a]

theorem direct (plans : I → List A) (g h : A → Bool) (allow : I → Prop) :
    U2147.Safe allow (residual plans g) (residual plans h)
      (fun i => ¬ (allow i ∧ ∀ a ∈ plans i, g a = h a)) :=
  U2147.incremental _ _ allow _ (fun i eq => (gap_iff g h (plans i)).mpr eq)

def refresh (plans : I → List A) (g h : A → Bool) (pick : I → Bool) (i : I) :=
  if pick i then residual plans h i else residual plans g i

-- This concerns numerical content only. Permission to import old approvals is
-- a separate conjunct in least. No correct selection can omit a changed list.
theorem replay_iff (plans : I → List A) (g h : A → Bool) (pick : I → Bool) :
    refresh plans g h pick = residual plans h ↔
      ∀ i, changed g h (plans i) → pick i = true := by
  constructor
  · intro e i diff
    have v := congrFun e i
    cases k : pick i with
    | true => rfl
    | false =>
      exact False.elim (((gap_changed g h _).mpr diff)
        (by simpa only [refresh,residual,k,Bool.false_eq_true,ite_false] using v))
  · intro all
    funext i
    cases k : pick i with
    | true => simp [refresh,k]
    | false =>
      have same : gap g (plans i) = gap h (plans i) := by
        apply Classical.byContradiction
        intro bad
        have yes := all i ((gap_changed _ _ _).mp bad)
        simp [k] at yes
      simpa [refresh,k,residual] using same

theorem aggregate (plans : I → List A) (g h : A → Bool) (pick : I → Bool)
    (readout : (I → List A) → R)
    (all : ∀ i, changed g h (plans i) → pick i = true) :
    readout (refresh plans g h pick) = readout (residual plans h) :=
  congrArg readout ((replay_iff plans g h pick).mpr all)

-- A support may retain alternative accepted witnesses. Their identity is still
-- evidence and not part of a Boolean support key.
def present (active : S → Prop) := ∃ s, active s

theorem one_backup (active : S → Prop) (s t : S) (ht : active t) (diff : t ≠ s) :
    present active ↔ present (fun u => active u ∧ u ≠ s) :=
  ⟨fun _ => ⟨t,ht,diff⟩,fun ⟨u,hu,_⟩ => ⟨u,hu⟩⟩

theorem lost_last (active : S → Prop) (s : S) (was : active s) :
    (present active ∧ ¬ present (fun t => active t ∧ t ≠ s)) ↔
      ∀ t, active t → t = s := by
  classical
  constructor
  · intro h t ht
    exact Classical.byContradiction fun ne => h.2 ⟨t,ht,ne⟩
  · intro one
    exact ⟨⟨s,was⟩,fun ⟨t,ht,ne⟩ => ne (one t ht)⟩

theorem authority_not_preserved :
    ∃ a b : Bool → Prop, (present a ↔ present b) ∧ a ≠ b := by
  refine ⟨(· = true),(· = false), ⟨fun _ => ⟨false,rfl⟩,fun _ => ⟨true,rfl⟩⟩, ?_⟩
  intro eq
  have wrong : true = false := Eq.mp (congrFun eq true) rfl
  cases wrong
end S1Delta
