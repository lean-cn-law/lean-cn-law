import Boundary

namespace OpenExt
def anyW (_ : State Nat) := True
def topW : State Nat := fun _ => True

theorem range_cost (n : Nat) (l : List Nat)
    (all : ∀ i, i < n → i ∈ l) : n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h := all k (by omega)
    have step := ih (l.erase k)
      (fun i hi => (List.mem_erase_of_ne (by omega : i ≠ k)).mpr (all i (by omega)))
    rw [List.length_erase_of_mem h] at step
    have pos : 0 < l.length := List.length_pos_of_mem h
    omega

/-- The worst-case cap cannot be reduced, even on an unrestricted domain. -/
theorem sharp (d b k : Nat) :
    (∀ S T : Rules Nat Unit, Width S d → BlockBound T b →
      (Probe anyW S T k → Covers anyW S T)) ↔ d+b ≤ k := by
  rw [uniform_iff]
  constructor
  · intro h
    obtain ⟨v,_,hit,_,l,le,sub⟩ :=
      h topW trivial (List.range (d+b)) (by simp) (fun _ _ => trivial)
    exact Nat.le_trans (range_cost _ l
      (fun i hi => sub i (hit i (List.mem_range.mpr hi)))) le
  · intro le w _ l len sub
    exact ⟨fromList l,trivial,fun _ h => h,sub,l,Nat.le_trans len le,fun _ h => h⟩

def together (v : State Nat) := v 0 ↔ v 1
theorem coupling : ¬ Restore together 1 1 := by
  intro h
  obtain ⟨v,hv,has,_,l,len,sub⟩ :=
    h topW (Iff.rfl) [0] (by simp) (fun _ _ => trivial)
  have z := has 0 (by simp [fromList])
  have t : 2 ≤ l.length := by
    apply range_cost 2
    intro i hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact sub _ z
    · exact sub _ (hv.mp z)
  omega

theorem coupling_repaired : Restore together 1 2 := by
  intro w hw l len sub
  by_cases h : 0 ∈ l ∨ 1 ∈ l
  · have z : w 0 := h.elim (sub 0) (fun i => hw.mpr (sub 1 i))
    have cover : ∀ i, i ∈ l → i = 0 ∨ i = 1 := by
      cases l with
      | nil => simp
      | cons x xs =>
        have e : xs = [] := by simpa using len
        subst xs
        simp at h ⊢
        exact h.imp Eq.symm Eq.symm
    refine ⟨fromList [0,1],by simp [together,fromList],?_,?_,[0,1],by simp,fun _ hi => hi⟩
    · exact fun i hi => by simpa [fromList] using cover i hi
    · intro i hi
      simp [fromList] at hi
      rcases hi with rfl | rfl
      · exact z
      · exact hw.mp z
  · have h0 : 0 ∉ l := fun x => h (Or.inl x)
    have h1 : 1 ∉ l := fun x => h (Or.inr x)
    exact ⟨fromList l,by simp [together,fromList,h0,h1],
      fun _ hi => hi,sub,l,by omega,fun _ hi => hi⟩

theorem fresh (l : List Nat) : ∃ n, n ∉ l := by
  apply Classical.byContradiction
  intro h
  have large := range_cost (l.length+1) l
    (fun i _ => Classical.byContradiction (fun hi => h ⟨i,hi⟩))
  omega

/-- Every route has zero positive conditions and a single exception.
    All finite supports pass. Only the infinite support reveals the loss. -/
def absent : Rules Nat Unit := fun _ p => ∃ i, p = ⟨[],[i]⟩

theorem everywhere_finite (k : Nat) : Probe anyW (want []) absent k := by
  rintro w _ ⟨l,_,sub⟩ _ _
  obtain ⟨i,f⟩ := fresh l
  exact ⟨⟨[],[i]⟩,⟨i,rfl⟩,by simp [inside,fromList],
    fun j hj wj => by
      have e : j = i := by simpa using hj
      subst j
      exact f (sub i wj)⟩

theorem infinite_break : ¬ Covers anyW (want []) absent := by
  intro h
  obtain ⟨p,⟨i,rfl⟩,_,off⟩ :=
    h topW trivial () ((want_iff [] _).mpr (fun _ _ => trivial))
  exact off i (by simp) trivial

theorem unlimited (b : Nat) : ¬ BlockBound absent b := by
  intro cap
  exact infinite_break ((cutoff (want_width [] (Nat.le_refl _)) cap
    (hereditary anyW _ (fun _ _ _ _ => trivial))).mpr (everywhere_finite _))

/-- Select at most one marker for each nonempty observed configuration. -/
theorem markers (obs : List (State Nat)) :
    ∃ m : List Nat, m.length ≤ obs.length ∧
      ∀ w ∈ obs, (∃ i, w i) → ∃ j, j ∈ m ∧ w j := by
  induction obs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons w tail ih =>
    obtain ⟨m,hm,hit⟩ := ih
    by_cases hw : ∃ i, w i
    · obtain ⟨i,wi⟩ := hw
      refine ⟨i::m,by simpa using hm,?_⟩
      intro v hv live
      rcases List.mem_cons.mp hv with rfl | t
      · exact ⟨i,by simp,wi⟩
      · obtain ⟨j,hj,hv'⟩ := hit v t live
        exact ⟨j,by simp [hj],hv'⟩
    · refine ⟨m,Nat.le.step hm,?_⟩
      intro v hv live
      rcases List.mem_cons.mp hv with rfl | t
      · exact False.elim (hw live)
      · exact hit v t live

/-- A bound on the size of a witness does not bound how many concrete
    configurations suffice on an open alphabet, even with arbitrary probes. -/
theorem unseen (obs : List (State Nat)) :
    ∃ p : Rule Nat, p.need.length = 1 ∧ p.ban.length ≤ obs.length ∧
      (∀ w ∈ obs, ¬ Fires p w) ∧ ∃ v, Small v 1 ∧ Fires p v := by
  obtain ⟨m,hm,hit⟩ := markers obs
  obtain ⟨i,hi⟩ := fresh m
  refine ⟨⟨[i],m⟩,rfl,hm,?_,fromList [i],⟨[i],by simp,fun _ h => h⟩,fun _ h => h,?_⟩
  · rintro w hw ⟨yes,no⟩
    obtain ⟨j,hj,wj⟩ := hit w hw ⟨i,yes i (by simp [fromList])⟩
    exact no j hj wj
  · intro j hj same
    have e : j = i := by simpa [fromList] using same
    subst j
    exact hi hj
end OpenExt
