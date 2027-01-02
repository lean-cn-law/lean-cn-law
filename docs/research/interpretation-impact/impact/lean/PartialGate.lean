import Dispatch

namespace PartialGate
variable {W I : Type} (D : W → Prop) (b : W → I → Bool)
  (seen : I → Option Bool)

-- 'none' is unknown. A predicate being false is a different observation.
def matchObs (w : W) := D w ∧ ∀ i x, seen i = some x → b w i = x
def May := ∃ w, matchObs D b seen w ∧ GateCert.Win b w
def MayNot := ∃ w, matchObs D b seen w ∧ ¬ GateCert.Win b w

theorem upper (h : May D b seen) : ∀ i, seen i ≠ some false := by
  obtain ⟨w,⟨_,m⟩,g⟩ := h
  exact fun i f => Bool.noConfusion ((m i false f).symm.trans (g i))

theorem lower (h : MayNot D b seen) : ¬ ∀ i, seen i = some true := by
  obtain ⟨w,⟨_,m⟩,n⟩ := h
  exact fun t => n (fun i => m _ true (t i))

theorem feasible (full : GateCert.Full D b) : ∃ w, matchObs D b seen w := by
  obtain ⟨w,d,q⟩ := full (fun i => (seen i).getD false)
  refine ⟨w,d,?_⟩
  intro i x h
  rw [q]
  simp [h]

theorem possible (full : GateCert.Full D b) :
    May D b seen ↔ ∀ i, seen i ≠ some false := by
  refine ⟨upper D b seen,?_⟩
  intro yes
  obtain ⟨w,d,q⟩ := full (fun _ => true)
  refine ⟨w,⟨d,?_⟩,fun i => congrFun q i⟩
  intro i x h
  cases x
  · exact (yes i h).elim
  · exact congrFun q i

theorem possibleNot (full : GateCert.Full D b) :
    MayNot D b seen ↔ ¬ ∀ i, seen i = some true := by
  refine ⟨lower D b seen,?_⟩
  intro n
  obtain ⟨w,d,q⟩ := full (fun i => (seen i).getD false)
  refine ⟨w,⟨d,?_⟩,?_⟩
  · intro i x h
    rw [q]
    simp [h]
  · intro win
    apply n
    intro i
    have t := (congrFun q i).symm.trans (win i)
    cases p : seen i with
    | none => simp [p] at t
    | some a => simpa [p] using t

theorem residual (full : GateCert.Full D b) :
    (May D b seen ∧ MayNot D b seen) ↔
    (∀ i, seen i ≠ some false) ∧ ¬ (∀ i, seen i = some true) := by
  rw [possible D b seen full,possibleNot D b seen full]

theorem impossibleOnRestricted (w : W) (h : matchObs D b seen w)
    (block : ∃ i, seen i = some false) : ¬ GateCert.Win b w := by
  rintro win
  obtain ⟨i,hi⟩ := block
  exact upper D b seen ⟨w,h,win⟩ i hi

theorem allOnRestricted (w : W) (h : matchObs D b seen w)
    (yes : ∀ i, seen i = some true) : GateCert.Win b w :=
  fun i => h.2 i true (yes i)

open AgeCert ImpactDispatch
theorem ageAlternatives (obs : Axis → Option Bool) :
    ((∃ w, matchObs grid slot obs w ∧ mark ⟨w,.compensation,true⟩ = true) ∧
     (∃ w, matchObs grid slot obs w ∧ mark ⟨w,.compensation,true⟩ ≠ true)) ↔
    (∀ i, obs i ≠ some false) ∧ ¬ (∀ i, obs i = some true) := by
  simpa only [May,MayNot,mark,Bool.true_and,Ne,signal_iff] using residual grid slot obs full

end PartialGate
