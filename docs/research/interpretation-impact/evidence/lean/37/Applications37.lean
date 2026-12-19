namespace Applications37
open CnLaw.Interpretation CnLaw.Examples.GuidingCases Applications36
open Noise37 Repair37

/-- All feasible branches must be covered separately, including branches with no current item. -/
theorem everyBranch {H F : Type} (s : H → Prop) (xs : H → List (Candidate F))
    (d : Nat) (f : F) (p : Prop) :
    (∀ h, s h → ConclusionAt (xs h) d f p) ↔
      (∀ h, s h → ∃ t ∈ xs h, t.eligibleAt d f) ∧
      (∀ t, (∃ h, s h ∧ t ∈ xs h) → t.eligibleAt d f → (t.holds f ↔ p)) := by
  constructor
  · intro a
    exact ⟨fun h hs => (a h hs).1,fun t ⟨h,hs,ht⟩ => (a h hs).2 t ht⟩
  · rintro ⟨cover,unanimity⟩ h hs
    exact ⟨cover h hs,fun t m => unanimity t ⟨h,hs,m⟩⟩

def waiting := item .unverified false
theorem pooled :
    ConclusionAt [yes,waiting] 20200101 true True ∧
    ¬ ConclusionAt [waiting] 20200101 true True := by
  have a := narrowOnly.1
  refine ⟨⟨⟨yes,by simp,(eligibility ..).mpr (by decide)⟩,?_⟩,pending _ _ _ _ rfl⟩
  intro t m e
  rcases List.mem_cons.mp m with rfl | m
  · exact a.2 yes (by simp) e
  · obtain rfl := List.mem_singleton.mp m
    have x := (eligibility ..).mp e
    exact False.elim (Bool.false_ne_true x.1)

theorem opposed :
    ConclusionAt [yes] 20200101 true True ∧
    ConclusionAt [no] 20200101 true False ∧
    ∀ p : Prop, ¬ConclusionAt [yes,no] 20200101 true p := by
  have a : yes.eligibleAt 20200101 true := (eligibility ..).mpr (by decide)
  have b : no.eligibleAt 20200101 true := (eligibility ..).mpr (by decide)
  refine ⟨narrowOnly.1,⟨⟨no,by simp,b⟩,?_⟩,?_⟩
  · intro t m _
    obtain rfl := List.mem_singleton.mp m
    exact ⟨Bool.false_ne_true,False.elim⟩
  · intro p h
    exact Bool.false_ne_true ((h.2 no (by simp) b).mpr ((h.2 yes (by simp) a).mp rfl))

def outcome (h : Bool) := route189 {sample189 with consent := some h}
def signal (h : Bool) (_ : Unit) := h

theorem distinctRoutes :
    outcome true = .outside ∧ outcome false = .mayConsiderBenefit ∧
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with benefitEstablished := none} = .benefitEvidenceNeeded := by decide

theorem discarded :
    fits signal false [()] [some true] 1 0 ∧ fits signal true [()] [some true] 1 0 ∧
    ¬Front (fun _ => True) before false ∧ outcome false ≠ outcome true := by
  exact ⟨by simp [fits,signal,loss],by simp [fits,signal,loss],reentry.1,by decide⟩

theorem returned :
    (∃ h, Front (fun _ => True) after h ∧ outcome h = .outside) ∧
    (∃ h, Front (fun _ => True) after h ∧ outcome h = .mayConsiderBenefit) ∧
    ¬∃ h, Front (fun _ => True) after h ∧ outcome h = .outside ∧ outcome h = .mayConsiderBenefit := by
  exact coexist _ _ true false (reentry.2.1 true) (reentry.2.1 false) outcome (by decide)

theorem copyRisk :
    fits signal false [()] [some true] 1 0 ∧
    ¬fits signal false [(),(),()] [some true,some true,some true] 1 0 ∧
    Safe (fun _ => True) outcome signal [(),(),()] 1 0 := by
  refine ⟨by simp [fits,signal,loss],by simp [fits,signal,loss],?_⟩
  rw [exactDistance]
  intro h t _ _ ne
  cases h <;> cases t <;> first | exact False.elim (ne rfl) | decide

def intention (skip : Bool) (x : Facts) :=
  let (v,r,p,i,g) := x
  exempt v r p (if skip then false else i) g

theorem erasedIntent :
    dist intention false true facts1176 = 1 ∧
    ∃ ys, fits intention false facts1176 ys 0 1 ∧ fits intention true facts1176 ys 0 1 := by
  have d : dist intention false true facts1176 = 1 := by decide
  exact ⟨d, collision _ _ _ _ _ _ _ (by omega)⟩

def limited90 (limited : Bool) (e : Encounter) :=
  if limited then moving e && !e.signal else stopDuty e

theorem twoPlaces :
    dist limited90 false true facts90 = 2 ∧
    (∃ ys, fits limited90 false facts90 ys 1 0 ∧ fits limited90 true facts90 ys 1 0) ∧
    ¬ (∃ ys, fits limited90 false facts90 ys 0 1 ∧ fits limited90 true facts90 ys 0 1) := by
  rw [collisionIff,collisionIff]
  decide

end Applications37

#print axioms Applications37.everyBranch
#print axioms Applications37.pooled
#print axioms Applications37.opposed
#print axioms Applications37.distinctRoutes
#print axioms Applications37.discarded
#print axioms Applications37.returned
#print axioms Applications37.copyRisk
#print axioms Applications37.erasedIntent
#print axioms Applications37.twoPlaces
