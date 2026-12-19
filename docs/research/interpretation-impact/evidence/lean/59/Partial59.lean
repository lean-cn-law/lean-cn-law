import Reading59
namespace Partial59
open Local58 Reading59
variable {F : Type}
abbrev Evidence (F : Type) := Option F → Option Bool
def Fits (p : Evidence F) (e : Env (Option F)) := ∀ i b, p i = some b → e i = b
def endpt (pol rise : Bool) (p : Evidence F) : Env (Option F) :=
  fun i => (p i).getD (if i.isNone then rise else pol == rise)
def bounds (xs : List F) (pol : Bool) (p : Evidence F) : Bool × Bool :=
  (branch xs pol (endpt pol false p),branch xs pol (endpt pol true p))

theorem extendsData (p : Evidence F) (pol rise : Bool) : Fits p (endpt pol rise p) := by
  intro i b h
  simp [endpt,h]

theorem atGate (p : Evidence F) {e : Env (Option F)} (ok : Fits p e) (b : Bool)
    (h : e none = b) (pol : Bool) : endpt pol b p none = b := by
  cases t : p none with
  | none => simp [endpt,t]
  | some d => simp [endpt,t,← ok _ _ t,h]

theorem atItem (p : Evidence F) {e : Env (Option F)} (ok : Fits p e)
    (x : F) (b pol : Bool) (h : e (some x) = (pol == b)) :
    endpt pol b p (some x) = (pol == b) := by
  cases t : p (some x) with
  | none => simp [endpt,t]
  | some d => simp [endpt,t,← ok _ _ t,h]

theorem anyExtreme (xs : List F) (p : Evidence F) {e : Env (Option F)} (ok : Fits p e)
    (pol b : Bool) (h : (xs.any fun i => e (some i)) = (pol == b)) :
    (xs.any fun i => endpt pol b p (some i)) = (pol == b) := by
  have move := atItem p ok
  cases c : (pol == b) with
  | true =>
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp (h.trans c)
    exact List.any_eq_true.mpr ⟨x,hx,(move _ _ _ (he.trans c.symm)).trans c⟩
  | false =>
    rw [List.any_eq_false] at ⊢
    intro x hx
    have n := List.any_eq_false.mp (h.trans c) x hx
    have fixed : e (some x) = false := by
      cases z : e (some x) with
      | false => rfl
      | true => exact (n z).elim
    intro contra
    have ff := (move _ _ _ (fixed.trans c.symm)).trans c
    rw [ff] at contra
    contradiction

theorem attained (xs : List F) (p : Evidence F) (pol b : Bool) :
    (∃ e, Fits p e ∧ branch xs pol e = b) ↔ branch xs pol (endpt pol b p) = b := by
  refine ⟨?_,fun h => ⟨_,extendsData p pol b,h⟩⟩
  rintro ⟨e,ok,h⟩
  unfold branch at *
  cases b with
  | true =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have v' : (xs.any fun i => e (some i)) = (pol == true) := by simpa using v
    rw [atGate p ok true u pol,anyExtreme xs p ok pol true v']
    simp
  | false =>
    cases t : e none with
    | false => simp [atGate p ok false t pol]
    | true =>
      have v : (xs.any fun i => e (some i)) = (pol == false) := by
        rw [t] at h
        revert h
        generalize xs.any (fun i => e (some i)) = a
        cases a <;> cases pol <;> decide
      rw [anyExtreme xs p ok pol false v]
      cases pol <;> simp

-- If facts are related, an endpoint is only a potential witness.
theorem guarded (xs : List F) (p : Evidence F) (pol b : Bool)
    (real : Env (Option F) → Prop) (h : real (endpt pol b p)) :
    (∃ e, real e ∧ Fits p e ∧ branch xs pol e = b) ↔
      branch xs pol (endpt pol b p) = b := by
  exact ⟨fun ⟨e,_,m,v⟩ => (attained xs p pol b).mp ⟨e,m,v⟩,
    fun v => ⟨_,h,extendsData _ _ _,v⟩⟩

theorem dependent :
    bounds [()] false (fun _ => none) = (false,true) ∧
    ∀ e : Env (Option Unit), e none = e (some ()) → branch [()] false e = false := by
  refine ⟨rfl,fun e h => ?_⟩
  simp only [branch,h,List.any_cons,List.any_nil]
  cases e (some ()) <;> rfl
end Partial59
#print axioms Partial59.extendsData
#print axioms Partial59.atGate
#print axioms Partial59.atItem
#print axioms Partial59.anyExtreme
#print axioms Partial59.attained
#print axioms Partial59.guarded
#print axioms Partial59.dependent
