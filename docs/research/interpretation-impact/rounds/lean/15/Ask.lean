namespace Ask
open Scope15.N Observation Minimum
open CnLaw.Semantics.LaborNoncompete
open Scope15.N.F
def base : Facts := fun _ => false
def ok (m : Nat) (s : Scope F) :=
  Cert (fun _ => True) (fun x : Facts => x) (eval m) base s
def left : Scope F := fun j => j = request ∨ j = requestPart
def right : Scope F := fun j => j = request ∨ j = excess
def wide : Scope F := fun j => j ≠ requestPart ∧ j ≠ excess
noncomputable def fee (s : Scope F) : Nat := by
  classical
  exact (if s request then 1 else 0) + (if s requestPart then 1 else 0) +
    (if s excess then 1 else 0) + (if s knewTrade then 1 else 0) +
    (if s sawTrade then 1 else 0) + (if s knewIP then 1 else 0) + (if s sawIP then 1 else 0)

theorem exactScope (m : Nat) (s : Scope F) :
    ok m s ↔ s request ∧ (s requestPart ∨ s excess ∨
      (s knewTrade ∧ s sawTrade ∧ s knewIP ∧ s sawIP)) := by
  classical
  constructor
  · intro c
    have rq : s request := Scope15.need _ _ _ _ c request ex (by simp [base,ex,eval,support,Clause.exposed,Exposure.any])
        (by intro j e; simp [base,ex,e])
    refine ⟨rq,?_⟩
    by_cases pa : s requestPart
    · exact .inl pa
    by_cases e : s excess
    · exact .inr (.inl e)
    let y : Facts := fun j => if s j then false else true
    have same := c y trivial (by intro j h; simp [base,y,h])
    simp [base,y,eval,support,Clause.exposed,Exposure.any,pa,e,rq] at same
    exact .inr (.inr (by grind))
  · rintro ⟨rq,p⟩ y _ same
    change ∀ j, s j → false = y j at same
    rcases p with pa | e | ⟨a,b,c,d⟩
    · simp [eval,support,base,Clause.exposed,Exposure.any,←same _ rq,←same _ pa]
    · simp [eval,support,base,Clause.exposed,Exposure.any,←same _ rq,←same _ e]
    · simp [eval,support,base,Clause.exposed,Exposure.any,←same _ rq,
        ←same _ a,←same _ b,←same _ c,←same _ d]

theorem irreducible (m : Nat) :
    ok m wide ∧ fee wide = 5 ∧
    ∀ t, (∀ j, t j → wide j) → ok m t → ∀ j, wide j → t j := by
  refine ⟨(exactScope _ _).mpr (by simp [wide]),by simp [fee,wide],?_⟩
  intro t sub ct j hj
  have a : ¬t requestPart := fun h => (sub _ h).1 rfl
  have b : ¬t excess := fun h => (sub _ h).2 rfl
  have h := (exactScope _ _).mp ct
  simp [a,b] at h
  cases j <;> simp [wide] at hj <;> grind

theorem floor (m : Nat) (s : Scope F) (c : ok m s) : 2 ≤ fee s := by
  classical
  obtain ⟨h,p⟩ := (exactScope m s).mp c
  rcases p with a | b | ⟨d,_,_,_⟩
  · simp [fee,h,a] <;> omega
  · simp [fee,h,b] <;> omega
  · simp [fee,h,d] <;> omega

theorem differentOptima (m : Nat) :
    ok m left ∧ ok m right ∧ fee left = 2 ∧ fee right = 2 ∧ left ≠ right ∧
    (∀ s, ok m s → fee left ≤ fee s) ∧ (∀ s, ok m s → fee right ≤ fee s) := by
  have l : fee left = 2 := by simp [fee,left]
  have r : fee right = 2 := by simp [fee,right]
  refine ⟨(exactScope m _).mpr (by simp [left]),(exactScope m _).mpr (by simp [right]),l,r,?_,
    fun s h => Nat.le_trans (Nat.le_of_eq l) (floor m s h),fun s h => Nat.le_trans (Nat.le_of_eq r) (floor m s h)⟩
  intro h
  have e := congrFun h requestPart
  simp [left,right] at e
end Ask

#print axioms Ask.exactScope
#print axioms Ask.irreducible
#print axioms Ask.floor
#print axioms Ask.differentOptima
