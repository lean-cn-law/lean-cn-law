namespace Source25
open Fix25 Rules25 Class25

inductive Op where
  | require | block | allow | record
  deriving DecidableEq

structure Row (K F : Type) where
  anchor : Nat
  since : Nat
  guards : List F
  op : Op
  role : K

variable {K F : Type} [DecidableEq F]

def enabled (day : Nat) (facts : List F) (r : Row K F) : Bool :=
  decide (r.since ≤ day) && r.guards.all (fun f => decide (f ∈ facts))
def pick (rows : List (Row K F)) (d : Nat) (fs : List F) (op : Op → Bool) :=
  (rows.filter (fun r => enabled d fs r && op r.op)).map Row.role
def needed (o : Op) := decide (o = .require ∨ o = .record)
def compileRows (rows : List (Row K F)) (d : Nat) (fs : List F) (edges : List (List K × K)) :
    Code K :=
  ⟨pick rows d fs needed, pick rows d fs (fun o => decide (o = .block)),
    pick rows d fs (fun o => decide (o = .allow)),edges⟩
def active (r : Row K F) (d : Nat) (fs : List F) :=
  r.since ≤ d ∧ ∀ f ∈ r.guards, f ∈ fs

theorem onRow (r : Row K F) (d : Nat) (fs : List F) :
    enabled d fs r = true ↔ active r d fs := by
  simp [enabled,active,List.all_eq_true]

theorem sourced (rows : List (Row K F)) (d : Nat) (fs : List F) (op : Op → Bool) (x : K) :
    x ∈ pick rows d fs op ↔ ∃ r ∈ rows, active r d fs ∧ op r.op = true ∧ r.role = x := by
  simp only [pick,List.mem_map,List.mem_filter,Bool.and_eq_true,onRow,and_assoc]

def obey (rows : List (Row K F)) (d : Nat) (fs : List F) (edges : List (List K × K))
    (s : K → Prop) :=
  (∀ r ∈ rows, active r d fs → (r.op = .require ∨ r.op = .record) → s r.role) ∧
  (∀ r ∈ rows, active r d fs → r.op = .block → ¬ s r.role) ∧
  (∀ xs a, (xs,a) ∈ edges → (∀ b ∈ xs, s b) → s a)

theorem exactRows (rows : List (Row K F)) (d : Nat) (fs : List F) (edges : List (List K × K))
    (s : K → Prop) :
    fits (spec (compileRows rows d fs edges)) s ↔ obey rows d fs edges s := by
  simp only [fits,spec,compileRows,sourced,needed,decide_eq_true_eq,obey]
  constructor
  · rintro ⟨h,n,e⟩
    exact ⟨fun r i a g => h _ ⟨r,i,a,g,rfl⟩,fun r i a g => n _ ⟨r,i,a,g,rfl⟩,e⟩
  · rintro ⟨h,n,e⟩
    refine ⟨?_,?_,e⟩
    · rintro _ ⟨r,i,a,g,rfl⟩
      exact h r i a g
    · rintro _ ⟨r,i,a,g,rfl⟩
      exact n r i a g

variable [DecidableEq K]
theorem licensed (rows : List (Row K F)) (d : Nat) (fs : List F) (edges : List (List K × K))
    (x : K) :
    status (compileRows rows d fs edges) x = 3 ↔
      (∃ r ∈ rows, active r d fs ∧ r.op = .allow ∧ r.role = x) ∧
      (∃ s, obey rows d fs edges s ∧ s x) ∧ ∃ t, obey rows d fs edges t ∧ ¬ t x := by
  let c := compileRows rows d fs edges
  have eq : status c x = 3 ↔ optional (spec c) x := by
    by_cases h : live (spec c)
    · exact allows _ _ h
    · constructor
      · intro t
        have := (conflict c x).mpr h
        omega
      · rintro ⟨_,⟨s,w,_⟩,_⟩
        exact False.elim (h ⟨s,w⟩)
  rw [eq]
  unfold Rules25.optional c
  simp only [exactRows]
  apply and_congr_left
  intro _
  simp only [spec,compileRows,sourced,decide_eq_true_eq]

theorem introducedBy (rows : List (Row K F)) (d : Nat) (fs : List F) (edges : List (List K × K))
    (x : K) (notSeed : x ∉ (compileRows rows d fs edges).req)
    (h : status (compileRows rows d fs edges) x = 1) :
    ∃ xs, (xs,x) ∈ edges ∧ ∀ y ∈ xs, status (compileRows rows d fs edges) y = 1 := by
  let c := compileRows rows d fs edges
  have l : live (spec c) := by
    apply Classical.byContradiction
    intro n
    have := (conflict c x).mpr n
    change status c x = 1 at h
    omega
  have v := (forced _ l x).mp ((accepts c x l).mp h)
  cases v with
  | source i => exact False.elim (notSeed i)
  | ask i => exact False.elim i
  | fire e g => exact ⟨_,e,fun y i => (accepts _ _ l).mpr ((forced _ l _).mpr (g y i))⟩
end Source25

#print axioms Source25.onRow
#print axioms Source25.sourced
#print axioms Source25.exactRows
#print axioms Source25.licensed
#print axioms Source25.introducedBy
