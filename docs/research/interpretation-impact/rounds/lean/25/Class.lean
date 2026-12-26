namespace Class25
open Fix25 Rules25
variable {K : Type} [DecidableEq K]
def status (c : Code K) (x : K) : Nat :=
  if test c [] then
    if close c [] x then 1 else if test c [x] then
      if x ∈ c.grant then 3 else 0
    else 2
  else 4

theorem ok (c : Code K) : test c [] = true ↔ live (spec c) := by
  have z : (fun a : K => a ∈ ([] : List K)) = zero := by funext a; simp [zero]
  rw [solves,joint,z,consistent]

theorem req (c : Code K) (x : K) (l : live (spec c)) :
    close c [] x = true ↔ mustHave (spec c) x := by
  have z : (fun a : K => a ∈ ([] : List K)) = zero := by funext a; simp [zero]
  rw [correct,z,forced _ l]

theorem single (c : Code K) (x : K) :
    test c [x] = true ↔ clean (spec c) (fun a => a = x) := by
  rw [solves,joint]
  simp only [List.mem_singleton]

theorem accepts (c : Code K) (x : K) (l : live (spec c)) :
    status c x = 1 ↔ mustHave (spec c) x := by
  rw [← req c x l]
  cases a : close c [] x <;> cases b : test c [x] <;> by_cases g : x ∈ c.grant <;>
    simp [status,(ok c).mpr l,a,b,g]

theorem refuses (c : Code K) (x : K) (l : live (spec c)) :
    status c x = 2 ↔ excluded (spec c) x := by
  rw [veto,← single]
  have z : close c [] x = true → test c [x] = true := by
    intro m
    obtain ⟨s,h⟩ := l
    exact (single c x).mpr ((possible _ _).mp ⟨s,h,(req c x ⟨s,h⟩).mp m s h⟩)
  cases a : close c [] x <;> cases b : test c [x] <;> by_cases g : x ∈ c.grant <;>
    simp [status,(ok c).mpr l,a,b,g] at z ⊢

theorem allows (c : Code K) (x : K) (l : live (spec c)) :
    status c x = 3 ↔ optional (spec c) x := by
  rw [permission _ l,← single,← forced _ l,← req _ _ l]
  change _ ↔ x ∈ c.grant ∧ _ ∧ _
  cases a : close c [] x <;> cases b : test c [x] <;> by_cases g : x ∈ c.grant <;>
    simp [status,(ok c).mpr l,a,b,g]

theorem conflict (c : Code K) (x : K) : status c x = 4 ↔ ¬ live (spec c) := by
  rw [← ok]
  cases t : test c [] <;> cases a : close c [] x <;> cases b : test c [x] <;>
    by_cases g : x ∈ c.grant <;> simp [status,t,a,b,g]

theorem unknown (c : Code K) (x : K) (l : live (spec c)) :
    status c x = 0 ↔ ¬ mustHave (spec c) x ∧ ¬ excluded (spec c) x ∧ ¬ optional (spec c) x := by
  rw [← accepts _ _ l,← refuses _ _ l,← allows _ _ l]
  cases a : close c [] x <;> cases b : test c [x] <;> by_cases g : x ∈ c.grant <;>
    simp [status,(ok c).mpr l,a,b,g]

def pair : Code Nat := ⟨[],[2],[0,1],[([0,1],2)]⟩
theorem incompatible : status pair 0 = 3 ∧ status pair 1 = 3 ∧ test pair [0,1] = false := by decide
theorem noAutoGrant : status (⟨[],[],[],[([0],1),([1],0)]⟩ : Code Nat) 0 = 0 := by decide
end Class25

#print axioms Class25.ok
#print axioms Class25.req
#print axioms Class25.single
#print axioms Class25.accepts
#print axioms Class25.refuses
#print axioms Class25.allows
#print axioms Class25.conflict
#print axioms Class25.unknown
#print axioms Class25.incompatible
#print axioms Class25.noAutoGrant
