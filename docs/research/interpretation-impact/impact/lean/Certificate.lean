import Std
/- A certificate discloses a fixed subset of tests, for one *actual*
   input. This is a static point certificate, not a discovery policy. -/
namespace GateCert
variable {W I : Type} (D : W → Prop) (b : W → I → Bool)
def Full := ∀ p : I → Bool, ∃ w, D w ∧ b w = p
def Win (w : W) := ∀ i, b w i = true
def Agree (s : I → Prop) (x y : W) := ∀ i, s i → b x i = b y i
def Fixes (s : I → Prop) (w : W) :=
  ∀ v, D v → Agree b s w v → (Win b w ↔ Win b v)

theorem oneBlock {s : I → Prop} {w : W} {i : I} (s₀ : s i) (off : b w i = false) :
    Fixes D b s w := by
  intro v _ h
  have wrong : b v i = false := (h i s₀).symm.trans off
  exact ⟨fun a => False.elim (Bool.noConfusion (off.symm.trans (a i))),
    fun a => False.elim (Bool.noConfusion (wrong.symm.trans (a i)))⟩

theorem sufficient (s : I → Prop) (w : W)
    (test : (∀ i, s i) ∨ ∃ i, s i ∧ b w i = false) : Fixes D b s w := by
  rcases test with all|⟨i,hi,neg⟩
  · intro v _ a
    exact ⟨fun h i => (a i (all i)).symm.trans (h i),fun h i => (a i (all i)).trans (h i)⟩
  · exact oneBlock D b hi neg

theorem fixes_iff (ind : Full D b) (s : I → Prop) (w : W) :
    Fixes D b s w ↔ (∀ i, s i) ∨ ∃ i, s i ∧ b w i = false := by
  classical
  refine ⟨?_,sufficient D b s w⟩
  intro cert
  by_cases n : ∃ i, s i ∧ b w i = false
  · exact .inr n
  left
  have ones : ∀ i, s i → b w i = true := by
    intro i hi
    cases t : b w i with
    | true => rfl
    | false => exact (n ⟨i,hi,t⟩).elim
  obtain ⟨u,du,hu⟩ := ind (fun _ => true)
  have link : Agree b s w u := fun i hi => (ones i hi).trans (congrFun hu i).symm
  have win : Win b w := (cert u du link).mpr (fun i => congrFun hu i)
  intro k
  apply Classical.byContradiction
  intro miss
  obtain ⟨z,dz,hz⟩ := ind (fun i => decide (i ≠ k))
  have link' : Agree b s w z := by
    intro i hi
    have ne : i ≠ k := fun h => miss (h ▸ hi)
    simp [hz,ne,ones i hi]
  have conflict := (cert z dz link').mp win k
  simp [hz] at conflict

theorem positive (ind : Full D b) {w : W} (h : Win b w) (s : I → Prop) :
    Fixes D b s w ↔ ∀ i, s i := by
  rw [fixes_iff D b ind]
  exact ⟨fun k => k.resolve_right (fun ⟨i,_,no⟩ => Bool.noConfusion (no.symm.trans (h i))),.inl⟩

theorem negative (ind : Full D b) {w : W} (h : ¬ Win b w) (s : I → Prop) :
    Fixes D b s w ↔ ∃ i, s i ∧ b w i = false := by
  rw [fixes_iff D b ind]
  refine ⟨fun t => t.elim (fun all => ?_) id,.inr⟩
  apply Classical.byContradiction
  intro absent
  apply h
  intro i
  cases v : b w i with
  | false => exact (absent ⟨i,all i,v⟩).elim
  | true => rfl

-- Sharp failure if facts are correlated. On the diagonal, the first
-- coordinate alone decides the conjunction, even when both hold.
theorem diagonal :
    Fixes (fun p : Bool → Bool => p false = p true) (fun p => p)
      (fun i => i = false) (fun _ => true) ∧
    ¬ (∀ i : Bool, i = false) := by
  refine ⟨?_,fun h => Bool.noConfusion (h true)⟩
  intro v d a
  have first : true = v false := a false rfl
  exact ⟨fun _ i => by cases i; exact first.symm; exact (first.trans d).symm,fun _ _ => rfl⟩

end GateCert
