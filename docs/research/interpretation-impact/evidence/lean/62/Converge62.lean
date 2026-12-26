import Core62
import Optimal62
/-!
Semantic termination counts distinct observation signatures. The ambient
world space can be infinite. Computing the one-step transformer still needs
an effective presentation of the admissible pools and the answer relation.
-/
namespace Converge62
open Core62 Weak62 Release62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {p r : W → Prop} {ws : List W}

def Stage (A : (W → Prop) → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) : Nat → W → Prop
 | 0 => fun _ => True
 | n+1 => Step A e q o (Stage A e q o n)

def Cover (e : K → W → Prop) (ws : List W) :=
  ∀ w, ∃ v ∈ ws, Follows e w v ∧ Follows e v w

theorem upper (n : Nat) : Sub (Core A e q o) (Stage A e q o n) := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    rw [fixed]
    exact step_mono ih

theorem down (n : Nat) : Sub (Stage A e q o (n+1)) (Stage A e q o n) := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih => exact step_mono ih

theorem closed (n : Nat) : Up e (Stage A e q o n) := by
  cases n with
  | zero => exact fun _ _ _ _ => trivial
  | succ => exact step_up

noncomputable def flag (p : W → Prop) (w : W) : Bool :=
  @decide (p w) (Classical.propDecidable _)
theorem flag_true (p : W → Prop) (w : W) : flag p w = true ↔ p w := by
  classical
  simp [flag]

noncomputable def rank (ws : List W) (p : W → Prop) := Optimal62.weight (flag p) ws

theorem strict (cov : Cover e ws) (pu : Up e p) (ru : Up e r) (sub : Sub p r)
    (diff : ¬Sub r p) : rank ws p < rank ws r := by
  have b : Small62.Below (flag p) (flag r) :=
    fun w h => (flag_true r w).mpr (sub w ((flag_true p w).mp h))
  obtain ⟨le,eq⟩ := Optimal62.compare b ws
  refine Nat.lt_of_le_of_ne le (fun t => diff (fun w h => ?_))
  obtain ⟨v,hv,a,c⟩ := cov w
  exact pu v w c ((flag_true p v).mp
    (eq t v hv ((flag_true r v).mpr (ru w v a h))))

theorem height (cov : Cover e ws) (n : Nat) (notDone : Stage A e q o n ≠ Core A e q o) :
    n + rank ws (Stage A e q o n) ≤ ws.length := by
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    suffices h : ∀ l : List W, rank l (Stage A e q o 0) ≤ l.length from h ws
    intro l
    unfold rank
    induction l with
    | nil => simp [Optimal62.weight]
    | cons w l h =>
      simp only [Optimal62.weight,List.length_cons]
      split <;> omega
  | succ n ih =>
    have diff : ¬Sub (Stage A e q o n) (Stage A e q o (n+1)) := by
      intro go
      have g : Sub (Stage A e q o n) (Core A e q o) := greatest go
      exact notDone (funext fun w => propext ⟨fun h => g w (down n w h),upper _ w⟩)
    have early : Stage A e q o n ≠ Core A e q o :=
      fun h => diff (fun w z => upper _ w ((congrFun h w).mp z))
    have less := strict cov (closed _) (closed _) (down _) diff
    have old := ih early
    omega

theorem terminates (cov : Cover e ws) :
    Stage A e q o ws.length = Core A e q o := by
  apply Classical.byContradiction
  intro notDone
  have diff : ¬Sub (Stage A e q o ws.length) (Stage A e q o (ws.length+1)) := by
    intro h
    exact notDone (funext fun w => propext ⟨greatest h w,upper _ w⟩)
  have old := height cov _ notDone
  have less := strict cov (closed _) (closed _) (down _) diff
  omega

theorem finite_formula (cov : Cover e ws) (inc : Up e p)
    (tests : List K) (allK : ∀ k, k ∈ tests) (w : W) :
    p w ↔ ∃ v ∈ ws, p v ∧ ∀ k ∈ tests, e k v → e k w := by
  constructor
  · intro h
    obtain ⟨v,hv,a,b⟩ := cov w
    exact ⟨v,hv,inc w v a h,fun k _ => b k⟩
  · rintro ⟨v,_,x,y⟩
    exact inc v w (fun k => y k (allK k)) x

end Converge62
