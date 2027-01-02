import Compact62
/-!
Sharp finite height and a non-compact family. Adjacent natural levels support
opposite answers. The singleton at level zero loses one answer first, then
the loss propagates along the whole chain. A world of level none, if present,
is linked to the chain only by the pool containing everyone.
-/
namespace Chain62
open Core62 Converge62 Compact62
variable {W : Type}
def obs (k w : W) := k = w
def reply (h : W → Option Nat) (g : Nat) (w : W) := (h w).getD 0 % 2 = g
def want (g : Nat) := g < 2
def Group (h : W → Option Nat) (X : W → Prop) :=
  (∃ i, h i = some 0 ∧ X = (· = i)) ∨
  (∃ i j m, h i = some m ∧ h j = some (m+1) ∧ X = (fun x => x = i ∨ x = j)) ∨
  ((∃ i, h i = none) ∧ X = (fun _ => True))
def At (h : W → Option Nat) := Stage (Group h) obs (reply h) want
def PredExists (h : W → Option Nat) := ∀ w m, h w = some (m+1) → ∃ t, h t = some m
def Unbounded (h : W → Option Nat) := (∃ i, h i = none) → ∀ m, ∃ t, h t = some m

theorem stage (h : W → Option Nat) (pred : PredExists h) (ub : Unbounded h)
    (n : Nat) (w : W) : At h n w ↔ ∀ m, h w = some m → n ≤ m := by
  induction n generalizing w with
  | zero => exact ⟨fun _ _ _ => Nat.zero_le _,fun _ => trivial⟩
  | succ n ih =>
    constructor
    · intro s m hm
      cases m with
      | zero =>
        obtain ⟨u,z,_,qu⟩ :=
          (s w (fun _ t => t) (· = w) (.inl ⟨w,hm,rfl⟩) rfl).2 1 (by unfold want; decide)
        change u = w at z
        simp [reply,z,hm] at qu
      | succ m =>
        obtain ⟨v,hv⟩ := pred w m hm
        obtain ⟨u,z,t,r⟩ :=
          (s w (fun _ t => t) (fun u => u = v ∨ u = w)
            (.inr (.inl ⟨v,w,m,hv,hm,rfl⟩)) (.inr rfl)).2
            (m%2) (by unfold want; omega)
        rcases z with rfl|rfl
        · exact Nat.succ_le_succ ((ih _).mp t _ hv)
        · simp only [reply,hm,Option.getD_some] at r
          omega
    · intro k v f X a z
      have same : w = v := f w rfl
      subst v
      refine ⟨fun g t => ?_,fun g t => ?_⟩
      · change _ % 2 = g at t
        unfold want
        omega
      · unfold want at t
        have pair (i j : W) (m : Nat) (hi : h i = some m) (hj : h j = some (m+1))
            (xi : X i) (xj : X j) (mn : n ≤ m) :
            PeerC62.Hit X (fun u => At h n u ∧ reply h g u) := by
          by_cases eq : m % 2 = g
          · exact ⟨i,xi,(ih i).mpr (by simp [hi,mn]),by simp [reply,hi,eq]⟩
          · refine ⟨j,xj,(ih j).mpr ?_,?_⟩
            · simp [hj]; omega
            · simp only [reply,hj,Option.getD_some]
              omega
        rcases a with ⟨i,hi,rfl⟩|⟨i,j,m,hi,hj,rfl⟩|⟨root,rfl⟩
        · change w = i at z
          have bad := k 0 (z.symm ▸ hi)
          omega
        · refine pair i j m hi hj (.inl rfl) (.inr rfl) ?_
          rcases z with rfl|rfl
          · have b := k _ hi
            omega
          · have b := k _ hj
            omega
        · obtain ⟨i,x⟩ := ub root n
          obtain ⟨j,y⟩ := ub root (n+1)
          exact pair i j n x y trivial trivial (Nat.le_refl _)

def idx (n : Nat) (w : Fin n) : Option Nat := some w.val
theorem finite_stage (n k : Nat) (w : Fin n) : At (idx n) k w ↔ k ≤ w.val := by
  have pred : PredExists (idx n) := by
    intro x m b
    have d := x.isLt
    simp [idx] at b
    exact ⟨⟨m,by omega⟩,rfl⟩
  have ub : Unbounded (idx n) := by simp [Unbounded,idx]
  simpa [idx] using stage (idx n) pred ub k w

theorem sharp (n : Nat) :
    (∀ k < n, At (idx n) k ≠ At (idx n) (k+1)) ∧ ∀ w, ¬At (idx n) n w := by
  constructor
  · intro k lt same
    let w : Fin n := ⟨k,lt⟩
    have f : At (idx n) (k+1) w := (congrFun same w).mp
      ((finite_stage n k w).mpr (Nat.le_refl _))
    exact (Nat.not_succ_le_self k) ((finite_stage n _ w).mp f)
  · intro w z
    exact (Nat.not_le_of_lt w.isLt) ((finite_stage n _ w).mp z)

theorem infinite_stage (k : Nat) (w : Option Nat) :
    At id k w ↔ ∀ m, w = some m → k ≤ m :=
  stage id (fun _ m _ => ⟨some m,rfl⟩) (fun _ m => ⟨some m,rfl⟩) k w

theorem gap : Limit (Group id) obs (reply id) want none ∧
    ∀ w, ¬Core (Group id) obs (reply id) want w := by
  refine ⟨fun n => (infinite_stage n none).mpr (by simp),?_⟩
  intro w a
  obtain ⟨v,_,b,r⟩ := ((congrFun fixed w).mp a w (fun _ x => x)
    (fun _ => True) (.inr (.inr ⟨⟨none,rfl⟩,rfl⟩)) trivial).2 1 (by unfold want; decide)
  cases v with
  | none => simp [reply] at r
  | some m =>
    have step : At id (m+1) (some m) := upper (m+1) _ b
    exact Nat.not_succ_le_self m ((infinite_stage _ _).mp step _ rfl)

end Chain62
