import Bases47
namespace Origin47
variable {W B V : Type} (D : W → Prop) (ans : W → B)

def conflict (v : W → V) (x y : W) :=
  D x ∧ D y ∧ ans x ≠ ans y ∧ v x = v y

def chain (v : Nat → W → V) (n : Nat) :=
  ∀ i, i < n → ∀ x y, D x → D y → v i x = v i y → v (i+1) x = v (i+1) y

def born (v : Nat → W → V) (x y : W) : Nat → Prop
  | 0 => conflict D ans (v 0) x y
  | i+1 => conflict D ans (v (i+1)) x y ∧ v i x ≠ v i y

theorem oneStep (a b : W → V)
    (coarse : ∀ x y, D x → D y → a x = a y → b x = b y) (x y : W) :
    conflict D ans b x y ↔
      conflict D ans a x y ∨ (conflict D ans b x y ∧ a x ≠ a y) := by
  constructor
  · intro h
    by_cases e : a x = a y
    · exact .inl ⟨h.1,h.2.1,h.2.2.1,e⟩
    · exact .inr ⟨h,e⟩
  · rintro (h|h)
    · exact ⟨h.1,h.2.1,h.2.2.1,coarse x y h.1 h.2.1 h.2.2.2⟩
    · exact h.1

variable (v : Nat → W → V) (n : Nat)

theorem later (step : chain D v n) {i j : Nat} (a : i ≤ j) (b : j ≤ n)
    {x y : W} (h : conflict D ans (v i) x y) : conflict D ans (v j) x y := by
  induction j with
  | zero =>
    have q : i = 0 := by omega
    subst i
    exact h
  | succ k ih =>
    by_cases q : i = k+1
    · subst i; exact h
    · have t := ih (by omega) (by omega)
      exact ⟨t.1,t.2.1,t.2.2.1,step k b x y t.1 t.2.1 t.2.2.2⟩

theorem here {x y : W} {i : Nat} (h : born D ans v x y i) : conflict D ans (v i) x y := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

theorem findOrigin (step : chain D v n) (x y : W) :
    conflict D ans (v n) x y ↔ ∃ i, i ≤ n ∧ born D ans v x y i := by
  constructor
  · intro bad
    induction n with
    | zero => exact ⟨0,(Nat.le_refl _),bad⟩
    | succ k ih =>
      rcases (oneStep D ans (v k) (v (k+1)) (step k (by omega)) x y).mp bad with h|h
      · obtain ⟨j,l,m⟩ := ih (fun i z => step i (by omega)) h
        exact ⟨j,by omega,m⟩
      · exact ⟨k+1,(Nat.le_refl _),h⟩
  · rintro ⟨j,l,m⟩
    exact later D ans v n step l (Nat.le_refl _) (here D ans v m)

theorem notEarlier (step : chain D v n) {x y : W} {i j : Nat}
    (b : born D ans v x y j) (h : j ≤ n) (lt : i < j) : ¬ conflict D ans (v i) x y := by
  intro h0
  cases j with
  | zero => omega
  | succ k => exact b.2 (later D ans v n step (show i ≤ k by omega) (by omega) h0).2.2.2

theorem unique (step : chain D v n) {x y : W} {i j : Nat}
    (a : i ≤ n ∧ born D ans v x y i) (b : j ≤ n ∧ born D ans v x y j) : i = j := by
  have h : ¬i < j := fun lt => notEarlier D ans v n step b.2 b.1 lt (here D ans v a.2)
  have g : ¬j < i := fun lt => notEarlier D ans v n step a.2 a.1 lt (here D ans v b.2)
  omega

theorem pairRepair (step : chain D v n) {x y : W} (bad : conflict D ans (v n) x y) :
    (∃ f : V → Bool, f (v 0 x) ≠ f (v 0 y)) ↔ ∃ i, i+1 ≤ n ∧ born D ans v x y (i+1) := by
  classical
  constructor
  · rintro ⟨f,sep⟩
    obtain ⟨i,h,b⟩ := (findOrigin D ans v n step x y).mp bad
    cases i with
    | zero => exact (sep (congrArg f b.2.2.2)).elim
    | succ i => exact ⟨i,h,b⟩
  · rintro ⟨i,l,b⟩
    have ne : v 0 x ≠ v 0 y := fun e => notEarlier D ans v n step b l
      (show 0 < i+1 by omega) ⟨bad.1,bad.2.1,bad.2.2.1,e⟩
    exact ⟨fun z => decide (v 0 x = z),by simp [ne]⟩

theorem canRepairAll {U : Type} [Nonempty B] (raw : W → V) (out : W → U)
    (factors : ∀ x y, D x → D y → raw x = raw y → out x = out y) :
    (∃ fix : V → B, ∀ x y, D x → D y → out x = out y → fix (raw x) = fix (raw y) → ans x = ans y) ↔
     ∀ x y, ¬conflict D ans raw x y := by
  classical
  constructor
  · rintro ⟨fix,h⟩ x y ⟨dx,dy,n,e⟩
    exact n (h x y dx dy (factors x y dx dy e) (congrArg fix e))
  · intro h
    obtain ⟨g,m⟩ := (Observe39.decoder raw ans D).mp
      (fun ⟨x,y,dx,dy,e,b⟩ => h x y ⟨dx,dy,b,e⟩)
    let f := fun u => if p : ∃ w, D w ∧ raw w = u then g ⟨u,p⟩ else Classical.choice (inferInstance : Nonempty B)
    have ok (x) (dx : D x) : f (raw x) = ans x := by
      have k : ∃ w, D w ∧ raw w = raw x := ⟨x,dx,rfl⟩
      simp only [f,dite_eq_left k]
      exact m x dx
    exact ⟨f, fun x y dx dy _ eq => (ok x dx).symm.trans (eq.trans (ok y dy))⟩
end Origin47

#print axioms Origin47.oneStep
#print axioms Origin47.later
#print axioms Origin47.here
#print axioms Origin47.findOrigin
#print axioms Origin47.notEarlier
#print axioms Origin47.unique
#print axioms Origin47.pairRepair
#print axioms Origin47.canRepairAll
