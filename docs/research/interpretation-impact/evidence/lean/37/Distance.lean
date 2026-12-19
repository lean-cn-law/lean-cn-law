namespace Noise37
variable {H G Q A : Type} [DecidableEq A]

def loss (x y : A) : Nat := if x = y then 0 else 1

def dist (f : H → Q → A) (h t : H) : List Q → Nat
  | [] => 0
  | q::qs => loss (f h q) (f t q) + dist f h t qs

/-- A missing field consumes an erasure, never a false answer. -/
def fits (f : H → Q → A) (h : H) : List Q → List (Option A) → Nat → Nat → Prop
  | [], [], _, _ => True
  | q::qs, some a::ys, b, e =>
    loss (f h q) a ≤ b ∧ fits f h qs ys (b - loss (f h q) a) e
  | _::qs, none::ys, b, e => 0 < e ∧ fits f h qs ys b (e-1)
  | _, _, _, _ => False

theorem triangle (x y z : A) : loss x y ≤ loss x z + loss y z := by
  by_cases e : x = y
  · simp [loss,e]
  by_cases a : x = z
  · subst z
    simp [loss,e,Ne.symm e]
  · simp [loss,e,a]

theorem commonBound (f : H → Q → A) (h t : H) (qs : List Q) (ys : List (Option A))
    (b c e : Nat) (l : fits f h qs ys b e) (r : fits f t qs ys c e) :
    dist f h t qs ≤ b + c + e := by
  induction qs generalizing ys b c e with
  | nil => simp [dist]
  | cons q qs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases y with
      | none =>
        simp only [fits] at l r
        have k := ih _ _ _ _ l.2 r.2
        have small : loss (f h q) (f t q) ≤ 1 := by unfold loss; split <;> decide
        rw [dist]
        omega
      | some a =>
        simp only [fits] at l r
        have k := ih _ _ _ _ l.2 r.2
        have t1 := triangle (f h q) (f t q) a
        rw [dist]
        omega

/-- Construct the ambiguous transcript from the two error budgets and one erasure budget. -/
theorem collision (f : H → Q → A) (h t : H) (qs : List Q) (b c e : Nat)
    (bound : dist f h t qs ≤ b+c+e) :
    ∃ ys, fits f h qs ys b e ∧ fits f t qs ys c e := by
  induction qs generalizing b c e with
  | nil => exact ⟨[],trivial,trivial⟩
  | cons q qs ih =>
    rw [dist] at bound
    by_cases same : f h q = f t q
    · obtain ⟨ys,l,r⟩ := ih b c e (by omega)
      exact ⟨some (f h q)::ys,by simpa [fits,loss] using l,by simpa [fits,loss,same] using r⟩
    · have diff : loss (f h q) (f t q) = 1 := by simp [loss,same]
      by_cases er : 0 < e
      · obtain ⟨ys,l,r⟩ := ih b c (e-1) (by omega)
        exact ⟨none::ys,⟨er,l⟩,⟨er,r⟩⟩
      by_cases pay : 0 < b
      · obtain ⟨ys,l,r⟩ := ih (b-1) c e (by omega)
        exact ⟨some (f t q)::ys,by simp only [fits,diff]; exact ⟨pay,l⟩,
          by simpa [fits,loss] using r⟩
      · have positive : 0 < c := by omega
        obtain ⟨ys,l,r⟩ := ih b (c-1) e (by omega)
        exact ⟨some (f h q)::ys,by simpa [fits,loss] using l,
          by simp only [fits,loss,ite_eq_right (Ne.symm same)]; exact ⟨positive,r⟩⟩

theorem collisionIff (f : H → Q → A) (h t : H) (qs : List Q) (b c e : Nat) :
    (∃ ys, fits f h qs ys b e ∧ fits f t qs ys c e) ↔ dist f h t qs ≤ b+c+e := by
  exact ⟨fun ⟨ys,l,r⟩ => commonBound f h t qs ys b c e l r,collision f h t qs b c e⟩

def Safe (s : H → Prop) (g : H → G) (f : H → Q → A) (qs : List Q) (b e : Nat) :=
  ∀ ys h t, s h → s t → fits f h qs ys b e → fits f t qs ys b e → g h = g t

theorem exactDistance (s : H → Prop) (g : H → G) (f : H → Q → A) (qs : List Q) (b e : Nat) :
    Safe s g f qs b e ↔
      ∀ h t, s h → s t → g h ≠ g t → 2*b + e < dist f h t qs := by
  constructor
  · intro ok h t u v ne
    apply Classical.byContradiction
    intro bound
    obtain ⟨ys,l,r⟩ := collision f h t qs b b e (by omega)
    exact ne (ok ys h t u v l r)
  · intro sep ys h t u v l r
    apply Classical.byContradiction
    intro ne
    have d := sep h t u v ne
    have k := commonBound f h t qs ys b b e l r
    omega

theorem noSpuriousStop (s : H → Prop) (g : H → G) (f : H → Q → A) (qs : List Q)
    (ys : List (Option A)) (b e : Nat) (h : H) (real : s h) (truth : fits f h qs ys b e)
    (ok : Safe s g f qs b e) :
    (∃ t, s t ∧ fits f t qs ys b e) ∧ ∀ t, s t → fits f t qs ys b e → g t = g h :=
  ⟨⟨h,real,truth⟩,fun _ m k => ok _ _ _ m real k truth⟩

theorem appendDistance (f : H → Q → A) (h t : H) (xs ys : List Q) :
    dist f h t (xs++ys) = dist f h t xs + dist f h t ys := by
  induction xs with
  | nil => simp [dist]
  | cons a xs ih => simp [dist,ih,Nat.add_assoc]

/-- Every pair with different goals needs its own residual number of separations. -/
theorem supplement (s : H → Prop) (g : H → G) (f : H → Q → A)
    (xs more : List Q) (b e : Nat) :
    Safe s g f (xs++more) b e ↔
    ∀ h t, s h → s t → g h ≠ g t →
      (2*b+e+1)-dist f h t xs ≤ dist f h t more := by
  rw [exactDistance]
  simp only [appendDistance]
  constructor
  · intro h u v a c ne
    have p := h u v a c ne
    omega
  · intro h u v a c ne
    have p := h u v a c ne
    omega

/-- World-specific remaining error budgets after a fixed prefix, and a common
future erasure cap. Only currently plausible worlds need to be separated. -/
theorem conditional (s : H → Prop) (g : H → G) (f : H → Q → A)
    (qs : List Q) (remaining : H → Nat) (e : Nat) :
    (∀ ys h t, s h → s t → fits f h qs ys (remaining h) e →
      fits f t qs ys (remaining t) e → g h = g t) ↔
    ∀ h t, s h → s t → g h ≠ g t → remaining h + remaining t + e < dist f h t qs := by
  constructor
  · intro alg h t a c ne
    apply Classical.byContradiction
    intro bound
    obtain ⟨ys,u,v⟩ := collision f h t qs (remaining h) (remaining t) e (by omega)
    exact ne (alg ys h t a c u v)
  · intro sep ys h t a c u v
    exact Classical.byContradiction fun ne =>
      Nat.not_lt_of_ge (commonBound f h t qs ys _ _ _ u v) (sep _ _ a c ne)

theorem tailExact (f : H → Q → A) (h : H) (q : Q) (a : A) (qs : List Q)
    (ys : List (Option A)) (b e : Nat) :
    fits f h (q::qs) (some a::ys) b e ↔ loss (f h q) a ≤ b ∧
       fits f h qs ys (b-loss (f h q) a) e := Iff.rfl
theorem unknown (f : H → Q → A) (h : H) (q : Q) (qs : List Q)
    (ys : List (Option A)) (b e : Nat) :
    fits f h (q::qs) (none::ys) b (e+1) ↔ fits f h qs ys b e := by simp [fits]
end Noise37

#print axioms Noise37.triangle
#print axioms Noise37.commonBound
#print axioms Noise37.collision
#print axioms Noise37.collisionIff
#print axioms Noise37.exactDistance
#print axioms Noise37.noSpuriousStop
#print axioms Noise37.appendDistance
#print axioms Noise37.supplement
#print axioms Noise37.conditional
#print axioms Noise37.tailExact
#print axioms Noise37.unknown
