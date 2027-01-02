namespace Tight20
open Limit20
variable {X A : Type}

-- An escaping answer has support at every stage but no common admissible support.
def noEscape (U : Nat → X → Prop) (R : X → A → Prop) :=
  ∀ a, (∀ n, image (U n) R a) → image (fun x => ∀ n, U n x) R a

-- For a finite vocabulary, rule out escaping support on upper approximations.
-- Every true answer must eventually get a positive certificate.
theorem iffStop (W U : Nat → X → Prop) (R : X → A → Prop)
    (answers : List A) (all : ∀ a, a ∈ answers)
    (up : ∀ i j, i ≤ j → ∀ x, W i x → W j x)
    (down : ∀ i j, i ≤ j → ∀ x, U j x → U i x)
    (sound : ∀ n x, W n x → ∀ k, U k x) :
    (∃ n, ∀ m, n ≤ m → closedAt (fun i => image (W i) R) (fun i => image (U i) R) m) ↔
    noEscape U R ∧
    ∀ a, image (fun x => ∀ n, U n x) R a → ∃ n, image (W n) R a := by
  constructor
  · rintro ⟨n,h⟩
    constructor
    · intro a p
      exact imageMono R (sound n) a (h n (Nat.le_refl n) a (p n))
    · intro a p
      exact ⟨n,h n (Nat.le_refl n) a (imageMono R (fun x q => q n) a p)⟩
  · rintro ⟨tight,cert⟩
    apply finiteAnswers _ _ (fun i j e => imageMono R (up i j e))
      (fun i j e => imageMono R (down i j e)) answers all
    intro a
    by_cases h : ∀ n, image (U n) R a
    · obtain ⟨n,p⟩ := cert a (tight a h)
      exact ⟨n,fun _ => p⟩
    · apply Classical.byContradiction
      intro bad
      exact h (fun n => Classical.byContradiction
        (fun z => bad ⟨n,fun p => (z p).elim⟩))

-- A finite initial support PER ANSWER suffices, even if the state type is infinite.
theorem tightFinite (U : Nat → X → Prop) (R : X → A → Prop)
    (down : ∀ i j, i ≤ j → ∀ x, U j x → U i x)
    (fibres : ∀ a, ∃ xs : List X, ∀ x, U 0 x → R x a → x ∈ xs) :
    noEscape U R := by
  intro a always
  apply Classical.byContradiction
  intro absent
  obtain ⟨xs,cover⟩ := fibres a
  have aux : ∀ ys : List X, ∃ n, ∀ x ∈ ys, U n x → ¬ R x a := by
    intro ys
    induction ys with
    | nil => exact ⟨0,fun _ p => by cases p⟩
    | cons x ys ih =>
      obtain ⟨n,b⟩ := ih
      have drop : ∃ k, U k x → ¬ R x a := by
        by_cases r : R x a
        · apply Classical.byContradiction
          intro no
          exact absent ⟨x,fun k => Classical.byContradiction
            (fun v => no ⟨k,fun u => (v u).elim⟩),r⟩
        · exact ⟨0,fun _ => r⟩
      obtain ⟨k,e⟩ := drop
      refine ⟨max k n,?_⟩
      intro y p u
      rcases List.mem_cons.mp p with q | q
      · subst y
        exact e (down k _ (by omega) x u)
      · exact b y q (down n _ (by omega) y u)
  obtain ⟨n,h⟩ := aux xs
  obtain ⟨x,u,r⟩ := always n
  exact h x (cover x (down 0 n (Nat.zero_le n) x u) r) u r

-- Rational comparison by scaling integers. Radius 1/(n+1) around score s.
def lowerTest (s t n : Nat) := (n+1)*t + 1 ≤ (n+1)*s
def upperTest (s t n : Nat) := (n+1)*t ≤ (n+1)*s + 1

theorem band (s t n : Nat) :
    (lowerTest s t n → t ≤ s) ∧ (t ≤ s → upperTest s t n) := by
  unfold lowerTest upperTest
  constructor
  · intro l
    by_cases e : t ≤ s
    · exact e
    · have h := Nat.mul_le_mul_left (n+1) (show s ≤ t by omega)
      omega
  · intro h
    have e := Nat.mul_le_mul_left (n+1) h
    omega

theorem margin (s t n : Nat) (after : 1 ≤ n) :
    (upperTest s t n ∧ ¬ lowerTest s t n) ↔ s = t := by
  unfold lowerTest upperTest
  constructor
  · rintro ⟨u,l⟩
    rcases Nat.lt_trichotomy s t with e|e|e
    · have h := Nat.mul_le_mul_left (n+1) (show s+1 ≤ t by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    · exact e
    · have h := Nat.mul_le_mul_left (n+1) (show t+1 ≤ s by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
  · rintro rfl
    omega
end Tight20

#print axioms Tight20.iffStop
#print axioms Tight20.tightFinite
#print axioms Tight20.band
#print axioms Tight20.margin
