import Std

namespace PeerB63

variable {X A : Type} (o : X → Nat → Bool) (a : X → A)

def Pref (n : Nat) (s t : Nat → Bool) : Prop :=
  ∀ i : Nat, i < n → s i = t i

def Uniform : Prop :=
  ∃ n : Nat, ∀ x y : X, Pref n (o x) (o y) → a x = a y

def Boundary (z : Nat → Bool) : Prop :=
  ∀ n : Nat, ∃ x y : X,
    a x ≠ a y ∧ Pref n (o x) z ∧ Pref n (o y) z

def Bad (p : X → Prop) (n : Nat) : Prop :=
  ∃ x y : X, p x ∧ a x ≠ a y ∧ Pref n (o x) (o y)

def Live (p : X → Prop) : Prop := ∀ n, Bad o a p n

theorem boundary_iff :
    (¬ Uniform o a) ↔ ∃ z, Boundary o a z := by
  classical
  constructor
  · intro hn
    have root : Live o a (fun _ => True) := by
      intro n
      apply Classical.byContradiction
      intro h
      apply hn
      refine ⟨n, ?_⟩
      intro x y e
      exact Classical.byContradiction (fun d => h ⟨x, y, trivial, d, e⟩)
    let T := {p : X → Prop // Live o a p}
    have step (p : T) (i : Nat) :
        ∃ b : Bool, Live o a (fun x => p.val x ∧ o x i = b) := by
      let q := fun (b : Bool) (x : X) => p.val x ∧ o x i = b
      apply Classical.byContradiction
      intro h
      have blocked (b : Bool) : ∃ k, ¬ Bad o a (q b) k := by
        apply Classical.byContradiction
        intro u
        exact h ⟨b, fun k => Classical.byContradiction
          (fun v => u ⟨k, v⟩)⟩
      obtain ⟨j, hj⟩ := blocked false
      obtain ⟨k, hk⟩ := blocked true
      obtain ⟨x, y, hx, d, e⟩ := p.property (j + k)
      cases hb : o x i with
      | false => exact hj ⟨x, y, ⟨hx, hb⟩, d, fun t ht => e t (by omega)⟩
      | true => exact hk ⟨x, y, ⟨hx, hb⟩, d, fun t ht => e t (by omega)⟩
    let advance (i : Nat) (p : T) : T :=
      ⟨fun x => p.val x ∧ o x i = Classical.choose (step p i),
       Classical.choose_spec (step p i)⟩
    let path : Nat → T :=
      Nat.rec (motive := fun _ => T) ⟨fun _ => True, root⟩ advance
    let z := fun n => Classical.choose (step (path n) n)
    have agree (n : Nat) : ∀ x, (path n).val x → Pref n (o x) z := by
      induction n with
      | zero => intro x _ i hi; omega
      | succ n ih =>
        intro x hx i hi
        change (path n).val x ∧ o x n = z n at hx
        by_cases e : i = n
        · subst i
          exact hx.2
        · exact ih x hx.1 i (by omega)
    refine ⟨z, ?_⟩
    intro n
    obtain ⟨x, y, hx, d, e⟩ := (path n).property n
    have ex := agree n x hx
    exact ⟨x, y, d, ex, fun i hi => (e i hi).symm.trans (ex i hi)⟩
  · rintro ⟨z, hz⟩ ⟨n, hn⟩
    obtain ⟨x, y, d, hx, hy⟩ := hz n
    exact d (hn x y (fun i hi => (hx i hi).trans (hy i hi).symm))

def probe (x i : Nat) : Bool := decide (x ≤ i)
def ans (x : Nat) : Nat := x % 2

theorem twoTests (x y : Nat) (h : probe x x = probe y x)
    (k : probe x (x - 1) = probe y (x - 1)) : x = y := by
  have hy : y ≤ x := by simpa [probe] using h.symm
  by_cases e : x = 0
  · omega
  have hx : ¬ (x ≤ x - 1) := by omega
  have hn : ¬ (y ≤ x - 1) := by simpa [probe, hx] using k.symm
  omega

theorem noFinite : ¬ Uniform probe ans := by
  apply (boundary_iff probe ans).mpr
  refine ⟨fun _ => false, ?_⟩
  intro n
  refine ⟨n, n + 1, ?_, ?_, ?_⟩
  · unfold ans
    omega
  · intro i hi
    simp [probe, show ¬ (n ≤ i) by omega]
  · intro i hi
    simp [probe, show ¬ (n + 1 ≤ i) by omega]

end PeerB63
