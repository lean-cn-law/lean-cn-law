import Std

namespace Open56

variable {W A O : Type}

def must (f : W → O) (t : W → A → Prop) (o : O) (a : A) :=
  ∀ w, f w = o → t w a

def may (f : W → O) (t : W → A → Prop) (o : O) (a : A) :=
  ∃ w, f w = o ∧ t w a

def gap (f : W → O) (t : W → A → Prop) (o : O) (a : A) :=
  may f t o a ∧ ¬ must f t o a

def sound (f : W → O) (t : W → A → Prop) (l u : O → A → Prop) :=
  ∀ w a, (l (f w) a → t w a) ∧ (t w a → u (f w) a)

theorem tight (f : W → O) (t : W → A → Prop) (l u : O → A → Prop) :
    sound f t l u ↔ ∀ o a, (l o a → must f t o a) ∧ (may f t o a → u o a) := by
  constructor
  · intro h o a
    constructor
    · intro hl w e
      exact (h w a).1 (e.symm ▸ hl)
    · rintro ⟨w, rfl, hw⟩
      exact (h w a).2 hw
  · intro h w a
    exact ⟨fun hl => (h (f w) a).1 hl w rfl, fun hw => (h (f w) a).2 ⟨w, rfl, hw⟩⟩

def feasible (f : W → O) (t : W → A → Prop) (ok : (A → Prop) → Prop) :=
  ∃ l u, sound f t l u ∧ ∀ w, ok (fun a => u (f w) a ∧ ¬ l (f w) a)

theorem optimum (f : W → O) (t : W → A → Prop) (ok : (A → Prop) → Prop)
    (down : ∀ s r : A → Prop, (∀ a, s a → r a) → ok r → ok s) :
    feasible f t ok ↔ ∀ w, ok (gap f t (f w)) := by
  constructor
  · rintro ⟨l,u,h,k⟩ w
    have d := (tight f t l u).mp h (f w)
    exact down _ _ (fun a e => ⟨(d a).2 e.1, fun hl => e.2 ((d a).1 hl)⟩) (k w)
  · intro h
    exact ⟨must f t, may f t, (tight _ _ _ _).mpr (fun _ _ => ⟨id,id⟩), h⟩

theorem flipIff (f : W → O) (t : W → A → Prop) (o : O) (a : A) :
    gap f t o a ↔ ∃ x y, f x = o ∧ f y = o ∧ t x a ∧ ¬ t y a := by
  classical
  constructor
  · rintro ⟨⟨x,hx,p⟩,n⟩
    apply Classical.byContradiction
    intro k
    exact n (fun y hy => Classical.byContradiction (fun q => k ⟨x,y,hx,hy,p,q⟩))
  · rintro ⟨x,y,hx,hy,p,q⟩
    exact ⟨⟨x,hx,p⟩,fun h => q (h y hy)⟩

def allows (bad : List A → Prop) (s : A → Prop) :=
  ∀ b, bad b → ¬ ∀ a ∈ b, s a

def blocks (f : W → O) (t : W → A → Prop) (bad : List A → Prop) :=
  ∀ w b, bad b → ∃ a ∈ b, ∀ x y, t x a → ¬ t y a → f x ≠ f w ∨ f y ≠ f w

theorem pattern (f : W → O) (t : W → A → Prop) (bad : List A → Prop) :
    feasible f t (allows bad) ↔ blocks f t bad := by
  classical
  rw [optimum f t _ (fun _ _ sub h b hb all => h b hb (fun a ha => sub a (all a ha)))]
  constructor
  · intro h w b hb
    apply Classical.byContradiction
    intro k
    apply h w b hb
    intro a ha
    apply Classical.byContradiction
    intro n
    apply k
    refine ⟨a,ha,?_⟩
    intro x y p q
    by_cases e : f x = f w
    · exact Or.inr (fun d => n ((flipIff _ _ _ _).mpr ⟨x,y,e,d,p,q⟩))
    · exact Or.inl e
  · intro h w b hb all
    obtain ⟨a,ha,k⟩ := h w b hb
    obtain ⟨x,y,e,d,p,q⟩ := (flipIff _ _ _ _).mp (all a ha)
    exact (k x y p q).elim (fun n => n e) (fun n => n d)

theorem budget {Q : Type} (read : Q → W → O) (cost : Q → Nat) (B : Nat)
    (t : W → A → Prop) (bad : List A → Prop) :
    (∃ q, cost q ≤ B ∧ feasible (read q) t (allows bad)) ↔
    ∃ q, cost q ≤ B ∧ blocks (read q) t bad := by
  simp only [pattern]

-- Pairwise disagreement never occupies all three slots. The common cell does.
inductive Slot where | a | b | c deriving DecidableEq
open Slot

theorem pairSmall (x y : Slot) : ∃ z : Slot, z ≠ x ∧ z ≠ y := by
  cases x <;> cases y
  · exact ⟨b, by decide⟩
  · exact ⟨c, by decide⟩
  · exact ⟨b, by decide⟩
  · exact ⟨c, by decide⟩
  · exact ⟨a, by decide⟩
  · exact ⟨a, by decide⟩
  · exact ⟨b, by decide⟩
  · exact ⟨a, by decide⟩
  · exact ⟨a, by decide⟩

theorem tripleFails :
    ¬ feasible (fun _ : Slot => ()) (fun w z => w = z)
        (allows (fun l => l = [a,b,c])) := by
  intro h
  obtain ⟨z,_,k⟩ := (pattern _ _ _).mp h a [a,b,c] rfl
  obtain ⟨y,e,_⟩ := pairSmall z z
  exact (k z y rfl e).elim (fun n => n rfl) (fun n => n rfl)

def scan (n w : Nat) := min w n
def singleton (w a : Nat) := w = a

theorem localExact (w : Nat) : ∀ n, w < n → ∀ v, scan n v = scan n w → v = w := by
  intro n hn v e
  unfold scan at e
  omega

theorem residual (n a : Nat) : gap (scan n) singleton n a ↔ n ≤ a := by
  rw [flipIff]
  constructor
  · rintro ⟨x,y,h,_,p,_⟩
    unfold scan at h
    unfold singleton at p
    omega
  · intro h
    exact ⟨a,a+1,by unfold scan; omega,by unfold scan; omega,rfl,by unfold singleton; omega⟩

theorem tailCriterion (n : Nat) (ok : (Nat → Prop) → Prop)
    (down : ∀ s r : Nat → Prop, (∀ a, s a → r a) → ok r → ok s) :
    feasible (scan n) singleton ok ↔ ok (fun a => n ≤ a) := by
  rw [optimum _ _ _ down]
  constructor
  · intro h
    have k := h n
    have e : scan n n = n := by unfold scan; omega
    rw [e] at k
    exact down _ _ (fun a ha => (residual n a).mpr ha) k
  · intro h w
    apply down _ _ _ h
    intro a ha
    by_cases e : w < n
    · obtain ⟨x,y,hx,hy,p,q⟩ := (flipIff _ _ _ _).mp ha
      rw [localExact w n e x hx] at p
      rw [localExact w n e y hy] at q
      exact False.elim (q p)
    · have eq : scan n w = n := by unfold scan; omega
      rw [eq] at ha
      exact (residual n a).mp ha

theorem noUniform (n : Nat) : ¬ feasible (scan n) singleton (fun s => ∀ a, ¬ s a) := by
  rw [tailCriterion n _ (fun _ _ sub h a ha => h a (sub a ha))]
  exact fun h => h n (Nat.le_refl n)

theorem cutoff (n k : Nat) :
    feasible (scan n) singleton (fun s => ∀ a, s a → k ≤ a) ↔ k ≤ n := by
  rw [tailCriterion n _ (fun _ _ sub h a ha => h a (sub a ha))]
  exact ⟨fun h => h n (Nat.le_refl n), fun h _ ha => Nat.le_trans h ha⟩

end Open56
#print axioms Open56.tight
#print axioms Open56.optimum
#print axioms Open56.flipIff
#print axioms Open56.pattern
#print axioms Open56.budget
#print axioms Open56.pairSmall
#print axioms Open56.tripleFails
#print axioms Open56.localExact
#print axioms Open56.residual
#print axioms Open56.tailCriterion
#print axioms Open56.noUniform
#print axioms Open56.cutoff
