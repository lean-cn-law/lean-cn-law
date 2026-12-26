import Source48
namespace Groups48
open Fault38
variable {W H I Q B : Type} (D : W → Prop) (A : W → H → Prop)
  (f : W → Q → B) (S : Q → Prop) (dep : I → Q → Prop)
def hit (xs : List I) (q : Q) := ∃ i, i ∈ xs ∧ dep i q
def covers (x y : W) (xs : List I) := ∀ q, S q → f x q ≠ f y q → hit dep xs q
def masks (k : Nat) (_ : W) (b : Q → Prop) :=
  ∃ xs : List I, xs.length ≤ k ∧ b = hit dep xs
def robust (k : Nat) := safe D A f S (masks (W := W) dep k)
def threshold (n : Nat) := ∀ x y, D x → D y → A x ≠ A y →
  ∀ xs : List I, xs.length ≤ n → ¬covers f S dep x y xs

theorem union (a b : List I) (q : Q) :
   hit dep (a ++ b) q ↔ hit dep a q ∨ hit dep b q := by
  constructor
  · rintro ⟨i,hi,di⟩
    exact (List.mem_append.mp hi).imp (fun m => ⟨i,m,di⟩) (fun m => ⟨i,m,di⟩)
  · rintro (⟨i,m,d⟩|⟨i,m,d⟩)
    · exact ⟨i,List.mem_append.mpr (Or.inl m),d⟩
    · exact ⟨i,List.mem_append.mpr (Or.inr m),d⟩

theorem criterionFor (budget : List I → Prop) :
    safe D A f S (fun _ b => ∃ xs : List I, budget xs ∧ b = hit dep xs) ↔
      ∀ x y, D x → D y → A x ≠ A y → ∀ u v, budget u → budget v →
        ¬ covers f S dep x y (u ++ v) := by
  rw [criterion]
  constructor
  · intro h x y dx dy ne u v bu bv cv
    obtain ⟨q,sq,nu,nv,df⟩ := h x y dx dy ne _ _ ⟨u,bu,rfl⟩ ⟨v,bv,rfl⟩
    exact ((union dep u v q).mp (cv q sq df)).elim nu nv
  · rintro h x y dx dy ne _ _ ⟨u,bu,rfl⟩ ⟨v,bv,rfl⟩
    apply Classical.byContradiction
    intro no
    apply h x y dx dy ne u v bu bv
    intro q sq df
    rw [union]
    exact Classical.byContradiction fun c =>
      no ⟨q,sq,fun a => c (Or.inl a),fun b => c (Or.inr b),df⟩

/-- Two adversarial error patterns can conceal a disagreement exactly when
their combined source sets cover the active differences. -/
theorem correction (k : Nat) :
    robust D A f S dep k ↔ threshold D A f S dep (2 * k) := by
  unfold robust masks
  rw [criterionFor]
  constructor
  · intro h x y dx dy ne xs le cv
    apply h x y dx dy ne (xs.take k) (xs.drop k)
    · exact (List.length_take_le _ _)
    · rw [List.length_drop]
      omega
    · rwa [List.take_append_drop]
  · intro h x y dx dy ne u v bu bv
    apply h x y dx dy ne
    rw [List.length_append]
    omega

def withErasures (k : Nat) := ∀ xs : List I, xs.length ≤ k →
  ∀ x y, D x → D y → (∀ q, S q → ¬hit dep xs q → f x q = f y q) → A x = A y

theorem erasure (k : Nat) : withErasures D A f S dep k ↔ threshold D A f S dep k := by
  constructor
  · intro h x y dx dy ne xs lt cv
    exact ne (h xs lt x y dx dy (fun q sq n => Classical.byContradiction fun e => n (cv q sq e)))
  · intro h xs lt x y dx dy agree
    apply Classical.byContradiction
    intro ne
    exact h x y dx dy ne xs lt fun q sq df =>
      Classical.byContradiction fun nc => df (agree q sq nc)

theorem twice (k : Nat) : robust D A f S dep k ↔ withErasures D A f S dep (2*k) :=
  (correction D A f S dep k).trans (erasure D A f S dep _).symm

/-- Overestimating dependency footprints is conservative for this threat model. -/
theorem pessimistic (dep' : I → Q → Prop) (incl : ∀ i q, dep i q → dep' i q)
    (k : Nat) (ok : robust D A f S dep' k) : robust D A f S dep k := by
  rw [correction] at ok ⊢
  intro x y dx dy ne xs lt cv
  apply ok x y dx dy ne xs lt
  intro q sq df
  obtain ⟨i,m,d⟩ := cv q sq df
  exact ⟨i,m,incl i q d⟩

/-- Re-express a report constrained on every selected coordinate as a
single latent state. The restriction by S is fixed before checking safety. -/
theorem reportBridge (m : W → (Q → Prop) → Prop) :
    safe D A f S m ↔
    Source48.reliable D A (fun _ => ()) (possible f S m) S := by
  constructor
  · rintro h ⟨x,t⟩ ⟨y,u⟩ ⟨dx,p⟩ ⟨dy,b,hb,g⟩ eq
    exact h x y t dx dy p ⟨b,hb,fun q sq n =>
      (((Separate47.sameKey _ _ _ _ _).mp eq).2 q sq).trans (g q sq n)⟩
  · intro h x y t dx dy l r
    exact h (x,t) (y,t) ⟨dx,l⟩ ⟨dy,r⟩ rfl

/-- A cost-two source cannot be split between two budgets of one. -/
theorem indivisible :
    (∃ z : List Unit, 2 * z.length ≤ 2 ∧ z ≠ []) ∧
    ¬∃ u v : List Unit, 2 * u.length ≤ 1 ∧ 2 * v.length ≤ 1 ∧ u ++ v ≠ [] := by
  refine ⟨⟨[()],by decide,by decide⟩,?_⟩
  rintro ⟨u,v,lu,lv,ne⟩
  have a : u.length = 0 := by omega
  have b : v.length = 0 := by omega
  exact ne (by rw [List.length_eq_zero_iff.mp a,List.length_eq_zero_iff.mp b];rfl)
end Groups48

#print axioms Groups48.union
#print axioms Groups48.criterionFor
#print axioms Groups48.correction
#print axioms Groups48.erasure
#print axioms Groups48.twice
#print axioms Groups48.pessimistic
#print axioms Groups48.reportBridge
#print axioms Groups48.indivisible
