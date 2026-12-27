import Facts
namespace Nested
open Safe46

variable {W I V K A Q : Type}

-- Questions may be correlated. Keep all comparisons in the original fibre.
def consistent (read : W → Q → A) (ask : Q → Prop) (x y : W) :=
  ∀ q, ask q → read x q = read y q

def pins (D : W → Prop) (read : W → Q → A) (f : W → V)
    (x : W) (ask : Q → Prop) : Prop :=
  ∀ y, D y → consistent read ask x y → f x = f y

theorem separates (D : W → Prop) (read : W → Q → A) (f : W → V)
    (x : W) (ask : Q → Prop) :
    pins D read f x ask ↔
      ∀ y, D y → f x ≠ f y → ∃ q, ask q ∧ read x q ≠ read y q := by
  constructor
  · intro h y dy ne
    apply Classical.byContradiction
    exact fun no => ne (h y dy fun q a => Classical.byContradiction fun diff => no ⟨q,a,diff⟩)
  · intro h y dy same
    apply Classical.byContradiction
    intro ne
    obtain ⟨q,a,d⟩ := h y dy ne
    exact d (same q a)

-- Both directions require a feasible anchor and a currently valid grant.
theorem anchor (D : W → Prop) (read : W → Q → A) (f : W → V)
    (x : W) (dx : D x) (ask : Q → Prop) :
    let t : Ticket W Unit V := ⟨fun _ => f x, fun y _ => f y, fun _ => True⟩
    Clear t (fun y => D y ∧ consistent read ask x y) () ↔ pins D read f x ask := by
  intro t
  exact ⟨fun h y a b => h.2.2 y ⟨a,b⟩,
    fun h => ⟨⟨x,dx,fun _ _ => rfl⟩,trivial,fun y hy => h y hy.1 hy.2⟩⟩

-- There is a sound decoder on reachable inputs exactly when each fibre is
-- constant. An omitted source dependency invalidates a path-only certificate.
theorem decoder (D : W → Prop) (key : W → K) (f : W → V) [Inhabited V] :
    (∃ get : K → V, ∀ w, D w → get (key w) = f w) ↔
      ∀ x y, D x → D y → key x = key y → f x = f y := by
  classical
  constructor
  · rintro ⟨get,g⟩ x y dx dy e
    exact (g x dx).symm.trans ((congrArg get e).trans (g y dy))
  · intro h
    let get := fun k => if a : ∃ w, D w ∧ key w = k then f (Classical.choose a) else default
    refine ⟨get,?_⟩
    intro w dw
    have a : ∃ y, D y ∧ key y = key w := ⟨w,dw,rfl⟩
    dsimp [get]
    rw [dite_eq_left a]
    exact h _ _ (Classical.choose_spec a).1 dw (Classical.choose_spec a).2

theorem suffix_source :
    ¬ ∃ get : Nat → Bool, ∀ w : List Bool, get (depth w) = w[2]?.getD false := by
  rintro ⟨get,h⟩
  have a : get 1 = false := h [true,false,false,true]
  have b : get 1 = true := h [true,false,true,true]
  exact Bool.noConfusion (a.symm.trans b)

-- Group g is one indivisible calculator. The least feasible work is the
-- image of the needed slots, not the individual mask interpreted as calls.
def Jobs (t : Ticket W I V) (D : W → Prop) (group : I → K) (j : K) :=
  ∃ i, Need t D i ∧ group i = j

theorem atomic_iff (t : Ticket W I V) (D : W → Prop) (group : I → K)
    (chosen : K → Prop) :
    Correct t D (fun i => chosen (group i)) ↔ ∀ j, Jobs t D group j → chosen j := by
  rw [correct_iff]
  constructor
  · rintro h _ ⟨i,n,rfl⟩
    exact h i n
  · exact fun h i n => h _ ⟨i,n,rfl⟩

theorem atomic_least (t : Ticket W I V) (D : W → Prop) (g : I → K) :
    Correct t D (fun i => Jobs t D g (g i)) ∧
    ∀ p : K → Prop, Correct t D (fun i => p (g i)) → ∀ j, Jobs t D g j → p j :=
  ⟨(atomic_iff t D g _).2 (fun _ x => x),fun p => (atomic_iff t D g p).1⟩

-- All costs must be in the same unit. One unmodified certificate, n uses.
theorem profitable (n build validate selective direct : Nat) :
    build + n * (validate + selective) < n * direct ↔
      build < n * (direct - (validate + selective)) := by
  rw [Nat.mul_sub]
  omega

theorem no_gain (n build validate selective direct : Nat)
    (h : direct ≤ validate + selective) :
    n * direct ≤ build + n * (validate + selective) :=
  Nat.le_trans (Nat.mul_le_mul_left n h) (Nat.le_add_left _ _)

-- Synthetic count envelope, valid only if all operations have unit cost
-- and all certificates are retained across identical benchmark batches.
theorem call_floor (n : Nat) :
    25 + n * 13 < n * 20 ↔ 4 ≤ n := by omega

theorem validate_floor (v n : Nat) (h : 7 ≤ v) :
    n * 20 ≤ 25 + n * (v + 13) := no_gain n 25 v 13 20 (by omega)

end Nested
