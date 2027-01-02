import Std

namespace PeerB62

variable {A I : Type}

def Answer (R : I → A × Bool → Prop) (x : A → Bool) : Prop :=
  ∃ i, ∀ l, R i l → x l.1 = l.2

def Lost (R : I → A × Bool → Prop) (D : (A → Bool) → Prop)
    (x₀ : A → Bool) : Prop :=
  Answer R x₀ ∧ ∃ x, D x ∧ ¬ Answer R x

def need (l : A × Bool) : Bool := !l.2

def Blocks (s : I → A × Bool) (x : A → Bool) : Prop :=
  ∀ i, x (s i).1 = need (s i)

theorem off_iff (v : Bool) (l : A × Bool) :
    v ≠ l.2 ↔ v = need l := by
  rcases l with ⟨a, b⟩
  cases v <;> cases b <;> simp [need]

theorem loss_iff (R : I → A × Bool → Prop) (D : (A → Bool) → Prop)
    (x₀ : A → Bool) (old : Answer R x₀) :
    Lost R D x₀ ↔ ∃ s : I → A × Bool, (∀ i, R i (s i)) ∧
      ∃ x, D x ∧ Blocks s x := by
  constructor
  · rintro ⟨_, x, hx, hn⟩
    have h : ∀ i, ∃ l, R i l ∧ x l.1 ≠ l.2 := by
      intro i
      apply Classical.byContradiction
      intro he
      apply hn
      refine ⟨i, ?_⟩
      intro l hl
      exact Classical.byContradiction (fun hne => he ⟨l, hl, hne⟩)
    let s : I → A × Bool := fun i => Classical.choose (h i)
    have hs : ∀ i, R i (s i) ∧ x (s i).1 ≠ (s i).2 :=
      fun i => Classical.choose_spec (h i)
    exact ⟨s, fun i => (hs i).1, x, hx,
      fun i => (off_iff _ (s i)).mp (hs i).2⟩
  · rintro ⟨s, hs, x, hx, hb⟩
    refine ⟨old, x, hx, ?_⟩
    rintro ⟨i, hi⟩
    exact (off_iff _ (s i)).mpr (hb i) (hi _ (hs i))

def Box (P : A → Bool → Prop) (x : A → Bool) : Prop :=
  ∀ a, P a (x a)

def Fits (P : A → Bool → Prop) (s : I → A × Bool) : Prop :=
  (∀ i, P (s i).1 (need (s i))) ∧
  ∀ i j, (s i).1 = (s j).1 → need (s i) = need (s j)

theorem realize (P : A → Bool → Prop) (z : A → Bool) (hz : Box P z)
    (s : I → A × Bool) (hf : Fits P s) :
    ∃ x, Box P x ∧ Blocks s x ∧
      ∀ a, x a ≠ z a → ∃ i, (s i).1 = a := by
  have h : ∀ a, ∃ b, P a b ∧
      (∀ i, (s i).1 = a → b = need (s i)) ∧
      (b ≠ z a → ∃ i, (s i).1 = a) := by
    intro a
    by_cases he : ∃ i, (s i).1 = a
    · obtain ⟨i, hi⟩ := he
      refine ⟨need (s i), ?_, fun j hj => hf.2 i j (hi.trans hj.symm),
        fun _ => ⟨i, hi⟩⟩
      rw [← hi]
      exact hf.1 i
    · exact ⟨z a, hz a, fun j hj => False.elim (he ⟨j, hj⟩),
        fun hn => False.elim (hn rfl)⟩
  exact ⟨fun a => Classical.choose (h a),
    fun a => (Classical.choose_spec (h a)).1,
    fun i => (Classical.choose_spec (h (s i).1)).2.1 i rfl,
    fun a => (Classical.choose_spec (h a)).2.2⟩

theorem joint_iff (P : A → Bool → Prop) (z : A → Bool) (hz : Box P z)
    (s : I → A × Bool) :
    (∃ x, Box P x ∧ Blocks s x) ↔ Fits P s := by
  constructor
  · rintro ⟨x, hx, hb⟩
    constructor
    · intro i
      rw [← hb i]
      exact hx _
    · intro i j e
      exact (hb i).symm.trans ((congrArg x e).trans (hb j))
  · intro hf
    obtain ⟨x, hx, hb, _⟩ := realize P z hz s hf
    exact ⟨x, hx, hb⟩

theorem box_loss_iff (R : I → A × Bool → Prop) (P : A → Bool → Prop)
    (x₀ : A → Bool) (old : Answer R x₀) (z : A → Bool) (hz : Box P z) :
    Lost R (Box P) x₀ ↔
      ∃ s : I → A × Bool, (∀ i, R i (s i)) ∧ Fits P s := by
  rw [loss_iff R (Box P) x₀ old]
  constructor
  · rintro ⟨s, hs, hj⟩
    exact ⟨s, hs, (joint_iff P z hz s).mp hj⟩
  · rintro ⟨s, hs, hf⟩
    exact ⟨s, hs, (joint_iff P z hz s).mpr hf⟩

end PeerB62
