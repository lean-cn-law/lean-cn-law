import Small62
/-!
Sharpness of the reduction. One witness per inclusion-minimal extension is
forced if *all* signed bodies with the prescribed positive demand must work.
No such lower bound is claimed for a single fixed body.
-/
namespace Optimal62
open Small62
variable {A : Type} {D : State A → Prop} {r : (A → Prop) → State A → Prop}
    {p : A → Prop}

def pin (p : A → Prop) (x : State A) (l : A × Bool) :=
  if l.2 then p l.1 else x l.1 = false

theorem characterize (p : A → Prop) (x y : State A) :
    Body (pin p x) y ↔ Need p y ∧ Below y x := by
  constructor
  · intro h
    refine ⟨fun a ha => h (a,true) ha, fun a ha => ?_⟩
    cases t : x a with
    | true => rfl
    | false =>
      have z : y a = false := h (a,false) t
      exact False.elim (Bool.false_ne_true (z.symm.trans ha))
  · rintro ⟨n,lt⟩ ⟨a,_|_⟩ h
    · change x a = false at h
      show y a = false
      cases z : y a with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (h.symm.trans (lt a z)))
    · exact n a h

theorem iff_complete (sound : ∀ y, r p y → D y) :
    Reps D r p ↔ ∀ b, pos b = p →
      ((∃ x, D x ∧ Body b x) ↔ ∃ y, r p y ∧ Body b y) := by
  constructor
  · rintro h b rfl
    exact small h
  · intro h
    refine ⟨sound,fun x d n => ?_⟩
    have ep : pos (pin p x) = p := by funext a; simp [pos,pin]
    obtain ⟨y,hy,m⟩ := (h (pin p x) ep).mp
      ⟨x,d,(characterize _ _ _).mpr ⟨n,fun _ e => e⟩⟩
    exact ⟨y,hy,(characterize _ _ _).mp m⟩

def minimal (D : State A → Prop) (p : A → Prop) (x : State A) :=
  D x ∧ Need p x ∧ ∀ y, D y → Need p y → Below y x → Below x y

theorem antisymm {x y : State A} (xy : Below x y) (yx : Below y x) : x = y := by
  funext a
  exact Bool.eq_iff_iff.mpr ⟨xy a,yx a⟩

theorem compulsory (h : Reps D r p) (x : State A) (m : minimal D p x) : r p x := by
  obtain ⟨y,v,n,l⟩ := h.2 x m.1 m.2.1
  have eq := antisymm l (m.2.2 y (h.1 _ v) n l)
  exact eq ▸ v

def weight (x : State A) : List A → Nat
 | [] => 0
 | k :: ks => weight x ks + if x k then 1 else 0

theorem compare {x y : State A} (xy : Below x y) (ks : List A) :
    weight x ks ≤ weight y ks ∧
    (weight x ks = weight y ks → ∀ k ∈ ks, y k = true → x k = true) := by
  induction ks with
  | nil => simp [weight]
  | cons k ks ih =>
    obtain ⟨m,e⟩ := ih
    simp only [weight]
    cases a : x k with
    | true =>
      rw [xy _ a]
      simp only [ite_true]
      refine ⟨by omega,fun he j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|u
      · exact fun _ => a
      · exact e (by omega) j u
    | false =>
      cases b : y k with
      | true =>
        simp only [Bool.false_eq_true,ite_false,ite_true]
        exact ⟨by omega,fun he => False.elim (by omega)⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        refine ⟨by omega,fun he j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl|u
        · exact fun z => False.elim (Bool.false_ne_true (b.symm.trans z))
        · exact e (by omega) j u

theorem finite (ks : List A) (all : ∀ k, k ∈ ks) (D : State A → Prop) (p : A → Prop) :
    Reps D (minimal D) p := by
  refine ⟨fun _ h => h.1, ?_⟩
  suffices h : ∀ n : Nat, ∀ x, D x → Need p x → weight x ks ≤ n →
      ∃ y, minimal D p y ∧ Need p y ∧ Below y x from
    fun x d u => h _ x d u (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x dx nx bound
    by_cases q : minimal D p x
    · exact ⟨x,q,nx,fun _ h => h⟩
    have down : ∃ y, D y ∧ Need p y ∧ Below y x ∧ ¬Below x y := by
      apply Classical.byContradiction
      intro nh
      exact q ⟨dx,nx,fun y a b c => Classical.byContradiction
        (fun z => nh ⟨y,a,b,c,z⟩)⟩
    obtain ⟨y,dy,ny,le,ne⟩ := down
    obtain ⟨a,b⟩ := compare le ks
    have t : weight y ks ≠ weight x ks := fun eq => ne (fun k => b eq k (all k))
    obtain ⟨z,m,w,lt⟩ := ih (weight y ks) (by omega) y dy ny (Nat.le_refl _)
    exact ⟨z,m,w,fun k h => le k (lt k h)⟩

theorem optimum (ks : List A) (all : ∀ k, k ∈ ks)
    (sound : ∀ y, r p y → D y) :
    Reps D r p ↔ ∀ x, minimal D p x → r p x := by
  constructor
  · exact compulsory
  · intro a
    refine ⟨sound,fun x d n => ?_⟩
    obtain ⟨y,m,t,lt⟩ := (finite ks all D p).2 x d n
    exact ⟨y,a y m,t,lt⟩
end Optimal62
