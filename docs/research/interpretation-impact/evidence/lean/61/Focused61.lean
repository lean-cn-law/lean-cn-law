import Master61
/-! Fixed answer. Recover all failed projections by one differing pair per
minimal nonredundant difference pattern. Unlike the universal basis, changing the
answer can invalidate this family. -/
namespace Focused61
open Chain61 Basis61
variable {W O Y K : Type} {D : W → Prop} {o : W → O} {a : W → Y}
    {f : K → W → Bool} {S : Pairs W}

def conflict (D : W → Prop) (o : W → O) (a : W → Y) (p : W × W) :=
  fiber D o p.1 p.2 ∧ a p.1 ≠ a p.2
def delta (f : K → W → Bool) (p : W × W) (k : K) := f k p.1 ≠ f k p.2
def le (f : K → W → Bool) (p q : W × W) := ∀ k, delta f p k → delta f q k
def exactOn (D : W → Prop) (o : W → O) (f : K → W → Bool) (S : Pairs W) (a : W → Y) :=
  ∀ s, Agrees (tested D (record o f s) S) a ↔ Agrees (fiber D (record o f s)) a
def essential (D : W → Prop) (o : W → O) (a : W → Y) (f : K → W → Bool) (p : W × W) :=
  conflict D o a p ∧ ∀ q, conflict D o a q → le f q p → le f p q

theorem domination :
    exactOn D o f S a ↔ ∀ p, conflict D o a p →
      ∃ q, conflict D o a q ∧ S q.1 q.2 ∧ le f q p := by
  constructor
  · intro full p h
    let s := fun k => f k p.1 = f k p.2
    apply Classical.byContradiction
    intro no
    apply h.2
    have e : Agrees (tested D (record o f s) S) a := by
      intro i j m
      obtain ⟨eq,ok⟩ := same.mp m.1.2.2
      apply Classical.byContradiction
      intro ne
      exact no ⟨(i,j),⟨⟨m.1.1,m.1.2.1,eq⟩,ne⟩,m.2,fun k d t => d (ok k t)⟩
    exact (full s).mp e _ _ ⟨h.1.1,h.1.2.1,same.mpr ⟨h.1.2.2,fun _ z => z⟩⟩
  · intro dom s
    constructor
    · intro ok i j m
      obtain ⟨eq,held⟩ := same.mp m.2.2
      apply Classical.byContradiction
      intro ne
      obtain ⟨q,h,e,l⟩ := dom (i,j) ⟨⟨m.1,m.2.1,eq⟩,ne⟩
      exact h.2 (ok _ _ ⟨⟨h.1.1,h.1.2.1,same.mpr ⟨h.1.2.2,
        fun k u => Classical.byContradiction fun diff => l k diff (held k u)⟩⟩,e⟩)
    · exact fun h x y e => h x y e.1

def score (f : K → W → Bool) (p : W × W) : List K → Nat
 | [] => 0
 | k::ks => score f p ks + (if f k p.1 ≠ f k p.2 then 1 else 0)

theorem weight {p q : W × W} (h : le f p q) (ks : List K) :
    score f p ks ≤ score f q ks ∧
    (score f p ks = score f q ks → ∀ k ∈ ks, delta f q k → delta f p k) := by
  induction ks with
  | nil => simp [score]
  | cons k ks ih =>
    obtain ⟨m,e⟩ := ih
    have t : f k p.1 ≠ f k p.2 → f k q.1 ≠ f k q.2 := h k
    simp only [score]
    by_cases b : f k p.1 ≠ f k p.2
    · simp only [ite_eq_left b,ite_eq_left (t b)]
      refine ⟨by omega,fun eq j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|u
      · exact fun _ => b
      · exact e (by omega) j u
    · simp only [ite_eq_right b]
      by_cases c : f k q.1 ≠ f k q.2
      · simp only [ite_eq_left c]
        exact ⟨by omega,fun eq => False.elim (by omega)⟩
      · simp only [ite_eq_right c]
        refine ⟨by omega,fun eq j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl|u
        · exact fun z => False.elim (c z)
        · exact e (by omega) j u

theorem below (ks : List K) (all : ∀ i, i ∈ ks) (p : W × W) (h : conflict D o a p) :
    ∃ q, essential D o a f q ∧ le f q p := by
  suffices z : ∀ n : Nat, ∀ b, conflict D o a b → score f b ks ≤ n →
      ∃ q, essential D o a f q ∧ le f q b from z _ p h (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b c lt
    by_cases e : essential D o a f b
    · exact ⟨b,e,fun _ z => z⟩
    have w : ∃ t, conflict D o a t ∧ le f t b ∧ ¬le f b t := by
      apply Classical.byContradiction
      intro bad
      exact e ⟨c,fun t u v => Classical.byContradiction fun ne => bad ⟨t,u,v,ne⟩⟩
    obtain ⟨t,u,v,ne⟩ := w
    obtain ⟨l,y⟩ := weight v ks
    have strict : score f t ks ≠ score f b ks := fun eq => ne (fun k => y eq k (all k))
    obtain ⟨q,r,z⟩ := ih (score f t ks) (by omega) t u (Nat.le_refl _)
    exact ⟨q,r,fun k d => v k (z k d)⟩

/-- Each minimal pattern is compulsory; among pairs of that pattern any witness works.
The empty pattern makes every field set fail, by a single alias conflict. -/
theorem critical_iff (ks : List K) (all : ∀ k, k ∈ ks) :
    exactOn D o f S a ↔ ∀ p, essential D o a f p →
      ∃ q, conflict D o a q ∧ S q.1 q.2 ∧ delta f q = delta f p := by
  rw [domination]
  constructor
  · intro h p e
    obtain ⟨q,m,t,l⟩ := h p e.1
    exact ⟨q,m,t,funext fun k => propext ⟨l k,e.2 q m l k⟩⟩
  · intro h p c
    obtain ⟨q,m,l⟩ := below (f:=f) ks all p c
    obtain ⟨r,z,t,eq⟩ := h q m
    exact ⟨r,z,t,fun k d => l k (by rw [← eq];exact d)⟩

theorem extract_from_universal (cut : robust D o f S) (ks : List K) (all : ∀ k, k ∈ ks)
    (p : W × W) (m : essential D o a f p) :
    ∃ q, conflict D o a q ∧ S q.1 q.2 ∧ delta f q = delta f p :=
  (critical_iff ks all).mp (fun s => reflect cut s a) p m
end Focused61
