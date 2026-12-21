import Fuse7

/- Observation order need not match correction order. This is a question
   about public notices with a specified replacement relation and date
   key, not a rule that the latest publication is legally controlling.
   Keep the whole set at the winning date, including tied provenance. -/
namespace S7.Notice
abbrev Ledger (K A : Type) := K → Nat → A → Prop
variable {K A : Type} (m : Ledger K A) (q : K) (t : Nat)
def last (v : Nat) (x : A) :=
  v ≤ t ∧ m q v x ∧ ∀ u y, m q u y → u ≤ t → u ≤ v
def add (k : K) (d : Nat) (a : A) : Ledger K A :=
  fun i j b => m i j b ∨ (i = k ∧ j = d ∧ b = a)
def projected {B : Type} (f : A → B) (b : B) :=
  ∃ v x, last m q t v x ∧ f x = b

variable {q t} {k : K} {d v : Nat} {a x : A}

theorem immaterial (h : q ≠ k ∨ t < d) :
    last (add m k d a) q t v x ↔ last m q t v x := by
  constructor
  · rintro ⟨le,u,b⟩
    refine ⟨le,?_,fun i y y0 z => b i y (.inl y0) z⟩
    rcases u with o|⟨rfl,rfl,_⟩
    · exact o
    · exact (Nat.not_le_of_lt (h.resolve_left (by simp)) le).elim
  · rintro ⟨le,u,b⟩
    refine ⟨le,.inl u,?_⟩
    rintro i y (o|⟨rfl,rfl,_⟩) z
    · exact b i y o z
    · exact (Nat.not_le_of_lt (h.resolve_left (by simp)) z).elim

-- Do not need a global maximum to discard a strictly older observation.
theorem late {j : Nat} {z : A} (older : d < j) (now : j ≤ t) (u : m q j z) :
    last (add m q d a) q t v x ↔ last m q t v x := by
  constructor
  · rintro ⟨le,p,b⟩
    refine ⟨le,?_,fun i y y0 w => b i y (.inl y0) w⟩
    rcases p with o|⟨_,rfl,_⟩
    · exact o
    · exact (Nat.not_le_of_lt older (b j z (.inl u) now)).elim
  · rintro ⟨le,p,b⟩
    refine ⟨le,.inl p,?_⟩
    rintro i y (o|⟨_,rfl,_⟩) w
    · exact b i y o w
    · exact Nat.le_trans (Nat.le_of_lt older) (b j z u now)

theorem arrives (now : d ≤ t) (ahead : ∀ i y, m q i y → i ≤ t → i < d) :
    last (add m q d a) q t v x ↔ v = d ∧ x = a := by
  constructor
  · rintro ⟨le,p,b⟩
    rcases p with o|⟨_,i,y⟩
    · exact (Nat.not_le_of_lt (ahead v x o le) (b d a (.inr ⟨rfl,rfl,rfl⟩) now)).elim
    · exact ⟨i,y⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨now,.inr ⟨rfl,rfl,rfl⟩,?_⟩
    rintro i y (o|⟨_,rfl,_⟩) w
    · exact Nat.le_of_lt (ahead i y o w)
    · exact Nat.le_refl _

theorem tie {y : A} (h : last m q t d y) :
    last (add m q d a) q t v x ↔ last m q t v x ∨ (v = d ∧ x = a) := by
  constructor
  · rintro ⟨le,p,b⟩
    rcases p with o|⟨_,i,z⟩
    · exact .inl ⟨le,o,fun i y y0 w => b i y (.inl y0) w⟩
    · exact .inr ⟨i,z⟩
  · rintro (⟨le,p,b⟩|⟨rfl,rfl⟩)
    · refine ⟨le,.inl p,?_⟩
      rintro i z (o|⟨_,rfl,_⟩) w
      · exact b i z o w
      · exact b _ _ h.2.1 h.1
    · refine ⟨h.1,.inr ⟨rfl,rfl,rfl⟩,?_⟩
      rintro i z (o|⟨_,rfl,_⟩) w
      · exact h.2.2 i z o w
      · exact Nat.le_refl _

theorem tieProjection {B : Type} (f : A → B) {y : A} (h : last m q t d y) :
    (∀ b, projected (add m q d a) q t f b ↔ projected m q t f b) ↔
      projected m q t f (f a) := by
  constructor
  · intro z
    exact (z _).mp ⟨d,a,(tie m h).mpr (.inr ⟨rfl,rfl⟩),rfl⟩
  · intro z b
    constructor
    · rintro ⟨v,x,u,rfl⟩
      rcases (tie m h).mp u with o|⟨rfl,rfl⟩
      · exact ⟨v,x,o,rfl⟩
      · exact z
    · rintro ⟨v,x,u,rfl⟩
      exact ⟨v,x,(tie m h).mpr (.inl u),rfl⟩
end S7.Notice
