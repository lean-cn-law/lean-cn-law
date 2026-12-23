import Kernel

namespace OpenExt
variable {X A : Type}

/-- A one-answer source requires a finite list of present features. -/
def want (l : List X) : Rules X Unit := fun _ p => p = ⟨l,[]⟩
theorem want_iff (l : List X) (v : State X) :
    Gives (want l) () v ↔ inside (fromList l) v := by
  constructor
  · rintro ⟨p,h,hn,_⟩
    change p = ⟨l,[]⟩ at h
    subst p
    exact hn
  · exact fun h => ⟨⟨l,[]⟩,rfl,h,by simp⟩

theorem want_width (l : List X) {d : Nat} (h : l.length ≤ d) :
    Width (want l) d := by
  intro _ p hp
  change p = ⟨l,[]⟩ at hp
  subst p
  exact h

/-- An adversarial comparison catalogue. One kind of route catches a feature
    outside w. The other catches the absence of a required feature. -/
def guard (w : State X) (l : List X) : Rules X Unit :=
  fun _ p => (∃ i, ¬ w i ∧ p = ⟨[i],[]⟩) ∨ (∃ i, i ∈ l ∧ p = ⟨[],[i]⟩)

theorem guard_bound (w : State X) (l : List X) {b : Nat} (len : l.length ≤ b) :
    BlockBound (guard w l) b := by
  apply finiteBans
  intro _
  refine ⟨l,len,?_⟩
  rintro p (⟨i,_,rfl⟩ | ⟨i,h,rfl⟩) x hx
  · simp at hx
  · simpa [show x = i by simpa using hx] using h

theorem guard_off (w : State X) (l : List X) (v : State X) :
    ¬ Gives (guard w l) () v ↔ inside v w ∧ inside (fromList l) v := by
  constructor
  · intro no
    constructor
    · intro i vi
      apply Classical.byContradiction
      intro wi
      apply no
      exact ⟨⟨[i],[]⟩,Or.inl ⟨i,wi,rfl⟩,by simpa [inside,fromList] using vi,by simp⟩
    · intro i hi
      apply Classical.byContradiction
      intro vi
      apply no
      exact ⟨⟨[],[i]⟩,Or.inr ⟨i,hi,rfl⟩,by simp [inside,fromList],by simpa using vi⟩
  · rintro ⟨sub,has⟩ ⟨p,(⟨i,wi,rfl⟩ | ⟨i,hi,rfl⟩),hn,off⟩
    · exact wi (sub i (hn i (by simp [fromList])))
    · exact off i (by simp) (has i hi)

/-- Exact domain criterion. The necessity direction ranges over ALL catalogues
    in the stated width classes. A fixed legal catalogue may need less. -/
theorem tests_iff (D : State X → Prop) (d b : Nat) (P : State X → Prop) :
    (∀ S T : Rules X Unit, Width S d → BlockBound T b →
      (Test D S T P → Covers D S T)) ↔ Basis D (d+b) P := by
  constructor
  · intro univ w hw l len sub
    let l₁ := l.take d
    let l₂ := l.drop d
    have eq : l₁ ++ l₂ = l := List.take_append_drop d l
    have h₁ : l₁.length ≤ d := by simp [l₁]; omega
    have h₂ : l₂.length ≤ b := by simp [l₂]; omega
    have project : inside (fromList l₁) w ∧ inside (fromList l₂) w := by
      rw [← eq] at sub
      exact ⟨fun i hi => sub i (List.mem_append.mpr (Or.inl hi)),
        fun i hi => sub i (List.mem_append.mpr (Or.inr hi))⟩
    apply Classical.byContradiction
    intro fail
    have localTest : Test D (want l₁) (guard w l₂) P := by
      intro v hv small a src
      cases a
      apply Classical.byContradiction
      intro neg
      obtain ⟨vw,has⟩ := (guard_off w l₂ v).mp neg
      apply fail
      refine ⟨v,hv,?_,vw,small⟩
      rw [← eq]
      exact fun i hi => (List.mem_append.mp hi).elim ((want_iff l₁ v).mp src i) (has i)
    have global := univ _ _ (want_width l₁ h₁) (guard_bound w l₂ h₂) localTest
    exact (guard_off w l₂ w).mpr ⟨fun _ h => h,project.2⟩
      (global w hw () ((want_iff l₁ w).mpr project.1))
  · intro shrink S T src dst
    exact (catalogue src dst shrink).mpr

theorem uniform_iff (D : State X → Prop) (d b k : Nat) :
    (∀ S T : Rules X Unit, Width S d → BlockBound T b →
      (Probe D S T k → Covers D S T)) ↔ Restore D (d+b) k :=
  tests_iff D d b (fun v => Small v k)

/-- External information is variable: the upper envelope need not be the
    true rulebook. An assertion for all books in the interval tests both ends. -/
def Between (D : State X → Prop) (L S U : Rules X A) :=
  Covers D L S ∧ Covers D S U

theorem interval {D : State X → Prop} {L U M : Rules X A}
    {d b k e c j : Nat}
    (ordered : Covers D L U)
    (hu : Width U d) (hm : BlockBound M b) (ru : Restore D (d+b) k)
    (hm' : Width M e) (hl : BlockBound L c) (rl : Restore D (e+c) j) :
    (∀ S, Between D L S U → Covers D S M ∧ Covers D M S) ↔
      Probe D U M k ∧ Probe D M L j := by
  constructor
  · intro all
    exact ⟨(cutoff hu hm ru).mp (all U ⟨ordered,fun _ _ _ h => h⟩).1,
           (cutoff hm' hl rl).mp (all L ⟨fun _ _ _ h => h,ordered⟩).2⟩
  · rintro ⟨up,low⟩ S ⟨ls,su⟩
    exact ⟨fun w hw a h => (cutoff hu hm ru).mpr up w hw a (su w hw a h),
           fun w hw a h => ls w hw a ((cutoff hm' hl rl).mpr low w hw a h)⟩

theorem exact_of_intermediate {D : State X → Prop} {L S U M : Rules X A}
    (fit : Between D L S U) (up : Covers D U M) (low : Covers D M L) :
    ∀ w, D w → ∀ a, Gives S a w ↔ Gives M a w := by
  intro w hw a
  exact ⟨fun h => up w hw a (fit.2 w hw a h), fun h => fit.1 w hw a (low w hw a h)⟩
end OpenExt
