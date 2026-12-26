import Permissions63

/-!
Sharp answer-set bounds for independent licence intervals. Empty lower input
is allowed. The true pool, however, must be nonempty and the upper bound must
be credible. No closure assumption on the actual law is derived here.
-/
namespace Stop63
open Pool63 Permissions63
variable {W Y : Type} {lo hi : W → Prop} {f : W → Y}

def hit (p : W → Prop) (f : W → Y) (y : Y) := ∃ w, p w ∧ f w = y
def contains (lo : W → Prop) (s : Pool hi) := ∀ w, lo w → s.val w
def upper (lo hi : W → Prop) (f : W → Y) (y : Y) :=
  ∃ s : Pool hi, contains lo s ∧ out f s y
def lower (lo hi : W → Prop) (f : W → Y) (y : Y) :=
  ∀ s : Pool hi, contains lo s → out f s y
def Ready (lo hi : W → Prop) := (∃ w, hi w) ∧ (∀ w, lo w → hi w)
def Done (lo hi : W → Prop) (f : W → Y) :=
  (∃ s : Pool hi, contains lo s) ∧
  ∃ r : Y → Prop, ∀ s : Pool hi, contains lo s → out f s = r

theorem live : (∃ s : Pool hi, contains lo s) ↔ Ready lo hi := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨i,u⟩ := s.property.1
    exact ⟨⟨i,s.property.2 i u⟩,fun j v => s.property.2 j (h j v)⟩
  · rintro ⟨h,i⟩
    exact ⟨⟨hi,h,fun _ z => z⟩,i⟩

theorem may (v : Ready lo hi) (f : W → Y) (y : Y) :
    upper lo hi f y ↔ hit hi f y :=
  ⟨fun ⟨s,_,w,a,b⟩ => ⟨w,s.property.2 w a,b⟩,
   fun h => ⟨⟨hi,v.1,fun _ z => z⟩,v.2,h⟩⟩

theorem must (v : Ready lo hi) (f : W → Y) (y : Y) :
    lower lo hi f y ↔ hit lo f y ∨ (∀ w, hi w → f w = y) := by
  constructor
  · intro l
    by_cases h : hit lo f y
    · exact Or.inl h
    right
    intro w a
    let s : Pool hi := ⟨fun r => lo r ∨ r = w, ⟨w,Or.inr rfl⟩,by
      rintro r (b|rfl)
      · exact v.2 r b
      · exact a⟩
    obtain ⟨r,u,b⟩ := l s (fun _ z => Or.inl z)
    rcases u with g|rfl
    · exact (h ⟨r,g,b⟩).elim
    · exact b
  · rintro (⟨w,a,b⟩|u) s h
    · exact ⟨_,h w a,b⟩
    · obtain ⟨w,a⟩ := s.property.1
      exact ⟨w,a,u w (s.property.2 w a)⟩

theorem precise :
    Done lo hi f ↔ Ready lo hi ∧ (∀ y, hit hi f y →
      hit lo f y ∨ (∀ w, hi w → f w = y)) := by
  constructor
  · rintro ⟨g,r,h⟩
    have v := live.mp g
    refine ⟨v,fun y u => (must v f y).mp ?_⟩
    obtain ⟨s,m,t⟩ := (may v f y).mpr u
    intro z b
    rwa [h s m,← h z b] at t
  · rintro ⟨v,b⟩
    refine ⟨live.mpr v, hit hi f,?_⟩
    intro s u
    funext y
    exact propext ⟨fun e => (may v f y).mp ⟨s,u,e⟩,fun e => (must v f y).mpr (b y e) s u⟩

/-- Either all possibilities agree, or every upper value needs a lower
representative. Even if no specific member is yet certified, a common
value can be mandatory. -/
theorem stop :
    Done lo hi f ↔ Ready lo hi ∧
      (constant hi f ∨ (∀ y, hit hi f y → hit lo f y)) := by
  rw [precise]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_cases c : constant hi f
    · exact Or.inl c
    · exact Or.inr fun y m => (h y m).resolve_right (fun k =>
        c fun r u t w => (k r u).trans (k t w).symm)
  · rintro (c|c) y m
    · obtain ⟨w,a,b⟩ := m
      exact Or.inr fun r h => (c r h w a).trans b
    · exact Or.inl (c _ m)

/-- A failed interval test is conclusive only if the witness pools really
are admissible. Correlations can force equality for a narrower family. -/
theorem blocked (v : Ready lo hi) (n : ¬Done lo hi f) :
    ∃ s t : Pool hi, contains lo s ∧ contains lo t ∧
      ∃ y, out f s y ∧ ¬out f t y := by
  apply Classical.byContradiction
  intro u
  apply n
  refine ⟨live.mpr v,upper lo hi f,?_⟩
  intro t h
  funext y
  apply propext
  refine ⟨fun e => ⟨t,h,e⟩,?_⟩
  rintro ⟨s,a,b⟩
  exact Classical.byContradiction fun c => u ⟨s,t,a,h,y,b,c⟩

theorem missing_upper :
    ¬Done (fun _ : Bool => False) (fun _ => False) id ∧
    ¬Done (fun _ : Bool => True) (fun i => i = true) id := by
  exact ⟨fun d => by obtain ⟨_,h⟩ := (stop.mp d).1.1; contradiction,
    fun d => Bool.false_ne_true ((stop.mp d).1.2 false trivial)⟩
end Stop63
