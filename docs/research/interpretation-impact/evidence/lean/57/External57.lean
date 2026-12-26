import Std
namespace External57
variable {X Q : Type} (m : Q → X → Prop) (h : Q → Prop)
-- Q contains only questions with a definite yes or a certified exhaustive no.
def Fits (s : X → Prop) := ∀ q, h q ↔ ∃ x, s x ∧ m q x
def Up (x : X) := ∀ q, m q x → h q
def Traps (r : X → Prop) := ∃ q, h q ∧ ∀ x, Up m h x → m q x → r x
def Low (x : X) := Traps m h (fun y => y = x)
def Live := ∃ s, Fits m h s

theorem included {s : X → Prop} (f : Fits m h s) {x : X} (sx : s x) : Up m h x :=
  fun q mq => (f q).mpr ⟨x,sx,mq⟩

theorem consistency : Live m h ↔ ∀ q, h q → ∃ x, Up m h x ∧ m q x := by
  constructor
  · rintro ⟨s,f⟩ q hq
    obtain ⟨x,sx,mx⟩ := (f q).mp hq
    exact ⟨x,included m h f sx,mx⟩
  · intro p
    exact ⟨Up m h,fun q => ⟨p q, fun ⟨_,u,mx⟩ => u q mx⟩⟩

theorem maximal (live : Live m h) : Fits m h (Up m h) :=
  fun q => ⟨(consistency m h).mp live q,fun ⟨_,u,mx⟩ => u q mx⟩

theorem possible (live : Live m h) (r : X → Prop) :
    (∃ s, Fits m h s ∧ ∃ x, s x ∧ r x) ↔ ∃ x, Up m h x ∧ r x := by
  constructor
  · rintro ⟨s,f,x,sx,rx⟩
    exact ⟨x,included m h f sx,rx⟩
  · exact fun a => ⟨_,maximal m h live,a⟩

-- A largest countermodel for each unforced existential question.
theorem avoiding (r : X → Prop) (no : ¬Traps m h r) :
    Fits m h (fun x => Up m h x ∧ ¬r x) := by
  intro q
  constructor
  · intro yes
    apply Classical.byContradiction
    intro bad
    exact no ⟨q,yes,fun x u mx => Classical.byContradiction fun nr =>
      bad ⟨x,⟨u,nr⟩,mx⟩⟩
  · rintro ⟨x,⟨u,_⟩,mx⟩
    exact u q mx

theorem forced (r : X → Prop) :
    (∀ s, Fits m h s → ∃ x, s x ∧ r x) ↔ Traps m h r := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    obtain ⟨_,⟨_,nr⟩,a⟩ := all _ (avoiding m h r no)
    exact nr a
  · rintro ⟨q,yes,keep⟩ s f
    obtain ⟨x,sx,mx⟩ := (f q).mp yes
    exact ⟨x,sx,keep x (included m h f sx) mx⟩

theorem certain (x : X) : (∀ s, Fits m h s → s x) ↔ Low m h x := by
  unfold Low
  rw [← forced]
  exact ⟨fun a s f => ⟨x,a s f,rfl⟩,fun a s f => by
    obtain ⟨y,sy,rfl⟩ := a s f
    exact sy⟩

theorem coverage (live : Live m h) (c : X → Prop) :
    (∀ s, Fits m h s → ∀ x, s x → c x) ↔ ∀ x, Up m h x → c x :=
  ⟨fun a => a _ (maximal m h live), fun a _ f x sx => a x (included m h f sx)⟩

theorem certification (live : Live m h) (c : X → Prop) :
    (∀ s, Fits m h s → s = c) ↔
      (∀ x, Up m h x → c x) ∧ (∀ x, c x → Low m h x) := by
  constructor
  · intro all
    exact ⟨fun x ux => (all _ (maximal m h live)) ▸ ux, fun x cx =>
      (certain m h x).mp fun s f => (all s f).symm ▸ cx⟩
  · rintro ⟨up,lo⟩ s f
    exact funext fun x => propext ⟨fun sx => up x (included m h f sx),
      fun cx => (certain m h x).mpr (lo x cx) s f⟩

-- No assumption that the generator contains any compatible target.
theorem sharp (s : X → Prop) (f : Fits m h s) (x : X) :
    Up m h x ∧ ¬Low m h x ↔
      (∃ a, Fits m h a ∧ a x) ∧ (∃ b, Fits m h b ∧ ¬ b x) := by
  constructor
  · rintro ⟨u,n⟩
    exact ⟨⟨_,maximal m h ⟨s,f⟩,u⟩,⟨_,avoiding m h (fun y => y = x) n,fun b => b.2 rfl⟩⟩
  · rintro ⟨⟨_,a,ax⟩,⟨_,b,bx⟩⟩
    exact ⟨included m h a ax,fun l => bx ((certain m h x).mpr l _ b)⟩
end External57
#print axioms External57.included
#print axioms External57.consistency
#print axioms External57.maximal
#print axioms External57.possible
#print axioms External57.avoiding
#print axioms External57.forced
#print axioms External57.certain
#print axioms External57.coverage
#print axioms External57.certification
#print axioms External57.sharp
