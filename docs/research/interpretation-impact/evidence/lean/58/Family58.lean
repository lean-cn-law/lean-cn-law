import External57
namespace Family58
open External57
variable {X Q W V : Type} (m : Q → X → Prop) (h : Q → Prop)
    (report : X → W → V)

-- Each reading returns one complete record. That record can contain a
-- list or set of consequences, reasons, a joint answer on several facts, etc.
def Has (s : X → Prop) (w : W) (v : V) := ∃ x, s x ∧ report x w = v
def Incl (a b : W) := ∀ s, Fits m h s → ∀ v, Has report s a v → Has report s b v

-- For a crossing reading, the greatest candidate countermodel at b
-- contains all possible readings avoiding its answer at a.
theorem transfer (a b : W) : Incl m h report a b ↔
    ∀ x, Up m h x → report x a = report x b ∨
      Traps m h (fun y => report y b = report x a) := by
  constructor
  · intro ok x hx
    by_cases same : report x a = report x b
    · exact .inl same
    right
    apply Classical.byContradiction
    intro no
    have fit := avoiding m h (fun y => report y b = report x a) no
    obtain ⟨_,⟨_,avoid⟩,eq⟩ := ok _ fit _ ⟨x,⟨hx,fun e => same e.symm⟩,rfl⟩
    exact avoid eq
  · rintro pass s fit _ ⟨x,sx,rfl⟩
    rcases pass x (included m h fit sx) with same|forcedAtB
    · exact ⟨x,sx,same.symm⟩
    · exact (forced m h _).mpr forcedAtB s fit

abbrev World := {s : X → Prop // Fits m h s}
def full (w : W) (s : World m h) (v : V) := Has report s.val w v

theorem equalIff (a b : W) : full m h report a = full m h report b ↔
    Incl m h report a b ∧ Incl m h report b a := by
  constructor
  · intro eq
    have e (s : X → Prop) (p : Fits m h s) (v : V) : Has report s a v = Has report s b v :=
      congrFun (congrFun eq ⟨s,p⟩) v
    exact ⟨fun s f v => (e s f v).mp, fun s f v => (e s f v).mpr⟩
  · rintro ⟨ab,ba⟩
    funext s v
    exact propext ⟨ab s.val s.property v,ba s.val s.property v⟩

-- This is stronger than comparing the union of all permitted answers at
-- each input. A negative case comes with an actual fitting countermodel.
theorem witness (a b : W) : ¬ Incl m h report a b ↔
    ∃ x, Up m h x ∧ report x a ≠ report x b ∧
      Fits m h (fun y => Up m h y ∧ report y b ≠ report x a) := by
  constructor
  · intro miss
    apply Classical.byContradiction
    intro no
    apply miss
    apply (transfer m h report a b).mpr
    intro x ux
    by_cases eq : report x a = report x b
    · exact .inl eq
    exact .inr (Classical.byContradiction fun gap =>
      no ⟨x,ux,eq,avoiding m h (fun y => report y b = report x a) gap⟩)
  · rintro ⟨x,hx,ne,fit⟩ ok
    obtain ⟨_,⟨_,neg⟩,eq⟩ := ok _ fit _ ⟨x,⟨hx,Ne.symm ne⟩,rfl⟩
    exact neg eq

-- A joint legal answer may survive even when a particular reading changes.
theorem uniqueAt (live : Live m h) (w : W) :
    (∀ i j : World m h, full m h report w i = full m h report w j) ↔
    ∀ x, Up m h x → Traps m h (fun y => report y w = report x w) := by
  constructor
  · intro agree x hx
    apply (forced m h _).mp
    intro s f
    have eq := congrFun (agree ⟨_,maximal m h live⟩ ⟨s,f⟩) (report x w)
    exact eq.mp ⟨x,hx,rfl⟩
  · intro force i j
    have inc (a b : World m h) (v : V) : full m h report w a v → full m h report w b v := by
      rintro ⟨x,hx,rfl⟩
      exact (forced m h _).mpr (force x (included m h a.property hx)) b.val b.property
    funext v
    exact propext ⟨inc i j v,inc j i v⟩
end Family58
#print axioms Family58.transfer
#print axioms Family58.equalIff
#print axioms Family58.witness
#print axioms Family58.uniqueAt
