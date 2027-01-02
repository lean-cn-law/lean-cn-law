import Limit6
/- A disclosure (as opposed to a correction) narrows the space of
   completions. No assumption of acyclicity, finiteness or nonempty
   evidence. Closure is simultaneous for parent edges and local causes. -/
namespace S7
open S6
structure Register (N E J : Type) where
  t : Trail N E J
  c : N → Prop

namespace Register
variable {N E J W : Type} (a b f : Register N E J)
def fits (t : Trail N E J) := a.t.Completion a.c t
def refines := ∀ t, b.fits t → a.fits t
def saturated (n : N) :=
  (∀ m, a.t.parent n m) ∧ (∀ j, a.t.origin n j)
def stamp :=
  a.fits b.t ∧ ∀ n, a.c n → b.c n ∨ a.saturated n
def top : Trail N E J :=
  ⟨a.t.start,fun n m => a.t.parent n m ∨ ¬ a.c n,
    fun n j => a.t.origin n j ∨ ¬ a.c n⟩

theorem self : a.fits a.t := a.t.actual a.c

theorem maxFits : a.fits a.top :=
  ⟨rfl,fun _ _ h => .inl h,fun _ _ h => .inl h,
    fun _ c _ h => h.resolve_right (· c),fun _ c _ h => h.resolve_right (· c)⟩

-- A closed node need not keep its stamp if every possible edge and
-- cause is already listed there. Testing the lower register alone fails.
theorem exact : a.refines b ↔ a.stamp b := by
  constructor
  · intro h
    refine ⟨h _ b.self,fun n x => ?_⟩
    by_cases v : b.c n
    · exact .inl v
    have r := h _ b.maxFits
    exact .inr ⟨fun m => r.2.2.2.1 _ x m (.inr v),
      fun j => r.2.2.2.2 _ x j (.inr v)⟩
  · rintro ⟨ab,h⟩ t bt
    refine ⟨bt.1.trans ab.1,fun n m p => bt.2.1 n m (ab.2.1 n m p),
      fun n j x => bt.2.2.1 n j (ab.2.2.1 n j x),?_,?_⟩
    · intro n u m x
      rcases h n u with q|q
      · exact ab.2.2.2.1 n u m (bt.2.2.2.1 n q m x)
      · exact q.1 m
    · intro n u j x
      rcases h n u with q|q
      · exact ab.2.2.2.2 n u j (bt.2.2.2.2 n q j x)
      · exact q.2 j

theorem twoTests : a.refines b ↔ a.fits b.t ∧ a.fits b.top := by
  constructor
  · intro h
    exact ⟨h _ b.self,h _ b.maxFits⟩
  · rintro ⟨s,t⟩
    apply (a.exact b).mpr
    refine ⟨s,fun n h => ?_⟩
    by_cases v : b.c n
    · exact .inl v
    · exact .inr ⟨fun m => t.2.2.2.1 n h m (.inr v),
        fun j => t.2.2.2.2 n h j (.inr v)⟩

theorem trans (ab : a.refines b) (bf : b.refines f) : a.refines f :=
  fun t h => ab t (bf t h)

variable (s : E → Prop) (k : Nat) (d : W → Prop)
  (r : E → W → Prop) (p : W → Prop)
def lo := (a.t.observe k d r).May s
def hi := ((a.t.fill a.c).observe k d r).May s
def valid := a.t.Assured a.c s k d r p

theorem bounds : a.valid s k d r p ↔
    (∃ w, a.lo s k d r w) ∧ (∀ w, a.hi s k d r w → p w) :=
  a.t.ends a.c s k d r p

theorem inner {t : Trail N E J} (q : a.fits t) (w : W) :
    a.lo s k d r w → (t.observe k d r).May s w :=
  a.t.enlarge s k d r (fun _ _ _ l => a.t.low a.c q l) w

theorem outer {t : Trail N E J} (q : a.fits t) (w : W) :
    (t.observe k d r).May s w → a.hi s k d r w :=
  t.enlarge s k d r (fun j e _ l => (a.t.sharp a.c j e).mpr (a.t.upper a.c q l)) w

theorem narrow (q : a.refines b) (w : W) :
    (a.lo s k d r w → b.lo s k d r w) ∧
    (b.hi s k d r w → a.hi s k d r w) :=
  ⟨a.inner s k d r (q _ b.self) w,a.outer s k d r (q _ (b.t.greatest b.c)) w⟩

-- An arbitrary valid old statement is still valid, including statements
-- that rule out whole sets of outputs rather than a single answer.
theorem keep (q : a.refines b) (v : a.valid s k d r p) :
    b.valid s k d r p := fun t h => v t (q t h)

theorem exactAt (q : a.refines b) (w : W)
    (same : a.lo s k d r w ↔ a.hi s k d r w) :
    (a.lo s k d r w ↔ b.lo s k d r w) ∧
    (a.hi s k d r w ↔ b.hi s k d r w) := by
  have v := a.narrow b s k d r q w
  have h := b.outer s k d r b.self w
  exact ⟨⟨v.1,fun u => same.mpr (v.2 (h u))⟩,
    ⟨fun u => h (v.1 (same.mpr u)),v.2⟩⟩

theorem gapOnly (q : a.refines b) (w : W)
    (x : (b.lo s k d r w ∧ ¬a.lo s k d r w) ∨
         (a.hi s k d r w ∧ ¬b.hi s k d r w)) :
    a.hi s k d r w ∧ ¬ a.lo s k d r w := by
  have v := a.narrow b s k d r q w
  rcases x with ⟨l,h⟩|⟨l,h⟩
  · exact ⟨v.2 (b.outer s k d r b.self w l),h⟩
  · exact ⟨l,fun t => h (b.outer s k d r b.self w (v.1 t))⟩
end Register
end S7
