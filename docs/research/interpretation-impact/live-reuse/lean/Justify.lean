import ReachBase
import TargetIndex

/- A rule is a checked implication about a *fixed* old cell and one joint
   possible new world. A dependency observed by a compiler is not such a rule.
   [] as a list of supports gives no proof; [[]] gives a checked leaf. -/
namespace Live29
open Loop
variable {N W V F : Type}
abbrev Rules (N : Type) := N → List (List N)

def step (r : Rules N) (x : Region N) (i : N) : Prop :=
  ∃ ds ∈ r i, ∀ j ∈ ds, x j

def grounded (r : Rules N) := mu (step r)

theorem grow (r : Rules N) : Mono (step r) := by
  rintro x y le i ⟨ds,h,all⟩
  exact ⟨ds,h,fun j hj => le j (all j hj)⟩

theorem unroll (r : Rules N) (i : N) : step r (grounded r) i ↔ grounded r i :=
  fixed (step r) (grow r) i

def same (t : Safe46.Ticket W N V) (w : W) (i : N) := t.old i = t.fresh w i

def Checked (r : Rules N) (t : Safe46.Ticket W N V) (D : Region W) :=
  ∀ w, D w → Sub (step r (same t w)) (same t w)

theorem propagates {r : Rules N} {t : Safe46.Ticket W N V} {D : Region W}
    (ok : Checked r t D) (w : W) (h : D w) : Sub (grounded r) (same t w) :=
  least (step r) (same t w) (ok w h)

def keep (r : Rules N) (p : Region N) (i : N) := p i ∧ grounded r i

theorem release {r : Rules N} {t : Safe46.Ticket W N V} {D : Region W}
    (ok : Checked r t D) (live : Safe46.Live D) (p : Region N) (v : Sub p t.valid) :
    Safe46.Correct t D (fun i => ¬ keep r p i) := by
  apply (Safe46.correct_iff _ _ _).mpr
  intro i need k
  exact need ⟨live,v i k.1,fun w h => propagates ok w h i k.2⟩

-- Use a conservative target index from the previous milestone only at leaves.
-- Other clauses propagate equality, never authorization or source identity.
theorem fromIndex {r : Rules N} {t : Safe46.Ticket W N V} {D : Region W}
    {ban : W → Frontier.Mask F} {b : TargetIndex.Index N F}
    (a : TargetIndex.Conservative t D ban b)
    {p : Region N} (v : Sub p t.valid) (s : Frontier.Mask F)
    (leaf : ∀ i, [] ∈ r i → TargetIndex.Skip b p s i)
    (edge : ∀ w, TargetIndex.Fibre D ban s w → ∀ i ds, ds ∈ r i → ds ≠ [] →
      (∀ j ∈ ds, same t w j) → same t w i) :
    Checked r t (TargetIndex.Fibre D ban s) := by
  rintro w hw i ⟨ds,m,h⟩
  by_cases e : ds = []
  · subst ds
    exact (TargetIndex.sound t D ban a v (leaf i m)).2.2 w hw
  · exact edge w hw i ds m e h

-- The old bit is true. Each possible new bit vector satisfying ALL known
-- implications is a possible state. This is an information model, not an
-- assumption of legal realizability of independent switches.
def envelope (r : Rules N) (x : Region N) := Sub (step r x) x
def canonical (p : Region N) : Safe46.Ticket (Region N) N Prop :=
  ⟨fun _ => True,fun x i => x i,p⟩

theorem attainable (r : Rules N) : envelope r (grounded r) :=
  fun i => (unroll r i).mp

theorem sharp (r : Rules N) (p : Region N) (i : N) :
    Safe46.Clear (canonical p) (envelope r) i ↔ keep r p i := by
  constructor
  · rintro ⟨_,v,h⟩
    exact ⟨v, Eq.mp (h _ (attainable r)) trivial⟩
  · rintro ⟨pi,g⟩
    exact ⟨⟨grounded r,attainable r⟩,pi,fun x hx =>
      propext ⟨fun _ => least _ x hx i g,fun _ => trivial⟩⟩

theorem worstCase (r : Rules N) (p q : Region N) :
    Safe46.Correct (canonical p) (envelope r) q ↔ Sub (fun i => ¬ keep r p i) q := by
  rw [Safe46.correct_iff]
  simp only [Loop.Sub, Safe46.Need, sharp]

-- Extra structure may give a strictly smaller reopen set in an actual domain.
-- A simultaneous separating world is NOT required to certify pointwise minimality.
theorem sharpOnDomain {r : Rules N} {t : Safe46.Ticket W N V} {D : Region W}
    (ok : Checked r t D) (live : Safe46.Live D) :
    (∀ i, Safe46.Clear t D i ↔ keep r t.valid i) ↔
    ∀ i, t.valid i → ¬ grounded r i → ∃ w, D w ∧ ¬ same t w i := by
  classical
  constructor
  · intro h i v n
    apply Classical.byContradiction
    intro no
    apply n
    exact ((h i).mp ⟨live,v,fun w hw => Classical.byContradiction
      (fun f => no ⟨w,hw,f⟩)⟩).2
  · intro sep i
    constructor
    · rintro ⟨_,v,h⟩
      refine ⟨v,Classical.byContradiction ?_⟩
      intro notg
      obtain ⟨w,d,f⟩ := sep i v notg
      exact f (h w d)
    · exact fun k => ⟨live,k.1,fun w h => propagates ok w h i k.2⟩

theorem emptyWorld (t : Safe46.Ticket W N V) (q : Region N) :
    Safe46.Correct t (fun _ => False) q ↔ ∀ i, q i := by
  rw [Safe46.correct_iff]
  simp [Safe46.Need,Safe46.Clear,Safe46.Live]

end Live29
