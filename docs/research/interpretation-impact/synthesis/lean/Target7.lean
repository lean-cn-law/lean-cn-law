import Case7
import Cheaper7
import Finite7

/- Bridge. Can the old list of questions still determine an answer at
   an actual world after a new observation? x must itself remain a lower
   witness. A roster enumerates upper worlds (possibly with repetition).
   Questions are about the world; E is a separate evidence alphabet. -/
namespace S7.Target
variable {W N J E Q V A : Type} (view : W → Q → V) (out : W → A)
  (x : W) (asked : List Q)

def conflict (y : W) :=
  out x ≠ out y ∧ S4Menu.sameOn view asked x y
variable (a b : Register N E J) (all : E → Prop)
  (k : Nat) (d : W → Prop) (r : E → W → Prop)

def tests := a.test (conflict view out x asked) k d r
def knows : Prop :=
  a.lo all k d r x ∧ (tests view out x asked a k d r).safe all

theorem point (rows : List W) (cover : ∀ y, y ∈ rows ↔ a.hi all k d r y) :
    knows view out x asked a all k d r ↔
      a.lo all k d r x ∧ S4Menu.point view out rows x asked := by
  unfold knows tests
  rw [Register.readAt,S4Menu.point_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro y mem ne
    apply Classical.byContradiction
    intro no
    apply h y ⟨ne,?_⟩ ((cover y).mp mem)
    intro q v
    exact Classical.byContradiction fun diff => no ⟨q,v,diff⟩
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    rintro y ⟨ne,same⟩ pos
    obtain ⟨q,v,diff⟩ := h _ ((cover _).mpr pos) ne
    exact diff (same _ v)

theorem confirmed (u : a.refines b)
    (old : knows view out x asked a all k d r) :
    knows view out x asked b all k d r :=
  ⟨(a.narrow b all k d r u x).1 old.1,
    (System.universal _ _).mpr (a.easier _ b k d r u) all old.2⟩

theorem change (stop : W → A) (d' : W → Prop) (k' : Nat)
    (r' : E → W → Prop) (names : List E) (total : ∀ i, i ∈ names)
    (old : knows view out x asked a all k d r) :
    knows view stop x asked b all k' d' r' ↔
      b.lo all k' d' r' x ∧
      ((tests view out x asked a k d r).basis
        (tests view stop x asked b k' d' r')).safe all := by
  unfold knows
  exact and_congr_right fun _ => System.replay _ _ all names total old.2

-- The old and new list hypotheses are explicit. Reusing the question
-- list is permitted here, reusing an old answer requires another test.
theorem combined (stop : W → A) (d' : W → Prop) (k' : Nat)
    (r' : E → W → Prop) (names : List E) (total : ∀ i, i ∈ names)
    (xs ys : List W) (prev : ∀ y, y ∈ xs ↔ a.hi all k d r y)
    (now : ∀ y, y ∈ ys ↔ b.hi all k' d' r' y)
    (life : a.lo all k d r x) (old : S4Menu.point view out xs x asked) :
    (b.lo all k' d' r' x ∧ S4Menu.point view stop ys x asked) ↔
    (b.lo all k' d' r' x ∧
      ((tests view out x asked a k d r).basis
        (tests view stop x asked b k' d' r')).safe all) :=
  (point view stop x asked b all k' d' r' ys now).symm.trans
    (change view out x asked a b all k d r stop d' k' r' names total
      ((point view out x asked a all k d r xs prev).mpr ⟨life,old⟩))

-- Both the answer and the old evidence may still be needed, even
-- though the same zero questions suffice for two constant functions.
theorem answerDiffers :
    S4Menu.point (fun (_ _ : Unit) => ()) (fun _ => false) [()] () [] ∧
    S4Menu.point (fun (_ _ : Unit) => ()) (fun _ => true) [()] () [] ∧
    false ≠ true :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,by decide⟩

end S7.Target

namespace S7.Routes
open RuleGauge.Contest S2Route
-- Same evidence, independent named-phase assumption. A challenge
-- targeting procurement documents cannot be substituted for a result.
theorem distinct (e : Evidence) (h : clearFor e) :
    ∃ a : Alternatives,
      dispose e .documents .named .established a false = .upheld .invalidateRestart ∧
      dispose e .result .named .established a false = .upheld .invalidateReplace := by
  obtain ⟨a,_,s,_⟩ := S7.Case.fork e h .result (.inr rfl)
  exact ⟨a,(JMOutcome.invalidate_iff ..).mpr
    ⟨h.1,h.2.1,h.2.2,by decide,rfl⟩,s⟩

theorem positive :
    ∃ e : Evidence, clearFor e ∧
      ∃ a : Alternatives,
        dispose e .documents .named .established a false = .upheld .invalidateRestart ∧
        dispose e .result .named .established a false = .upheld .invalidateReplace := by
  let e : Evidence := { findings := some true }
  have h : clearFor e := ⟨rfl,rfl,rfl⟩
  exact ⟨e,h,distinct e h⟩
end S7.Routes
