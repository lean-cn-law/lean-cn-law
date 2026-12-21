import Price7
import Refine7

/- The blockers are extracted from the S5 semantics, not an assumed
   specification of what would be useful to check. -/
namespace S7
open S5Trust
variable {W E H : Type} (m : Model W E H) (bad : W → Prop)
def cuts : System E := ⟨fun q => ∃ x, m.scope x ∧ bad x ∧
  ∃ h, m.fault h ∧ q = fun e => m.intact h e ∧ ¬m.allow e x⟩

theorem cover (s : E → Prop) : (cuts m bad).safe s ↔ m.Cover s bad := by
  constructor
  · intro y x d z h f
    exact y _ ⟨x,d,z,h,f,rfl⟩
  · rintro y q ⟨x,d,z,h,f,rfl⟩
    exact y x d z h f

theorem reads (s : E → Prop) :
    (cuts m bad).safe s ↔ ∀ x, bad x → ¬ m.May s x :=
  (cover m bad s).trans (m.cut s bad)

namespace Register
variable {N J : Type} (a b : Register N E J)
  (k : Nat) (d : W → Prop) (r : E → W → Prop)
def test := cuts ((a.t.fill a.c).observe k d r) bad

theorem readAt (s : E → Prop) : (a.test bad k d r).safe s ↔
    ∀ x, bad x → ¬a.hi s k d r x :=
  reads _ _ s

theorem allOK (s : E → Prop) :
    a.valid s k d r (fun x => ¬bad x) ↔
    (∃ x, a.lo s k d r x) ∧ (a.test bad k d r).safe s := by
  rw [bounds,readAt]
  exact ⟨fun h => ⟨h.1,fun x v u => h.2 x u v⟩,fun h => ⟨h.1,fun x u v => h.2 x v u⟩⟩

theorem easier (h : a.refines b) :
    (a.test bad k d r).covers (b.test bad k d r) := by
  apply (System.universal _ _).mp
  intro s
  rw [readAt,readAt]
  intro y x v u
  exact y _ v ((a.narrow b s k d r h x).2 u)

-- Anchor against the whole intake. A successful small selection only
-- explains why counterexamples have been excluded. It cannot provide
-- this nonemptiness certificate.
def support (all s : E → Prop) :=
  (∀ e, s e → all e) ∧ (∃ x, a.lo all k d r x) ∧ (a.test bad k d r).safe s

theorem release {all s : E → Prop} (h : a.support bad k d r all s) :
    a.valid all k d r (fun w => ¬bad w) :=
  (a.allOK bad k d r all).mpr ⟨h.2.1, System.mono _ _ h.1 h.2.2⟩

theorem disclosure {all s : E → Prop} (n : a.refines b)
    (h : a.support bad k d r all s) : b.support bad k d r all s := by
  obtain ⟨sub,⟨x,u⟩,v⟩ := h
  exact ⟨sub,⟨x,(a.narrow b all k d r n x).1 u⟩,
    (System.universal _ _).mpr (a.easier bad b k d r n) s v⟩

-- b can have a new world type, new graph and new failure budget.
-- Never treat a successful cross-question test as identity of questions.
theorem transfer {V N' J' : Type} (f : Register N' E J') (bad' : V → Prop)
    (k' : Nat) (d' : V → Prop) (r' : E → V → Prop) (xs : List E)
    (full : ∀ e, e ∈ xs) {all s : E → Prop} (all' : E → Prop)
    (h : a.support bad k d r all s) :
    f.support bad' k' d' r' all' s ↔
      (∀ e, s e → all' e) ∧ (∃ x, f.lo all' k' d' r' x) ∧
      ((a.test bad k d r).basis (f.test bad' k' d' r')).safe s := by
  unfold support
  rw [System.replay _ _ s xs full h.2.2]

-- Holding for all old statements is stronger than preserving a single
-- named answer. The old lower witness prevents vacuity in this test.
theorem everyTarget (s : E → Prop) (life : ∃ w, a.lo s k d r w) :
    (∀ p, a.valid s k d r p → b.valid s k d r p) ↔
    (∃ w, b.lo s k d r w) ∧ (∀ w, b.hi s k d r w → a.hi s k d r w) := by
  constructor
  · intro t
    exact (b.bounds s k d r _).mp
      (t _ ((a.bounds s k d r _).mpr ⟨life,fun _ u => u⟩))
  · intro t p h
    exact (b.bounds s k d r p).mpr
      ⟨t.1,fun w u => ((a.bounds s k d r p).mp h).2 w (t.2 w u)⟩

end Register
end S7
