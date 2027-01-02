import Scope6
/- An evidence list must meet one blocker for every admissible counterexample.
   It is possible to compare versions even when their challenges have different
   types and their old and new sufficient lists are not unique. -/
namespace S7
structure System (E : Type) where
  row : (E → Prop) → Prop

namespace System
variable {E : Type} (a b : System E) (s : E → Prop)
def hit (r : E → Prop) := ∃ e, s e ∧ r e
def safe := ∀ r, a.row r → hit s r
def inherited (r : E → Prop) := ∃ q, a.row q ∧ ∀ e, q e → r e
def extra (r : E → Prop) := b.row r ∧ ¬a.inherited r
def covers := ∀ r, b.row r → a.inherited r
def delta : System E := ⟨a.extra b⟩

theorem mono {t : E → Prop} (d : ∀ e, s e → t e) (h : a.safe s) : a.safe t := by
  intro r j
  obtain ⟨e,x,y⟩ := h r j
  exact ⟨e,d _ x,y⟩

theorem guard (r : E → Prop) :
    (∀ t, a.safe t → hit t r) ↔ a.inherited r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have x : a.safe (fun e => ¬r e) := by
      intro q iq
      apply Classical.byContradiction
      intro u
      exact no ⟨q,iq,fun e y => Classical.byContradiction (fun v => u ⟨e,v,y⟩)⟩
    obtain ⟨_,u,v⟩ := h _ x
    exact u v
  · rintro ⟨q,y,sub⟩ t h
    obtain ⟨e,u,f⟩ := h _ y
    exact ⟨e,u,sub _ f⟩

theorem universal : (∀ t, a.safe t → b.safe t) ↔ a.covers b := by
  constructor
  · intro k r y
    exact (a.guard r).mp (fun t x => k t x r y)
  · intro k t x r v
    exact (a.guard r).mpr (k r v) t x

theorem checkOnly (h : a.safe s) : b.safe s ↔ (a.delta b).safe s := by
  constructor
  · exact fun g r w => g r w.1
  · intro x r w
    by_cases v : a.inherited r
    · exact (a.guard r).mpr v s h
    · exact x r ⟨w,v⟩

-- A version failing to cover one old blocker has an explicit new
-- certificate with no old counterpart. No compactness assumption.
theorem fresh (r : E → Prop) (h : b.extra a r) :
    b.safe (fun e => ¬r e) ∧ ¬a.safe (fun e => ¬r e) := by
  constructor
  · intro q y
    apply Classical.byContradiction
    intro u
    exact h.2 ⟨q,y,fun e v => Classical.byContradiction (fun p => u ⟨e,p,v⟩)⟩
  · intro x
    obtain ⟨_,u,v⟩ := x _ h.1
    exact u v

def refinementTarget (z : System E) := ∀ s, a.safe s → z.safe s → b.safe s
def union (z : System E) : System E := ⟨fun r => a.row r ∨ z.row r⟩

-- A residual checker is sufficient exactly when it dominates every
-- blocker that cannot already be discharged by the old proof.
theorem residual (z : System E) :
    a.refinementTarget b z ↔ z.covers (a.delta b) := by
  constructor
  · intro g r h
    have all : ∀ t, (a.union z).safe t → b.safe t :=
      fun t u => g t (fun q v => u q (.inl v)) (fun q v => u q (.inr v))
    obtain ⟨q,v,w⟩ := ((a.union z).universal b).mp all _ h.1
    rcases v with v|v
    · exact (h.2 ⟨q,v,w⟩).elim
    · exact ⟨q,v,w⟩
  · intro g s v u
    exact (a.checkOnly b s v).mpr ((z.universal _).mpr g _ u)

-- Irredundancy and a least representative family when selecting actual
-- new blockers. No claim that arbitrary tests must literally read rows.
def essential (r : E → Prop) :=
  a.extra b r ∧ ∀ q, a.extra b q → (∀ e, q e → r e) → q = r
def basis : System E := ⟨a.essential b⟩
def wellBased := ∀ r, a.extra b r → (a.basis b).inherited r

theorem basisLeast (g : a.wellBased b) :
    a.refinementTarget b (a.basis b) ∧
    ∀ z, (∀ r, z.row r → b.row r) → a.refinementTarget b z →
      ∀ r, (a.basis b).row r → z.row r := by
  refine ⟨(a.residual b _).mpr g,?_⟩
  intro z sub ok r ir
  obtain ⟨q,u,l⟩ := (a.residual b z).mp ok r ir.1
  have x : ¬ a.inherited q := by
    rintro ⟨t,v,w⟩
    exact ir.1.2 ⟨t,v,fun e y => l _ (w e y)⟩
  exact (ir.2 q ⟨sub q u,x⟩ l) ▸ u

end System
end S7
