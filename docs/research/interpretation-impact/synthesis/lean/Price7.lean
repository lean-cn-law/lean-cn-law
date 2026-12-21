import Basis7

/- A passed support, a cheapest support, and an old rejection all have
   different transport obligations. The menu and prices can both change.
   Ties are allowed and the fee need not be additive. -/
namespace S7.System
variable {E : Type} (a b : System E) (s : E → Prop)

def misses (q : E → Prop) := ¬hit s q
def inheritedMiss := ∃ q, a.row q ∧ misses s q ∧ b.inherited q

theorem reject (h : a.inheritedMiss b s) : ¬b.safe s := by
  obtain ⟨q,_,u,c⟩ := h
  exact fun g => u ((b.guard q).mpr c _ g)

theorem replay (xs : List E) (full : ∀ e, e ∈ xs) (p : a.safe s) :
    b.safe s ↔ (a.basis b).safe s := by
  constructor
  · intro h q m
    exact h _ m.1.1
  · exact (a.finiteLeast b xs full).1 s p

variable (m n : (E → Prop) → Prop) (fee pay : (E → Prop) → Nat)
def best := m s ∧ a.safe s ∧ ∀ t, m t → fee t < fee s → ¬ a.safe t
-- A newly viable challenger either was not a cheaper admissible option
-- or has lost all of its old blocking witnesses.
def challengers (t : E → Prop) :=
  n t ∧ pay t < pay s ∧ ¬a.inheritedMiss b t ∧
  (¬ (m t ∧ fee t < fee s) ∨ ¬ a.safe t)

theorem optimum (xs : List E) (full : ∀ e, e ∈ xs) (p : a.best s m fee) :
    b.best s n pay ↔
      n s ∧ (a.basis b).safe s ∧
      ∀ t, a.challengers b s m n fee pay t → ¬ b.safe t := by
  constructor
  · rintro ⟨new,yes,least⟩
    exact ⟨new,(a.replay b s xs full p.2.1).mp yes,fun t y => least t y.1 y.2.1⟩
  · rintro ⟨new,yes,check⟩
    refine ⟨new,(a.replay b s xs full p.2.1).mpr yes,?_⟩
    intro t mt x tt
    apply check t _ tt
    refine ⟨mt,x,fun h => a.reject b t h tt,?_⟩
    by_cases h : m t ∧ fee t < fee s
    · exact .inr (p.2.2 t h.1 h.2)
    · exact .inl h

-- If every new success implies old success and the order relative to
-- s does not change downwards, only the winner needs testing.
theorem incumbent (xs : List E) (full : ∀ e, e ∈ xs) (p : a.best s m fee)
    (harder : b.covers a)
    (stable : ∀ t, n t → pay t < pay s → m t ∧ fee t < fee s) :
    b.best s n pay ↔ n s ∧ (a.basis b).safe s := by
  constructor
  · intro h
    exact ⟨h.1,(a.replay b s xs full p.2.1).mp h.2.1⟩
  · rintro ⟨x,y⟩
    refine ⟨x,(a.replay b s xs full p.2.1).mpr y,?_⟩
    intro t q r good
    have old := stable t q r
    exact p.2.2 t old.1 old.2 ((b.universal a).mpr harder t good)

theorem released (p : a.best s m fee) (h : a.covers b)
    {t : E → Prop} (q : b.best t m fee) : fee t ≤ fee s :=
  Nat.le_of_not_gt fun cheaper => q.2.2 s p.1 cheaper ((a.universal b).mpr h _ p.2.1)

end S7.System
