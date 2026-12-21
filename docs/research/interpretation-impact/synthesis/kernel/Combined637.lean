import Bindings637

namespace Joint637

/- The common index I means one *identified* operation. A source comparison,
   an input challenge and a review row need not be the same object. The three
   supplied maps are part of the evidence of a concrete instantiation. -/
section Combined
variable {W H V I B T Y E : Type} (D : W → Prop) (ans : W → H → Prop)
  (view : W → V) (ask : W → I → B) (pool : T → Prop) (action : I → T → Y)
  (a b : S7.System E) (allowed : Pick E → Prop) (row : I → Pick E)

def combined := (distinction D ans view ask).joint
    ((suite pool action).counter.joint (retry a b allowed row).counter)

def obligations (s : Pick I) :=
  Separate47.exactAt D ans view ask s ∧
  Cuts63.basis pool action s ∧ (retry a b allowed row).exactOn s

theorem combined_iff (ok : ∀ i, b.row (row i)) (s : Pick I) :
    obligations D ans view ask pool action a b allowed row s ↔
      (combined D ans view ask pool action a b allowed row).covers s := by
  rw [obligations,combined,Need.joint_iff,Need.joint_iff,
      historical,suiteBasis,retryExact a b allowed row ok]

/-- Cheapest simultaneous plan. Every cheaper admissible competitor must miss
    a pair, a fixed subfamily, or a registered old pass accepted in error. -/
theorem joint_minimum (ok : ∀ i, b.row (row i)) (menu : Pick I → Prop)
    (fee : Pick I → Nat) (s : Pick I) :
    let works := obligations D ans view ask pool action a b allowed row
    let needs := combined D ans view ask pool action a b allowed row
    (menu s ∧ works s ∧ ∀ t, menu t → works t → fee s ≤ fee t) ↔
    menu s ∧ works s ∧ ∀ t, menu t → fee t < fee s → ∃ x, needs.missed t x := by
  dsimp only
  have link := combined_iff D ans view ask pool action a b allowed row ok
  simp only [link]
  exact Need.optimal_iff _ _ _ _

/-- A common admissible domain is checked separately from the implication test. -/
def live := (∃ x, D x) ∧ (∃ w, pool w) ∧ ∃ p, allowed p ∧ a.safe p

theorem enabled (s : Pick I) :
    (live D pool a allowed ∧ obligations D ans view ask pool action a b allowed row s) ↔
     (∃ x, D x) ∧ Separate47.exactAt D ans view ask s ∧
     (suite pool action).ready s ∧ (retry a b allowed row).ready s := by
  have good : (suite pool action).harmless s := fun _ _ h i _ => h i
  have alive : (∃ w, pool w) ↔ ∃ z, (suite pool action).D z := by
    constructor
    · exact fun h => ⟨⟨pool,h,fun _ e => e⟩,trivial⟩
    · rintro ⟨z,_⟩
      obtain ⟨w,q⟩ := z.property.1
      exact ⟨w,z.property.2 w q⟩
  constructor
  · rintro ⟨⟨d,h,p⟩,q,t,r⟩
    exact ⟨d,q,⟨alive.mp h,((suite pool action).transpose s).mpr
      ⟨good,(suiteBasis _ _ _).mp t⟩⟩,p,r⟩
  · rintro ⟨d,q,⟨h,t⟩,p,r⟩
    exact ⟨⟨d,alive.mpr h,p⟩,q,(suiteBasis _ _ _).mpr
      (((suite pool action).transpose s).mp t).2,r⟩
end Combined

section Delivery
variable {V E I N J : Type} (a : S7.System E) (b : S7.Register N E J)
  (bad : V → Prop) (k : Nat) (d : V → Prop) (r : E → V → Prop)
  (allowed : Pick E → Prop) (row : I → Pick E) (s : Pick I)

/-- No finite evidence roster or old legal endorsement is needed.
    New intake availability and its positive anchor are still mandatory.
    Only the selected probes have to be harmless. -/
theorem receipt {p : Pick E} (all : Pick E)
    (previous : a.safe p) (admitted : allowed p)
    (harmless : (retry a (b.test bad k d r) allowed row).harmless s)
    (certificate : (retry a (b.test bad k d r) allowed row).counter.covers s) :
    b.support bad k d r all p ↔
      (∀ e, p e → all e) ∧ (∃ v, b.lo all k d r v) ∧
      ∀ i, s i → S7.System.hit p (row i) := by
  have full := ((retry a (b.test bad k d r) allowed row).transpose s).mpr
    ⟨harmless,certificate⟩ p ⟨admitted,previous⟩
  exact and_congr_right fun _ => and_congr_right fun _ => full.symm

end Delivery
end Joint637
