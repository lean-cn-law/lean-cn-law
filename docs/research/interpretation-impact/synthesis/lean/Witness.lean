import Fixtures
import Ground
namespace S5Checked
open S5 S5Panel S5Source

-- A common upstream dependency defeats an apparent majority.
-- The triangle has intersecting pairs but no single common root.
theorem distinct :
    pQ_copies.status = .mixed ∧ pQ_single_hub.status = .mixed ∧
    pQ_two_sources.status = .holds ∧ pQ_triangle.status = .holds ∧
    pQ_triangle_out.status = .mixed ∧ pQ_triangle2.status = .mixed := by
  decide

theorem equalVote :
    pQ_triangle.menu.length = pQ_single_hub.menu.length ∧
    pQ_triangle.status ≠ pQ_single_hub.status := by decide

theorem cherry :
    pQ_conflict.status = .conflict ∧ pQ_conflict.support.isNone = true ∧
    pQ_conflict.b.which (pQ_conflict.menu.take 2) pQ_conflict.bad.contains = .holds := by
  decide

theorem vacuity :
    pQ_vacuous.status = .holds ∧ pQ_vacuous.b.present pQ_vacuous.menu
      pQ_vacuous.trigger.contains = false ∧ pQ_vacuous.b.live pQ_vacuous.menu ≠ [] := by
  decide

theorem gradeFork :
    pGZ_one.b.live pGZ_one.menu = pGZ_all.b.live pGZ_all.menu ∧
    pGZ_one.status = .holds ∧ pGZ_all.status = .mixed := by decide

theorem witness :
    pQ_split_failure.status = .holds ∧
    (pQ_split_failure.b.which (pQ_split_failure.menu.take 1)
      pQ_split_failure.bad.contains = .mixed) ∧
    (pQ_split_failure.b.which (pQ_split_failure.menu.drop 1)
      pQ_split_failure.bad.contains = .mixed) := by decide

def fee (s : Option (List Item)) := s.map (Pool52.total Item.price)

theorem gap :
    fee pQ_narrow.support = some 2 ∧ fee pQ_narrow.exactPlan = some 5 := by decide

theorem strict {x y : List Item} (l : pQ_narrow.support = some x)
    (u : pQ_narrow.exactPlan = some y) :
    Pool52.total Item.price x < Pool52.total Item.price y ∧
    ¬pQ_narrow.b.faithful pQ_narrow.menu x := by
  have g := gap
  simp only [fee,l,u,Option.map_some,Option.some.injEq] at g
  have a : Pool52.total Item.price x < Pool52.total Item.price y := by omega
  refine ⟨a,fun e => Nat.not_le.mpr a ?_⟩
  exact (pQ_narrow.preserve_min _ u).2.2.2 x (pQ_narrow.support_min _ l).2.1 e

def checkK (k : Nat) := ({pQ_conflict_fix with k} : Panel).status
theorem windowChanges :
    checkK 0 = .conflict ∧ checkK 1 = .holds ∧ checkK 2 = .mixed := by decide

-- Two competing receipts can each have an explanation. The chosen
-- fault sets need not be the same across alternative worlds.
def duo : Book Bool Bool Bool := ⟨[true,false],[true,false],(· == ·),(· == ·)⟩
theorem perRow :
    duo.which [true,false] id = .mixed ∧
    ¬∃ h : Bool, ∀ w ∈ duo.live [true,false], duo.test [true,false] w h = true := by
  constructor
  · decide
  rintro ⟨h,f⟩
  cases h
  · exact Bool.noConfusion (f true (by decide))
  · exact Bool.noConfusion (f false (by decide))

end S5Checked
