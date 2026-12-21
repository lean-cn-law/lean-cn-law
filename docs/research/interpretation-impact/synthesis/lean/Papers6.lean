import Scope6
import Rupture
import Rows6
import Extra6
import Invoice6
import Authority
/- The tests are conditional readings of public material, not findings
   on the merits of any decision. The model input is re-generated
   and checked separately. No PDF text is used as a logical premise. -/
namespace S6.Papers
open Engine Engine.Rows S5 S5Panel
def may (x : Card) (w : String) := survived x x.p.menu w
def testLive (x : Card) := (book x).live x.p.menu
theorem liftRow (x : Card) (ok : x.spec.sane = true) (w : String) :
    may x w ↔ w ∈ testLive x := (correct x _ ok (fun _ z => z) w).symm

theorem aligned : (∀ w, ¬may pYN_aligned0 w) ∧ may pYN_aligned1 "0" ∧ may pYN_aligned1 "1" := by
  have empty : testLive pYN_aligned0 = [] := by decide
  refine ⟨fun w => ?_,(liftRow _ (by decide) _).mpr (by decide),
    (liftRow _ (by decide) _).mpr (by decide)⟩
  rw [liftRow _ (by decide),empty]
  exact List.not_mem_nil

theorem linkage :
    pYN_naive.p.menu = pYN_shared.p.menu ∧ pYN_shared.p.menu = pYN_unverified.p.menu ∧
    ¬may pYN_naive "1" ∧ may pYN_naive "0" ∧ may pYN_shared "1" ∧ may pYN_unverified "1" := by
  refine ⟨rfl,rfl,?_,(liftRow _ (by decide) _).mpr (by decide),
    (liftRow _ (by decide) _).mpr (by decide),(liftRow _ (by decide) _).mpr (by decide)⟩
  rw [liftRow _ (by decide)]
  decide

theorem keys :
    testLive pYN_distinct_keys = ["10"] ∧ testLive pYN_one_bid = ["10","11"] ∧
    (∀ x, (Bridge.input x).single = x) := by
  exact ⟨by decide,by decide,Bridge.oneBidIsNotUnique.1⟩

theorem denials :
    testLive pFJ_lookup = ["00","01","10","11"] ∧ testLive pFJ_named_reply = ["00"] ∧
    testLive pFJ_one_letter = ["00","01","10","11"] ∧
    testLive pFJ_relay = testLive pFJ_one_letter ∧
    testLive pFJ_count_twice = ["00"] ∧ may pFJ_open "11" := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,
    (liftRow _ (by decide) _).mpr (by decide)⟩

theorem externalPair :
    testLive Extra.pdistinct_proved = ["0"] ∧
    testLive Extra.poutside_common_root = ["0","1"] ∧
    ¬ ∃ choose : (Bool → Bool → Prop) → Prop, ∀ h,
       choose (fun i j => (Break.trace h).parent (some i) (some j)) ↔
         (Break.trace h).Warrant (Break.distinct Bool) Eq (fun _ => True) :=
  ⟨by decide,by decide,Break.cannotLearn⟩

-- With two distinct channels a closure certificate must include each
-- starting point, but the unreferenced node none need not be checked.
open _root_.S6.Break
def used (n : Option Bool) := ∃ x, n = some x
theorem required_iff (n : Option Bool) : (trace false).required (fun _ => True) n ↔ used n := by
  constructor
  · rintro ⟨e,_,v⟩
    exact ⟨e,clear v⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,trivial,.start⟩
theorem pairMinimum (c : Option Bool → Prop) :
    (trace false).Robust c (distinct Bool) Eq (fun _ => True) ↔ ∀ i, c (some i) := by
  have sep : (trace false).Neighbor (distinct Bool) Eq (fun _ => True) := by
    intro x _
    refine ⟨!x,trivial,⟨some (!x),some (!x),.start,rfl⟩,?_⟩
    rintro i j rfl rfl
    exact ⟨_,_,.here _,.here _,.inl (by change x ≠ !x; cases x <;> decide)⟩
  rw [(trace false).leastFrontier c (distinct Bool) Eq _ sep]
  refine ⟨fun q i => q.2 _ ((required_iff _).mpr ⟨i,rfl⟩), fun h => ⟨licensed,?_⟩⟩
  intro n p
  obtain ⟨x,rfl⟩ := (required_iff n).mp p
  exact h x

-- Removing the separated-neighbour premise invalidates necessity.
-- One selected role can already absorb all hidden causes.
theorem noNeighbor :
    (trace false).Robust (fun _ => False) (distinct Bool) Eq (· = true) ∧
    (trace false).required (· = true) (some true) := by
  refine ⟨?_,true,rfl,.start⟩
  apply ((trace false).complete ..).mpr
  intro j
  obtain ⟨z,a,g⟩ := paid Bool true
  exact ⟨z,a,fun e m _ => g e trivial (Eq.symm m)⟩
end S6.Papers
