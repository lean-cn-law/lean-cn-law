import Parentage
import BenchS5
import ReviewS5
import CaseTrace
import CnLaw.Semantics.Economic.GovernmentProcurement.MethodGroundsEvidence
import CnLaw.Semantics.Economic.GovernmentProcurement.MethodAgreement
/- Material existence, the attributed statement, and event truth are
   different predicates. These are adapters, not findings about an award. -/
namespace S6.Bridge
open CnLaw.Organization
open CnLaw.Semantics.Economic.GovernmentProcurement
open MethodGrounds MethodGroundsEvidence RuleGauge.Route
open File

structure Triple where
  unique : FactStatus
  urgent : FactStatus
  blocked : FactStatus

def Triple.denied (t : Triple) :=
  t.unique = .negated ∧ (t.urgent = .negated ∨ t.blocked = .negated)
def Triple.eval (t : Triple) (extra : FactStatus) :=
  soleSource.expected t.unique t.urgent t.blocked extra
def values : List FactStatus := [.negated,.undetermined,.established]
def grid : List Triple := values.flatMap fun i => values.flatMap fun j =>
  values.map fun m => ⟨i,j,m⟩
def count (v : FactStatus) :=
  (grid.filter fun t => decide (t.eval .negated = v)).length

theorem cube (t : Triple) : t ∈ grid := by
  obtain ⟨x,y,z⟩ := t
  exact List.mem_flatMap.mpr ⟨x,by cases x <;> decide,
    List.mem_flatMap.mpr ⟨y,by cases y <;> decide,List.mem_map.mpr ⟨z,by cases z <;> decide,rfl⟩⟩⟩
theorem counts : grid.length = 27 ∧ count .negated = 5 ∧
    count .undetermined = 11 ∧ count .established = 11 := by decide

theorem after (t : Triple) (c m v : FactStatus) (o p n : Nat)
    (over : o < 10 * (p+n)) :
    t.eval (addition.expected c m v o p n) = .negated ↔ t.denied :=
  after_excess _ _ _ _ _ _ _ _ _ over

-- For a fixed unit and aggregate only. Missing evidence on one path
-- can remain relevant, or be masked by a sufficient alternative.
theorem edge (p n : Nat) (m : FactStatus) :
    let a := addition.expected .established m .undetermined (10*(p+n)) p
    soleSource.expected .negated .negated .negated (a n) = .undetermined ∧
    soleSource.expected .negated .negated .negated (a (n+1)) = .negated ∧
    ∀ x y, soleSource.expected .established x y (a (n+1)) = .established := by
  dsimp only
  obtain ⟨v,h⟩ := one_fen_with_missing_evidence m p n
  rw [v,h]
  exact ⟨rfl,rfl,fun _ _ => (sole_source_iff ..).mpr (.inl rfl)⟩

theorem known (g : Grounds) (pos : 0 < g.increment)
    (over : g.original < 10 * (g.previous+g.increment)) :
    g.single = false ↔ g.uniqueSource = false ∧
      ((g.urgent && g.unforeseeable) = false ∨ g.othersUnavailable = false) := by
  have v := RuleGauge.MethodAgreement.sole_source_agrees g
  rw [ite_eq_left pos] at v
  have m : ∀ t, FactStatus.ofBool t = .negated ↔ t = false := by
    intro t; cases t <;> decide
  rw [← m g.single, ← v, after_excess _ _ _ _ _ _ _ _ _ over]
  simp only [m]

theorem zeroGuard (o p : Nat) (h : 10 * p ≤ o) :
    addition.expected .established .negated .established o p 0 = .established ∧
    topUp o p 0 true false true = false :=
  RuleGauge.MethodAgreement.zero_increment o p h

theorem sparse (c t n : Nat) (h : n < 3)
    (venue media archive host invited present inspected read : Bool) :
    RuleGauge.Tender.opening c t n venue media archive host invited present inspected read =
      false := by
  simp [RuleGauge.Tender.opening,show ¬ n ≥ 3 by omega]

-- Same recorded one submission, no urgent path, no new incremental
-- purchase. Unobserved uniqueness still separates the two answers.
def input (x : Bool) : Grounds :=
  { (default : Grounds) with
    irreplaceableTechnology := true
    onlyOne := x
    urgent := false
    increment := 0 }

theorem oneBidIsNotUnique :
    (∀ x, (input x).single = x) ∧
    soleSource.expected .undetermined .negated .undetermined .negated = .undetermined ∧
    RuleGauge.Tender.opening 7 7 1 true true true true true false true true = false := by
  exact ⟨by intro x; cases x <;> decide,rfl,sparse _ _ _ (by decide) ..⟩

-- The two statements about the bodies can coexist precisely when
-- the body/action/time keys differ in this sparse event language.
def compatible {K : Type} (x y : K) :=
  ∃ (formed issued : K → Prop), (∀ k, issued k → formed k) ∧ issued x ∧ ¬formed y
theorem keys {K : Type} (x y : K) : compatible x y ↔ x ≠ y := by
  constructor
  · rintro ⟨_,_,p,i,j⟩ rfl
    exact j (p _ i)
  · intro neq
    exact ⟨(x = ·),(x = ·),fun _ h => h,rfl,neq⟩

variable {E I J N : Type} (b : File I) (dep : E → I → Prop) (s : E → Prop)
  (k : Nat) (src : Trail N E J)
theorem verifyMethod (d : Triple → Prop) (a : E → Triple → Prop)
    (v : b.OK) (h : src.Warrant b dep s)
    (live : ((outside src.lost k).observe d a).Live s)
    (pass : ∀ t, b.Possible k dep d a s t → t.denied)
    (c m z : FactStatus) (o p n : Nat) (over : o < 10 * (p+n)) :
    ((outside src.lost k).observe d a).Release s (fun t =>
      t.eval (addition.expected c m z o p n) = .negated) := by
  refine ⟨live,?_⟩
  intro t w
  exact (after _ _ _ _ _ _ _ over).mpr
    (pass t (b.transport dep s src.lost v ((src.parents ..).mp h) k d a _ w))

open S4Front
theorem verifyShortcut (d : W → Prop) (a : E → W → Prop)
    (v : b.OK) (h : src.Warrant b dep s)
    (live : ((outside src.lost k).observe d a).Live s)
    (pass : ∀ w, b.Possible k dep d a s w → S5Procure.bad w ≠ true) :
    ((outside src.lost k).observe d a).Release s
      (fun w => shortcut w = S3Port.run S4Four.port (valid w)) := by
  refine ⟨live,?_⟩
  intro w q
  exact (S5Procure.upstream w).mp
    (pass w (b.transport dep s src.lost v ((src.parents ..).mp h) k d a _ q))

-- New rows are the exact incremental obligation. No reuse of an old
-- signature or of an old reason is implied.
theorem revisit {X H L : Type} (before : S5.Book X E H) (now : S5.Book X E L)
    (old cur : List E) (p : X → Prop)
    (h : before.model.Entails (S5.chosen old) p) :
    now.model.Release (S5.chosen cur) p ↔ now.live cur ≠ [] ∧
      ∀ x, x ∈ now.live cur ∧ x ∉ before.live old → p x :=
  S5Review.residual before now old cur p h
end S6.Bridge
