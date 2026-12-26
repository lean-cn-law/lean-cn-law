import Recall637
import Cuts63
import Connective7

namespace Joint637

section Observation
variable {W H I B : Type} (xs : List W) (out : W → H → Prop) (ask : W → I → B)
theorem namedRoster (s : List I) :
    S4Menu.batch ask out xs s ↔
      (distinction (fun x => x ∈ xs) out (fun _ => ()) ask).covers (fun q => q ∈ s) := by
  rw [S4Menu.wholeSets]
  constructor
  · intro h p e
    exact h _ _ e.1 e.2.1 e.2.2.1
  · intro h x y a b d
    exact h (x,y) ⟨a,b,d,rfl⟩
end Observation

section Tests
variable {W I Y : Type} (m : W → Prop) (f : I → W → Y)
open Cuts63

/-- Each world for this screen is one fixed subfamily for the whole suite.
    The witness may vary with the answer; the subfamily cannot vary with the test. -/
def suite : Screen (Pool63.Pool m) I :=
  ⟨fun _ => True, fun s => ∀ x, pass s f x, fun s => pass s f⟩

theorem suiteDetect (s : Pick I) :
    detects m f s ↔ (suite m f).counter.covers s := by
  have pos : (suite m f).harmless s := fun _ _ g i _ => g i
  constructor
  · intro h
    exact ((Screen.transpose _ _).mp
      (show (suite m f).exactOn s from fun a _ => ⟨h a,pos a trivial⟩)).2
  · intro c a
    exact (((suite m f).transpose s).mpr ⟨pos,c⟩ a trivial).mp

theorem suiteBasis (s : Pick I) :
    basis m f s ↔ (suite m f).counter.covers s :=
  criterion.symm.trans (suiteDetect m f s)

theorem suiteReadout (s : Pick I) :
    (suite m f).counter.covers s ↔ ∀ t : Pool63.Pool m, (∀ i, s i → pass t f i) →
    ∀ x b, occupied (cell m f x b) ↔ Pool63.out (f x) t b := by
  rw [←suiteDetect]
  exact ⟨fun h a v x => (image a x).mp (h a v x),
    fun h a v x => (image a x).mpr (h a v x)⟩
end Tests

section Review
variable {E I : Type} (a b : S7.System E) (allowed : Pick E → Prop) (row : I → Pick E)

/-- A recheck catalogue may contain aliases; the admission predicate
    can constrain the supported combinations of evidence. -/
def retry : Screen (Pick E) I :=
  ⟨fun p => allowed p ∧ a.safe p,b.safe,fun p i => S7.System.hit p (row i)⟩

theorem retryExact (ok : ∀ i, b.row (row i)) (s : Pick I) :
    (retry a b allowed row).exactOn s ↔ (retry a b allowed row).counter.covers s := by
  rw [Screen.transpose]
  exact and_iff_right (fun _ _ g i _ => g _ (ok i))

theorem retryReduced (s : Pick I) (old : a.wellBased b) :
    (retry a b allowed row).exactOn s ↔
    ∀ p, allowed p → a.safe p → ((∀ i, s i → S7.System.hit p (row i)) ↔ (a.basis b).safe p) := by
  have sub (p : Pick E) (passed : a.safe p) : b.safe p ↔ (a.basis b).safe p :=
    ⟨fun yes q h => yes q h.1.1,(a.basisLeast b old).1 p passed⟩
  exact ⟨fun h p m g => (h p ⟨m,g⟩).trans (sub p g),
    fun h p d => (h p d.1 d.2).trans (sub p d.2).symm⟩

theorem finiteAPI (a b : S7.Finite.Bank) (allowed : S7.Finite.Row → Prop) (s : Pick I)
    (probe : I → S7.Finite.Row) (ok : ∀ i, probe i ∈ b) :
    (Screen.counter (X := S7.Finite.Row) (I := I)
      ⟨fun p => allowed p ∧ S7.Finite.check a p = true,
        fun p => S7.Finite.check (S7.Finite.reduce a b) p = true,
        fun p i => S7.Finite.marked p (probe i) = true⟩).covers s ↔
      ∀ p, allowed p → S7.Finite.check a p = true →
        ((∀ i, s i → S7.Finite.marked p (probe i) = true) ↔ S7.Finite.check b p = true) := by
  let gate : Screen S7.Finite.Row I :=
    ⟨fun p => allowed p ∧ S7.Finite.check a p = true,
      fun p => S7.Finite.check (S7.Finite.reduce a b) p = true,
      fun p i => S7.Finite.marked p (probe i) = true⟩
  have d (p : S7.Finite.Row) (h : S7.Finite.check a p = true) :
      S7.Finite.check b p = true ↔ gate.target p := by
    change S7.Finite.check b p = true ↔ S7.Finite.check (S7.Finite.reduce a b) p = true
    rw [S7.Finite.dynamic a b p h]
  have pos : gate.harmless s := by
    intro p h t i _
    have good := (S7.Finite.checked b p).mp ((d p h.2).mpr t)
    exact (S7.Finite.found p _).mpr (good _ ⟨probe i,ok i,rfl⟩)
  constructor
  · intro c p u v
    exact ((gate.transpose s).mpr ⟨pos,c⟩ p ⟨u,v⟩).trans (d p v).symm
  · intro t
    exact ((gate.transpose s).mp fun p h => (t p h.1 h.2).trans (d p h.2)).2

end Review
end Joint637
