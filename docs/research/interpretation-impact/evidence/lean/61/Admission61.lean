import Guard61
/-! Raw licences are external. Being recognized is not being authorised.
Require exact input identity plus a proof that a certified block yields the external target. -/
namespace Admission61
open Guard61 Grammar61 Fields61 Compile61

structure Source where
  authority : String
  edition : String
  raw : String
  links : List String
  question : String
  deriving DecidableEq

variable {W Y : Type}
def lookup (admitted : List Source) (p : Source → W → Y) (s : Source) (w : W) :=
  if s ∈ admitted then some (p s w) else none

theorem admissible {approved : List Source} {p ref : Source → W → Y}
    {domain : Source → W → Prop}
    (audit : ∀ s ∈ approved, ∀ w, domain s w → p s w = ref s w)
    (s : Source) (w : W) (d : domain s w) (y : Y) :
    lookup approved p s w = some y → y = ref s w := by
  intro used
  by_cases a : s ∈ approved
  · have eq : p s w = y := by simpa [lookup,a] using used
    exact eq.symm.trans (audit s a w d)
  · simp [lookup,a] at used

theorem unseen (p : Source → W → Y) (old current : Source) (w : W)
    (newText : old.raw ≠ current.raw ∨ old.edition ≠ current.edition ∨ old.links ≠ current.links ∨
      old.authority ≠ current.authority ∨ old.question ≠ current.question) :
    lookup [old] p current w = none := by
  have ne : current ≠ old := by
    rintro rfl
    simp at newText
  simp [lookup,ne]

/-- Two synthetic sentences differing at a single character, never called a quotation. -/
def synthetic (c : Char) := "并".toList ++ [c] ++ "保留".toList
def simplified (c : Char) := if c = '须' ∨ c = '勿' then '□' else c
def obs (c : Char) := (synthetic c).map simplified

theorem lost :
    obs '须' = obs '勿' ∧
    ¬ ∃ decode : List Char → Bool, decode (obs '须') = true ∧ decode (obs '勿') = false := by
  have h : obs '须' = obs '勿' := by decide
  refine ⟨h,?_⟩
  rintro ⟨decode,p,n⟩
  rw [h,n] at p
  contradiction

theorem skipped :
    "并保留".toList ≠ "并不保留".toList ∧
    accepts ["并".toList,"保留".toList] "并保留".toList = true ∧
    accepts ["并".toList,"保留".toList] "并不保留".toList = true := by decide

/-- Admissible readings must be nonempty to claim a substantive robust result. -/
def robustOn {I : Type} (allowed : I → Prop) (q : I → Prop) :=
  (∃ i, allowed i) ∧ ∀ i, allowed i → q i

theorem empty {I : Type} (q : I → Prop) : ¬ robustOn (fun _ => False) q :=
  fun h => h.1.elim (fun _ x => x)

def constantMap (i _x : Bool) := i
def alternating (i x : Bool) := i != x
theorem marginals :
    (∀ x y, (∃ i, constantMap i x = y) ∧ (∃ j, alternating j x = y)) ∧
    (∀ i, constantMap i false = constantMap i true) ∧
    (∀ j, alternating j false ≠ alternating j true) := by
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro x y
    refine ⟨⟨y,rfl⟩,y != x,?_⟩
    cases x <;> cases y <;> decide
  · intro j; cases j <;> decide
end Admission61
