import Release59
namespace Bands59
open Surface59 Grammar59 Chart59 Leaf59 Local58
def Weaker (a b : Lang) :=
  (∀ t, a.atomOk t = true → b.atomOk t = true) ∧ a.signs ⊆ b.signs
variable {lo hi : Lang} {t : Txt}

theorem extend (ext : Weaker lo hi) {i : Nat} {f : Form} (p : Parses lo i t f) :
    Parses hi i t f := by
  induction p with
  | one i t hn ha => exact .one i t hn (ext.1 _ ha)
  | two i l s r o p q mo ne _ _ h j => exact .two i l s r o p q (ext.2 mo) ne h j

theorem monotone (ext : Weaker lo hi) (t : Txt) :
    classes lo t ⊆ classes hi t := by
  intro a m
  obtain ⟨f,p,l⟩ := (exactChart lo t _).mp m
  exact (exactChart hi t _).mpr ⟨f,extend ext p,l⟩

def Safe (family : Form → Prop) (keep : List Addr) :=
  ∀ f, family f → Depends keep (Leaf59.eval f)
def Bracket (lo hi : Lang) (t : Txt) (family : Form → Prop) :=
  (∀ f, Parses lo 0 t f → family f) ∧ (∀ f, family f → Parses hi 0 t f)
theorem sandwich {family : Form → Prop} (within : Bracket lo hi t family) (keep : List Addr) :
    (Safe family keep → classes lo t ⊆ keep) ∧
    (classes hi t ⊆ keep → Safe family keep) := by
  exact ⟨fun h => (minimum lo t keep).mp (fun f m => h f (within.1 f m)),
    fun h f m => (minimum hi t keep).mpr h f (within.2 f m)⟩

theorem sharp (ext : Weaker lo hi) (t : Txt) :
    (∀ family : Form → Prop, Bracket lo hi t family →
      ∀ keep : List Addr, Safe family keep ↔ classes lo t ⊆ keep) ↔
      classes hi t ⊆ classes lo t := by
  constructor
  · intro h
    apply (minimum hi t _).mp
    exact (h (Parses hi 0 t) ⟨fun _ m => extend ext m,fun _ m => m⟩ _).mpr (List.Subset.refl _)
  · intro sub a ha keep
    have d := sandwich ha keep
    exact ⟨d.1,fun incl => d.2 (fun _ m => incl (sub m))⟩

-- With identical address sets and even a single tokenization, the result itself can be ambiguous.
def exprLeft : Form := .fork .conj (.atom (0,1)) (.atom (2,1))
def exprRight : Form := .fork .disj (.atom (0,1)) (.atom (2,1))
def amb : Lang := ⟨fun x => x == ['甲'] || x == ['乙'],[(['及'],.conj),(['及'],.disj)]⟩
theorem ambiguity :
    Parses amb 0 ['甲','及','乙'] exprLeft ∧ Parses amb 0 ['甲','及','乙'] exprRight ∧
    leaves exprLeft = leaves exprRight ∧
    ∃ e : Env Addr, Leaf59.eval exprLeft e ≠ Leaf59.eval exprRight e := by
  have a : Parses amb 0 ['甲'] (.atom (0,1)) := .one _ _ (by decide) (by decide)
  have b : Parses amb 2 ['乙'] (.atom (2,1)) := .one _ _ (by decide) (by decide)
  exact ⟨.two 0 ['甲'] ['及'] ['乙'] .conj _ _ (by decide) (by decide) a b,
    .two 0 ['甲'] ['及'] ['乙'] .disj _ _ (by decide) (by decide) a b,rfl,
    fun z => z.1 == 0,by decide⟩
end Bands59
#print axioms Bands59.extend
#print axioms Bands59.monotone
#print axioms Bands59.sandwich
#print axioms Bands59.sharp
#print axioms Bands59.ambiguity
