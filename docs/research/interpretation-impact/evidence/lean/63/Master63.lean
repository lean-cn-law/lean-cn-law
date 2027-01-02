import Tight63
/-!
Main theorem. One decoder, raw observations only, uniformly over every
nonempty licence pool between fixed bounds and all admissible facts.
The reference recipe and credible external upper/lower bounds are separate
inputs. The decoded output is membership of a joint answer, not the reason.
-/
namespace Master63
open Cards63 Merits63 Boundary63 Pool63 Plan63 Circuit63 Source63 Tokens63
open Concrete63 Basis63
variable {s l : Bool} {M : Scheme → Prop} {t : List Fact} {src : Corpus Doc}

abbrev Readout := List Bool → Pair → Bool
def Correct (s l : Bool) (M : Scheme → Prop) (t : List Fact) (d : Readout) :=
  sub M l ∧
  ∀ x, D s x → ∀ S : Pool (Menu l), Stop63.contains M S →
    ∀ z, d (observe t x) z = true ↔ out (joint x) S z
def permit (s l : Bool) (M : Scheme → Prop) (t : List Fact) :=
  sub M l ∧ Spectrum63.catalogue s l ⊆ t ∧ Basis63.keep l M

def whole (l) : Pool (Menu l) :=
  ⟨Menu l,live l,fun _ e => e⟩

theorem raw {d} (h : Correct s l M t d) : Spectrum63.catalogue s l ⊆ t := by
  apply (Spectrum63.tight s l t).1.mp
  intro x y a b e
  have eq : observe t x = observe t y :=
    (Dual63.same (o:=fun a : Facts => a) (s:=t) (x:=x) (y:=y)).mpr e
  funext z
  apply Bool.eq_iff_iff.mpr
  change feasible x l z = true ↔ feasible y l z = true
  have ix : d (observe t x) z = true ↔ May x (Menu l) z := h.2 x a (whole l) h.1 z
  have iy : d (observe t y) z = true ↔ May y (Menu l) z := h.2 y b (whole l) h.1 z
  rw [envelope a.1,envelope b.1,← ix,← iy,eq]

theorem stable {d} (h : Correct s l M t d) {x} (a : D s x) :
    Stop63.Done M (Menu l) (joint x) := by
  refine ⟨⟨whole l,h.1⟩,fun z => d (observe t x) z = true,?_⟩
  exact fun S v => funext fun z => propext (h.2 x a S v z).symm

theorem diverse {x} (n : kind x false = false) (p : kind x true = true) :
    ¬ Permissions63.constant (Menu l) (joint x) := by
  intro h
  have eq : kind x false = kind x true := congrArg Prod.fst (h _ (base l false) _ (base l true))
  rw [n,p] at eq
  contradiction

theorem need {d} (h : Correct s l M t d) : Basis63.keep l M := by
  have e (x) (a : D s x) (q : kind x false = false) (r : kind x true = true) :
      full x l M :=
    ((Stop63.stop.mp (stable h a)).2.resolve_left (diverse q r))
  apply (tests h.1).mp
  obtain ⟨a,b⟩ := tests_in_domain s
  exact ⟨e _ a (by decide) (by decide),fun _ => e _ b (by decide) (by decide)⟩

theorem release (p : pinnedSites src l) (h : permit s l M t) :
    Correct s l M t (decoder src l t) := by
  obtain ⟨b,k,e⟩ := h
  refine ⟨b,?_⟩
  intro x a S w z
  rw [reconstruct p k a]
  constructor
  · intro j
    obtain ⟨r,m,q⟩ := sufficient e a.1 z j
    exact ⟨r,w r m,q⟩
  · rintro ⟨r,m,q⟩
    exact ⟨r,S.property.2 r m,q⟩

theorem main_iff :
    (∃ d, Correct s l M t d) ↔ permit s l M t :=
  ⟨fun ⟨_,h⟩ => ⟨h.1,raw h,need h⟩,fun h => ⟨_,release (present _) h⟩⟩

theorem executable (p : pinnedSites src l) :
    (∃ d, Correct s l M t d) ↔ Correct s l M t (decoder src l t) :=
  ⟨fun e => release p (main_iff.mp e),fun h => ⟨_,h⟩⟩

theorem test_iff :
    (∃ d, Correct s l M t d) ↔
      sub M l ∧ Spectrum63.catalogue s l ⊆ t ∧ full Tight63.almost l M ∧
        (l = true → full linkedRow l M) := by
  rw [main_iff]
  unfold permit
  apply and_congr_right
  intro h
  exact and_congr_right fun _ => (basis (s:=s) h).symm.trans (Tight63.nearest h)

theorem conditional {d} (h : Correct s l M t d) (x : Facts) (a : D s x)
    (Q : Pair → Prop) (covered : ∀ z, Q z → May x (Menu l) z)
    (witnessed : ∀ z, May x M z → Q z) :
    ∀ z, d (observe t x) z = true ↔ Q z := by
  intro z
  have k : d (observe t x) z = true ↔ May x (Menu l) z := h.2 x a (whole l) h.1 z
  exact k.trans ⟨fun p => witnessed z (sufficient (need h) a.1 z p), covered z⟩

/-- Neither a one-sided external upper bound nor all goal marginals may be
silently promoted to actual output equality. -/
theorem one_way :
    (∀ y, May hidden diagonal y → May hidden (Menu false) y) ∧
    ¬(∀ y, May hidden (Menu false) y → May hidden diagonal y) := by
  refine ⟨?_,fun h => missed_middle.2.2.2.2 (h _ missed_middle.2.2.2.1)⟩
  rintro z ⟨r,m,q⟩
  refine ⟨r,?_,q⟩
  rcases m with rfl|rfl <;> simp [Menu]
end Master63
