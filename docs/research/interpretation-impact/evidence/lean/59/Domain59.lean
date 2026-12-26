import Chart59
import Refine59
import Pattern59
namespace Domain59
open Surface59 Leaf59 Grammar59 Chart59 Local58 Decide58 Refine59
variable {F : Type}
structure Plan (F : Type) where
  lang : Lang
  text : Txt
  permit : Form → Bool
  bindKey : Addr → F
  extra : List F
  feasible : Env F → Bool

variable (p : Plan F)
def readings := (forest p.lang p.text).filter p.permit
def OkRead (f : Form) := Parses p.lang 0 p.text f ∧ p.permit f = true
theorem readIff (f : Form) : f ∈ readings p ↔ OkRead p f := by
  simp [readings,OkRead,forestIff]

def value (u : Env F) (f : Form) := Leaf59.eval f (u ∘ p.bindKey)
def report (u : Env F) := (readings p).map (value p u)
def covered := (classes p.lang p.text).map p.bindKey

theorem sufficient : Depends (covered p) (report p) := by
  intro u v eq
  apply Pattern59.mapIff.mpr
  intro f mf
  have parse := ((readIff p f).mp mf).1
  apply (minimum p.lang p.text _).mpr (List.Subset.refl _) f parse
  exact fun a h => eq _ (List.mem_map.mpr ⟨a,h,rfl⟩)

def legal (s : Env F × Env F) : Prop :=
  p.feasible s.1 = true ∧ p.feasible s.2 = true

variable [DecidableEq F] (catalog : List F)
def inputs := (covered p ++ p.extra ++ catalog).eraseDups
def domain := (tables (inputs p catalog)).filter p.feasible
def tests := (domain p catalog).flatMap (fun x => (domain p catalog).map fun y => (x,y))
def problem : Problem (Env F) F Bool (List Bool) :=
  ⟨catalog,tests p catalog,fun f e => e f,report p⟩
def Consistent := Depends (covered p ++ p.extra) p.feasible

theorem trials (x : Env F × Env F) :
    x ∈ (problem p catalog).trials ↔ x.1 ∈ domain p catalog ∧ x.2 ∈ domain p catalog := by
  rcases x with ⟨x,y⟩
  simp [problem,tests,List.mem_flatMap]

theorem valid : ValidTrials (problem p catalog) (legal p) := by
  intro x m
  obtain ⟨l,r⟩ := (trials p catalog x).mp m
  exact ⟨(List.mem_filter.mp l).2,(List.mem_filter.mp r).2⟩

theorem sample (fit : Consistent p) (e : Env F) (ok : p.feasible e = true) :
    ∃ g ∈ domain p catalog, SameOn catalog e g ∧ report p e = report p g := by
  obtain ⟨g,mg,h⟩ := covers (inputs p catalog) e
  have req : SameOn (covered p ++ p.extra) e g :=
    fun a m => h a (List.mem_eraseDups.mpr (List.mem_append_left _ m))
  exact ⟨g,List.mem_filter.mpr ⟨mg,(fit _ _ req).symm.trans ok⟩,
    fun a m => h a (List.mem_eraseDups.mpr (List.mem_append_right _ m)),
    sufficient p _ _ (fun a m => req a (List.mem_append_left _ m))⟩

theorem cover (fit : Consistent p) : Covers (problem p catalog) (legal p) := by
  intro z l diff
  obtain ⟨x,mx,hx,rx⟩ := sample p catalog fit _ l.1
  obtain ⟨y,my,hy,ry⟩ := sample p catalog fit _ l.2
  exact ⟨(x,y),(trials p catalog _).mpr ⟨mx,my⟩,
    fun e => diff (rx.trans (e.trans ry.symm)),fun a ma eq =>
      (hx a ma).symm.trans (eq.trans (hy a ma))⟩

theorem hasInput (fit : Consistent p) :
    domain p catalog ≠ [] ↔ ∃ e, p.feasible e = true := by
  constructor
  · intro hn
    obtain ⟨x,mx⟩ : ∃ x, x ∈ domain p catalog := by
      cases h : domain p catalog with
      | nil => contradiction
      | cons x xs => exact ⟨x,List.mem_cons_self⟩
    exact ⟨x,(List.mem_filter.mp mx).2⟩
  · rintro ⟨e,he⟩ h
    obtain ⟨g,m,_⟩ := sample p catalog fit e he
    simp [h] at m

theorem identifies (fit : Consistent p) :
    (solve (problem p catalog)).witness = none ↔
      ∀ u v, p.feasible u = true → p.feasible v = true → SameOn catalog u v →
        ∀ f, OkRead p f → value p u f = value p v f := by
  rw [success_iff_catalog _ _ (valid p catalog) (cover p catalog fit)]
  constructor
  · intro h u v hu hv eq f pf
    exact Pattern59.mapIff.mp (show report p u = report p v from h (u,v) ⟨hu,hv⟩ eq)
      f ((readIff p f).mpr pf)
  · intro h s hs eq
    exact Pattern59.mapIff.mpr (fun f m => h _ _ hs.1 hs.2 eq f ((readIff p f).mp m))

theorem available (fit : Consistent p) :
    (solve (problem p (covered p))).witness = none := by
  rw [success_iff_catalog _ _ (valid p _) (cover p _ fit)]
  exact fun _ _ h => sufficient p _ _ h
end Domain59
#print axioms Domain59.readIff
#print axioms Domain59.sufficient
#print axioms Domain59.trials
#print axioms Domain59.valid
#print axioms Domain59.sample
#print axioms Domain59.cover
#print axioms Domain59.hasInput
#print axioms Domain59.identifies
#print axioms Domain59.available
