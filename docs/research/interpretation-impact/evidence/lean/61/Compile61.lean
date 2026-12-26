import Frames61
import Kernel61

/-! Source site extraction is separate from semantic permission. The latter must be checked
against the source, including co-reference, exceptions and governing subject. -/
namespace Compile61
open Surface59 Frames61 Derive61 Kernel61
variable {A G I : Type}

structure Block (I : Type) where
  id : I
  body : Txt

abbrev Site := Mark × Nat × Nat
abbrev Lex (I A G : Type) := I → Site → Book A G

/-- External annotation at a precise site. An undecoded occurrence contributes no rule. -/
def compile (src : List (Block I)) (lex : Lex I A G) : Book A G :=
  src.flatMap fun q => (candidates styles q.body).flatMap (lex q.id)

/-- Specifications use raw string decompositions, not the implementation's candidate list. -/
def legal (src : List (Block I)) (lex : Lex I A G) : Norm A G := fun g r =>
  ∃ q ∈ src, ∃ h : Head, h.mark ∈ styles ∧ h.mark.lead ≠ [] ∧ h.mark.mode ≠ [] ∧
    render h = q.body ∧ (g,r) ∈ lex q.id (h.mark,offsets h)

def masked (src : List (Block I)) : List (Block I) :=
  src.map (fun q => ⟨q.id,q.body.map (redact styles)⟩)

theorem compile_exact (src : List (Block I)) (lex : Lex I A G) :
    law (compile (masked src) lex) = legal src lex := by
  funext g r
  apply propext
  constructor
  · intro x
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp x
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hb
    obtain ⟨t,mt,lt⟩ := List.mem_flatMap.mp h
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp ((site_audit q.body t).mp mt)
    obtain ⟨a,b,c,d⟩ := exact_frame.mp mu
    exact ⟨q,m,u,a,b,c,d,lt⟩
  · rintro ⟨q,m,h,a,b,c,d,l⟩
    refine List.mem_flatMap.mpr ⟨⟨q.id,q.body.map (redact styles)⟩,List.mem_map.mpr ⟨q,m,rfl⟩,?_⟩
    exact List.mem_flatMap.mpr ⟨_,(site_audit q.body _).mpr
      (List.mem_map.mpr ⟨h,exact_frame.mpr ⟨a,b,c,d⟩,rfl⟩),l⟩

variable [DecidableEq G]
def engine (src : List (Block I)) (lex : Lex I A G) :=
  answer (compile (masked src) lex)

theorem source_to_output (src : List (Block I)) (lex : Lex I A G) (v : A → Bool) (g : G) :
    engine src lex v g = true ↔ Derives (legal src lex) v g := by
  unfold engine
  rw [exact_result,compile_exact]

theorem path_exact (src : List (Block I)) (lex : Lex I A G) (v : A → Bool) (g : G) :
    engine src lex v g = true ↔ ∃ t : Tree (legal src lex) g, Fits v t :=
  (source_to_output _ _ _ _).trans characterize

theorem omitted (src : List (Block I)) (lex : Lex I A G) {v w : A → Bool}
    (g : G) (keep : A → Prop) (agree : ∀ a, keep a → v a = w a)
    (yes : engine src lex v g = true) (no : engine src lex w g = false) :
    (∃ t : Tree (legal src lex) g, Fits v t) ∧
    ∀ t : Tree (legal src lex) g, Fits v t →
      ∃ l p, Path l t p ∧ ¬keep l.1 ∧ v l.1 = l.2 ∧ w l.1 ≠ l.2 := by
  refine ⟨(path_exact _ _ _ _).mp yes,fun t z => missing t z ?_ _ agree⟩
  intro d
  exact Bool.false_ne_true (no.symm.trans ((source_to_output _ _ _ _).mpr d))

/-- Absence in the parser does not become an external negative label.
A set of possible readings can be bounded independently, without a unique true outcome. -/
theorem sandwich {W Y : Type} (P : W → Prop) (lo ref hi : W → Y → Prop)
    (under : ∀ w y, P w → lo w y → ref w y)
    (over : ∀ w y, P w → ref w y → hi w y) {x z : W} {y : Y}
    (a : P x) (b : P z) (u : lo x y) (v : ¬ hi z y) :
    ref x ≠ ref z := by
  intro same
  apply v
  apply over z y b
  rw [← same]
  exact under x y a u

end Compile61
