import Compile61

/-! Synthesis returns a list read out of raw site annotations. Its sufficiency is not
postulated. A change that the *smaller* schema cannot notice is witnessed
by a failed literal on each live support. -/
namespace Fields61
open Derive61 Compile61 Kernel61
variable {A G I : Type}

def fields (b : Book A G) : List A := b.flatMap (fun p => p.2.tests.map Prod.fst)
def generate (src : List (Block I)) (lex : Lex I A G) :=
  fields (compile (masked src) lex)

theorem member {a : A} {b : Book A G} :
    a ∈ fields b ↔ ∃ g r v, law b g r ∧ (a,v) ∈ r.tests := by
  constructor
  · intro h
    obtain ⟨⟨g,r⟩,m,t⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,v⟩,n,e⟩ := List.mem_map.mp t
    change u = a at e
    subst u
    exact ⟨g,r,v,m,n⟩
  · rintro ⟨g,r,v,m,n⟩
    exact List.mem_flatMap.mpr ⟨(g,r),m,List.mem_map.mpr ⟨(a,v),n,rfl⟩⟩

theorem at_source {src : List (Block I)} {lex : Lex I A G} {a : A} :
    a ∈ generate src lex ↔ ∃ g r v, legal src lex g r ∧ (a,v) ∈ r.tests := by
  unfold generate
  rw [member,compile_exact]

theorem path_field {src : List (Block I)} {lex : Lex I A G}
    {g : G} {t : Tree (legal src lex) g} {l p}
    (loc : Path l t p) : l.1 ∈ generate src lex := by
  induction loc with
  | @here g r h k m => exact at_source.mpr ⟨g,r,l.2,h,m⟩
  | down _ _ ih => exact ih

variable [DecidableEq G]
theorem complete {src : List (Block I)} {lex : Lex I A G} {v w : A → Bool}
    (same : ∀ a ∈ generate src lex, v a = w a) :
    engine src lex v = engine src lex w := by
  funext g
  apply Bool.eq_iff_iff.mpr
  rw [source_to_output, source_to_output]
  constructor
  · intro d
    obtain ⟨t,ok⟩ := extract d
    exact replay t ok fun _ _ h => same _ (path_field h)
  · intro d
    obtain ⟨t,ok⟩ := extract d
    exact replay t ok fun _ _ h => (same _ (path_field h)).symm

/-- Semantic authority and completeness of the translation are visible hypotheses. -/
theorem conditional {W : Type} (src : List (Block I)) (lex : Lex I A G)
    (facts : W → A → Bool) (domain : W → Prop) (ref : W → G → Prop)
    (bridge : ∀ x, domain x → ∀ g, Derives (legal src lex) (facts x) g ↔ ref x g)
    {x y : W} (hx : domain x) (hy : domain y)
    (same : ∀ a ∈ generate src lex, facts x a = facts y a) : ref x = ref y := by
  classical
  funext g
  apply propext
  rw [← bridge x hx g, ← bridge y hy g, ← source_to_output, ← source_to_output,
    complete same]

theorem diagnosis (src : List (Block I)) (lex : Lex I A G)
    {v w : A → Bool} (k : A → Prop) (same : ∀ a, k a → v a = w a)
    (g : G) (yes : engine src lex v g = true) (no : engine src lex w g = false) :
    (∃ t : Tree (legal src lex) g, Fits v t) ∧
    ∀ t : Tree (legal src lex) g, Fits v t →
      ∃ l p, Path l t p ∧ l.1 ∈ generate src lex ∧ ¬k l.1 ∧ v l.1 = l.2 ∧ w l.1 ≠ l.2 := by
  obtain ⟨ex,h⟩ := omitted src lex g k same yes no
  refine ⟨ex, fun t m => ?_⟩
  obtain ⟨l,p,e,r⟩ := h t m
  exact ⟨l,p,e,path_field e,r⟩
end Fields61
