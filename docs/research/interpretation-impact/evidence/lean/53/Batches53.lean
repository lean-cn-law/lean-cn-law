import Spine53
namespace Batches53
open Rank53 Spine53
variable {X Y K : Type}
/-- Compare each item with the first in its externally supplied group.
The validity of that grouping is a separate, explicit requirement. -/
def star : List X → List (X × X)
  | [] => []
  | a::xs => xs.map fun b => (a,b)
def compare (g : List (List X)) := g.flatMap star
def uniform (xs : List X) (f : X → Y) := ∀ x ∈ xs, ∀ y ∈ xs, f x = f y
structure Grouped (xs : List X) (k : X → K) (g : List (List X)) : Prop where
  inside : ∀ t ∈ g, ∀ x ∈ t, x ∈ xs
  constant : ∀ t ∈ g, uniform t k
  together : ∀ x ∈ xs, ∀ y ∈ xs, k x = k y → ∃ t ∈ g, x ∈ t ∧ y ∈ t

theorem single (t : List X) (f : X → Y) : agree (star t) f ↔ uniform t f := by
  cases t with
  | nil =>
    constructor
    · intro _ _ e; cases e
    · intro _ _ e; cases e
  | cons a xs =>
    constructor
    · intro h
      have atRoot : ∀ x ∈ a::xs, f a = f x := by
        intro x mx
        rcases List.mem_cons.mp mx with rfl|e
        · rfl
        · exact h (a,x) (List.mem_map.mpr ⟨x,e,rfl⟩)
      exact fun _ mx _ my => (atRoot _ mx).symm.trans (atRoot _ my)
    · intro h p m
      obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
      exact h _ List.mem_cons_self _ (List.mem_cons_of_mem _ e)

theorem check (xs : List X) (k : X → K) (g : List (List X)) (f : X → Y)
    (plan : Grouped xs k g) : agree (compare g) f ↔ stable xs k f := by
  constructor
  · intro h x mx y my e
    obtain ⟨t,m,u,v⟩ := plan.together x mx y my e
    have same := (single t f).mp fun p a => h p (List.mem_flatMap.mpr ⟨t,m,a⟩)
    exact same _ u _ v
  · intro st p m
    obtain ⟨t,u,v⟩ := List.mem_flatMap.mp m
    exact (single t f).mpr (fun x mx y my =>
      st x (plan.inside _ u _ mx) y (plan.inside _ u _ my) (plan.constant _ u _ mx _ my)) p v

theorem count (g : List (List X)) (pos : ∀ t ∈ g, t ≠ []) :
    (compare g).length + g.length = g.flatten.length := by
  induction g with
  | nil => rfl
  | cons t ys ih =>
    have prev := ih (fun s m => pos s (List.mem_cons_of_mem _ m))
    have top := pos t List.mem_cons_self
    have e : (star t).length + 1 = t.length := by
      cases t with
      | nil => exact (top rfl).elim
      | cons a x => simp [star]
    change (star t ++ compare ys).length + (t::ys).length = (t ++ ys.flatten).length
    rw [List.length_append,List.length_cons,List.length_append]
    omega

theorem best [DecidableEq X] [DecidableEq K] (xs : List X) (k : X → K)
    (g : List (List X)) (nd : xs.Nodup) (pos : ∀ t ∈ g, t ≠ [])
    (n : g.flatten.length = xs.length) (m : g.length = rank xs k)
    (ps : List (X × X)) (h : certifies xs k ps) :
    (compare g).length ≤ ps.length := by
  have a := count g pos
  have b := lower xs k ps h
  rw [original _ nd] at b
  omega

/-- Keeping a representative requires the identity and the result
projection to follow from certificates, not just historical equality. -/
theorem representatives (xs : List X) (k : X → K) (f : X → Y) (seen : List X)
    (inside : ∀ x ∈ seen, x ∈ xs)
    (link : ∀ x ∈ xs, ∃ y ∈ seen, k y = k x ∧ f y = f x) :
    stable seen k f ↔ stable xs k f := by
  constructor
  · intro h x mx y my e
    obtain ⟨a,ma,ka,fa⟩ := link x mx
    obtain ⟨b,mb,kb,fb⟩ := link y my
    exact fa.symm.trans ((h a ma b mb (ka.trans (e.trans kb.symm))).trans fb)
  · exact fun h x mx y my => h x (inside _ mx) y (inside _ my)
end Batches53

#print axioms Batches53.single
#print axioms Batches53.check
#print axioms Batches53.count
#print axioms Batches53.best
#print axioms Batches53.representatives
