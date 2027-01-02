import Basis60
import Neg60
namespace Grouping60
variable {K : Type}
abbrev Group (K : Type) := List (List K)
-- Each group carries a single 'not (a or b or ...)'. Different groups are joined by 'or'.
def covers (xs : List K) (g : Group K) : Prop :=
  (∀ a ∈ g, a ≠ []) ∧ (∀ k, k ∈ xs ↔ ∃ a ∈ g, k ∈ a)
def view (g : Group K) (v : K → Bool) : Bool :=
  g.any fun a => a.all fun k => !(v k)
def broad (xs : List K) : Group K := [xs]
def each (xs : List K) : Group K := xs.map (fun k => [k])
theorem whenTrue (g : Group K) (v : K → Bool) :
    view g v = true ↔ ∃ a ∈ g, ∀ k ∈ a, v k = false := by
  simp [view,List.any_eq_true,List.all_eq_true]
theorem wideTrue (xs : List K) (v : K → Bool) :
    view (broad xs) v = true ↔ ∀ k ∈ xs, v k = false := by
  simp [whenTrue,broad]
theorem anyTrue (xs : List K) (v : K → Bool) :
    view (each xs) v = true ↔ ∃ k ∈ xs, v k = false := by
  rw [whenTrue]
  constructor
  · rintro ⟨a,m,ha⟩
    obtain ⟨k,t,rfl⟩ := List.mem_map.mp m
    exact ⟨k,t,ha k (by simp)⟩
  · rintro ⟨k,m,hk⟩
    exact ⟨[k],List.mem_map.mpr ⟨k,m,rfl⟩,by simpa using hk⟩
theorem boundaries {xs : List K} (hn : xs ≠ []) :
    covers xs (broad xs) ∧ covers xs (each xs) := by
  simp [covers,broad,each,hn]
  intro k
  constructor
  · exact fun m => ⟨[k],⟨k,m,rfl⟩,by simp⟩
  · rintro ⟨_,⟨j,m,rfl⟩,e⟩
    exact (List.mem_singleton.mp e).symm ▸ m
theorem bracket {xs : List K} {g : Group K} (cover : covers xs g) (hn : xs ≠ [])
    (v : K → Bool) :
    (view (broad xs) v = true → view g v = true) ∧
    (view g v = true → view (each xs) v = true) := by
  constructor
  · intro h
    obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil xs hn
    obtain ⟨b,t,_⟩ := (cover.2 k).mp m
    exact (whenTrue _ _).mpr ⟨b,t,fun i r => (wideTrue _ _).mp h i
      ((cover.2 i).mpr ⟨b,t,r⟩)⟩
  · intro h
    obtain ⟨b,t,good⟩ := (whenTrue _ _).mp h
    obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil b (cover.1 b t)
    exact (anyTrue _ _).mpr ⟨k,(cover.2 k).mpr ⟨b,t,m⟩,good k m⟩
-- The complete set of Boolean answers at one fixed fact is represented by two endpoints.
theorem hull {xs : List K} (hn : xs ≠ []) (genuine : Group K → Prop)
    (bound : ∀ g, genuine g → covers xs g)
    (low : genuine (broad xs)) (high : genuine (each xs)) (v : K → Bool) (out : Bool) :
    (∃ g, genuine g ∧ view g v = out) ↔
      view (broad xs) v = out ∨ view (each xs) v = out := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨u,d⟩ := bracket (bound g hg) hn v
    cases h : view g v with
    | false =>
      left
      cases w : view (broad xs) v with
      | false => rfl
      | true => exact (Bool.false_ne_true (h.symm.trans (u w))).elim
    | true => exact Or.inr (d h)
  · rintro (a|b)
    · exact ⟨_,low,a⟩
    · exact ⟨_,high,b⟩

-- A verified cover can license all subgroups containing an already sufficient block.
def refines (a b : Group K) := ∀ u ∈ a, ∃ t ∈ b, t ⊆ u
theorem sound (a b : Group K) (h : refines a b) (v : K → Bool) :
    view a v = true → view b v = true := by
  intro yes
  obtain ⟨u,m,f⟩ := (whenTrue _ _).mp yes
  obtain ⟨t,n,small⟩ := h u m
  exact (whenTrue _ _).mpr ⟨t,n,fun k mk => f k (small mk)⟩
def Probe (D : (K → Bool) → Prop) (a : Group K) : Prop :=
  ∀ u ∈ a, ∃ v, D v ∧ ∀ k, v k = false ↔ k ∈ u
theorem inclusion (D : (K → Bool) → Prop) (a b : Group K) (can : Probe D a) :
    (∀ v, D v → view a v = true → view b v = true) ↔ refines a b := by
  constructor
  · intro h u m
    obtain ⟨v,d,e⟩ := can u m
    have q := h v d ((whenTrue _ _).mpr ⟨u,m,fun j n => (e j).mpr n⟩)
    obtain ⟨t,n,got⟩ := (whenTrue _ _).mp q
    exact ⟨t,n,fun {k} mk => (e k).mp (got k mk)⟩
  · exact fun h v _ => sound a b h v
theorem probes (a : Group K) : Probe (fun _ => True) a := by
  classical
  intro u _
  exact ⟨fun k => !(decide (k ∈ u)),trivial,by simp⟩
theorem sameFunction (D : (K → Bool) → Prop) (a b : Group K)
    (ca : Probe D a) (cb : Probe D b) :
    (∀ v, D v → view a v = view b v) ↔ refines a b ∧ refines b a := by
  rw [← inclusion _ _ _ ca,← inclusion _ _ _ cb]
  constructor
  · intro h
    exact ⟨fun v m => by rw [h v m]; simp,fun v m => by rw [h v m]; simp⟩
  · rintro ⟨s,t⟩ v m
    exact Bool.eq_iff_iff.mpr ⟨s v m,t v m⟩

-- Coarse legal facts can forbid the probes used by the converse.
theorem restricted :
    (∀ v : Bool → Bool, v true = v false →
       view (broad [false,true]) v = view (each [false,true]) v) ∧
    ¬ refines (each [false,true]) (broad [false,true]) := by
  constructor
  · intro v e; simp [view,broad,each,e]
  · intro h
    obtain ⟨t,m,s⟩ := h [false] (by simp [each])
    have eq : t = [false,true] := List.mem_singleton.mp m
    subst t
    have bad : true ∈ [false] := s (by simp)
    simp at bad

def xs : List Nat := [0,1,2]
def mid : Group Nat := [[0,1],[2]]
def v₁ (k : Nat) := decide (k ≠ 1)
def v₂ (k : Nat) := decide (k ≠ 2)
def paired (g : Group Nat) := (view g v₁,view g v₂)
theorem twoFacts :
    covers xs mid ∧ paired mid = (false,true) ∧
    paired (broad xs) = (false,false) ∧ paired (each xs) = (true,true) := by
  refine ⟨?_,by decide⟩
  simp [covers,mid,xs,or_assoc]
theorem linguistic (x y : Bool) :
    view (broad [0,1]) (Neg60.value x y) = Scope60.eval (Neg60.value x y) Neg60.wide ∧
    view (each [0,1]) (Neg60.value x y) = Scope60.eval (Neg60.value x y) Neg60.shared := by
  cases x <;> cases y <;> decide
end Grouping60

#print axioms Grouping60.whenTrue
#print axioms Grouping60.wideTrue
#print axioms Grouping60.anyTrue
#print axioms Grouping60.boundaries
#print axioms Grouping60.bracket
#print axioms Grouping60.hull
#print axioms Grouping60.sound
#print axioms Grouping60.inclusion
#print axioms Grouping60.probes
#print axioms Grouping60.sameFunction
#print axioms Grouping60.restricted
#print axioms Grouping60.twoFacts
#print axioms Grouping60.linguistic
