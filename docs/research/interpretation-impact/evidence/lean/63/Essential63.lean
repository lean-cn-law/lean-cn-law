import Compile63
/-!
A classifier may ignore source inputs if reliable domain implications are
available. Per-coordinate pairs give lower bounds without counting syntactic
mentions. The catalogue here permits only raw coordinates, not arbitrary tests.
-/
namespace Essential63
open Source63 Compile63 Margins63
variable {K Y : Type}
def Agree (s : List K) (x y : Row K) := ∀ k ∈ s, x k = y k
def FitsTarget (D : Row K → Prop) (t : Row K → Y) (s : List K) :=
  ∀ x y, D x → D y → Agree s x y → t x = t y
def Pivot (D : Row K → Prop) (t : Row K → Y) (k : K) :=
  ∃ x y, D x ∧ D y ∧ (∀ j, j ≠ k → x j = y j) ∧ t x ≠ t y
def keys (f : Form K) : List K := (inputs f true).map Prod.fst

theorem enough (f : Form K) {x y : Row K} (h : Agree (keys f) x y) :
    eval x f = eval y f := by
  obtain ⟨d,m,e⟩ := Compile63.enough f true
  apply Bool.eq_iff_iff.mpr
  refine (e x).symm.trans (Iff.trans ?_ (e y))
  refine ⟨m _ _ ?_,m _ _ ?_⟩
  · intro j a
    simp only [offered,h j.1 (List.mem_map_of_mem a),imp_self]
  · intro j a
    simp only [offered,h j.1 (List.mem_map_of_mem a),imp_self]

theorem must {D : Row K → Prop} {t : Row K → Y} {k} {s : List K}
    (h : FitsTarget D t s) (p : Pivot D t k) : k ∈ s := by
  obtain ⟨x,y,a,b,v,f⟩ := p
  apply Classical.byContradiction
  exact fun n => f (h x y a b fun i l => v i fun g => n (g ▸ l))

theorem min_iff {D : Row K → Prop} {t : Row K → Y} {k : List K}
    (upper : FitsTarget D t k) (lb : ∀ i ∈ k, Pivot D t i) (s : List K) :
    FitsTarget D t s ↔ k ⊆ s :=
  ⟨fun h _ p => must h (lb _ p),
    fun inc x y a b m => upper x y a b fun i l => m i (inc l)⟩

/-- This lower certificate is necessary for mandatory inclusion on a finite
covering list. No independence of input coordinates is assumed. -/
theorem pivotal [DecidableEq K] (allK : List K) (cover : ∀ k, k ∈ allK)
    {D : Row K → Prop} {t : Row K → Y} (k : K) :
    Pivot D t k ↔ ∀ s, FitsTarget D t s → k ∈ s := by
  refine ⟨fun a _ h => must h a,?_⟩
  intro necessary
  apply Classical.byContradiction
  intro no
  let s := allK.filter (· != k)
  have f : FitsTarget D t s := by
    intro x y a b m
    apply Classical.byContradiction
    exact fun d => no ⟨x,y,a,b,fun j n =>
      m j (List.mem_filter.mpr ⟨cover j,by simp [n]⟩),d⟩
  have := necessary s f
  simp [s] at this

theorem size {k s : List K} (n : k.Nodup) (h : k ⊆ s) : k.length ≤ s.length := by
  classical
  induction k generalizing s with
  | nil => simp
  | cons a t ih =>
    obtain ⟨f,u⟩ := List.nodup_cons.mp n
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (h List.mem_cons_self)
    have inc : t ⊆ p ++ q := by
      intro i m
      have g := h (List.mem_cons_of_mem _ m)
      have ne : i ≠ a := fun e => f (e ▸ m)
      simpa [List.mem_append,ne] using g
    have := ih u inc
    simp only [List.length_append,List.length_cons] at *
    omega

/-- Exact optimum among coordinate plans if there are no repeated keys. -/
theorem cost {D : Row K → Prop} {t : Row K → Y} {k s : List K}
    (n : k.Nodup) (lb : ∀ i ∈ k, Pivot D t i) (h : FitsTarget D t s) :
    k.length ≤ s.length :=
  size n (fun _ m => must h (lb _ m))
end Essential63
