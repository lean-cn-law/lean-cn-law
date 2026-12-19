namespace Trace24
variable {X Y : Type}
def agrees (D : X → Prop) (u v : X → Y) := ∀ x, D x → u x = v x
def fits (D : X → Prop) (u : X → Y) (r : List (X → Y)) :=
  ∃ v ∈ r, agrees D u v
def incl (D : X → Prop) (l r : List (X → Y)) := ∀ u ∈ l, fits D u r
def same (D : X → Prop) (l r : List (X → Y)) := incl D l r ∧ incl D r l
def panel (s : List X) (x : X) := x ∈ s

-- One coordinate per rival suffices, without enumerating the domain.
theorem missing (D : X → Prop) (u : X → Y) (r : List (X → Y))
    (h : ¬ fits D u r) :
    ∃ s : List X, s.length ≤ r.length ∧ (∀ x ∈ s, D x) ∧ ¬ fits (panel s) u r := by
  induction r with
  | nil => exact ⟨[],by simp,by simp,by simp [fits]⟩
  | cons v r ih =>
    have tail : ¬ fits D u r := by
      rintro ⟨w,m,e⟩
      exact h ⟨w,List.mem_cons_of_mem _ m,e⟩
    have ne : ¬ agrees D u v := fun e => h ⟨v,by simp,e⟩
    unfold agrees at ne
    obtain ⟨x,b⟩ := Classical.not_forall.mp ne
    have d : D x := Classical.byContradiction (fun n => b (fun t => False.elim (n t)))
    obtain ⟨s,a,k,m⟩ := ih tail
    refine ⟨x::s,by simpa using a,?_,?_⟩
    · intro y z
      rcases List.mem_cons.mp z with rfl|e
      · exact d
      · exact k y e
    · rintro ⟨w,z,e⟩
      rcases List.mem_cons.mp z with rfl|f
      · exact b (fun _ => e x (by simp [panel]))
      · exact m ⟨w,f,fun y j => e y (List.mem_cons_of_mem _ j)⟩

theorem finiteTest (D : X → Prop) (l r : List (X → Y)) :
    incl D l r ↔ ∀ s : List X, s.length ≤ r.length → (∀ x ∈ s, D x) → incl (panel s) l r := by
  constructor
  · intro h s _ d u a
    obtain ⟨v,b,e⟩ := h u a
    exact ⟨v,b,fun x c => e x (d x c)⟩
  · intro h u a
    apply Classical.byContradiction
    intro k
    obtain ⟨s,n,d,m⟩ := missing _ _ _ k
    exact m (h s n d u a)

theorem both (D : X → Prop) (l r : List (X → Y)) :
    same D l r ↔ ∀ s : List X, s.length ≤ max l.length r.length →
      (∀ x ∈ s, D x) → same (panel s) l r := by
  constructor
  · rintro ⟨a,b⟩ s _ t
    have rest : ∀ p q : List (X → Y), incl D p q → incl (panel s) p q := by
      intro p q h u m
      obtain ⟨v,n,e⟩ := h u m
      exact ⟨v,n,fun x f => e x (t x f)⟩
    exact ⟨rest l r a,rest r l b⟩
  · intro h
    exact ⟨(finiteTest _ _ _).mpr (fun s a t => (h s (by omega) t).1),
      (finiteTest _ _ _).mpr (fun s a t => (h s (by omega) t).2)⟩

def blank (_ : Nat) := false
def spike (i x : Nat) := decide (x = i)
def rivals (k : Nat) := (List.range k).map spike

theorem sharp (k : Nat) :
    ¬ fits (fun _ => True) blank (rivals k) ∧
    ∀ s : List Nat, s.length < k → same (panel s) (blank :: rivals k) (rivals k) := by
  constructor
  · rintro ⟨v,m,e⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    have c := e i trivial
    simp [blank,spike] at c
  · intro s h
    have ex : ∃ i ∈ List.range k, i ∉ s := by
      apply Classical.byContradiction
      intro w
      have sub : List.range k ⊆ s := by
        intro i hi
        exact Classical.byContradiction (fun t => w ⟨i,hi,t⟩)
      have bound := List.Nodup.length_le_of_subset List.nodup_range sub
      rw [List.length_range] at bound
      omega
    obtain ⟨i,mi,t⟩ := ex
    constructor
    · intro u mu
      rcases List.mem_cons.mp mu with rfl|a
      · refine ⟨spike i,List.mem_map.mpr ⟨i,mi,rfl⟩,?_⟩
        intro x hx
        have ne : x ≠ i := fun z => t (z ▸ (show x ∈ s from hx))
        simp [blank,spike,ne]
      · exact ⟨u,a,fun _ _ => rfl⟩
    · exact fun u mu => ⟨u,List.mem_cons_of_mem _ mu,fun _ _ => rfl⟩
end Trace24

#print axioms Trace24.missing
#print axioms Trace24.finiteTest
#print axioms Trace24.both
#print axioms Trace24.sharp
