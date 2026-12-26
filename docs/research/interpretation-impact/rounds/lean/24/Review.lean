namespace Review24
open Trace24
variable {X Y : Type}
def conflict (D : X → Prop) (l r : List (X → Y)) (s : List X) :=
  s.length ≤ max l.length r.length ∧ (∀ x ∈ s, D x) ∧ ¬ same (panel s) l r
def safe (D : X → Prop) (l r : List (X → Y)) (R : X → Prop) :=
  same (fun x => D x ∧ ¬ R x) l r
def hits (C : List X → Prop) (R : X → Prop) :=
  ∀ s, C s → ∃ x ∈ s, R x

theorem hitIff (D : X → Prop) (l r : List (X → Y)) (R : X → Prop) :
    safe D l r R ↔ hits (conflict D l r) R := by
  unfold safe
  rw [both]
  constructor
  · intro h s c
    apply Classical.byContradiction
    intro n
    exact c.2.2 (h s c.1 (fun x m => ⟨c.2.1 x m,fun a => n ⟨x,m,a⟩⟩))
  · intro h s m k
    apply Classical.byContradiction
    intro a
    obtain ⟨x,b,c⟩ := h s ⟨m,fun x w => (k x w).1,a⟩
    exact (k x b).2 c

def privateFor (C : List X → Prop) (R : X → Prop) (x : X) :=
  ∃ s, C s ∧ x ∈ s ∧ ∀ z ∈ s, R z → z = x
theorem critical (C : List X → Prop) (R : X → Prop) (ok : hits C R) :
    (∀ x, R x → privateFor C R x) ↔
    ∀ B : X → Prop, (∀ x, B x → R x) → hits C B → ∀ x, R x → B x := by
  constructor
  · intro h B sub done x k
    obtain ⟨s,c,_,v⟩ := h x k
    obtain ⟨z,m,w⟩ := done s c
    exact v z m (sub z w) ▸ w
  · intro h x rx
    have n : ¬ hits C (fun z => R z ∧ z ≠ x) :=
      fun w => (h _ (fun _ q => q.1) w x rx).2 rfl
    unfold hits at n
    obtain ⟨s,g⟩ := Classical.not_forall.mp n
    have c := Classical.byContradiction (p := C s) (fun u => g (fun e => False.elim (u e)))
    have only : ∀ z ∈ s, R z → z = x := fun z m q =>
      Classical.byContradiction (fun u => g (fun _ => ⟨z,m,q,u⟩))
    obtain ⟨z,m,v⟩ := ok s c
    exact ⟨s,c,only z m v ▸ m,only⟩

-- Cardinal minimality and subset minimality are different.
theorem minCost (D : X → Prop) (l r : List (X → Y)) (cost : (X → Prop) → Nat)
    (R : X → Prop) :
    (safe D l r R ∧ ∀ B, safe D l r B → cost R ≤ cost B) ↔
    (hits (conflict D l r) R ∧ ∀ B, cost B < cost R → ¬ hits (conflict D l r) B) := by
  simp only [hitIff]
  constructor
  · exact fun h => ⟨h.1,fun B m b => Nat.not_lt_of_le (h.2 B b) m⟩
  · exact fun h => ⟨h.1,fun B b => Nat.le_of_not_lt (fun m => h.2 B m b)⟩

-- If interpretations must be transported by a fixed coupling, a stronger guarantee is needed.
def delta {I : Type} (a b : I → X → Y) (D : X → Prop) (x : X) :=
  D x ∧ ∃ i, a i x ≠ b i x
theorem fixedLeast {I : Type} (a b : I → X → Y) (D R : X → Prop) :
    (∀ i x, D x → ¬ R x → a i x = b i x) ↔ ∀ x, delta a b D x → R x := by
  constructor
  · rintro h x ⟨d,i,n⟩
    exact Classical.byContradiction (fun m => n (h i x d m))
  · intro h i x d m
    exact Classical.byContradiction (fun n => m (h x ⟨d,i,n⟩))

-- Dropping an index before joint comparison can merge incompatible histories.
theorem fixedSafe {I : Type} (is : List I) (a b : I → X → Y) (D R : X → Prop)
    (sub : ∀ x, delta a b D x → R x) : safe D (is.map a) (is.map b) R := by
  have eq := (fixedLeast a b D R).mpr sub
  constructor
  · intro u m
    obtain ⟨i,p,rfl⟩ := List.mem_map.mp m
    exact ⟨b i,List.mem_map.mpr ⟨i,p,rfl⟩,fun x d => eq i x d.1 d.2⟩
  · intro u m
    obtain ⟨i,p,rfl⟩ := List.mem_map.mp m
    exact ⟨a i,List.mem_map.mpr ⟨i,p,rfl⟩,fun x d => (eq i x d.1 d.2).symm⟩

theorem impossibleEmpty (D R : X → Prop) (v : X → Y) (vs : List (X → Y)) :
    ¬ safe D (v::vs) [] R := by
  intro h
  obtain ⟨_,m,_⟩ := h.1 v (by simp)
  contradiction

theorem infiniteLimit :
    (∀ s : List Nat, ∃ i, agrees (panel s) blank (spike i)) ∧
    ¬ ∃ i, agrees (fun _ => True) blank (spike i) := by
  constructor
  · intro s
    obtain ⟨w,m,e⟩ := ((sharp (s.length+1)).2 s (by omega)).1 blank (by simp)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have a := e i trivial
    simp [blank,spike] at a
end Review24

#print axioms Review24.hitIff
#print axioms Review24.critical
#print axioms Review24.minCost
#print axioms Review24.fixedLeast
#print axioms Review24.fixedSafe
#print axioms Review24.impossibleEmpty
#print axioms Review24.infiniteLimit
