import History53
namespace Memo53
open History53
variable {X E V : Type} [DecidableEq X] [DecidableEq V]
abbrev Memory (X E : Type) := List ((X × X) × List E)
def row (m : Memory X E) (x y : X) :=
  (m.filter fun p => decide (p.1 = (x,y))).map Prod.snd
def first {A : Type} : List A → List A
  | [] => []
  | a::_ => [a]
def save (xs : List X) (f : X → X → List (List E)) : Memory X E :=
  xs.flatMap fun x => xs.flatMap fun y => (first (f x y)).map fun w => ((x,y),w)

theorem mem (m : Memory X E) (x y : X) (w : List E) :
    w ∈ row m x y ↔ ((x,y),w) ∈ m := by
  simp [row,List.mem_map,List.mem_filter]

theorem stored (xs : List X) (f : X → X → List (List E)) (x y : X)
    (listed : ∀ s, s ∈ xs) (w : List E) :
    w ∈ row (save xs f) x y ↔ w ∈ first (f x y) := by
  rw [mem]
  simp [save,List.mem_flatMap,List.mem_map,listed,and_assoc]
  constructor
  · rintro ⟨a,b,c,h,rfl,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,_,_,h,rfl,rfl,rfl⟩

theorem subset {A : Type} (ls : List A) : first ls ⊆ ls := by
  cases ls
  · exact fun _ h => h
  · intro x m
    exact List.mem_cons.mpr (.inl (List.mem_singleton.mp m))

theorem absent {A : Type} (ls : List A) : first ls = [] ↔ ls = [] := by cases ls <;> simp [first]

theorem miss (xs : List X) (f : X → X → List (List E)) (x y : X)
    (listed : ∀ s, s ∈ xs) :
    row (save xs f) x y = [] ↔ f x y = [] := by
  rw [← absent (f x y)]
  simp only [List.eq_nil_iff_forall_not_mem,stored xs f x y listed]

variable (u : X → E → X) (v : X → V) (xs : List X) (es : List E)
def initial (x y : X) : List (List E) := if v x = v y then [] else [[]]
def extend (m : Memory X E) (x y : X) :=
  es.flatMap fun e => (row m (u x e) (u y e)).map (e :: ·)
def choose (m : Memory X E) (x y : X) :=
  let old := row m x y
  if old.isEmpty then extend u es m x y else old
def levels : Nat → Memory X E
  | 0 => save xs (initial v)
  | n+1 => save xs (choose u es (levels n))

theorem available (m : Memory X E) (x y : X) (allEvents : ∀ e, e ∈ es) :
    choose u es m x y = [] ↔
      row m x y = [] ∧ ∀ e, row m (u x e) (u y e) = [] := by
  by_cases z : row m x y = []
  · simp [choose,z,extend,List.flatMap_eq_nil_iff,allEvents]
  · simp [choose,z]

theorem exact (allStates : ∀ x, x ∈ xs) (allEvents : ∀ e, e ∈ es)
    (n : Nat) (x y : X) :
    row (levels u v xs es n) x y = [] ↔ untilD u v n x y := by
  induction n generalizing x y with
  | zero =>
    rw [levels,miss _ _ _ _ allStates]
    have eq : untilD u v 0 x y ↔ v x = v y := by
      constructor
      · intro h
        exact h [] (by simp)
      · intro h w a
        cases w
        · exact h
        · simp at a
    simp [initial,eq]
  | succ n ih =>
    rw [levels,miss _ _ _ _ allStates,available _ _ _ _ _ allEvents]
    simp only [ih]
    constructor
    · exact fun h => (History53.next u v n x y).mpr ⟨h.1 [] (by simp),h.2⟩
    · exact fun h => ⟨fun w m => h w (by omega),((History53.next _ _ _ _ _).mp h).2⟩

theorem witness (allStates : ∀ x, x ∈ xs) (allEvents : ∀ e, e ∈ es)
    (n : Nat) (x y : X) (w : List E)
    (picked : w ∈ row (levels u v xs es n) x y) :
    w.length ≤ n ∧ future u v x w ≠ future u v y w ∧
      ∀ r : List E, r.length < w.length → future u v x r = future u v y r := by
  induction n generalizing x y w with
  | zero =>
    rw [levels,stored xs _ x y allStates] at picked
    by_cases h : v x = v y
    · simp [initial,h,first] at picked
    · simp [initial,h,first] at picked
      subst w
      exact ⟨Nat.le_refl _,h,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    rw [levels,stored xs _ x y allStates] at picked
    have m := subset _ picked
    let db := levels u v xs es n
    change w ∈ choose u es db x y at m
    by_cases h : row db x y = []
    · have a : w ∈ extend u es db x y := by simpa [choose,h] using m
      obtain ⟨e,_,entry⟩ := List.mem_flatMap.mp a
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp entry
      have prior := ih _ _ _ mt
      have b := (exact u v xs es allStates allEvents n x y).mp h
      refine ⟨Nat.succ_le_succ prior.1,prior.2.1,?_⟩
      intro r g
      apply b r
      exact Nat.le_trans (Nat.lt_succ_iff.mp g) prior.1
    · have a : w ∈ row db x y := by simpa [choose,h] using m
      obtain ⟨b,wit⟩ := ih _ _ _ a
      exact ⟨Nat.le_succ_of_le b,wit⟩

def cache := levels u v xs es (xs.length - Rank53.rank xs v)
theorem equivalent (allStates : ∀ x, x ∈ xs) (allEvents : ∀ e, e ∈ es) (x y : X) :
    row (cache u v xs es) x y = [] ↔ future u v x = future u v y :=
  (exact _ _ _ _ allStates allEvents _ _ _).trans (cutoff u v xs allStates x y)
end Memo53

#print axioms Memo53.mem
#print axioms Memo53.stored
#print axioms Memo53.subset
#print axioms Memo53.absent
#print axioms Memo53.miss
#print axioms Memo53.available
#print axioms Memo53.exact
#print axioms Memo53.witness
#print axioms Memo53.equivalent
