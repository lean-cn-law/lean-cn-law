import Docket59
namespace Binder59
-- Observation lower bound on *jointly feasible* records. The relation need not be decidable.
variable {A V Y : Type}
def Safe (real : (A → V) → Prop) (out : (A → V) → Y) (seen : A → Prop) :=
  ∀ x y, real x → real y → (∀ i, seen i → x i = y i) → out x = out y
def Tracks (rel : A → A → Prop) (seen : A → Prop) :=
  ∀ i, ∃ j, seen j ∧ rel i j
def Tied (real : (A → V) → Prop) (rel : A → A → Prop) :=
  ∀ x, real x → ∀ i j, rel i j → x i = x j
def Essential (real : (A → V) → Prop) (out : (A → V) → Y) (rel : A → A → Prop) :=
  ∀ i, ∃ x y, real x ∧ real y ∧ out x ≠ out y ∧ (∀ j, ¬rel i j → x j = y j)

theorem baseIff (real : (A → V) → Prop) (out : (A → V) → Y) (rel : A → A → Prop)
    (tie : Tied real rel) (pivot : Essential real out rel) (seen : A → Prop) :
    Safe real out seen ↔ Tracks rel seen := by
  constructor
  · intro s i
    obtain ⟨x,y,hx,hy,bad,same⟩ := pivot i
    exact Classical.byContradiction fun none =>
      bad (s x y hx hy (fun j hj => same j (fun h => none ⟨j,hj,h⟩)))
  · intro t x y hx hy agree
    apply congrArg out
    funext i
    obtain ⟨j,hj,m⟩ := t i
    exact (tie x hx i j m).trans ((agree j hj).trans (tie y hy i j m).symm)

-- With actual keys, both existence of representatives and the lower bound follow.
theorem partition {I : Type} (real : (A → V) → Prop) (out : (A → V) → Y)
    (key : A → I) (tie : Tied real (fun i j => key i = key j))
    (pivot : Essential real out (fun i j => key i = key j)) (reps kept : List A)
    (covers : ∀ i, ∃ j ∈ reps, key i = key j)
    (unique : (reps.map key).Nodup) (valid : Safe real out (· ∈ kept)) :
    Safe real out (· ∈ reps) ∧ reps.length ≤ kept.length := by
  have eq := baseIff real out _ tie pivot
  refine ⟨(eq _).mpr covers,?_⟩
  have sub : reps.map key ⊆ kept.map key := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨j,hj,g⟩ := (eq _).mp valid i
    exact List.mem_map.mpr ⟨j,hj,g.symm⟩
  simpa using List.Nodup.length_le_of_subset unique sub

inductive K where
  | source | tagL | excA | excB | actor | tagR | purpose
  deriving Repr, DecidableEq
open K
abbrev Row := K → Bool
def k (same : Bool) (i : K) := if same && i == tagR then tagL else i
def valid (same : Bool) (x : Row) := same = true → x tagL = x tagR
def out (x : Row) :=
  (Except59.applies (x source && x tagL) (x excA) (x excB), x tagR && x actor && x purpose)
def allOn : Row := fun i => !(i == excA || i == excB)
def flip (s : Bool) (i : K) : Row := fun j =>
  if k s i == k s j then !allOn j else allOn j

theorem sameKey (s : Bool) : Tied (valid s) (fun i j => k s i = k s j) := by
  intro x h i j e
  have norm (a : K) : x a = x (k s a) := by
    unfold k
    split
    · rename_i b
      obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp b
      rw [beq_iff_eq.mp ha]
      exact (h hs).symm
    · rfl
  exact (norm i).trans ((congrArg x e).trans (norm j).symm)

theorem moved (s : Bool) (i : K) :
    valid s allOn ∧ valid s (flip s i) ∧ out allOn ≠ out (flip s i) := by
  cases s <;> cases i <;> unfold valid <;> decide

theorem essential (s : Bool) : Essential (valid s) out (fun i j => k s i = k s j) := by
  intro i
  obtain ⟨h,g,j⟩ := moved s i
  refine ⟨allOn,flip s i,h,g,j,?_⟩
  intro a neq
  simp [flip,neq]

def choose (s : Bool) := [source,tagL,excA,excB,actor,purpose] ++ (if s then [] else [tagR])
theorem exactMinimum (s : Bool) (kept : List K) (ok : Safe (valid s) out (· ∈ kept)) :
    Safe (valid s) out (· ∈ choose s) ∧
    (choose s).length = (if s then 6 else 7) ∧ (choose s).length ≤ kept.length := by
  have covers : ∀ i, ∃ j ∈ choose s, k s i = k s j := by
    intro i
    cases s <;> cases i <;> decide
  have uniq : ((choose s).map (k s)).Nodup := by cases s <;> decide
  have h := partition _ _ (k s) (sameKey s) (essential s) _ _ covers uniq ok
  exact ⟨h.1,by cases s <;> rfl,h.2⟩

theorem optimum (s : Bool) :
    Safe (valid s) out (· ∈ choose s) ∧ (choose s).length = (if s then 6 else 7) ∧
    ∀ kept : List K, Safe (valid s) out (· ∈ kept) → (if s then 6 else 7) ≤ kept.length := by
  have full : Safe (valid s) out (· ∈ choose false) := by
    intro x y _ _ h
    exact congrArg out (funext fun i => h i (by cases i <;> decide))
  obtain ⟨h,l,_⟩ := exactMinimum s _ full
  refine ⟨h,l,fun kept good => ?_⟩
  rw [← l]
  exact (exactMinimum s kept good).2.2

open Docket59
variable {I : Type}
def observed (f : FileFacts I) (a b : I) : Row
  | source => f.similar a && f.entered a && f.found a
  | tagL => f.guiding a
  | excA => f.conflicts a
  | excB => f.replaced a
  | actor => f.actor b
  | tagR => f.guiding b
  | purpose => f.invoked b

theorem faithful (f : FileFacts I) (a b : I) :
    out (observed f a b) = ((flags f a).1,(flags f b).2) := rfl
theorem aligned (f : FileFacts I) (a b : I) (s : Bool) (ok : s = true → a = b) :
    valid s (observed f a b) := fun h => congrArg f.guiding (ok h)
def realize (x : Row) : FileFacts Bool :=
  ⟨fun _ => x source,fun _ => true,fun _ => true,
   fun i => if i then x tagR else x tagL,fun _ => x excA,fun _ => x excB,
   fun _ => x actor,fun _ => x purpose⟩
theorem reachable (x : Row) (s : Bool) (ok : valid s x) :
    observed (realize x) false (!s) = x := by
  funext i
  cases i <;> simp [observed,realize]
  exact ok

theorem dropFails :
    valid false allOn ∧ valid false (flip false tagR) ∧
    (∀ i ∈ choose true, allOn i = flip false tagR i) ∧
    out allOn = (true,true) ∧ out (flip false tagR) = (true,false) := by
  refine ⟨(moved false tagR).1,(moved false tagR).2.1,?_,rfl,rfl⟩
  intro i
  cases i <;> decide
end Binder59
#print axioms Binder59.baseIff
#print axioms Binder59.partition
#print axioms Binder59.sameKey
#print axioms Binder59.moved
#print axioms Binder59.essential
#print axioms Binder59.exactMinimum
#print axioms Binder59.optimum
#print axioms Binder59.faithful
#print axioms Binder59.aligned
#print axioms Binder59.reachable
#print axioms Binder59.dropFails
