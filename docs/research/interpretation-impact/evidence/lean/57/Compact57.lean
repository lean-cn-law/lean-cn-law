import Bridge57
namespace Compact57
open External57 Limit57
variable {A B I : Type}
def Small (p : A → Prop) := ∃ l : List A, ∀ x, p x → x ∈ l

theorem finiteSeparator (x : I → B) (l : List (I → B)) :
    ∃ d : List I, ∀ y, y ∈ l → agree y x d → y = x := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons z r ih =>
    obtain ⟨d,h⟩ := ih
    by_cases e : z = x
    · refine ⟨d,fun y hy a => ?_⟩
      rcases List.mem_cons.mp hy with rfl | m
      · exact e
      · exact h _ m a
    · have diff : ∃ i, z i ≠ x i := Classical.byContradiction fun n =>
        e (funext fun i => Classical.byContradiction fun q => n ⟨i,q⟩)
      obtain ⟨i,ne⟩ := diff
      refine ⟨i::d,fun y hy a => ?_⟩
      rcases List.mem_cons.mp hy with rfl | m
      · exact False.elim (ne (a i (by simp)))
      · exact h _ m fun j hj => a j (List.mem_cons_of_mem _ hj)

theorem finiteEnough (s : (I → B) → Prop) (fin : Small s) : Closed s ∧ Private s := by
  obtain ⟨l,p⟩ := fin
  constructor
  · intro x nx
    obtain ⟨d,v⟩ := finiteSeparator x l
    exact ⟨d,fun y sy a => nx ((v y (p y sy) a) ▸ sy)⟩
  · intro x _
    obtain ⟨d,v⟩ := finiteSeparator x l
    exact ⟨d,fun y sy => v y (p y sy)⟩

theorem largeCell (p : A → Prop) (f : A → B) (colors : List B)
    (all : ∀ b, b ∈ colors) (large : ¬Small p) :
    ∃ b, ¬Small (fun x => p x ∧ f x = b) := by
  apply Classical.byContradiction
  intro no
  have every (b : B) : Small (fun x => p x ∧ f x = b) :=
    Classical.byContradiction fun bad => no ⟨b,bad⟩
  have finite (l : List B) : Small (fun x => p x ∧ f x ∈ l) := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons b r ih =>
      obtain ⟨a,u⟩ := every b
      obtain ⟨c,v⟩ := ih
      refine ⟨a++c,?_⟩
      rintro x ⟨px,fx⟩
      apply List.mem_append.mpr
      exact (List.mem_cons.mp fx).imp (fun e => u x ⟨px,e⟩) (fun m => v x ⟨px,m⟩)
  obtain ⟨l,g⟩ := finite colors
  exact large ⟨l,fun x px => g _ ⟨px,all _⟩⟩

def near (s : (Nat → B) → Prop) (x : Nat → B) (n : Nat) (y : Nat → B) :=
  s y ∧ ∀ i, i < n → y i = x i
abbrev Node (s : (Nat → B) → Prop) (n : Nat) := {x // ¬ Small (near s x n)}

theorem start (s : (Nat → B) → Prop) (big : ¬Small s) : Nonempty (Node s 0) := by
  have someX : ∃ x, s x := Classical.byContradiction fun no =>
    big ⟨[],fun x sx => False.elim (no ⟨x,sx⟩)⟩
  obtain ⟨x,_⟩ := someX
  refine ⟨⟨x,?_⟩⟩
  rintro ⟨l,p⟩
  exact big ⟨l,fun y sy => p y ⟨sy,fun i hi => by omega⟩⟩

theorem step (s : (Nat → B) → Prop) (colors : List B) (all : ∀ b, b ∈ colors)
    (n : Nat) (x : Node s n) :
    ∃ y : Node s (n+1), ∀ i, i < n → y.val i = x.val i := by
  obtain ⟨b,h⟩ := largeCell _ (fun z => z n) colors all x.property
  let y := fun i => if i = n then b else x.val i
  have good : ¬Small (near s y (n+1)) := by
    rintro ⟨l,p⟩
    apply h
    refine ⟨l,?_⟩
    rintro z ⟨⟨sz,az⟩,ez⟩
    apply p
    refine ⟨sz,fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      simpa [y] using ez
    · simpa [y,e] using az i (by omega)
  exact ⟨⟨y,good⟩,fun i hi => by simp [y,show i ≠ n by omega]⟩

theorem accumulation (s : (Nat → B) → Prop) (colors : List B) (all : ∀ b, b ∈ colors)
    (big : ¬Small s) :
    ∃ x : Nat → B, ∀ d : List Nat, ¬ Small (fun y => s y ∧ agree y x d) := by
  let path : (n : Nat) → Node s n := Nat.rec (motive := Node s)
    (Classical.choice (start s big)) (fun n z => Classical.choose (step s colors all n z))
  let x := fun i => (path (i+1)).val i
  have compat (n : Nat) : ∀ i, i < n → (path n).val i = x i := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases e : i = n
      · subst i
        rfl
      · have lt : i < n := by omega
        exact (Classical.choose_spec (step s colors all n (path n)) i lt).trans (ih i lt)
  refine ⟨x,?_⟩
  rintro d ⟨l,p⟩
  apply (path (d.sum+1)).property
  refine ⟨l,?_⟩
  rintro y ⟨sy,ay⟩
  apply p
  refine ⟨sy,?_⟩
  intro i hi
  have le : ∀ t : List Nat, i ∈ t → i ≤ t.sum := by
    intro t ht
    induction t with
    | nil => simp at ht
    | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp ht with rfl | hm
      · omega
      · have := ih hm
        omega
  have lt := Nat.lt_succ_of_le (le d hi)
  exact (ay i lt).trans (compat _ i lt)

theorem exactFinite (s : (Nat → B) → Prop) (colors : List B) (all : ∀ b, b ∈ colors) :
    (∃ c, Receipt56.issued (Bridge57.target probe (ans s)) (Bridge57.obs probe (ans s)) () c)
      ↔ Small s := by
  rw [Bridge57.finalBridge]
  refine ⟨?_,finiteEnough s⟩
  rintro ⟨closed,privateRow⟩
  apply Classical.byContradiction
  intro big
  obtain ⟨x,cluster⟩ := accumulation s colors all big
  have sx : s x := by
    apply Classical.byContradiction
    intro nx
    obtain ⟨d,no⟩ := closed x nx
    exact cluster d ⟨[],fun y hy => False.elim (no y hy.1 hy.2)⟩
  obtain ⟨d,one⟩ := privateRow x sx
  exact cluster d ⟨[x],fun y hy => List.mem_singleton.mpr (one y hy.1 hy.2)⟩
end Compact57
#print axioms Compact57.finiteSeparator
#print axioms Compact57.finiteEnough
#print axioms Compact57.largeCell
#print axioms Compact57.start
#print axioms Compact57.step
#print axioms Compact57.accumulation
#print axioms Compact57.exactFinite
