import Grammar57
namespace Saturate57
open Cells57 Grammar57
variable {cuts : List Nat}

inductive Next (l : List (Rule cuts)) : Rule cuts → Prop where
  | ge (t : Cut cuts) : Next l (.ge t)
  | le (t : Cut cuts) : Next l (.le t)
  | neg {p} : p ∈ l → Next l (.neg p)
  | conj {p q} : p ∈ l → q ∈ l → Next l (.conj p q)
  | disj {p q} : p ∈ l → q ∈ l → Next l (.disj p q)
  | except {p q} : p ∈ l → q ∈ l → Next l (.except p q)

def left (l : List (Rule cuts)) : List (List Bool) → Nat
  | [] => 0
  | h::t => (if h ∈ l.map code then 0 else 1) + left l t

theorem decreases (l : List (Rule cuts)) (p : Rule cuts) (new : ¬ Has l p)
    (u : List (List Bool)) :
    left (p::l) u ≤ left l u ∧ (code p ∈ u → left (p::l) u < left l u) := by
  have fresh : code p ∉ l.map code := by
    intro m
    obtain ⟨q,mq,e⟩ := List.mem_map.mp m
    exact new ⟨q,mq,e.symm⟩
  induction u with
  | nil => simp [left]
  | cons h t ih =>
    rw [left,left,List.map_cons]
    by_cases eq : h = code p
    · subst h
      rw [ite_eq_left (List.mem_cons.mpr (Or.inl rfl)),ite_eq_right fresh]
      constructor <;> intros <;> omega
    · simp only [List.mem_cons,eq,Ne.symm eq,false_or]
      exact ⟨Nat.add_le_add_left ih.1 _,fun a => Nat.add_lt_add_left (ih.2 a) _⟩

theorem frontier (l : List (Rule cuts)) (openL : ¬ Seal l) :
    ∃ r, Next l r ∧ ¬ Has l r := by
  apply Classical.byContradiction
  intro no
  have f (r) (g : Next l r) : Has l r := Classical.byContradiction fun n => no ⟨r,g,n⟩
  exact openL ⟨fun t => ⟨f _ (.ge t),f _ (.le t)⟩,fun _ m => f _ (.neg m),
    fun _ m _ b => ⟨f _ (.conj m b),f _ (.disj m b),f _ (.except m b)⟩⟩

inductive Builds (l : List (Rule cuts)) : List (Rule cuts) → Prop where
  | start : Builds l l
  | add {a p} : Builds l a → Next a p → ¬Has a p → Builds l (p::a)

theorem finish (l : List (Rule cuts)) (a : List (Rule cuts)) (h : Builds l a) (n : Nat)
    (bound : left a (words (1+2*cuts.length)) ≤ n) :
    ∃ b, Builds l b ∧ Seal b ∧ b.length ≤ a.length + n := by
  induction n generalizing a with
  | zero =>
    refine ⟨a,h,?_,by omega⟩
    apply Classical.byContradiction
    intro o
    obtain ⟨p,_,np⟩ := frontier a o
    have := (decreases a p np _).2 (candidates p)
    omega
  | succ n ih =>
    by_cases closed : Seal a
    · exact ⟨a,h,closed,by omega⟩
    obtain ⟨p,next,np⟩ := frontier a closed
    have := (decreases a p np _).2 (candidates p)
    obtain ⟨b,hb,sb,lim⟩ := ih (p::a) (.add h next np) (by omega)
    rw [List.length_cons] at lim
    exact ⟨b,hb,sb,by omega⟩

theorem exhaust (ts : List Nat) :
    ∃ b : List (Rule ts), Builds [] b ∧ (∀ r, Has b r) ∧ b.length ≤ 2^(1+2*ts.length) := by
  have all (u : List (List Bool)) : left ([] : List (Rule ts)) u = u.length := by
    induction u with
    | nil => rfl
    | cons h t ih => simp [left,ih,Nat.add_comm]
  obtain ⟨b,h,s,lim⟩ := finish ([] : List (Rule ts)) [] .start (2^(1+2*ts.length))
    (by rw [all,wordsSize]; exact Nat.le_refl _)
  exact ⟨b,h,(check b).mp s,by simpa using lim⟩
end Saturate57
#print axioms Saturate57.decreases
#print axioms Saturate57.frontier
#print axioms Saturate57.finish
#print axioms Saturate57.exhaust
