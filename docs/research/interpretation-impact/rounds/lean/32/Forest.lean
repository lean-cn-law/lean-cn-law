namespace Forest32
variable {K : Type}
structure Grammar (K : Type) where
  word : Nat → Nat → List K
  join : Nat → Nat → Nat → K → K → List K

-- Intervals are half-open. Empty spans and unary cycles are not in this grammar.
inductive Derives (g : Grammar K) : Nat → Nat → K → Prop where
  | leaf {i j a} : i < j → a ∈ g.word i j → Derives g i j a
  | pair {i k j a b c} : Derives g i k a → Derives g k j b →
    c ∈ g.join i k j a b → Derives g i j c

def cuts (i j : Nat) := (List.range j).filter (fun k => decide (i < k))
theorem splitAt (i j k : Nat) : k ∈ cuts i j ↔ i < k ∧ k < j := by
  simp [cuts,and_comm]

def spans (n : Nat) :=
  (List.range n).flatMap (fun i =>
    ((List.range (n+1)).filter (fun j => decide (i < j))).map (fun j => (i,j)))
theorem span (n i j : Nat) : (i,j) ∈ spans n ↔ i < j ∧ j ≤ n := by
  simp only [spans,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x,_,y,⟨a,b⟩,rfl,rfl⟩
    exact ⟨b,by omega⟩
  · rintro ⟨l,h⟩
    exact ⟨i,by omega,j,⟨by omega,l⟩,rfl,rfl⟩
def generate (g : Grammar K) : Nat → Nat → Nat → List K
  | 0,_,_ => []
  | n+1,i,j => (if i < j then g.word i j else []) ++
      (cuts i j).flatMap fun k =>
        (generate g n i k).flatMap fun a =>
          (generate g n k j).flatMap fun b => g.join i k j a b

theorem positive {g : Grammar K} {i j a} (p : Derives g i j a) : i < j := by
  induction p with
  | leaf l _ => exact l
  | pair _ _ _ l h => exact Nat.lt_trans l h

theorem sound (g : Grammar K) (n i j : Nat) (c : K)
    (h : c ∈ generate g n i j) : Derives g i j c := by
  induction n generalizing i j c with
  | zero => simp [generate] at h
  | succ n ih =>
    rw [generate,List.mem_append] at h
    rcases h with m | m
    · split at m
      next l => exact .leaf l m
      next => simp at m
    · obtain ⟨k,_,v⟩ := List.mem_flatMap.mp m
      obtain ⟨a,ma,v⟩ := List.mem_flatMap.mp v
      obtain ⟨b,mb,e⟩ := List.mem_flatMap.mp v
      exact .pair (ih i k a ma) (ih k j b mb) e

theorem complete {g : Grammar K} {i j : Nat} {c : K} (p : Derives g i j c)
    {n : Nat} (h : j-i ≤ n) : c ∈ generate g n i j := by
  induction p generalizing n with
  | leaf l t =>
    cases n with
    | zero => omega
    | succ n => rw [generate,ite_eq_left l]; exact List.mem_append_left _ t
  | @pair i k j a b c u v t left right =>
    have ik := positive u
    have kj := positive v
    cases n with
    | zero => omega
    | succ n =>
      rw [generate,List.mem_append]
      exact Or.inr (List.mem_flatMap.mpr ⟨k,(splitAt _ _ _).mpr ⟨ik,kj⟩,
        List.mem_flatMap.mpr ⟨a,left (n := n) (by omega),
          List.mem_flatMap.mpr ⟨b,right (n := n) (by omega),t⟩⟩⟩)

def parse (g : Grammar K) (i j : Nat) := generate g (j-i) i j
theorem exact (g : Grammar K) (i j : Nat) (c : K) :
    c ∈ parse g i j ↔ Derives g i j c :=
  ⟨sound _ _ _ _ _,fun p => complete p (Nat.le_refl _)⟩

def sourceSpan (s : List Char) (i j : Nat) := (s.drop i).take (j-i)
theorem words (s : List Char) (i j : Nat) :
    (i,j) ∈ spans s.length ↔
      ∃ l w r, s = l ++ w ++ r ∧ l.length = i ∧ w ≠ [] ∧
        l.length+w.length = j ∧ w = sourceSpan s i j := by
  rw [span]
  constructor
  · rintro ⟨a,b⟩
    have len : (sourceSpan s i j).length = j-i := by
      simp only [sourceSpan,List.length_take,List.length_drop]; omega
    refine ⟨s.take i,sourceSpan s i j,(s.drop i).drop (j-i),?_,?_,?_,?_,rfl⟩
    · simp only [sourceSpan,List.append_assoc,List.take_append_drop]
    · simp only [List.length_take]; omega
    · intro bad
      rw [bad] at len
      simp at len
      omega
    · simp only [List.length_take]; omega
  · rintro ⟨l,w,r,e,t,u,m,_⟩
    have pos := List.length_pos_iff.mpr u
    rw [e,List.length_append,List.length_append]
    omega

def anyTree : Grammar Unit := ⟨fun _ _ => [()],fun _ _ _ _ _ => [()]⟩
#eval (List.range 7).map (fun n => (parse anyTree 0 n).length)
end Forest32

#print axioms Forest32.splitAt
#print axioms Forest32.span
#print axioms Forest32.positive
#print axioms Forest32.sound
#print axioms Forest32.complete
#print axioms Forest32.exact
#print axioms Forest32.words
