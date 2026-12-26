namespace Compose32
open Induce32 Forest32
variable {K V : Type} [DecidableEq K] [DecidableEq V]
def compile (g : List (Rule K V)) (surface : Nat → Nat → V) : Grammar K :=
  ⟨fun i j => g.flatMap fun r => match r with
    | .lex k w => if w = surface i j then [k] else []
    | _ => [],
   fun _ _ _ a b => g.flatMap fun r => match r with
    | .join k l t => if l = a ∧ t = b then [k] else []
    | _ => []⟩
variable (g : List (Rule K V)) (s : Nat → Nat → V)

theorem lexical (i j : Nat) (k : K) :
    k ∈ (compile g s).word i j ↔ Rule.lex k (s i j) ∈ g := by
  constructor
  · intro h
    obtain ⟨r,m,p⟩ := List.mem_flatMap.mp h
    cases r with
    | lex a v =>
      by_cases e : v = s i j
      · simp [e] at p
        rw [p,←e]; exact m
      · simp [e] at p
    | join => simp at p
  · exact fun m => List.mem_flatMap.mpr ⟨_,m,by simp⟩

theorem binary (i k j : Nat) (a b c : K) :
    c ∈ (compile g s).join i k j a b ↔ Rule.join c a b ∈ g := by
  constructor
  · intro h
    obtain ⟨r,m,p⟩ := List.mem_flatMap.mp h
    cases r with
    | lex => simp at p
    | join x y z =>
      by_cases e : y = a ∧ z = b
      · simp [e.1,e.2] at p
        rw [p,←e.1,←e.2]; exact m
      · simp [e] at p
  · exact fun m => List.mem_flatMap.mpr ⟨_,m,by simp⟩

inductive Align (raw : Nat → Nat → V) : Nat → Nat → Tree K V → Prop where
  | leaf {i j k} : i < j → Align raw i j (.leaf k (raw i j))
  | join {i m j k a b} : Align raw i m a → Align raw m j b → Align raw i j (.fork k a b)

omit [DecidableEq K] [DecidableEq V] in
theorem details (p : Rule K V → Prop) (k : K) (a b : Tree K V) :
    run p (.fork k a b) ↔ p (.join k (cat a) (cat b)) ∧ run p a ∧ run p b := by
  simp only [run,pieces,top,List.forall_mem_cons,List.forall_mem_append]

theorem back {i j k} (h : Derives (compile g s) i j k) :
    ∃ t, Align s i j t ∧ cat t = k ∧ run (fun r => r ∈ g) t := by
  induction h with
  | @leaf i j k l w =>
    refine ⟨.leaf k (s i j),.leaf l,rfl,?_⟩
    exact fun u m => by rw [List.mem_singleton.mp m]; exact (lexical g s i j k).mp w
  | @pair i m j a b c _ _ e l r =>
    obtain ⟨x,xx,rfl,hx⟩ := l
    obtain ⟨y,yy,rfl,hy⟩ := r
    exact ⟨.fork c x y,.join xx yy,rfl,
      (details _ _ _ _).mpr ⟨(binary g s i m j _ _ _).mp e,hx,hy⟩⟩

theorem forth {i j t} (a : Align (K := K) s i j t) (u : run (fun r => r ∈ g) t) :
    Derives (compile g s) i j (cat t) := by
  induction a with
  | @leaf i j k h => exact .leaf h ((lexical g s i j k).mpr (u _ (self _)))
  | @join i m j k x y _ _ l r =>
    obtain ⟨a,b,c⟩ := (details _ _ _ _).mp u
    exact .pair (l b) (r c) ((binary g s i m j _ _ k).mpr a)

theorem pipeline (D : Tree K V → Prop) (xs : List (Tree K V))
    (clean : ∀ t ∈ xs, D t) (sub : down D) (glue : mix D)
    (attested : ∀ t, D t → top t ∈ learn xs) (i j : Nat) (a : K) :
    a ∈ parse (compile (learn xs) s) i j ↔
      ∃ t, Align s i j t ∧ cat t = a ∧ D t := by
  have sem := (trainingExact D xs clean).mpr ⟨sub,glue,attested⟩
  rw [Forest32.exact]
  constructor
  · intro h
    obtain ⟨t,z,k,u⟩ := back _ _ h
    exact ⟨t,z,k,(sem t).mp u⟩
  · rintro ⟨t,z,rfl,h⟩
    exact forth _ _ z ((sem t).mpr h)
end Compose32

#print axioms Compose32.lexical
#print axioms Compose32.binary
#print axioms Compose32.details
#print axioms Compose32.back
#print axioms Compose32.forth
#print axioms Compose32.pipeline
