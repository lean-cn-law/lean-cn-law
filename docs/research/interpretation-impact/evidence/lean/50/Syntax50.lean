import Prior48
namespace Syntax50
open Text31
variable {K : Type}
inductive Mark (K : Type) where
  | name (k : K)
  | con | dis | exc | alt | neg
  deriving DecidableEq, Repr

/-- A controlled surface without implicit precedence. -/
def spell : Cue K → List (Mark K)
  | .fact k => [.name k]
  | .negative p => .neg :: spell p
  | .both p q => spell p ++ .con :: spell q
  | .either p q => spell p ++ .dis :: spell q
  | .exception p q => spell p ++ .exc :: spell q
  | .sole p q => spell p ++ .alt :: spell q

def cuts {T : Type} : List T → List (List T × T × List T)
  | [] => []
  | a::w => ([],a,w) :: (cuts w).map (fun b => (a::b.1,b.2))

theorem cutsSpec {T : Type} (w l : List T) (op : T) (r : List T) :
    (l,op,r) ∈ cuts w ↔ l ++ op::r = w := by
  induction w generalizing l with
  | nil => cases l <;> simp [cuts]
  | cons a w ih =>
    cases l with
    | nil => simp [cuts]
    | cons h t =>
      simp only [cuts,List.mem_cons,List.mem_map,Prod.mk.injEq,List.cons_append,
        List.cons.injEq,List.cons_ne_nil,false_and,false_or]
      constructor
      · rintro ⟨⟨u,i,v⟩,m,e⟩
        simp only [Prod.mk.injEq] at e
        obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
        exact ⟨rfl,(ih _).mp m⟩
      · rintro ⟨rfl,d⟩
        exact ⟨(t,op,r),(ih _).mpr d,⟨rfl,rfl⟩,rfl⟩

def joiner (p q : Cue K) : Mark K → List (Cue K)
  | .con => [.both p q]
  | .dis => [.either p q]
  | .exc => [.exception p q]
  | .alt => [.sole p q]
  | _ => []

def leaf : List (Mark K) → List (Cue K)
  | [.name k] => [.fact k]
  | _ => []

def unary (go : List (Mark K) → List (Cue K)) : List (Mark K) → List (Cue K)
  | .neg :: u => (go u).map Cue.negative
  | _ => []

def forks (go : List (Mark K) → List (Cue K)) (w : List (Mark K)) :=
  (cuts w).flatMap fun z =>
    (go z.1).flatMap fun p => (go z.2.2).flatMap fun q => joiner p q z.2.1

def parse : Nat → List (Mark K) → List (Cue K)
  | 0, _ => []
  | n+1, w => leaf w ++ unary (parse n) w ++ forks (parse n) w

theorem leafOk (w : List (Mark K)) (c : Cue K) (m : c ∈ leaf w) : spell c = w := by
  unfold leaf at m
  split at m
  · cases List.mem_singleton.mp m; rfl
  · cases m

theorem sound (n : Nat) (w : List (Mark K)) (c : Cue K) (m : c ∈ parse n w) :
    spell c = w := by
  induction n generalizing w c with
  | zero => cases m
  | succ n ih =>
    rw [parse,List.mem_append,List.mem_append] at m
    rcases m with (a|a)|a
    · exact leafOk w c a
    · unfold unary at a
      split at a
      · obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
        rw [spell,ih _ _ h]
      · cases a
    · obtain ⟨⟨u,o,v⟩,h,j⟩ := List.mem_flatMap.mp a
      obtain ⟨p,hp,b⟩ := List.mem_flatMap.mp j
      obtain ⟨q,hq,d⟩ := List.mem_flatMap.mp b
      have ep : spell p = u := ih _ _ hp
      have eq : spell q = v := ih _ _ hq
      have e := (cutsSpec w u o v).mp h
      change c ∈ joiner p q o at d
      cases o <;> simp only [joiner,List.mem_singleton,List.not_mem_nil] at d <;>
        first | contradiction | (subst c; rw [spell,ep,eq,e])

theorem binary (p q c : Cue K) (o : Mark K)
    (j : c ∈ joiner p q o) (s : spell c = spell p ++ o::spell q)
    (ip : ∀ n, (spell p).length ≤ n → p ∈ parse n (spell p))
    (iq : ∀ n, (spell q).length ≤ n → q ∈ parse n (spell q))
    (n : Nat) (le : (spell c).length ≤ n) : c ∈ parse n (spell c) := by
  rw [s] at le ⊢
  simp only [List.length_append,List.length_cons] at le
  cases n with
  | zero => omega
  | succ n =>
    rw [parse,List.mem_append]
    refine Or.inr (List.mem_flatMap.mpr ⟨(spell p,o,spell q),(cutsSpec _ _ _ _).mpr rfl,?_⟩)
    exact List.mem_flatMap.mpr ⟨p,ip n (by omega),List.mem_flatMap.mpr ⟨q,iq n (by omega),j⟩⟩

theorem complete (c : Cue K) (n : Nat) (le : (spell c).length ≤ n) :
    c ∈ parse n (spell c) := by
  induction c generalizing n with
  | fact k =>
    cases n with
    | zero => cases le
    | succ n => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (.inl List.mem_cons_self)))
  | negative p ih =>
    rw [spell,List.length_cons] at le
    cases n with
    | zero => omega
    | succ n =>
      rw [parse,spell,List.mem_append,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨p,ih n (by omega),rfl⟩))
  | both p q ip iq => exact binary p q _ .con List.mem_cons_self rfl ip iq n le
  | either p q ip iq => exact binary p q _ .dis List.mem_cons_self rfl ip iq n le
  | exception p q ip iq => exact binary p q _ .exc List.mem_cons_self rfl ip iq n le
  | sole p q ip iq => exact binary p q _ .alt List.mem_cons_self rfl ip iq n le

theorem forest (w : List (Mark K)) (c : Cue K) :
    c ∈ parse w.length w ↔ spell c = w := by
  constructor
  · exact sound _ _ _
  · intro h
    subst w
    exact complete c _ (Nat.le_refl _)
end Syntax50

#print axioms Syntax50.cutsSpec
#print axioms Syntax50.leafOk
#print axioms Syntax50.sound
#print axioms Syntax50.binary
#print axioms Syntax50.complete
#print axioms Syntax50.forest
