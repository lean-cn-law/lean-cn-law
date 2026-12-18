namespace Lex35
variable {A T : Type} [DecidableEq A]
def spell (w : T → List A) (ts : List T) := ts.flatMap w
def allowed (d : List T) (w : T → List A) (ts : List T) :=
  ∀ t ∈ ts, t ∈ d ∧ w t ≠ []

def scan (d : List T) (w : T → List A) : Nat → List A → List (List T)
  | 0, s => if s = [] then [[]] else []
  | n+1, s => (if s = [] then [[]] else []) ++
      d.flatMap fun t =>
        if w t ≠ [] ∧ s.take (w t).length = w t then
          (scan d w n (s.drop (w t).length)).map (t :: ·)
        else []

omit [DecidableEq A] in
theorem headOK (a b s : List A) :
    (s.take a.length = a ∧ b = s.drop a.length) ↔ a ++ b = s := by
  constructor
  · rintro ⟨eq,rfl⟩
    exact (congrArg (· ++ s.drop a.length) eq.symm).trans (List.take_append_drop _ _)
  · rintro rfl
    simp

theorem limit (d : List T) (w : T → List A) (n : Nat) (s : List A) (ts : List T) :
    ts ∈ scan d w n s ↔ ts.length ≤ n ∧ allowed d w ts ∧ spell w ts = s := by
  induction n generalizing s ts with
  | zero =>
    cases ts <;> simp [scan,allowed,spell,eq_comm]
  | succ n ih =>
    cases ts with
    | nil =>
      simp only [scan,List.mem_append,List.mem_flatMap]
      simp [allowed,spell,eq_comm]
    | cons t ts =>
      have he : t :: ts ∉ (if s = [] then ([[]] : List (List T)) else []) := by
        split <;> simp
      rw [scan,List.mem_append,or_iff_right he,List.mem_flatMap]
      constructor
      · rintro ⟨u,mem,step⟩
        split at step
        · rename_i guard
          obtain ⟨tail,sub,e⟩ := List.mem_map.mp step
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          obtain ⟨ln,ok,eq⟩ := (ih _ _).mp sub
          refine ⟨Nat.succ_le_succ ln,?_,(headOK _ _ _).mp ⟨guard.2,eq⟩⟩
          simpa [allowed] using And.intro (And.intro mem guard.1) ok
        · simp at step
      · rintro ⟨ln,ok,eq⟩
        have ht := ok t (by simp)
        have tail : allowed d w ts := fun a m => ok a (List.mem_cons_of_mem _ m)
        have pre := (headOK (w t) (spell w ts) s).mpr eq
        refine ⟨t,ht.1,?_⟩
        rw [ite_eq_left ⟨ht.2,pre.1⟩,List.mem_map]
        exact ⟨ts,(ih _ _).mpr ⟨Nat.le_of_succ_le_succ ln,tail,pre.2⟩,rfl⟩

omit [DecidableEq A] in
theorem wordBound (d : List T) (w : T → List A) (ts : List T) (h : allowed d w ts) :
    ts.length ≤ (spell w ts).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have p := List.length_pos_iff.mpr (h t (by simp)).2
    have q := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    change ts.length + 1 ≤ (w t ++ spell w ts).length
    rw [List.length_append]
    omega

theorem exactScan (d : List T) (w : T → List A) (s : List A) (ts : List T) :
    ts ∈ scan d w s.length s ↔ allowed d w ts ∧ spell w ts = s := by
  rw [limit]
  exact ⟨And.right,fun h => ⟨h.2 ▸ wordBound d w ts h.1,h⟩⟩
end Lex35

#print axioms Lex35.headOK
#print axioms Lex35.limit
#print axioms Lex35.wordBound
#print axioms Lex35.exactScan
