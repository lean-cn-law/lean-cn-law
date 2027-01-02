namespace Lex22
variable {A T : Type}
abbrev Part (A T : Type) := List A × T
def spells (dict : List (Part A T)) (w : List A) (p : List (Part A T)) :=
  (∀ a ∈ p, a ∈ dict ∧ a.1 ≠ []) ∧ p.flatMap Prod.fst = w

def paths [DecidableEq A] (dict : List (Part A T)) (w : List A) :
    Nat → List (List (Part A T))
  | 0 => if w = [] then [[]] else []
  | n+1 =>
      (if w = [] then [[]] else []) ++
      dict.flatMap (fun a =>
        if a.1 ≠ [] ∧ w.take a.1.length = a.1 then
          (paths dict (w.drop a.1.length) n).map (List.cons a) else [])

theorem peel (a : Part A T) (p : List (Part A T)) (dict : List (Part A T)) (w : List A) :
    spells dict w (a::p) ↔
    a ∈ dict ∧ a.1 ≠ [] ∧ w.take a.1.length = a.1 ∧ spells dict (w.drop a.1.length) p := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨m,e⟩ := h a (by simp)
    exact ⟨m,e,by simp,fun x q => h x (by simp [q]),by simp⟩
  · rintro ⟨m,e,t,h,f⟩
    refine ⟨?_,?_⟩
    · intro x b
      rcases List.mem_cons.mp b with rfl | z
      · exact ⟨m,e⟩
      · exact h x z
    · rw [List.flatMap_cons, f]
      exact (congrArg (fun u => u ++ w.drop a.1.length) t.symm).trans (List.take_append_drop _ _)

theorem bounded [DecidableEq A] (dict : List (Part A T)) (w : List A)
    (p : List (Part A T)) (n : Nat) :
    p ∈ paths dict w n ↔ spells dict w p ∧ p.length ≤ n := by
  induction n generalizing p w with
  | zero =>
    by_cases h : w = [] <;> cases p <;> simp [paths,h,spells,Ne.symm]
  | succ n ih =>
    cases p with
    | nil =>
      by_cases h : w = [] <;> simp [paths,h,spells,List.mem_flatMap]
    | cons a p =>
      rw [paths,List.mem_append,peel]
      have h : a :: p ∉ (if w = [] then [[]] else []) := by split <;> simp
      simp only [h,false_or,List.mem_flatMap,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨b,mb,q⟩
        split at q
        · rename_i e
          obtain ⟨z,k,hz⟩ := List.mem_map.mp q
          obtain ⟨rfl,rfl⟩ := List.cons.inj hz
          exact ⟨⟨mb,e.1,e.2,((ih _ _).mp k).1⟩,((ih _ _).mp k).2⟩
        · simp at q
      · rintro ⟨⟨m,e,t,u⟩,v⟩
        refine ⟨a,m,?_⟩
        rw [ite_eq_left ⟨e,t⟩]
        exact List.mem_map.mpr ⟨p,(ih _ _).mpr ⟨u,v⟩,rfl⟩

theorem cost (dict : List (Part A T)) (w : List A) (p : List (Part A T))
    (h : spells dict w p) : p.length ≤ w.length := by
  induction p generalizing w with
  | nil => simp
  | cons a p ih =>
    obtain ⟨_,e,t,u⟩ := (peel a p dict w).mp h
    have q := ih _ u
    have k := congrArg List.length t
    have j := List.length_pos_iff.mpr e
    simp only [List.length_take,List.length_drop,List.length_cons] at q k ⊢
    omega

theorem full [DecidableEq A] (dict : List (Part A T)) (w : List A) (p : List (Part A T)) :
    p ∈ paths dict w w.length ↔ spells dict w p :=
  (bounded _ _ _ _).trans ⟨And.left,fun h => ⟨h,cost _ _ _ h⟩⟩

def generate [DecidableEq A] {B : Type} (dict : List (Part A T)) (w : List A)
    (read : List T → List B) :=
  (paths dict w w.length).flatMap (fun p => read (p.map Prod.snd))

theorem exactRead [DecidableEq A] {B : Type} (dict : List (Part A T)) (w : List A)
    (read : List T → List B) (b : B) :
    b ∈ generate dict w read ↔
    ∃ p, spells dict w p ∧ b ∈ read (p.map Prod.snd) := by
  simp only [generate,List.mem_flatMap,full]

theorem textAlone :
    let a : Part Bool Bool := ([true],true)
    let b : Part Bool Bool := ([true],false)
    let read := fun x : List Bool => x
    true ∈ generate [a] [true] read ∧ false ∉ generate [a] [true] read ∧
      false ∈ generate [a,b] [true] read := by decide
end Lex22

#print axioms Lex22.peel
#print axioms Lex22.bounded
#print axioms Lex22.cost
#print axioms Lex22.full
#print axioms Lex22.exactRead
#print axioms Lex22.textAlone
