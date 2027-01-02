namespace Deep36
open FCA36 Probe35
abbrev r (i : Nat) (x : Fact) := v i x = true
def old (t : Row Fact) := t = r 2 ∨ t = r 3
def plus (t : Row Fact) := old t ∨ t = r 4

theorem intersection (x : Fact) : r 4 x ↔ r 2 x ∧ r 3 x := by
  obtain ⟨i,j,k,l⟩ := x
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem notOriginal : ¬old (r 4) := by
  rintro (e|e)
  · have yes : r 4 (true,false,false,true) := e.symm ▸ (by decide : r 2 (true,false,false,true))
    exact (by decide : ¬r 4 (true,false,false,true)) yes
  · have yes : r 4 (true,false,true,false) := e.symm ▸ (by decide : r 3 (true,false,true,false))
    exact (by decide : ¬r 4 (true,false,true,false)) yes

theorem samePositive (x : Row Fact) (a : Fact) :
    impl old x a ↔ impl plus x a := by
  constructor
  · intro h t ht sub
    rcases ht with k|rfl
    · exact h t k sub
    · exact (intersection a).mpr ⟨h _ (Or.inl rfl) (fun u m => ((intersection u).mp (sub u m)).1),
        h _ (Or.inr rfl) (fun u m => ((intersection u).mp (sub u m)).2)⟩
  · exact fun h t ht => h t (Or.inl ht)

theorem allPointwise (x : Fact) (b : Bool) :
    (∃ i ∈ [2,3], v i x = b) ↔ (∃ i ∈ [2,3,4], v i x = b) := by
  obtain ⟨i,j,k,l⟩ := x
  cases i <;> cases j <;> cases k <;> cases l <;> cases b <;> decide

def p : Fact := (true,false,false,true)
def q : Fact := (true,false,true,false)
def premise (a : Fact × Bool) := a = (p,false) ∨ a = (q,false)
def target : Fact × Bool := (p,true)

theorem signedSplit :
    impl (image old) premise target ∧ ¬impl (image plus) premise target := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩ e
    rcases ht with rfl|rfl
    · have h : ¬r 2 p := e (p,false) (Or.inl rfl)
      exact False.elim (h (by decide))
    · have h : ¬r 3 q := e (q,false) (Or.inr rfl)
      exact False.elim (h (by decide))
  · intro h
    have result : r 4 p := h (sign (r 4)) ⟨r 4,Or.inr rfl,rfl⟩ (by
      rintro _ (rfl|rfl)
      · exact (by decide : ¬r 4 p)
      · exact (by decide : ¬r 4 q))
    exact (by decide : ¬r 4 p) result

/-- Deleting any one of these two negative literals allows a surviving witness. -/
theorem witnesses : (¬ r 2 q ∧ r 2 p) ∧ (¬ r 3 p ∧ r 3 q) ∧ (¬r 4 p ∧ ¬r 4 q) := by
  decide
end Deep36

#print axioms Deep36.intersection
#print axioms Deep36.notOriginal
#print axioms Deep36.samePositive
#print axioms Deep36.allPointwise
#print axioms Deep36.signedSplit
#print axioms Deep36.witnesses
