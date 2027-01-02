import Transfer

namespace Safe46
variable {W I V : Type}

-- A probe must be attainable. Its passing must dominate all attainable
-- comparisons. This is equivalent to exact reuse for a currently valid slot.
theorem dominating_iff (t : Ticket W I V) (D : W → Prop) (i : I)
    (x : W) (dx : D x) (v : t.valid i) :
    (Clear t D i ↔ t.old i = t.fresh x i) ↔
    (t.old i = t.fresh x i → ∀ w, D w → t.old i = t.fresh w i) :=
  ⟨fun exactRow same => (exactRow.mpr same).2.2,
    fun dominates => ⟨fun h => h.2.2 x dx,
      fun same => ⟨⟨x,dx⟩,v,dominates same⟩⟩⟩

-- For this monotone predicate in its first argument the old answer chooses
-- the demanding end of a nonempty family. The family may have holes.
def cutTicket (prior age : Nat) : Ticket Nat Unit Bool :=
  ⟨fun _ => threshold prior age, fun b _ => threshold b age, fun _ => True⟩

def probeCut (prior age lo hi : Nat) : Nat := if prior ≤ age then hi else lo

theorem extreme (prior age lo hi : Nat) (D : Nat → Prop)
    (left : D lo) (right : D hi)
    (encloses : ∀ b, D b → lo ≤ b ∧ b ≤ hi) :
    Clear (cutTicket prior age) D () ↔
      threshold prior age = threshold (probeCut prior age lo hi) age := by
  have inside : D (probeCut prior age lo hi) := by
    unfold probeCut
    split
    · exact right
    · exact left
  apply (dominating_iff (cutTicket prior age) D () _ inside trivial).2
  intro same b db
  obtain ⟨l,h⟩ := encloses b db
  by_cases priorAnswer : prior ≤ age
  · have hh : hi ≤ age := by
      simpa [cutTicket,threshold,probeCut,priorAnswer] using same
    have hb : b ≤ age := Nat.le_trans h hh
    simp [cutTicket,threshold,priorAnswer,hb]
  · have ll : age < lo := by
      simpa [cutTicket,threshold,probeCut,priorAnswer] using same
    have hb : ¬ b ≤ age := by omega
    simp [cutTicket,threshold,priorAnswer,hb]

def once (prior age lo hi : Nat) : Bool :=
  threshold prior age == threshold (probeCut prior age lo hi) age

theorem once_exact (prior age lo hi : Nat) (D : Nat → Prop)
    (left : D lo) (right : D hi)
    (encloses : ∀ b, D b → lo ≤ b ∧ b ≤ hi) :
    once prior age lo hi = true ↔ Clear (cutTicket prior age) D () := by
  rw [extreme prior age lo hi D left right encloses]
  simp [once]

-- Neither fixed end works uniformly, even for this monotone rule.
theorem wrong_side :
    threshold 14 13 = threshold 16 13 ∧ once 14 13 12 16 = false ∧
    threshold 14 15 = threshold 12 15 ∧ once 14 15 12 16 = false := by decide

-- A hole in the output, not merely a hole in the feasible domain.
theorem exception_inside :
    let rule := fun b : Nat => decide (b ≠ 14)
    rule 12 = true ∧ rule 16 = true ∧ rule 14 = false := by decide

-- If only bounds on the family are known, checking an outside extreme may
-- cause extra work. A failure at an unrealizable bound is not a real change.
theorem outside_edge :
    Clear (cutTicket 14 13) (fun b => b = 14 ∨ b = 16) () ∧
      once 14 13 12 16 = false := by
  refine ⟨?_,by decide⟩
  apply (once_exact 14 13 14 16 _ (.inl rfl) (.inr rfl) ?_).mp
  · decide
  · rintro b (rfl|rfl) <;> decide
end Safe46
