namespace Thin17
open Ground17 Space17
variable {A I : Type}
def Provides (xs : List A) (b : List (Rule A)) :=
  ∀ x ∈ xs, Proved b x
def Core (feasible : List (Rule A) → Prop) (xs : List A) (b : List (Rule A)) :=
  feasible b ∧ Provides xs b ∧
  ∀ c, feasible c → Incl c b → Provides xs c → b.length ≤ c.length
-- Descent is *inside* the actual feasible family, not in an independent powerset.
theorem thin (feasible : List (Rule A) → Prop) (xs : List A)
    (b : List (Rule A)) (ok : feasible b) (p : Provides xs b) :
    ∃ c, Incl c b ∧ Core feasible xs c := by
  have aux (n : Nat) (w : List (Rule A)) (h : feasible w) (g : Provides xs w)
      (k : w.length < n) : ∃ c, Incl c w ∧ Core feasible xs c := by
    induction n generalizing w with
    | zero => omega
    | succ n ih =>
      by_cases good : Core feasible xs w
      · exact ⟨w,fun _ e => e,good⟩
      have shorter : ∃ c, feasible c ∧ Incl c w ∧ Provides xs c ∧ c.length < w.length := by
        apply Classical.byContradiction
        intro no
        exact good ⟨h,g,fun c a d t => Nat.le_of_not_gt (fun z => no ⟨c,a,d,t,z⟩)⟩
      obtain ⟨c,hc,m,pc,lt⟩ := shorter
      obtain ⟨v,u,d⟩ := ih c hc pc (by omega)
      exact ⟨v,fun x a => m x (u x a),d⟩
  exact aux (b.length+1) b ok p (by omega)

theorem exactMay (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (feasible : List (Rule A) → Prop) (xs : List A) :
    (∃ b, feasible b ∧ LegalIn tag keys vs b xs) ↔
    xs.map tag = keys.map some ∧
      ∃ c, Core feasible xs c ∧ ¬Blocks (Proved c) vs xs := by
  constructor
  · rintro ⟨b,h,e,p,n⟩
    obtain ⟨c,le,d⟩ := thin feasible xs b h p
    refine ⟨e,c,d,?_⟩
    rintro ⟨r,m,j,t⟩
    exact n ⟨r,m,extend le _ j,t⟩
  · rintro ⟨e,c,d,n⟩
    exact ⟨c,d.1,e,d.2.1,n⟩

-- A global minimum is not enough. The shortest route is defeated.
def sink : List (Rule Bool) := [⟨1,[],true⟩,⟨2,[],false⟩]
def longer : List (Rule Bool) := [⟨3,[],true⟩,⟨4,[true],true⟩,⟨5,[true],true⟩]
def options (b : List (Rule Bool)) := b = sink ∨ b = longer
theorem bothMinimal :
    Core options [true] sink ∧ Core options [true] longer := by
  constructor
  · refine ⟨.inl rfl,?_,?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact (closeIff _ _).mp (by decide)
    · rintro c (rfl|rfl) _ _ <;> decide
  · refine ⟨.inr rfl,?_,?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact (closeIff _ _).mp (by decide)
    · rintro c (rfl|rfl) h _
      · have m := h ⟨1,[],true⟩ (by simp [sink])
        simp [longer] at m
      · exact Nat.le_refl _
theorem shortestFails :
    sink.length < longer.length ∧
    true ∈ close sink ∧ true ∈ close longer ∧
    [true] ∉ generate Interval17.slot [()] Interval17.veto sink ∧
    [true] ∈ generate Interval17.slot [()] Interval17.veto longer := by decide
end Thin17

#print axioms Thin17.thin
#print axioms Thin17.exactMay
#print axioms Thin17.shortestFails
