namespace Methods18
variable {R Q A : Type}
def alarm (d : Bool × R → Prop) := ∃ r, d (false,r) ∧ d (true,r)
def block (r : R) (i : Bool × R) := i.2 = r
theorem single (i : Bool × R) : ¬ alarm (fun j => j = i) := by
  rintro ⟨r,h,g⟩
  have t := h.trans g.symm
  have e : false = true := congrArg Prod.fst t
  cases e
theorem joint (r : R) : alarm (block r) := ⟨r,rfl,rfl⟩
theorem separate (r s : R) (d : r ≠ s) (i : Bool × R) : ¬(block r i ∧ block s i) :=
  fun h => d (h.1.symm.trans h.2)
theorem minimal (d : Bool × R → Prop) :
    alarm d ↔ ∃ r, ∀ i, block r i → d i := by
  constructor
  · rintro ⟨r,h,g⟩
    refine ⟨r,?_⟩
    rintro ⟨b,t⟩ e
    change t = r at e
    subst t
    cases b
    · exact h
    · exact g
  · rintro ⟨r,p⟩
    exact ⟨r,p _ rfl,p _ rfl⟩
def fits (f : R → Q → A) (target : Q → A) (qs : List Q) (r : R) :=
  ∀ q ∈ qs, f r q = target q
theorem certificate (f : R → Q → A) (target : Q → A) (qs : List Q) (comp : R → Prop) :
    (¬ ∃ r, comp r ∧ fits f target qs r) ↔
    ∀ r, comp r → ∃ q ∈ qs, f r q ≠ target q := by
  constructor
  · intro no r h
    exact Classical.byContradiction (fun n =>
      no ⟨r,h,fun q m => Classical.byContradiction (fun v => n ⟨q,m,v⟩)⟩)
  · rintro h ⟨r,m,g⟩
    obtain ⟨q,w,v⟩ := h r m
    exact v (g q w)
theorem project (f : R → Q → A) (target : Q → A) (qs : List Q) (comp : R → Prop)
    (h : ∃ r, comp r ∧ fits f target qs r) :
    ∀ q ∈ qs, ∃ r, comp r ∧ f r q = target q := by
  obtain ⟨r,m,g⟩ := h
  exact fun q i => ⟨r,m,g q i⟩
end Methods18

#print axioms Methods18.single
#print axioms Methods18.joint
#print axioms Methods18.separate
#print axioms Methods18.minimal
#print axioms Methods18.certificate
#print axioms Methods18.project
