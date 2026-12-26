import Compile
namespace Back42
open Source42
variable {X : Type} [DecidableEq X]

/-- Every variable left unconstrained can be assigned false. -/
def fill (p : Term X) (x : X) := decide ((x,true) ∈ p)
def passes (p : Term X) := p.all (fun l => fill p l.1 == l.2)
theorem realize (p : Term X) :
    passes p = true ↔ ∃ t : X → Bool, ∀ l ∈ p, t l.1 = l.2 := by
  simp only [passes,List.all_eq_true,beq_iff_eq]
  constructor
  · exact fun h => ⟨fill p,h⟩
  · rintro ⟨t,h⟩ ⟨x,b⟩ hb
    change decide ((x,true) ∈ p) = b
    cases b with
    | true => exact decide_eq_true hb
    | false =>
      apply decide_eq_false
      intro i
      have e : t x = true := h _ i
      have d : t x = false := h _ hb
      exact Bool.false_ne_true (d.symm.trans e)

def can (a : F X) (v : Bool) := (cubes a v).any passes
theorem solve (a : F X) (v : Bool) : can a v = true ↔ ∃ t, eval t a = v := by
  simp only [can, List.any_eq_true,realize]
  constructor
  · rintro ⟨p,h,t,s⟩
    exact ⟨t,(generate t a v).mp ⟨p,h,s⟩⟩
  · rintro ⟨t,e⟩
    obtain ⟨p,h,s⟩ := (generate t a v).mpr e
    exact ⟨p,h,t,s⟩
def gap (source model : F X) := can (except source model) true
theorem witness (s m : F X) :
    gap s m = true ↔ ∃ t, eval t s = true ∧ eval t m = false := by
  simp only [gap,solve,except,conjunction,eval,Bool.and_eq_true,Bool.not_eq_true']
theorem noGap (s m : F X) :
    gap s m = false ↔ ∀ t, eval t s = true → eval t m = true := by
  constructor
  · intro h t a
    cases b : eval t m with
    | true => rfl
    | false => exact (Bool.false_ne_true (h.symm.trans ((witness s m).mpr ⟨t,a,b⟩))).elim
  · intro h
    cases u : gap s m with
    | false => rfl
    | true =>
      obtain ⟨t,a,b⟩ := (witness s m).mp u
      exact (Bool.false_ne_true (b.symm.trans (h t a))).elim
theorem preciseBoth (s m : F X) :
    gap s m = false ∧ gap m s = false ↔ ∀ t, eval t s = eval t m := by
  rw [noGap,noGap]
  constructor
  · rintro ⟨h,k⟩ t
    cases l : eval t s <;> cases r : eval t m
    · rfl
    · exact l.symm.trans (k t r)
    · exact (h t l).symm.trans r
    · rfl
  · intro h
    exact ⟨fun t e => (h t).symm.trans e,fun t e => (h t).trans e⟩
theorem onlyMissing (f : F X) (r : X → Prop) :
    Env41.uniform (book f) (reports r) ↔
      ∀ x, ¬r x → can (both f (.atom x)) true = false := by
  rw [precise]
  constructor
  · intro h x n
    cases a : can (both f (.atom x)) true with
    | false => rfl
    | true =>
      obtain ⟨t,e⟩ := (solve _ _).mp a
      rw [conjunction, Bool.and_eq_true] at e
      exact (n (h t e.1 x e.2)).elim
  · intro h t e x i
    apply Classical.byContradiction
    intro n
    have j := h x n
    exact Bool.false_ne_true (j.symm.trans ((solve _ _).mpr ⟨t,by rw [conjunction,Bool.and_eq_true]; exact ⟨e,i⟩⟩))

end Back42

#print axioms Back42.realize
#print axioms Back42.solve
#print axioms Back42.witness
#print axioms Back42.noGap
#print axioms Back42.preciseBoth
#print axioms Back42.onlyMissing
