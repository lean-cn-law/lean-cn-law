namespace Purpose26
open CnLaw.Interpretation Cover26 Shadow26
variable {X : Type}
def graph (d : Nat) (c : Candidate X) (p : X × Bool) :=
  c.eligibleAt d p.1 ∧ (c.holds p.1 ↔ p.2 = true)
theorem availability (d : Nat) (c : Candidate X) (x : X) :
    c.eligibleAt d x ↔ ∃ b, graph d c (x,b) := by
  constructor
  · intro h
    by_cases q : c.holds x
    · exact ⟨true,h,iff_of_true q rfl⟩
    · exact ⟨false,h,iff_of_false q Bool.false_ne_true⟩
  · exact fun ⟨_,h,_⟩ => h

theorem sameView (d e : Nat) (c f : Candidate X) :
    (∀ p, graph d c p ↔ graph e f p) ↔
      (∀ x, c.eligibleAt d x ↔ f.eligibleAt e x) ∧
        EquivalentOn (c.eligibleAt d) c.holds f.holds := by
  constructor
  · intro h
    constructor
    · intro x
      simp only [availability d c x,availability e f x,h]
    · intro x g
      obtain ⟨b,_,u⟩ := (availability d c x).mp g
      exact u.trans (((h (x,b)).mp ⟨g,u⟩).2.symm)
  · rintro ⟨t,r⟩ ⟨x,b⟩
    exact ⟨fun ⟨g,u⟩ => ⟨(t x).mp g,(r x g).symm.trans u⟩,
      fun ⟨g,u⟩ => ⟨(t x).mpr g,(r x ((t x).mpr g)).trans u⟩⟩

theorem renamed (c : Candidate X) (d : Nat) (label : String) :
    ∀ p, graph d c p ↔ graph d {c with id := label} p := fun _ => Iff.rfl

theorem outVsFalse (d : Nat) (c : Candidate X) (x : X)
    (g : c.eligibleAt d x) (h : ¬ c.holds x) :
    graph d c (x,false) ∧ ¬ graph d {c with applies := fun _ => False} (x,false) :=
  ⟨⟨g,iff_of_false h Bool.false_ne_true⟩,fun p => p.1.2.2⟩

-- A priority fact must be supplied separately from mere incompatibility.
structure Defeat (T : Type) where
  inside : T → Prop
  incompatible : T → Prop
  priority : T → Prop
def beats (q : Defeat X) (x : X) := q.inside x ∧ q.incompatible x ∧ q.priority x
theorem lackPriority (old : X → Prop) (q : Defeat X) (x : X)
    (present : old x) (n : ¬ q.priority x) : remain old (beats q) x :=
  ⟨present,fun v => n v.2.2⟩
theorem priorityGap (old : X → Prop) (q : Defeat X) (x : X)
    (h : old x) (w : ∀ y, old y → q.inside y ∧ q.incompatible y) :
    gone old (beats {q with priority := fun _ => True}) ∧
    ¬ gone old (beats {q with priority := fun _ => False}) := by
  refine ⟨(noResidual _ _).mpr ⟨⟨x,h⟩,?_⟩,?_⟩
  · exact fun y v => ⟨(w y v).1,(w y v).2,trivial⟩
  · exact fun f => f.2 ⟨x,h,fun u => u.2.2⟩
theorem conditionalBlock :
    gone (fun _ : Bool => True) (unionOf (fun i x => x = i) (fun _ => True)) ∧
    (∀ i : Bool, ¬ gone (fun _ : Bool => True) (fun x => x = i)) := by
  refine ⟨(noResidual _ _).mpr ⟨⟨true,trivial⟩,fun x _ => ⟨x,trivial,rfl⟩⟩,?_⟩
  exact switching.2
end Purpose26

#print axioms Purpose26.availability
#print axioms Purpose26.sameView
#print axioms Purpose26.renamed
#print axioms Purpose26.outVsFalse
#print axioms Purpose26.lackPriority
#print axioms Purpose26.priorityGap
#print axioms Purpose26.conditionalBlock
