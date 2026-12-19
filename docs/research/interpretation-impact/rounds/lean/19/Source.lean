namespace Source19
variable {F X I : Type}

inductive Rule (F : Type) where
  | atom (i : F)
  | both (a b : Rule F)
  | any (a b : Rule F)
  | exceptIf (body bar : Rule F)

def eval (g : F → Bool) : Rule F → Bool
  | .atom i => g i
  | .both a b => eval g a && eval g b
  | .any a b => eval g a || eval g b
  | .exceptIf a b => eval g a && !(eval g b)

def reads : Rule F → List F
  | .atom i => [i]
  | .both a b | .any a b | .exceptIf a b => reads a ++ reads b

theorem sufficient (g h : F → Bool) (a : Rule F)
    (same : ∀ i ∈ reads a, g i = h i) : eval g a = eval h a := by
  induction a with
  | atom i => exact same i (by simp [reads])
  | both a b l r | any a b l r | exceptIf a b l r =>
    have u := l (fun i hi => same i (by simp [reads,hi]))
    have v := r (fun i hi => same i (by simp [reads,hi]))
    simp only [eval,u,v]

-- Bracket uncertain atoms. Reversing the bounds for blockers matters.
def bounds (l u : F → Prop) : Rule F → Prop × Prop
  | .atom i => (l i, u i)
  | .both a b => ((bounds l u a).1 ∧ (bounds l u b).1,
                  (bounds l u a).2 ∧ (bounds l u b).2)
  | .any a b => ((bounds l u a).1 ∨ (bounds l u b).1,
                 (bounds l u a).2 ∨ (bounds l u b).2)
  | .exceptIf a b => ((bounds l u a).1 ∧ ¬(bounds l u b).2,
                    (bounds l u a).2 ∧ ¬(bounds l u b).1)

theorem enclosure (l u : F → Prop) (g : F → Bool)
    (atom : ∀ i, (l i → g i = true) ∧ (g i = true → u i)) (a : Rule F) :
    ((bounds l u a).1 → eval g a = true) ∧
    (eval g a = true → (bounds l u a).2) := by
  induction a with
  | atom i => exact atom i
  | both a b l r =>
    simp only [bounds,eval,Bool.and_eq_true]
    exact ⟨fun h => ⟨l.1 h.1,r.1 h.2⟩,fun h => ⟨l.2 h.1,r.2 h.2⟩⟩
  | any a b l r =>
    simp only [bounds,eval,Bool.or_eq_true]
    exact ⟨Or.imp l.1 r.1,Or.imp l.2 r.2⟩
  | exceptIf a b l r =>
    simp only [bounds,eval,Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · intro h
      refine ⟨l.1 h.1, ?_⟩
      cases hb : eval g b with
      | false => rfl
      | true => exact (h.2 (r.2 hb)).elim
    · intro h
      exact ⟨l.2 h.1,fun v => Bool.noConfusion (h.2.symm.trans (r.1 v))⟩

theorem correlation (i : F) :
    let a : Rule F := .exceptIf (.atom i) (.atom i)
    (bounds (fun _ => False) (fun _ => True) a).2 ∧
    ∀ g, eval g a = false := by
  refine ⟨⟨True.intro,id⟩, ?_⟩
  intro g
  simp [eval]

def gate (body : X → Prop) (bar : X → I → Prop) (keep : I → Prop) (x : X) :=
  body x ∧ ¬ ∃ i, keep i ∧ bar x i

theorem exceptionCover (D body : X → Prop) (bar : X → I → Prop) (keep : I → Prop) :
    (∀ x, D x → (gate body bar keep x ↔ gate body bar (fun _ => True) x)) ↔
    ∀ x, D x → body x → (∃ i, bar x i) → ∃ i, keep i ∧ bar x i := by
  constructor
  · intro h x d b e
    apply Classical.byContradiction
    intro n
    obtain ⟨i,hi⟩ := e
    exact ((h x d).mp ⟨b,n⟩).2 ⟨i,trivial,hi⟩
  · intro h x d
    constructor
    · rintro ⟨b,n⟩
      exact ⟨b,fun ⟨i,_,v⟩ => n (h x d b ⟨i,v⟩)⟩
    · rintro ⟨b,n⟩
      exact ⟨b,fun ⟨i,_,v⟩ => n ⟨i,trivial,v⟩⟩

theorem pathCover (D body : X → Prop) (bar : X → I → Prop) (keep : I → Prop) :
    (∀ x, D x → body x → ∀ i, (keep i ∧ bar x i ↔ bar x i)) ↔
    ∀ i, (∃ x, D x ∧ body x ∧ bar x i) → keep i := by
  constructor
  · rintro h i ⟨x,d,b,v⟩
    exact ((h x d b i).mpr v).1
  · intro h x d b i
    exact ⟨And.right,fun v => ⟨h i ⟨x,d,b,v⟩,v⟩⟩
end Source19

#print axioms Source19.sufficient
#print axioms Source19.enclosure
#print axioms Source19.correlation
#print axioms Source19.exceptionCover
#print axioms Source19.pathCover
