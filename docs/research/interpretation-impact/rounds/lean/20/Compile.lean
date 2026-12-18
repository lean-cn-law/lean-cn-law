namespace Compile20
open Parse20
variable {F H : Type}
def means (v : F → Bool) : Expr F → Prop
  | .leaf f => v f = true
  | .neg a => ¬ means v a
  | .pair .conj a b => means v a ∧ means v b
  | .pair .alt a b => means v a ∨ means v b
  | .pair .exceptIf a b => means v a ∧ ¬ means v b

inductive Core (F : Type) where
  | lit (key : F) (pol : Bool)
  | meet (x y : Core F)
  | union (x y : Core F)

-- Positive/negative polarity drives the De Morgan transformation.
def lower : Bool → Expr F → Core F
  | p, .leaf f => .lit f p
  | p, .neg a => lower (!p) a
  | true, .pair .conj a b => .meet (lower true a) (lower true b)
  | false, .pair .conj a b => .union (lower false a) (lower false b)
  | true, .pair .alt a b => .union (lower true a) (lower true b)
  | false, .pair .alt a b => .meet (lower false a) (lower false b)
  | true, .pair .exceptIf a b => .meet (lower true a) (lower false b)
  | false, .pair .exceptIf a b => .union (lower false a) (lower true b)

def eval (v : F → Bool) : Core F → Bool
  | .lit f p => v f == p
  | .meet a b => eval v a && eval v b
  | .union a b => eval v a || eval v b

theorem dual (v : F → Bool) (x : Expr F) :
    (eval v (lower true x) = true ↔ means v x) ∧
    (eval v (lower false x) = true ↔ ¬ means v x) := by
  induction x with
  | leaf f =>
    simp only [lower,eval,means]
    cases v f <;> decide
  | neg a ih =>
    simp only [lower,means,Bool.not_true,Bool.not_false,ih.1,ih.2]
    by_cases h : means v a <;> simp [h]
  | pair op a b l r =>
    cases op <;> simp only [lower,eval,means,Bool.and_eq_true,Bool.or_eq_true,l.1,l.2,r.1,r.2] <;>
      by_cases ha : means v a <;> by_cases hb : means v b <;> simp [ha,hb]

def atoms : Expr F → List F
  | .leaf f => [f]
  | .neg a => atoms a
  | .pair _ a b => atoms a ++ atoms b

def keys : Core F → List F
  | .lit f _ => [f]
  | .meet a b | .union a b => keys a ++ keys b

theorem order (p : Bool) (a : Expr F) : keys (lower p a) = atoms a := by
  induction a generalizing p with
  | leaf f => rfl
  | neg a ih => exact ih _
  | pair op a b l r => cases op <;> cases p <;> simp only [lower,keys,atoms,l,r]

def build (h : H) (w : List (Tok F)) : Option (H × Core F) :=
  (parse w).map (fun a => (h,lower true a))

theorem accepted (h k : H) (w : List (Tok F)) (z : Core F) :
    build h w = some (k,z) ↔
      h = k ∧ ∃ x, w = encode x ∧ z = lower true x := by
  constructor
  · intro p
    unfold build at p
    cases e : parse w with
    | none => simp [e] at p
    | some x =>
      simp [e] at p
      exact ⟨p.1,x,(parseIff w x).mp e,p.2.symm⟩
  · rintro ⟨rfl,x,rfl,rfl⟩
    simp [build,(parseIff (encode x) x).mpr rfl]

theorem faithful (h k : H) (w : List (Tok F)) (z : Core F)
    (pass : build h w = some (k,z)) :
    h = k ∧ ∃ x, w = encode x ∧ keys z = atoms x ∧
      ∀ v, eval v z = true ↔ means v x := by
  obtain ⟨e,x,t,rfl⟩ := (accepted h k w z).mp pass
  exact ⟨e,x,t,order true x,fun v => (dual v x).1⟩

theorem retainedKeysDoNotSuffice :
    let a : Expr Unit := .leaf ()
    keys (lower true a) = keys (lower true (.neg a)) ∧
      eval (fun _ => true) (lower true a) ≠ eval (fun _ => true) (lower true (.neg a)) :=
  ⟨rfl,by decide⟩
end Compile20

#print axioms Compile20.dual
#print axioms Compile20.order
#print axioms Compile20.accepted
#print axioms Compile20.faithful
#print axioms Compile20.retainedKeysDoNotSuffice
