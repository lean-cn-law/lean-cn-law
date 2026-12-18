namespace Text31
open Atom28
inductive Mode where
  | duty | deniedGround | permission | usualPermission | usualDenial
  deriving DecidableEq, Repr
inductive Target where
  | stop | objection | reduction | excessFinding | incomeReference
  deriving DecidableEq, Repr
structure Head where
  source : String
  mode : Mode
  target : Target
  deriving DecidableEq, Repr

inductive Cue (A : Type) where
  | fact (a : A)
  | both (a b : Cue A)
  | either (a b : Cue A)
  | exception (main except : Cue A)
  | sole (reason alternative : Cue A)
  | negative (a : Cue A)

variable {A : Type}
def means (x : A → Bool) : Cue A → Prop
  | .fact k => x k = true
  | .both a b => means x a ∧ means x b
  | .either a b => means x a ∨ means x b
  | .exception a b => means x a ∧ ¬means x b
  | .sole a b => means x a ∧ ¬means x b
  | .negative a => ¬means x a

def lower : Cue A → Expr A
  | .fact k => .atom k
  | .both a b => .conj (lower a) (lower b)
  | .either a b => .alt (lower a) (lower b)
  | .exception a b | .sole a b => .conj (lower a) (.neg (lower b))
  | .negative a => .neg (lower a)

theorem faithful (x : A → Bool) (a : Cue A) : eval x (lower a) = true ↔ means x a := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  induction a <;> simp only [lower, means, eval, Bool.and_eq_true, Bool.or_eq_true, *]

def compile (r : Head × Cue A) := (r.1,lower r.2)
def hit (x : A → Bool) (rows : List (Head × Expr A)) (h : Head) :=
  ∃ e, (h,e) ∈ rows ∧ eval x e = true
theorem exact (x : A → Bool) (rs : List (Head × Cue A)) (h : Head) :
    hit x (rs.map compile) h ↔ ∃ c, (h,c) ∈ rs ∧ means x c := by
  constructor
  · rintro ⟨e,m,p⟩
    obtain ⟨⟨t,c⟩,k,u⟩ := List.mem_map.mp m
    change (t,lower c) = (h,e) at u
    cases u
    exact ⟨c,k,(faithful _ _).mp p⟩
  · rintro ⟨c,k,p⟩
    exact ⟨_,List.mem_map.mpr ⟨(h,c),k,rfl⟩,(faithful _ _).mpr p⟩

theorem changedHead (x : A → Bool) (c : Cue A) (h g : Head) (d : h ≠ g)
    (a : means x c) :
    hit x [compile (h,c)] h ∧ ¬hit x [compile (g,c)] h := by
  refine ⟨⟨lower c,List.mem_cons_self,(faithful _ _).mpr a⟩,?_⟩
  rintro ⟨e,k,_⟩
  exact d (congrArg Prod.fst (List.mem_singleton.mp k))

theorem ignoredMode :
    let a : Head := ⟨"65.3",.usualDenial,.reduction⟩
    let b : Head := ⟨"65.3",.duty,.reduction⟩
    a.target = b.target ∧ a.source = b.source ∧ a ≠ b := by decide
theorem guardOnly (a b : Cue A) :
    lower (.sole a b) = lower (.exception a b) ∧ (Cue.sole a b) ≠ Cue.exception a b := by
  refine ⟨rfl,?_⟩
  intro h
  cases h
end Text31

#print axioms Text31.faithful
#print axioms Text31.exact
#print axioms Text31.changedHead
#print axioms Text31.ignoredMode
#print axioms Text31.guardOnly
