namespace Parse20
variable {F : Type}
inductive Bin where | conj | alt | exceptIf
  deriving DecidableEq, Repr
inductive Expr (F : Type) where
  | leaf (f : F)
  | neg (x : Expr F)
  | pair (op : Bin) (x y : Expr F)
  deriving Repr
inductive Tok (F : Type) where
  | read (f : F)
  | flip
  | join (op : Bin)
  deriving Repr

def encode : Expr F → List (Tok F)
  | .leaf f => [.read f]
  | .neg x => encode x ++ [.flip]
  | .pair op x y => encode x ++ encode y ++ [.join op]

abbrev Stack (F : Type) := Option (List (Expr F))
def push : Stack F → Tok F → Stack F
  | some s, .read f => some (.leaf f :: s)
  | some (x :: s), .flip => some (.neg x :: s)
  | some (y :: x :: s), .join op => some (.pair op x y :: s)
  | _, _ => none

def parse (w : List (Tok F)) : Option (Expr F) :=
  match w.foldl push (some []) with
  | some [x] => some x
  | _ => none

def rep : List (Expr F) → List (Tok F)
  | [] => []
  | x :: xs => rep xs ++ encode x

theorem shift (a b : List (Expr F)) (t : Tok F) (h : push (some a) t = some b) :
    rep b = rep a ++ [t] := by
  cases t with
  | read f =>
    simp [push] at h
    subst b
    rfl
  | flip =>
    cases a with
    | nil => cases h
    | cons x s =>
      simp [push] at h
      subst b
      simp [rep,encode]
  | join op =>
    cases a with
    | nil => cases h
    | cons y s =>
      cases s with
      | nil => cases h
      | cons x s =>
        simp [push] at h
        subst b
        simp [rep,encode]

theorem dead (w : List (Tok F)) : w.foldl push none = none := by
  induction w with
  | nil => rfl
  | cons t ts ih => cases t <;> exact ih

theorem consumed (w : List (Tok F)) (a b : List (Expr F))
    (h : w.foldl push (some a) = some b) : rep b = rep a ++ w := by
  induction w generalizing a with
  | nil =>
    simp at h
    subst b
    simp
  | cons t w ih =>
    rw [List.foldl_cons] at h
    cases e : push (some a) t with
    | none => rw [e,dead] at h; cases h
    | some c =>
      rw [e] at h
      rw [ih c h,shift a c t e]
      simp

theorem complete (x : Expr F) (s : List (Expr F)) :
    (encode x).foldl push (some s) = some (x :: s) := by
  induction x generalizing s with
  | leaf f => rfl
  | neg x ih =>
    rw [encode,List.foldl_append,ih]
    rfl
  | pair op x y l r =>
    rw [encode,List.foldl_append,List.foldl_append,l,r]
    rfl

theorem parseIff (w : List (Tok F)) (x : Expr F) :
    parse w = some x ↔ w = encode x := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i y e
      have u := consumed w [] [y] e
      cases h
      simpa [rep] using u.symm
    · cases h
  · rintro rfl
    simp [parse,complete]

theorem unique (x y : Expr F) (h : encode x = encode y) : x = y := by
  have a := (parseIff (encode x) x).mpr rfl
  rw [h,(parseIff (encode y) y).mpr rfl] at a
  exact Option.some.inj a.symm
end Parse20

#print axioms Parse20.shift
#print axioms Parse20.dead
#print axioms Parse20.consumed
#print axioms Parse20.complete
#print axioms Parse20.parseIff
#print axioms Parse20.unique
