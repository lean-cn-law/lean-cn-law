import Std

namespace Scope60

variable {α β : Type}

/- A blocking condition can itself contain exceptions. -/
inductive Cond (α : Type) where
  | atom (key : α)
  | conj (a b : Cond α)
  | disj (a b : Cond α)
  | neg (a : Cond α)
  | exc (base blocker : Cond α)

def eval (v : α → Bool) : Cond α → Bool
  | .atom k => v k
  | .conj a b => eval v a && eval v b
  | .disj a b => eval v a || eval v b
  | .neg a => !(eval v a)
  | .exc a b => eval v a && !(eval v b)

inductive Polarity where
  | pos
  | neg

def signed : Polarity → Bool → Bool
  | .pos, b => b
  | .neg, b => !b

/- Only literals have a sign in the target language. -/
inductive Nnf (α : Type) where
  | lit (p : Polarity) (key : α)
  | conj (a b : Nnf α)
  | disj (a b : Nnf α)

def run (v : α → Bool) : Nnf α → Bool
  | .lit p k => signed p (v k)
  | .conj a b => run v a && run v b
  | .disj a b => run v a || run v b

def compile : Polarity → Cond α → Nnf α
  | p, .atom k => .lit p k
  | .pos, .conj a b => .conj (compile .pos a) (compile .pos b)
  | .neg, .conj a b => .disj (compile .neg a) (compile .neg b)
  | .pos, .disj a b => .disj (compile .pos a) (compile .pos b)
  | .neg, .disj a b => .conj (compile .neg a) (compile .neg b)
  | .pos, .neg a => compile .neg a
  | .neg, .neg a => compile .pos a
  | .pos, .exc a b => .conj (compile .pos a) (compile .neg b)
  | .neg, .exc a b => .disj (compile .neg a) (compile .pos b)

theorem compile_exact (v : α → Bool) (p : Polarity) (t : Cond α) :
    run v (compile p t) = signed p (eval v t) := by
  induction t generalizing p with
  | atom k => cases p <;> rfl
  | conj a b ha hb =>
    cases p <;> simp only [compile, run, eval, ha, hb, signed] <;>
      cases eval v a <;> cases eval v b <;> rfl
  | disj a b ha hb =>
    cases p <;> simp only [compile, run, eval, ha, hb, signed] <;>
      cases eval v a <;> cases eval v b <;> rfl
  | neg a ha =>
    cases p <;> simp only [compile, eval, ha, signed] <;>
      cases eval v a <;> rfl
  | exc a b ha hb =>
    cases p <;> simp only [compile, run, eval, ha, hb, signed] <;>
      cases eval v a <;> cases eval v b <;> rfl

/- A path's destination is independent of the polarity inside its guard. -/
inductive Side where
  | support
  | reject
  deriving BEq

def other : Side → Side
  | .support => .reject
  | .reject => .support

def hit (check : β → Bool) (q : Side) : List (Side × β) → Bool
  | [] => false
  | r :: rs => ((r.1 == q) && check r.2) || hit check q rs

def query (check : β → Bool) (rs : List (Side × β)) : Bool × Bool :=
  (hit check .support rs, hit check .reject rs)

def prepare (r : Side × Cond α) : Side × Nnf α :=
  (r.1, compile .pos r.2)

theorem hit_exact (v : α → Bool) (q : Side) (rs : List (Side × Cond α)) :
    hit (run v) q (rs.map prepare) = hit (eval v) q rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (((r.1 == q) && run v (compile .pos r.2)) ||
      hit (run v) q (rs.map prepare)) =
      (((r.1 == q) && eval v r.2) || hit (eval v) q rs)
    simp only [compile_exact, signed, ih]

theorem query_exact (v : α → Bool) (rs : List (Side × Cond α)) :
    query (run v) (rs.map prepare) = query (eval v) rs := by
  simp only [query, hit_exact]

theorem drop_inactive (check : β → Bool) (q s : Side) (g : β)
    (pre post : List (Side × β)) (off : ((s == q) && check g) = false) :
    hit check q (pre ++ ((s, g) :: post)) = hit check q (pre ++ post) := by
  induction pre with
  | nil =>
    exact congrArg (fun z : Bool => z || hit check q post) off
  | cons r rs ih =>
    exact congrArg (fun z : Bool => ((r.1 == q) && check r.2) || z) ih

/- An active exception erases exactly this contribution. The opposite bit
   also agrees with its value before the exception was attached. -/
theorem cancel_exact (v : α → Bool) (s : Side) (g e : Cond α)
    (pre post : List (Side × Cond α)) (blocked : eval v e = true) :
    (∀ q : Side, hit (eval v) q (pre ++ ((s, .exc g e) :: post)) =
      hit (eval v) q (pre ++ post)) ∧
    hit (eval v) (other s) (pre ++ ((s, .exc g e) :: post)) =
      hit (eval v) (other s) (pre ++ ((s, g) :: post)) := by
  have erase (q : Side) : hit (eval v) q (pre ++ ((s, .exc g e) :: post)) =
      hit (eval v) q (pre ++ post) := by
    apply drop_inactive
    change ((s == q) && (eval v g && !(eval v e))) = false
    rw [blocked] <;> cases (s == q) <;> cases eval v g <;> rfl
  refine ⟨erase, (erase (other s)).trans ?_⟩
  symm
  apply drop_inactive
  cases s <;> rfl

theorem cancel_witness (s : Side) :
    ∃ (v : Nat → Bool) (g e : Cond Nat),
      eval v g = true ∧ eval v e = true ∧
      hit (eval v) s [(s, g)] = true ∧
      query (eval v) [(s, .exc g e)] = (false, false) := by
  cases s <;> exact ⟨fun _ => true, .atom 0, .atom 1, rfl, rfl, rfl, rfl⟩

/- A deliberately incorrect rewrite, kept separate from compile. -/
def flatExc (a : Cond α) : Cond α → Cond α
  | .exc b c => .exc a (.disj b c)
  | e => .exc a e

def flatten : Cond α → Cond α
  | .atom k => .atom k
  | .conj a b => .conj (flatten a) (flatten b)
  | .disj a b => .disj (flatten a) (flatten b)
  | .neg a => .neg (flatten a)
  | .exc a b => flatExc (flatten a) (flatten b)

theorem flatten_gap (v : α → Bool) (a b c : Cond α) :
    (eval v (.exc a (.exc b c)) != eval v (.exc a (.disj b c))) =
      (eval v a && eval v c) := by
  change ((eval v a && !(eval v b && !(eval v c))) !=
    (eval v a && !(eval v b || eval v c))) = _
  cases eval v a <;> cases eval v b <;> cases eval v c <;> rfl

def nodes : Cond α → Nat
  | .atom _ => 1
  | .conj a b => nodes a + nodes b + 1
  | .disj a b => nodes a + nodes b + 1
  | .neg a => nodes a + 1
  | .exc a b => nodes a + nodes b + 1

theorem nodes_positive (t : Cond α) : 1 ≤ nodes t := by
  cases t <;> exact Nat.succ_le_succ (Nat.zero_le _)

theorem nested_size (a b c : Cond α) : 5 ≤ nodes (.exc a (.exc b c)) :=
  Nat.succ_le_succ (Nat.add_le_add (nodes_positive a)
    (Nat.succ_le_succ (Nat.add_le_add (nodes_positive b) (nodes_positive c))))

theorem flatten_small (t : Cond α) (h : nodes t < 5) : flatten t = t := by
  have parts (i j : Nat) (u : i + j + 1 < 5) : i < 5 ∧ j < 5 := by
    have ij : i + j < 5 := Nat.lt_of_le_of_lt (Nat.le_succ (i + j)) u
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ij,
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ij⟩
  induction t with
  | atom k => rfl
  | conj a b ha hb =>
    have hs := parts (nodes a) (nodes b) h
    rw [flatten, ha hs.1, hb hs.2]
  | disj a b ha hb =>
    have hs := parts (nodes a) (nodes b) h
    rw [flatten, ha hs.1, hb hs.2]
  | neg a ha =>
    rw [flatten, ha (Nat.lt_of_le_of_lt (Nat.le_succ (nodes a)) h)]
  | exc a b ha hb =>
    have hs := parts (nodes a) (nodes b) h
    rw [flatten, ha hs.1, hb hs.2]
    cases b with
    | exc x y => exact False.elim (Nat.not_lt_of_ge (nested_size a x y) h)
    | _ => rfl

def tiny : Cond Unit := .exc (.atom ()) (.exc (.atom ()) (.atom ()))

theorem flatten_witness :
    nodes tiny = 5 ∧ eval (fun _ => true) tiny = true ∧
      eval (fun _ => true) (flatten tiny) = false :=
  ⟨rfl, rfl, rfl⟩

end Scope60

#print axioms Scope60.compile_exact
#print axioms Scope60.hit_exact
#print axioms Scope60.query_exact
#print axioms Scope60.drop_inactive
#print axioms Scope60.cancel_exact
#print axioms Scope60.cancel_witness
#print axioms Scope60.flatten_gap
#print axioms Scope60.nodes_positive
#print axioms Scope60.nested_size
#print axioms Scope60.flatten_small
#print axioms Scope60.flatten_witness
