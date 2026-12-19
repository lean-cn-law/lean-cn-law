import Bands59
namespace Cache59
open Surface59 Grammar59 Chart59 Inside59 Local58
-- First-order storage. Each closed row is materialized before it can serve as an argument.
inductive Store where
  | start
  | layer (k : Nat) (row : List Cell) (older : Store)
def get : Store → Table
  | .start => fun _ _ => []
  | .layer k row older => fun i n => if n = k then row[i]?.getD [] else get older i n
def fill (g : Lang) (src : Txt) : Nat → Store
  | 0 => .start
  | n+1 =>
    let old := fill g src n
    let row := (List.range (src.length+1)).map fun i =>
      if i+(n+1) ≤ src.length then step g (get old) i ((src.drop i).take (n+1)) else []
    .layer (n+1) row old
def cached (g : Lang) (src : Txt) := get (fill g src src.length) 0 src.length

theorem agree (g : Lang) (src : Txt) (n : Nat) :
    get (fill g src n) = chart g src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fill,get,chart,roll,ih]

theorem same (g : Lang) (src : Txt) :
    cached g src = classes g src := by rw [cached,agree]; rfl

theorem certified (g : Lang) (src : Txt) (kept : List Addr) :
    (cached g src ≠ [] ∧ cached g src ⊆ kept) ↔
      (∃ f, Parses g 0 src f) ∧
        ∀ f, Parses g 0 src f → Depends kept (Leaf59.eval f) := by
  rw [same,nonempty,minimum]
end Cache59
#print axioms Cache59.agree
#print axioms Cache59.same
#print axioms Cache59.certified
