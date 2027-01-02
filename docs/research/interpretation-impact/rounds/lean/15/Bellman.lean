namespace Bellman
open Adaptive
variable {X I Y : Type}
variable (read : X → I → Bool) (out : X → Y)
def child (xs : List X) (i : I) (b : Bool) :=
  xs.filter (fun x => read x i == b)
def varies (xs : List X) := ∃ x ∈ xs, ∃ y ∈ xs, out x ≠ out y
def correct (t : Tree I Bool Y) (xs : List X) := ∀ x ∈ xs, run read x t = out x
def total : Tree I Bool Y → List X → Nat
 | .stop _, _ => 0
 | .ask i a, xs => xs.length + total (a false) (child read xs i false) +
     total (a true) (child read xs i true)
inductive LB : List X → Nat → Prop where
 | zero (xs) : LB xs 0
 | split (xs : List X) (n : Nat) (l r : I → Nat)
    (diff : varies out xs)
    (left : ∀ i, LB (child read xs i false) (l i))
    (right : ∀ i, LB (child read xs i true) (r i))
    (pay : ∀ i, n ≤ xs.length + l i + r i) : LB xs n

theorem childSound (xs : List X) (i : I) (a : Bool → Tree I Bool Y) (b : Bool)
    (ok : correct read out (.ask i a) xs) : correct read out (a b) (child read xs i b) := by
  intro x mem
  simp [child] at mem
  have h := ok x mem.1
  simpa [run,mem.2] using h

theorem lower (xs : List X) (n : Nat) (h : LB read out xs n)
    (t : Tree I Bool Y) (ok : correct read out t xs) : n ≤ total read t xs := by
  induction h generalizing t with
  | zero _ => exact Nat.zero_le _
  | split xs n l r diff _ _ pay ihL ihR =>
    cases t with
    | stop v =>
      obtain ⟨x,hx,y,hy,d⟩ := diff
      exact False.elim (d ((ok x hx).symm.trans (ok y hy)))
    | ask i a =>
      have u := ihL i _ (childSound read out xs i a false ok)
      have v := ihR i _ (childSound read out xs i a true ok)
      exact Nat.le_trans (pay i) (Nat.add_le_add (Nat.add_le_add_left u _) v)
theorem optimal (t : Tree I Bool Y) (xs : List X) (ok : correct read out t xs)
    (lb : LB read out xs (total read t xs)) :
    correct read out t xs ∧ ∀ t', correct read out t' xs → total read t xs ≤ total read t' xs :=
  ⟨ok,fun t' h => lower read out _ _ lb t' h⟩
theorem nonconstant (xs : List X) (diff : varies out xs) : LB read out xs xs.length :=
  .split _ _ (fun _ => 0) (fun _ => 0) diff (fun _ => .zero _) (fun _ => .zero _)
    (fun _ => Nat.le_refl _)

abbrev W := Bool × Bool
def bit (w : W) (i : Bool) := if i then w.2 else w.1
def ans (w : W) := w.1 || w.2
def pop : List W := [(false,false),(false,true),(true,false),(true,true)]
def orTree : Tree Bool Bool Bool := .ask false
  (fun b => if b then .stop true else .ask true (fun z => .stop z))
theorem six : LB bit ans pop 6 := by
  refine .split pop 6 (fun _ => 2) (fun _ => 0) ?_ ?_ (fun _ => .zero _) (fun _ => by decide)
  · exact ⟨(false,false),by decide,(true,true),by decide,by decide⟩
  · intro i
    cases i
    · exact nonconstant bit ans [(false,false),(false,true)]
        ⟨(false,false),by decide,(false,true),by decide,by decide⟩
    · exact nonconstant bit ans [(false,false),(true,false)]
        ⟨(false,false),by decide,(true,false),by decide,by decide⟩
theorem exactSix :
    total bit orTree pop = 6 ∧ correct bit ans orTree pop ∧
    ∀ t, correct bit ans t pop → total bit orTree pop ≤ total bit t pop := by
  refine ⟨rfl,optimal bit ans orTree pop ?_ six⟩
  rintro ⟨a,b⟩ _
  cases a <;> cases b <;> rfl
end Bellman

#print axioms Bellman.childSound
#print axioms Bellman.lower
#print axioms Bellman.optimal
#print axioms Bellman.nonconstant
#print axioms Bellman.six
#print axioms Bellman.exactSix
