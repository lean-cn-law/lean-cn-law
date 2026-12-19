import Rank53
namespace Spine53
open Rank53 Adaptive
variable {X Y K : Type} [DecidableEq K] (k : X → K)
def witness (x : X) (xs : List X) := xs.find? fun y => decide (k y = k x)
def edges : List X → List (X × X)
  | [] => []
  | x::xs =>
    match witness k x xs with
    | none => edges xs
    | some y => (x,y) :: edges xs

theorem noneCase (x : X) (xs : List X) :
    witness k x xs = none ↔ k x ∉ tags k xs := by
  rw [witness,List.find?_eq_none,member]
  simp

theorem someCase (x : X) (xs : List X) (y : X) (e : witness k x xs = some y) :
    y ∈ xs ∧ k y = k x :=
  ⟨List.mem_of_find?_eq_some e,of_decide_eq_true (List.find?_some (p := fun z => decide (k z = k x)) (a := y) (l := xs) e)⟩

theorem size (xs : List X) :
    rank xs k + (edges k xs).length = xs.length := by
  unfold rank
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tags,edges,List.length_cons]
    cases e : witness k a xs with
    | none =>
      rw [ite_eq_right ((noneCase _ _ _).mp e),List.length_cons]
      change (tags k xs).length + 1 + (edges k xs).length = _
      omega
    | some y =>
      have v : k a ∈ tags k xs := (member _ _ _).mpr ⟨y,someCase _ _ _ _ e⟩
      rw [ite_eq_left v]
      change (tags k xs).length + ((edges k xs).length+1) = _
      omega

theorem accurate (xs : List X) (f : X → Y) :
    agree (edges k xs) f ↔ stable xs k f := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ e;cases e
    · intro _ _ e;cases e
  | cons a xs ih =>
    have step : stable (a::xs) k f ↔
        stable xs k f ∧ ∀ x ∈ xs, k x = k a → f x = f a := by
      constructor
      · intro s
        exact ⟨fun x mx y my => s x (List.mem_cons_of_mem _ mx) y (List.mem_cons_of_mem _ my),
          fun x mx => s x (List.mem_cons_of_mem _ mx) a List.mem_cons_self⟩
      · rintro ⟨s,e⟩ x mx y my h
        rcases List.mem_cons.mp mx with rfl|u <;>
          rcases List.mem_cons.mp my with rfl|v
        · rfl
        · exact (e _ v h.symm).symm
        · exact e _ u h
        · exact s _ u _ v h
    rw [step,edges]
    cases e : witness k a xs with
    | none =>
      constructor
      · intro g
        exact ⟨ih.mp g,fun x m eq =>
          (((noneCase k a xs).mp e) ((member _ _ _).mpr ⟨x,m,eq⟩)).elim⟩
      · exact fun g => ih.mpr g.1
    | some b =>
      obtain ⟨m,eq⟩ := someCase _ _ _ _ e
      constructor
      · intro g
        have prev := ih.mp (fun p l => g p (List.mem_cons_of_mem _ l))
        have ab : f a = f b := g _ List.mem_cons_self
        exact ⟨prev,fun x mx hx => (prev x mx b m (hx.trans eq.symm)).trans ab.symm⟩
      · rintro ⟨s,q⟩ p hp
        rcases List.mem_cons.mp hp with rfl|d
        · exact (q _ m eq).symm
        · exact ih.mpr s p d

theorem optimum [DecidableEq X] (xs : List X) (nd : xs.Nodup) (es : List (X × X))
    (ok : certifies xs k es) : (edges k xs).length ≤ es.length := by
  have a := lower xs k es ok
  rw [original _ nd] at a
  have b := size k xs
  omega

def path : Tree (X × X) Bool Bool → List (X × X)
  | .stop _ => []
  | .ask p c => p :: path (c true)
def query (f : X → Bool) (p : X × X) := decide (f p.1 = f p.2)
def blank (_ : X) := false

omit [DecidableEq K] in
theorem indistinguishable (t : Tree (X × X) Bool Bool) (f : X → Bool)
    (ok : agree (path t) f) :
    run query f t = run query blank t := by
  induction t with
  | stop _ => rfl
  | ask p c ih =>
    have e : query f p = true := decide_eq_true (ok p List.mem_cons_self)
    rw [run,run,e,show query blank p = true from decide_eq_true rfl]
    exact ih _ (fun q m => ok q (List.mem_cons_of_mem p m))

theorem adaptiveLower [DecidableEq X] (xs : List X) (nd : xs.Nodup)
    (t : Tree (X × X) Bool Bool) (exactT : ∀ f, run query f t = true ↔ stable xs k f) :
    (edges k xs).length ≤ (path t).length := by
  apply optimum k xs nd
  intro f agreeF
  exact (exactT f).mp ((indistinguishable t f agreeF).trans
    ((exactT blank).mpr (fun _ _ _ _ _ => rfl)))

theorem signalCheck :
    (edges (fun x : Nat => x % 2) [0,1,2,3,4,5]).length = 4 := by decide
end Spine53

#print axioms Spine53.noneCase
#print axioms Spine53.someCase
#print axioms Spine53.size
#print axioms Spine53.accurate
#print axioms Spine53.optimum
#print axioms Spine53.indistinguishable
#print axioms Spine53.adaptiveLower
#print axioms Spine53.signalCheck
