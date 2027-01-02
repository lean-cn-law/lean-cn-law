import S4Master

namespace S4Reuse
open S4Menu S4Tree Pool52 Adaptive
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q) (xs ys : List W)

-- Only genuinely new pairs need to be tested on extension. Old states
-- retain the exact observation function, target, menu and costs.
def cross (s : List Q) := ∀ x ∈ xs, ∀ z ∈ ys,
    sameOn read s x z → out x = out z
theorem appendIff (s : List Q) :
    batch read out (xs ++ ys) s ↔
      batch read out xs s ∧ batch read out ys s ∧ cross read out xs ys s := by
  simp only [all_iff]
  constructor
  · intro h
    exact ⟨fun x m z n => h x (List.mem_append_left _ m) z (List.mem_append_left _ n),
      fun x m z n => h x (List.mem_append_right _ m) z (List.mem_append_right _ n),
      fun x m z n => h x (List.mem_append_left _ m) z (List.mem_append_right _ n)⟩
  · rintro ⟨a,b,c⟩ x m z n e
    rcases List.mem_append.mp m with u|u <;> rcases List.mem_append.mp n with v|v
    · exact a x u z v e
    · exact c x u z v e
    · exact (c z v x u (fun i r => (e i r).symm)).symm
    · exact b x u z v e

theorem fixedAgain (s : List Q)
    (best : costed read out price menu xs (fun _ => true) s) :
    costed read out price menu (xs ++ ys) (fun _ => true) s ↔
      batch read out ys s ∧ cross read out xs ys s := by
  constructor
  · exact fun h => ((appendIff ..).mp h.2.1).2
  · intro h
    exact ⟨best.1,(appendIff ..).mpr ⟨best.2.1,h⟩,
      fun t m ok => best.2.2 t m ((appendIff ..).mp ok).1⟩

def optimum (n : Nat) (t : Tree Q R A) :=
  good read out price menu xs n t ∧ ∀ j, wins read out price menu xs j → n ≤ j
theorem adaptiveAgain (n : Nat) (t : Tree Q R A)
    (old : optimum read out price menu xs n t) :
    optimum read out price menu (xs ++ ys) n t ↔
    ∀ x ∈ ys, run read x t = out x ∧ total price (path read x t) ≤ n := by
  constructor
  · exact fun h x m => h.1.2 x (List.mem_append_right _ m)
  · intro h
    refine ⟨⟨old.1.1,?_⟩,fun j g =>
      old.2 j (S4Tree.restrict _ _ _ _ (fun _ m => List.mem_append_left ys m) j g)⟩
    intro x m
    exact (List.mem_append.mp m).elim (old.1.2 x) (h x)

-- Unknown responses must not pick the unused default branch of a
-- synthesized tree. The reply function is used only on the visited path.
def see (r : Q → R) (_ : Unit) := r
def agrees (t : Tree Q R A) (r : Q → R) (w : W) :=
  ∀ q ∈ path (see r) () t, r q = read w q

theorem consistent (t : Tree Q R A) (r : Q → R) (w : W) (h : agrees read t r w) :
    run (see r) () t = run read w t ∧ path (see r) () t = path read w t := by
  induction t with
  | stop _ => exact ⟨rfl,rfl⟩
  | ask q k ih =>
    have e : r q = read w q := h q List.mem_cons_self
    have d := ih (r q) (fun i mi => h i (List.mem_cons_of_mem q mi))
    simp only [run,path,see,← e]
    exact ⟨d.1,congrArg (List.cons q) d.2⟩

variable [DecidableEq R]
def accept (t : Tree Q R A) (r : Q → R) : Option A :=
  if xs.any (fun w => (path (see r) () t).all fun q => decide (r q = read w q))
    then some (run (see r) () t) else none

theorem miss (t : Tree Q R A) (r : Q → R) :
    accept read xs t r = none ↔ ¬ ∃ w ∈ xs, agrees read t r w := by
  have E : (xs.any fun w => (path (see r) () t).all fun q => decide (r q = read w q)) =
      true ↔ ∃ w ∈ xs, agrees read t r w := by
    simp [agrees]
  simp [accept,E]

theorem release (n : Nat) (t : Tree Q R A) (g : good read out price menu xs n t)
    (r : Q → R) (w : W) (m : w ∈ xs) (h : agrees read t r w) :
    accept read xs t r = some (out w) ∧ total price (path (see r) () t) ≤ n := by
  have v := consistent read t r w h
  have u := g.2 w m
  have y : (xs.any fun x => (path (see r) () t).all fun q => decide (r q = read x q)) = true :=
    List.any_eq_true.mpr ⟨w,m,List.all_eq_true.mpr fun q i => decide_eq_true (h q i)⟩
  exact ⟨by rw [accept,ite_eq_left y,v.1,u.1],by rw [v.2]; exact u.2⟩

theorem admitted (n : Nat) (t : Tree Q R A) (g : good read out price menu xs n t)
    (w : W) (m : w ∈ xs) :
    accept read xs t (read w) = some (out w) :=
  (release _ _ _ _ _ n t g _ w m (fun _ _ => rfl)).1

end S4Reuse
