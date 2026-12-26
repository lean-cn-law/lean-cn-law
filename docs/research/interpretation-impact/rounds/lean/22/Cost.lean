namespace Cost22
open Demand22
variable {A J : Type}
def extend (c : A → Prop) (xs : List A) := fun a => c a ∨ a ∈ xs

-- The target need not be monotone. Stop when one valid list is obtained.
def search (pool : List A) (check : List A → Bool) : Nat → Bool
  | 0 => check []
  | n+1 => check [] || pool.any (fun a => search pool (fun xs => check (a::xs)) n)

theorem exactSearch (pool : List A) (check : List A → Bool) (n : Nat) :
    search pool check n = true ↔
    ∃ xs, (∀ a ∈ xs, a ∈ pool) ∧ xs.length ≤ n ∧ check xs = true := by
  induction n generalizing check with
  | zero =>
    constructor
    · exact fun h => ⟨[],by simp,by simp,h⟩
    · rintro ⟨xs,_,k,h⟩
      have e : xs = [] := by simpa using k
      subst xs
      exact h
  | succ n ih =>
    rw [search,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (e|⟨a,m,q⟩)
      · exact ⟨[],by simp,by simp,e⟩
      obtain ⟨xs,k,l,h⟩ := (ih _).mp q
      exact ⟨a::xs,by simpa [m] using k,by simpa using l,h⟩
    · rintro ⟨xs,m,l,e⟩
      cases xs with
      | nil => exact .inl e
      | cons a xs =>
        exact .inr ⟨a,m a (by simp),(ih _).mpr ⟨xs,
          fun x t => m x (by simp [t]),by simpa using l,e⟩⟩

def good (u c : A → Prop) (need : J → A → Prop) (ys : List A) :=
  hits need (fun a => u a ∧ extend c ys a)

-- Smallest number of new identities that could suffice in some feasible reference.
theorem repair (u c : A → Prop) (need : J → A → Prop) (ys : List A) :
    good u c need ys ↔
      ∃ s, viable u need s ∧ ∀ a, s a → ¬ c a → a ∈ ys := by
  constructor
  · intro h
    exact ⟨_,⟨fun _ e => e.1,h⟩,fun _ p q => p.2.resolve_left q⟩
  · rintro ⟨s,⟨sub,ok⟩,fix⟩ j
    obtain ⟨x,e,k⟩ := ok j
    by_cases w : c x
    · exact ⟨x,e,sub x k,.inl w⟩
    · exact ⟨x,e,sub x k,.inr (fix x k w)⟩

theorem residual (u c : A → Prop) (need : J → A → Prop) (ys : List A) :
    good u c need ys ↔ ∀ j, (∀ a, need j a → u a → ¬ c a) →
        ∃ a ∈ ys, u a ∧ need j a := by
  constructor
  · intro h j n
    obtain ⟨a,f,k,w⟩ := h j
    exact ⟨a,w.resolve_left (n a f k),k,f⟩
  · intro h j
    by_cases q : ∃ a, need j a ∧ u a ∧ c a
    · obtain ⟨a,f,u',c'⟩ := q
      exact ⟨a,f,u',.inl c'⟩
    obtain ⟨a,e,k,f⟩ := h j (fun a f k w => q ⟨a,f,k,w⟩)
    exact ⟨a,f,k,.inr e⟩

theorem minimum (pool : List A) (check : List A → Bool) (n : Nat)
    (yes : search pool check (n+1) = true) (no : search pool check n = false) :
    (∃ xs, (∀ a ∈ xs, a ∈ pool) ∧ xs.length = n+1 ∧ check xs = true) ∧
    ∀ xs, (∀ a ∈ xs, a ∈ pool) → check xs = true → n+1 ≤ xs.length := by
  have lb : ∀ xs, (∀ a ∈ xs, a ∈ pool) → check xs = true → n+1 ≤ xs.length := by
    intro xs e g
    apply Classical.byContradiction
    intro q
    have r := (exactSearch pool check n).mpr ⟨xs,e,by omega,g⟩
    simp [no] at r
  obtain ⟨xs,f,h,k⟩ := (exactSearch pool check _).mp yes
  exact ⟨⟨xs,f,Nat.le_antisymm h (lb xs f k),k⟩,lb⟩

-- Executable certificate for covering all listed groups over a finite candidate pool.
def checker [DecidableEq A] (pool : List A) (groups : List J)
    (has : A → Bool) (rel : J → A → Bool) (ys : List A) :=
  groups.all (fun j => pool.any (fun a => rel j a && (has a || decide (a ∈ ys))))

theorem checkGood [DecidableEq A] (pool : List A) (groups : List J) (allJ : ∀ j, j ∈ groups)
    (has : A → Bool) (rel : J → A → Bool) (ys : List A) :
    checker pool groups has rel ys = true ↔
      good (fun a => a ∈ pool) (fun a => has a = true) (fun j a => rel j a = true) ys := by
  simp only [checker,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,good,hits,extend]
  constructor
  · intro h j
    obtain ⟨a,m,r,e⟩ := h j (allJ j)
    exact ⟨a,r,m,e⟩
  · intro h j _
    obtain ⟨a,r,m,e⟩ := h j
    exact ⟨a,m,r,e⟩

-- Triangle: a disjoint lower bound of one need not be sharp.
def tr := checker [0,1,2] [0,1,2] (fun _ => false) (fun i a : Nat => i != a)
theorem triangle :
    search [0,1,2] tr 1 = false ∧ search [0,1,2] tr 2 = true ∧
    (∀ i ∈ [0,1,2], ∀ j ∈ [0,1,2], ∃ k ∈ [0,1,2], i ≠ (k : Nat) ∧ j ≠ k) := by
  refine ⟨by decide,by decide,?_⟩
  intro i hi j hj
  simp at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> simp
end Cost22

#print axioms Cost22.exactSearch
#print axioms Cost22.repair
#print axioms Cost22.residual
#print axioms Cost22.minimum
#print axioms Cost22.checkGood
#print axioms Cost22.triangle
