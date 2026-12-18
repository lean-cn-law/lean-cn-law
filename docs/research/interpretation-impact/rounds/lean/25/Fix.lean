namespace Fix25
open Rules25
variable {K : Type} [DecidableEq K]
structure Code (A : Type) where
  req : List A
  ban : List A
  grant : List A
  rules : List (List A × A)

def spec (c : Code K) : Policy K :=
  ⟨fun a => a ∈ c.req, fun a => a ∈ c.ban,fun a => a ∈ c.grant,
    fun xs a => (xs,a) ∈ c.rules⟩
def update (c : Code K) (s : K → Bool) (x : K) :=
  s x || c.rules.any (fun e => decide (e.2 = x) && e.1.all s)
def run (c : Code K) : Nat → (K → Bool) → K → Bool
  | 0, s => s
  | n+1, s => run c n (update c s)
def heads (c : Code K) := c.rules.map Prod.snd
def remn (xs : List K) (s : K → Bool) := (xs.filter fun x => !s x).length

theorem grow (c : Code K) (s : K → Bool) (x : K) (h : s x = true) :
    update c s x = true := by simp [update,h]

omit [DecidableEq K] in
theorem noninc (xs : List K) (s t : K → Bool) (g : ∀ x, s x = true → t x = true) :
    remn xs t ≤ remn xs s := by
  induction xs with
  | nil => simp [remn]
  | cons a xs ih =>
    have z := g a
    unfold remn at *
    cases u : s a <;> cases v : t a <;> simp [u,v] at z ⊢ <;> omega

omit [DecidableEq K] in
theorem dec (xs : List K) (s t : K → Bool) (g : ∀ x, s x = true → t x = true)
    (x : K) (m : x ∈ xs) (a : s x = false) (b : t x = true) :
    remn xs t < remn xs s := by
  induction xs with
  | nil => simp at m
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl|u
    · have h := noninc ys s t g
      unfold remn at *
      simp [a,b]
      omega
    · have h := ih u
      have z := g y
      unfold remn at *
      cases l : s y <;> cases r : t y <;> simp [l,r] at z ⊢ <;> omega

theorem progress (c : Code K) (s : K → Bool) (n : update c s ≠ s) :
    remn (heads c) (update c s) < remn (heads c) s := by
  have contra : ¬ ∀ x, update c s x = s x := fun h => n (funext h)
  obtain ⟨x,u⟩ := Classical.not_forall.mp contra
  have a : s x = false := by
    cases t : s x with
    | false => rfl
    | true => exact False.elim (u ((grow c s x t).trans t.symm))
  have b : update c s x = true := by
    cases t : update c s x with
    | true => rfl
    | false => exact False.elim (u (t.trans a.symm))
  apply dec _ s _ (grow c s) x _ a b
  simp only [update,a,Bool.false_or,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨e,m,q,_⟩ := b
  exact List.mem_map.mpr ⟨e,m,q⟩

theorem stable (c : Code K) (n : Nat) (s : K → Bool) (fixed : update c s = s) :
    run c n s = s := by
  induction n with
  | zero => rfl
  | succ k h => rw [run,fixed,h]

theorem finish (c : Code K) (n : Nat) (s : K → Bool) (bound : remn (heads c) s ≤ n) :
    update c (run c n s) = run c n s := by
  induction n generalizing s with
  | zero =>
    apply Classical.byContradiction
    intro h
    have := progress c s h
    omega
  | succ n ih =>
    by_cases h : update c s = s
    · rw [stable c _ _ h,h]
    · have := progress c s h
      rw [run]
      exact ih _ (by omega)

def start (c : Code K) (e : List K) (x : K) := decide (x ∈ c.req ∨ x ∈ e)
def close (c : Code K) (e : List K) := run c c.rules.length (start c e)
def test (c : Code K) (e : List K) := c.ban.all (fun a => !close c e a)
theorem converged (c : Code K) (e : List K) : update c (close c e) = close c e := by
  unfold close
  apply finish
  have b : remn (heads c) (start c e) ≤ (heads c).length := List.length_filter_le _ _
  simpa [heads] using b

theorem persist (c : Code K) (n : Nat) (s : K → Bool) (x : K) :
    s x = true → run c n s x = true := by
  induction n generalizing s with
  | zero => exact id
  | succ n h => exact fun m => h _ (grow c s x m)

theorem correct (c : Code K) (e : List K) (x : K) :
    close c e x = true ↔ Steps (spec c) (fun a => a ∈ e) x := by
  constructor
  · have go : ∀ n s, (∀ a, s a = true → Steps (spec c) (fun b => b ∈ e) a) →
        ∀ a, run c n s a = true → Steps (spec c) (fun b => b ∈ e) a := by
      intro n
      induction n with
      | zero => exact fun _ h => h
      | succ n ih =>
        intro s h
        apply ih (update c s)
        intro a z
        simp only [update,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
        rcases z with t|⟨⟨xs,y⟩,m,eq,v⟩
        · exact h a t
        · change y = a at eq
          subst y
          exact .fire (xs:=xs) m (fun b i => h b (List.all_eq_true.mp v b i))
    apply go _ (start c e) _ x
    intro a t
    exact (of_decide_eq_true t).elim (fun h => .source h) (fun h => .ask h)
  · intro step
    induction step with
    | source a => exact persist c _ (start c e) _ (decide_eq_true (.inl a))
    | ask b => exact persist c _ (start c e) _ (decide_eq_true (.inr b))
    | @fire xs a rule _ ih =>
      have t : update c (close c e) a = true := by
        simp only [update,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        exact .inr ⟨(xs,a),rule,rfl,List.all_eq_true.mpr ih⟩
      rw [converged c e] at t
      exact t

theorem solves (c : Code K) (e : List K) :
    test c e = true ↔ feasible (spec c) (fun a => a ∈ e) := by
  rw [joint]
  simp only [test,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h a s veto
    have m := (correct c e a).mpr s
    have n := h a veto
    simp [m] at n
  · intro h a veto
    cases z : close c e a with
    | false => rfl
    | true => exact False.elim (h a ((correct c e a).mp z) veto)
end Fix25

#print axioms Fix25.grow
#print axioms Fix25.noninc
#print axioms Fix25.dec
#print axioms Fix25.progress
#print axioms Fix25.stable
#print axioms Fix25.finish
#print axioms Fix25.converged
#print axioms Fix25.persist
#print axioms Fix25.correct
#print axioms Fix25.solves
