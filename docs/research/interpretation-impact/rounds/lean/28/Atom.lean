namespace Atom28
variable {K A Y : Type}
inductive Expr (K : Type) where
  | atom (k : K)
  | neg (a : Expr K)
  | conj (a b : Expr K)
  | alt (a b : Expr K)
def eval (x : K → Bool) : Expr K → Bool
  | .atom k => x k
  | .neg a => !(eval x a)
  | .conj a b => eval x a && eval x b
  | .alt a b => eval x a || eval x b
def refs : Expr K → List K
  | .atom k => [k]
  | .neg a => refs a
  | .conj a b | .alt a b => refs a ++ refs b
def Enough (f : (K → A) → Y) (s : K → Prop) :=
  ∀ x y, (∀ k, s k → x k = y k) → f x = f y
def matters (f : (K → A) → Y) (k : K) :=
  ∃ x y, (∀ i, i ≠ k → x i = y i) ∧ f x ≠ f y

theorem pairEq (op : Bool → Bool → Bool) {x y a b : Bool} (h : x = y) (g : a = b) :
    op x a = op y b := by rw [h,g]

theorem upper (e : Expr K) : Enough (fun x => eval x e) (· ∈ refs e) := by
  intro x y h
  induction e with
  | atom k => exact h k List.mem_cons_self
  | neg a ih => exact congrArg Bool.not (ih h)
  | conj a b i j =>
    exact pairEq Bool.and (i (fun k m => h k (List.mem_append.mpr (.inl m))))
      (j (fun k m => h k (List.mem_append.mpr (.inr m))))
  | alt a b i j =>
    exact pairEq Bool.or (i (fun k m => h k (List.mem_append.mpr (.inl m))))
      (j (fun k m => h k (List.mem_append.mpr (.inr m))))

theorem lower (f : (K → A) → Y) (s : K → Prop) (h : Enough f s) (k : K)
    (p : matters f k) : s k := by
  obtain ⟨x,y,a,b⟩ := p
  exact Classical.byContradiction fun n => b (h x y (fun i m => a i (fun e => n (e ▸ m))))

theorem hybrid [DecidableEq K] (f : (K → A) → Y) (s : List K)
    (h : Enough f (· ∈ s)) : Enough f (matters f) := by
  intro x y eq
  have move (t : List K) (z : K → A) (kept : ∀ i, matters f i → z i = y i)
      (rest : ∀ i ∈ s, i ∉ t → z i = y i) : f z = f y := by
    induction t generalizing z with
    | nil => exact h z y (fun i m => rest i m (by simp))
    | cons k ks ih =>
      let v := fun i => if i = k then y i else z i
      have fixed : ∀ i, i ≠ k → z i = v i := fun i n => by simp [v,n]
      have one : f z = f v := by
        by_cases m : matters f k
        · have e : z = v := by
            funext i
            by_cases p : i = k
            · subst i; simp [v,kept k m]
            · exact fixed i p
          exact congrArg f e
        · exact Classical.byContradiction fun n => m ⟨z,v,fixed,n⟩
      refine one.trans (ih v ?_ ?_)
      · intro i p
        simp [v,kept i p]
      · intro i a b
        by_cases r : i = k
        · simp [v,r]
        · exact (fixed i r).symm.trans (rest i a (by simp [r,b]))
  exact move s x eq (fun _ m n => (n m).elim)

theorem minimum [DecidableEq K] (e : Expr K) (s : K → Prop) :
    Enough (fun x => eval x e) s ↔ ∀ k, matters (fun x => eval x e) k → s k := by
  exact ⟨lower _ _,
    fun sm x y h => hybrid _ _ (upper e) x y (fun i m => h i (sm i m))⟩

theorem correlated :
    let valid := fun x : Bool → Bool => x true = x false
    (∀ x y, valid x → valid y → ∀ k : Bool, (∀ i, i ≠ k → x i = y i) → x true = y true) ∧
    ∃ x y, valid x ∧ valid y ∧ x true ≠ y true := by
  constructor
  · intro x y a b k h
    cases k with
    | false => exact h true (by decide)
    | true => exact a.trans ((h false (by decide)).trans b.symm)
  · exact ⟨fun _ => false,fun _ => true,rfl,rfl,by decide⟩
end Atom28

#print axioms Atom28.upper
#print axioms Atom28.lower
#print axioms Atom28.hybrid
#print axioms Atom28.minimum
#print axioms Atom28.correlated
#print axioms Atom28.pairEq
