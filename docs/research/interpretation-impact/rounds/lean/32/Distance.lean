namespace Distance32
variable {A : Type} [DecidableEq A]

def d (x y : Nat → A) : Nat → Nat
  | 0 => 0
  | n+1 => d x y n + if x n = y n then 0 else 1

theorem near (x y z : Nat → A) (n : Nat) :
    d x y n ≤ d x z n + d y z n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [d]
    split <;> split <;> split <;> first | omega | grind

def put (x : Nat → A) (n : Nat) (v : A) (i : Nat) := if i=n then v else x i
theorem unchanged (x z : Nat → A) (v : A) (n m : Nat) (u : m ≤ n) :
    d x (put z n v) m = d x z m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    have e : put z n v i = z i := by simp [put,show i ≠ n by omega]
    rw [d,d,ih (by omega),e]
theorem add (x z : Nat → A) (v : A) (n : Nat) :
    d x (put z n v) (n+1) = d x z n + if x n = v then 0 else 1 := by
  rw [d,unchanged x z v n n (Nat.le_refl _)]
  simp [put]

theorem center (x y : Nat → A) (n p q : Nat) (h : d x y n ≤ p+q) :
    ∃ z, d x z n ≤ p ∧ d y z n ≤ q := by
  induction n generalizing p q with
  | zero => exact ⟨x,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    rw [d] at h
    by_cases e : x n = y n
    · obtain ⟨z,a,b⟩ := ih p q (by omega)
      exact ⟨put z n (y n),by rw [add]; simp [e,a],by rw [add]; simp [b]⟩
    · rw [ite_eq_right e] at h
      by_cases t : p = 0
      · obtain ⟨z,a,b⟩ := ih p (q-1) (by omega)
        exact ⟨put z n (x n),by rw [add]; simp [a],by rw [add,ite_eq_right (Ne.symm e)]; omega⟩
      · obtain ⟨z,a,b⟩ := ih (p-1) q (by omega)
        exact ⟨put z n (y n),by rw [add,ite_eq_right e]; omega,by rw [add]; simp [b]⟩

theorem balls (x y : Nat → A) (n p q : Nat) :
    (∃ z, d x z n ≤ p ∧ d y z n ≤ q) ↔ d x y n ≤ p+q := by
  constructor
  · rintro ⟨z,h,t⟩
    exact Nat.le_trans (near x y z n) (Nat.add_le_add h t)
  · exact center _ _ _ _ _
variable {W B : Type}
def recover (D : W → Prop) (s : W → Nat → A) (f : W → B) (n t : Nat) :=
  ∀ x y, D x → D y → ∀ r, d (s x) r n ≤ t → d (s y) r n ≤ t → f x = f y
theorem radius (D : W → Prop) (s : W → Nat → A) (f : W → B) (n t : Nat) :
    recover D s f n t ↔
      ∀ x y, D x → D y → f x ≠ f y → 2*t < d (s x) (s y) n := by
  constructor
  · intro h x y a b e
    apply Classical.byContradiction
    intro k
    obtain ⟨z,u,v⟩ := (balls (s x) (s y) n t t).mpr (by omega)
    exact e (h x y a b z u v)
  · intro h x y a b r u v
    exact Classical.byContradiction fun e =>
      (Nat.not_lt_of_le ((balls _ _ n t t).mp ⟨r,u,v⟩)) (by simpa [Nat.two_mul] using h x y a b e)

def copies (b : Bool) (_ : Nat) := b
theorem naivelyThree : recover (fun _ : Bool => True) copies id 3 1 := by
  rw [radius]
  intro x y _ _ h
  cases x <;> cases y <;> first | exact (h rfl).elim | decide

def sameOrigin : Nat → Unit := fun _ => ()
theorem actuallyOne :
    ¬Source32.unique (fun _ : Bool => True)
      (Source32.copy (fun _ : Unit → Prop => True) sameOrigin) copies id := by
  rw [Source32.robust]
  intro h
  have a : Source32.copy (fun _ : Unit → Prop => True) sameOrigin (fun _ => True) :=
    ⟨fun _ => True,True.intro,rfl⟩
  exact h false true True.intro True.intro Bool.false_ne_true
    ⟨_,_,a,a,fun _ _ => Or.inl True.intro⟩
end Distance32

#print axioms Distance32.near
#print axioms Distance32.unchanged
#print axioms Distance32.add
#print axioms Distance32.center
#print axioms Distance32.balls
#print axioms Distance32.radius
#print axioms Distance32.naivelyThree
#print axioms Distance32.actuallyOne
