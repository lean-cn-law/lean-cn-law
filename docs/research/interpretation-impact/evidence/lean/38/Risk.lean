namespace Risk38

/-- Finite exact counts. Index worlds by tickets; duplicate tickets encode rational mass. -/
def total (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total v n + v n

theorem same {f g : Nat → Nat} (n : Nat) (eq : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i h => eq i (by omega)),eq n (by omega)]

theorem le {f g : Nat → Nat} (n : Nat) (eq : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i h => eq i (by omega))) (eq n (by omega))

theorem const (a n : Nat) : total (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem scale (a n : Nat) (f : Nat → Nat) :
    total (fun i => a*f i) n = a*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem plus (n : Nat) (f g : Nat → Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,total,total]; omega

theorem exchange (v : Nat → Nat → Nat) (n m : Nat) :
    total (fun j => total (v j) n) m =
    total (fun i => total (fun j => v j i) m) n := by
  induction m with
  | zero => simp [total,const]
  | succ m ih =>
    rw [total,ih]
    simp only [total,plus]

def countAt (v : Nat → Nat → Nat) (n k : Nat) (j : Nat) :=
  if k ≤ total (v j) n then 1 else 0

/-- k times the mass of threshold events is at most the sum of all margins. -/
theorem ceiling (v : Nat → Nat → Nat) (n m k a : Nat)
    (margin : ∀ i, i < n → total (fun j => v j i) m ≤ a) :
    k * total (countAt v n k) m ≤ min (k*m) (n*a) := by
  rw [Nat.le_min]
  constructor
  · have t : total (countAt v n k) m ≤ total (fun _ => 1) m := by
      exact le m (fun j _ => by unfold countAt; split <;> decide)
    rw [const,Nat.mul_one] at t
    exact Nat.mul_le_mul_left k t
  · rw [←scale]
    calc
      _ ≤ total (fun j => total (v j) n) m := by
        apply le
        intro j _
        unfold countAt
        split <;> simp_all only [Nat.mul_one,Nat.mul_zero,Nat.zero_le]
      _ = _ := exchange v n m
      _ ≤ total (fun _ => a) n := le n margin
      _ = _ := const a n

theorem shiftOne (f : Nat → Nat) (n : Nat) :
    total (fun j => f (j+1)) n + f 0 = total f n + f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total]; omega

theorem rotate (f : Nat → Nat) (n : Nat) (periodic : ∀ i, f (i+n) = f i) (a : Nat) :
    total (fun i => f (a+i)) n = total f n := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := shiftOne (fun i => f (a+i)) n
    simp only [Nat.add_zero,periodic,ih] at h
    have e : (fun i => f (a+1+i)) = fun i => f (a+(i+1)) := by
      funext i; congr 1; omega
    rw [e]
    omega

def bit (n k z : Nat) := if z % n < k then 1 else 0
def cyclic (n k a j i : Nat) := if j < n*a then bit n k (j+i) else 0

theorem baseCount (n k : Nat) (hk : k ≤ n) : total (bit n k) n = k := by
  have aux (m : Nat) (sm : m ≤ n) : total (bit n k) m = min m k := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total,ih (by omega),bit,Nat.mod_eq_of_lt (by omega)]
      split <;> omega
  rw [aux n (by omega),Nat.min_eq_right hk]

theorem blockCount (n k a : Nat) (hk : k ≤ n) :
    total (fun i => bit n k (a+i)) n = k := by
  rw [rotate _ n (by intro j; simp [bit]),baseCount n k hk]

theorem addTotal (f : Nat → Nat) (n m : Nat) :
    total f (n+m) = total f n + total (fun j => f (n+j)) m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [←Nat.add_assoc,total,ih,total,Nat.add_assoc]

theorem marginCount (n k a i : Nat) (hk : k ≤ n) :
    total (fun j => bit n k (j+i)) (n*a) = a*k := by
  induction a with
  | zero => simp [total]
  | succ a ih =>
    rw [Nat.mul_succ,addTotal,ih,Nat.succ_mul]
    congr 1
    have eq : (fun j => bit n k (n*a+j+i)) = fun j => bit n k (n*a+i+j) := by
      funext j; congr 1; omega
    rw [eq,blockCount n k _ hk]

theorem cutoff (f : Nat → Nat) (n m : Nat) (hn : n ≤ m) :
    total (fun j => if j < n then f j else 0) m = total f n := by
  induction m with
  | zero => have : n=0 := by omega
            subst n
            rfl
  | succ m ih =>
    by_cases sm : n ≤ m
    · rw [total,ih sm,ite_eq_right (by omega : ¬m<n),Nat.add_zero]
    · apply same (m+1) (g:=f) (f:=fun j => if j<n then f j else 0) (fun j h => by simp [show j<n by omega]) |>.trans
      rw [show n=m+1 by omega]

/-- Joint distribution on k*d equally weighted tickets with each margin ≤ k*p.
First n*a tickets use cyclic consecutive k-sets, others have no errors. -/
theorem achieve (n k p d : Nat) (pos : 0 < k) (nk : k ≤ n) (pd : n*p ≤ k*d) :
    (∀ i, total (fun j => cyclic n k p j i) (k*d) = k*p) ∧
    total (countAt (cyclic n k p) n k) (k*d) = n*p := by
  constructor
  · intro i
    unfold cyclic
    rw [cutoff _ _ _ pd,marginCount n k p i nk,Nat.mul_comm p k]
  · have eq : countAt (cyclic n k p) n k = fun j => if j < n*p then 1 else 0 := by
      funext j
      by_cases good : j < n*p
      · have e : cyclic n k p j = fun i => bit n k (j+i) := by funext i; simp [cyclic,good]
        simp [countAt,e,good,blockCount n k j nk]
      · have e : cyclic n k p j = fun _ => 0 := by funext i; simp [cyclic,good]
        simp [countAt,e,good,const,Nat.ne_of_gt pos]
    rw [eq,cutoff (fun _ => 1) _ _ pd,const,Nat.mul_one]

/-- At or above k/n, the cyclic n-ticket distribution attains probability one. -/
theorem saturated (n k p d : Nat) (_pos : 0 < k) (nk : k ≤ n) (pd : k*d ≤ n*p) :
    (∀ i, total (fun j => bit n k (j+i)) n * d ≤ n*p) ∧
    total (countAt (fun j i => bit n k (j+i)) n k) n = n := by
  constructor
  · intro i
    have h := marginCount n k 1 i nk
    simp only [Nat.mul_one,Nat.one_mul] at h
    rw [h]; exact pd
  · have eq : countAt (fun j i => bit n k (j+i)) n k = fun _ => 1 := by
      funext j; simp [countAt,blockCount n k j nk]
    rw [eq,const,Nat.mul_one]

def Margins (v : Nat → Nat → Nat) (n m p d : Nat) :=
  ∀ i, i < n → total (fun j => v j i) m * d ≤ m*p

theorem limit (v : Nat → Nat → Nat) (n m k p d : Nat) (marg : Margins v n m p d) :
    (k*d)*total (countAt v n k) m ≤ m * min (k*d) (n*p) := by
  have B : k * total (countAt v n k) m ≤ total (fun j => total (v j) n) m := by
    rw [←scale]
    apply le
    intro j _
    unfold countAt
    split <;> simp_all only [Nat.mul_one,Nat.mul_zero,Nat.zero_le]
  have C : total (countAt v n k) m ≤ total (fun _ => 1) m :=
    le m (fun j _ => by unfold countAt; split <;> decide)
  rw [const,Nat.mul_one] at C
  by_cases a : k*d ≤ n*p
  · rw [Nat.min_eq_left a,Nat.mul_comm m]
    exact Nat.mul_le_mul_left _ C
  rw [Nat.min_eq_right (by omega)]
  calc
    _ = d*(k * total (countAt v n k) m) := by ac_rfl
    _ ≤ d*total (fun j => total (v j) n) m := Nat.mul_le_mul_left d B
    _ = total (fun i => d * total (fun j => v j i) m) n := by rw [exchange,scale]
    _ ≤ total (fun _ => m*p) n := le n (fun i h => by rw [Nat.mul_comm]; exact marg i h)
    _ = m*(n*p) := by rw [const]; ac_rfl

theorem sharp (n k p d : Nat) (pos : 0 < k) (nk : k ≤ n) (den : 0 < d) :
    ∃ m, 0 < m ∧ ∃ v, (∀ j i, v j i ≤ 1) ∧ Margins v n m p d ∧
        (k*d)*total (countAt v n k) m = m * min (k*d) (n*p) := by
  by_cases small : n*p ≤ k*d
  · obtain ⟨mar,h⟩ := achieve n k p d pos nk small
    refine ⟨k*d,Nat.mul_pos pos den,cyclic n k p,?_,?_,?_⟩
    · intro j i
      unfold cyclic bit
      split <;> first | decide | split <;> decide
    · intro i _
      rw [mar]; exact Nat.le_of_eq (by ac_rfl)
    · rw [h,Nat.min_eq_right small]
  · have large : k*d ≤ n*p := by omega
    obtain ⟨mar,h⟩ := saturated n k p d pos nk large
    refine ⟨n,by omega,fun j i => bit n k (j+i),?_,fun i _ => mar i,?_⟩
    · intro j i; change bit n k (j+i) ≤ 1; unfold bit; split <;> decide
    · rw [h,Nat.min_eq_left large,Nat.mul_comm (k*d)]
end Risk38

#print axioms Risk38.same
#print axioms Risk38.le
#print axioms Risk38.const
#print axioms Risk38.scale
#print axioms Risk38.plus
#print axioms Risk38.exchange
#print axioms Risk38.ceiling
#print axioms Risk38.shiftOne
#print axioms Risk38.rotate
#print axioms Risk38.baseCount
#print axioms Risk38.blockCount
#print axioms Risk38.addTotal
#print axioms Risk38.marginCount
#print axioms Risk38.cutoff
#print axioms Risk38.achieve
#print axioms Risk38.saturated
#print axioms Risk38.limit
#print axioms Risk38.sharp
