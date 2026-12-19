namespace PR23
-- Independent arithmetic reconstruction of the fixture in PR 2242, not its DSL.
def answer (t n : Nat) := decide (t ≤ n)
def active (t date : Nat) := t ≠ 3 ∨ 20180311 ≤ date
def answers (ts : List Nat) (date n : Nat) (b : Bool) :=
  0 < n ∧ ∃ t ∈ ts, active t date ∧ answer t n = b

theorem separation (a b : Nat) (h : a < b) :
    answer a a ≠ answer b a := by
  simp [answer,Nat.not_le.mpr h]

theorem extremes (a b c n : Nat) (h : a ≤ b) (k : b ≤ c) :
    answer b n = answer a n ∨ answer b n = answer c n := by
  by_cases q : b ≤ n
  · exact .inl (by simp [answer,q,Nat.le_trans h q])
  · exact .inr (by simp [answer,q,show ¬c ≤ n from fun m => q (Nat.le_trans k m)])

theorem noRepresentative (a b c : Nat) (h : a < b) (k : b < c) :
    ¬ ∃ d ∈ [a,c], ∀ n, answer b n = answer d n := by
  rintro ⟨d,m,e⟩
  simp at m
  rcases m with rfl|rfl
  · exact separation _ _ h (e _).symm
  · exact separation _ _ k (e _)

theorem later (date n : Nat) (b : Bool) (atDate : 20180311 ≤ date) :
    answers [1,2,3] date n b ↔ answers [1,3] date n b := by
  have act : ∀ t, active t date := fun _ => .inr atDate
  constructor
  · rintro ⟨p,t,m,e,rfl⟩
    refine ⟨p,?_⟩
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨1,by simp,act _,rfl⟩
    · rcases extremes 1 2 3 n (by decide) (by decide) with a|a
      · exact ⟨1,by simp,act _,a.symm⟩
      · exact ⟨3,by simp,act _,a.symm⟩
    · exact ⟨3,by simp,act _,rfl⟩
  · rintro ⟨p,t,m,q,v⟩
    exact ⟨p,t,by simp at m ⊢; exact m.imp_right Or.inr,q,v⟩

theorem before (date : Nat) (h : date < 20180311) :
    answers [1,2,3] date 1 false ∧ ¬ answers [1,3] date 1 false := by
  refine ⟨⟨by decide,2,by simp,.inl (by decide),rfl⟩,?_⟩
  rintro ⟨_,t,m,q,e⟩
  simp at m
  rcases m with rfl|rfl
  · contradiction
  · exact (Nat.not_le.mpr h) (q.resolve_left (by decide))

-- If the external grammar allows any upward-closed Bool rule between the
-- two extremes at all positive naturals, a cut at 1 or 2 identifies its class.
theorem between (q : Nat → Bool)
    (mono : ∀ x y, 0 < x → x ≤ y → q x = true → q y = true)
    (forced : q 3 = true) :
    ∃ t ∈ [1,2,3], ∀ n, 0 < n → q n = answer t n := by
  by_cases h : q 1 = true
  · exact ⟨1,by simp,fun n a => (mono 1 n (by decide) a h).trans (by simp [answer,show 1 ≤ n by omega])⟩
  by_cases k : q 2 = true
  · refine ⟨2,by simp,?_⟩
    intro n p
    by_cases v : 2 ≤ n
    · simp [answer,v,mono 2 n (by decide) v k]
    · have a : n = 1 := by omega
      subst n
      simp [answer,h]
  · refine ⟨3,by simp,?_⟩
    intro n p
    by_cases v : 3 ≤ n
    · simp [answer,v,mono 3 n (by decide) v forced]
    · have a : n = 1 ∨ n = 2 := by omega
      rcases a with rfl|rfl <;> simp [answer,h,k]

def zig (n : Nat) := decide (n = 1 ∨ 3 ≤ n)
theorem outside :
    zig 3 = true ∧ ¬ ∃ t : Nat, ∀ n, 0 < n → zig n = answer t n := by
  refine ⟨rfl,?_⟩
  rintro ⟨t,q⟩
  have a := q 1 (by decide)
  have b := q 2 (by decide)
  simp [zig,answer] at a b
  omega
end PR23

#print axioms PR23.separation
#print axioms PR23.extremes
#print axioms PR23.noRepresentative
#print axioms PR23.later
#print axioms PR23.before
#print axioms PR23.between
#print axioms PR23.outside
