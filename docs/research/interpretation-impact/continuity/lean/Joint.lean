import Dynamic

namespace Policy
variable {W Q V : Type} (m : Model W Q V)

-- No lower-cost path can distinguish a given pair if every separator
-- is expensive. This applies to every exact adaptive competitor.
theorem must_pay (x y : W) (p : Plan Q V) (c : Nat)
    (price : ∀ q, m.read x q ≠ m.read y q → c ≤ m.price q)
    (diff : run m x p ≠ run m y p) : c ≤ cost m x p := by
  induction p with
  | stop v => exact False.elim (diff rfl)
  | ask q l r il ir =>
    rw [run,run] at diff
    rw [cost]
    by_cases e : m.read x q = m.read y q
    · rw [← e] at diff
      cases h : m.read x q with
      | true =>
        simp only [h,ite_true] at diff
        exact Nat.le_trans (il diff) (Nat.le_add_left _ _)
      | false =>
        simp only [h,Bool.false_eq_true,ite_false] at diff
        exact Nat.le_trans (ir diff) (Nat.le_add_left _ _)
    · exact Nat.le_trans (price q e) (Nat.le_add_right _ _)

-- General coupled lower bound. No side information is carried between
-- epochs except what is already encoded by the two models.
def linked (u : Model W Q V) (rel : W → W → Prop)
    (p r : Plan Q V) (b : Nat) :=
  ∀ x y, rel x y → good m p x ∧ good u r y ∧ cost m x p + cost u y r ≤ b

theorem lower_pair (u : Model W Q V) (rel : W → W → Prop)
    (p r : Plan Q V) (b : Nat) (ok : linked m u rel p r b)
    (x y i j : W) (xy : rel x y) (ij : rel i j)
    (a c : Nat) (f : m.target x ≠ m.target i) (g : u.target y ≠ u.target j)
    (l : ∀ q, m.read x q ≠ m.read i q → a ≤ m.price q)
    (k : ∀ q, u.read y q ≠ u.read j q → c ≤ u.price q) :
    a+c ≤ b := by
  obtain ⟨ox,oy,pay⟩ := ok _ _ xy
  obtain ⟨oi,oj,_⟩ := ok _ _ ij
  have one := must_pay m x i p a l (by rw [ox.2,oi.2];exact f)
  have two := must_pay u y j r c k (by rw [oy.2,oj.2];exact g)
  exact Nat.le_trans (Nat.add_le_add one two) pay

namespace Switch
abbrev State := Bool × Bool × Bool

def model (a b : Nat) : Model State (Fin 3) Bool where
  read x q := if q = 0 then x.1 else if q = 1 then x.2.1 else x.2.2
  target x := if x.1 then x.2.2 else x.2.1
  menu := [0,1,2]
  price q := if q = 0 then 0 else if q = 1 then a else b

def policy : Plan (Fin 3) Bool := .ask 0
  (.ask 2 (.stop true) (.stop false)) (.ask 1 (.stop true) (.stop false))

theorem works (a b : Nat) (s : State) :
    good (model a b) policy s ∧
    cost (model a b) s policy = if s.1 then b else a := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp [good,policy,cost,legal,run,model]

-- Prices a,b are arbitrary. If the selector is
-- shared, each real pair pays both bills once, never the larger twice.
theorem exact_linked (a b : Nat) :
    linked (model a b) (model b a) (fun x y => x.1 = y.1) policy policy (a+b) ∧
    ∀ p r k, linked (model a b) (model b a) (fun x y => x.1 = y.1) p r k → a+b ≤ k := by
  constructor
  · intro x y e
    refine ⟨(works a b x).1,(works b a y).1,?_⟩
    rw [(works a b x).2,(works b a y).2,e]
    split <;> omega
  · intro p r k ok
    apply lower_pair _ _ _ p r k ok (false,false,false) (false,false,false)
      (false,true,false) (false,true,false) rfl rfl a b (by simp [model]) (by simp [model])
    · intro q h
      by_cases z : q = 0
      · simp [model,z] at h
      by_cases o : q = 1
      · simp [model,o]
      · simp [model,z,o] at h
    · intro q h
      by_cases z : q = 0
      · simp [model,z] at h
      by_cases o : q = 1
      · simp [model,o]
      · simp [model,z,o] at h

theorem exact_free (a b : Nat) (ord : b ≤ a) :
    linked (model a b) (model b a) (fun _ _ => True) policy policy (a+a) ∧
    ∀ p r k, linked (model a b) (model b a) (fun _ _ => True) p r k → a+a ≤ k := by
  constructor
  · intro x y _
    refine ⟨(works a b x).1,(works b a y).1,?_⟩
    rw [(works a b x).2,(works b a y).2]
    split <;> split <;> omega
  · intro p r k ok
    apply lower_pair _ _ _ p r k ok (false,false,false) (true,false,false)
      (false,true,false) (true,false,true) trivial trivial a a (by simp [model]) (by simp [model])
    · intro q h
      by_cases z : q = 0
      · simp [model,z] at h
      by_cases o : q = 1
      · simp [model,o]
      · simp [model,z,o] at h
    · intro q h
      by_cases z : q = 0
      · simp [model,z] at h
      by_cases o : q = 1
      · simp [model,o] at h
      · simp [model,z,o]
end Switch
end Policy
