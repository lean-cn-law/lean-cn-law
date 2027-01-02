import Plan
namespace Policy
variable {W Q V : Type} [DecidableEq V] (m : Model W Q V)

def flat (d : List W) := d.all (fun x => d.all (fun y => decide (m.target x = m.target y)))

theorem flat_iff (d : List W) :
    flat m d = true ↔ ∀ x ∈ d, ∀ y ∈ d, m.target x = m.target y := by
  simp [flat,List.all_eq_true]

theorem constant_ok [Inhabited V] (d : List W) (b : Nat) (h : flat m d = true) :
    attainable m d b := by
  cases d with
  | nil => exact ⟨.stop default,fun _ e => nomatch e⟩
  | cons w ws =>
    refine ⟨.stop (m.target w),?_⟩
    intro x hx
    exact ⟨⟨trivial,(flat_iff m _).mp h w (by simp) x hx⟩,Nat.zero_le _⟩

def splitAtQ (d : List W) (q : Q) : Bool :=
  decide ((branch m d q true).length < d.length) &&
  decide ((branch m d q false).length < d.length)

omit [DecidableEq V] in
theorem split_iff (d : List W) (q : Q) :
    splitAtQ m d q = true ↔
    (∃ x ∈ d, m.read x q = false) ∧ (∃ x ∈ d, m.read x q = true) := by
  simp [splitAtQ,branch,List.length_filter_lt_length_iff_exists]

omit [DecidableEq V] in
theorem sizes {d : List W} {q : Q} {n : Nat}
    (cut : splitAtQ m d q = true) (h : d.length ≤ n+1) :
    (branch m d q true).length ≤ n ∧ (branch m d q false).length ≤ n := by
  simp [splitAtQ] at cut
  omega

def win : Nat → List W → Nat → Bool
  | 0,d,_ => flat m d
  | n+1,d,b =>
    flat m d || m.menu.any fun q =>
      splitAtQ m d q && decide (m.price q ≤ b) &&
      win n (branch m d q true) (b-m.price q) &&
      win n (branch m d q false) (b-m.price q)

theorem step (d : List W) (n b : Nat) :
    win m (n+1) d b = true ↔ flat m d = true ∨
    ∃ q ∈ m.menu, splitAtQ m d q = true ∧ m.price q ≤ b ∧
      win m n (branch m d q true) (b-m.price q) = true ∧
      win m n (branch m d q false) (b-m.price q) = true := by
  simp [win,List.any_eq_true,and_assoc]

theorem sound [Inhabited V] (d : List W) (n b : Nat) (h : win m n d b = true) :
    attainable m d b := by
  induction n generalizing d b with
  | zero => exact constant_ok m _ _ h
  | succ n ih =>
    rcases (step m d n b).mp h with f | ⟨q,hq,cut,hc,l,r⟩
    · exact constant_ok m _ _ f
    obtain ⟨w,hw,_⟩ := ((split_iff m _ _).mp cut).1
    obtain ⟨u,hu⟩ := ih _ _ l
    obtain ⟨v,hv⟩ := ih _ _ r
    exact ⟨.ask q u v,(ask_iff m d w hw _ _ _ _).2 ⟨hq,hc,hu,hv⟩⟩

-- The competitor may test redundant or zero-cost queries arbitrarily often.
-- Constant answers permit erasing that node without spending depth.
theorem complete (p : Plan Q V) (d : List W) (n b : Nat) (size : d.length ≤ n)
    (ok : fits m d p b) : win m n d b = true := by
  induction p generalizing d n b with
  | stop v =>
    have f : flat m d = true := (flat_iff m d).2 fun x hx y hy =>
      ((ok x hx).1.2.symm.trans (ok y hy).1.2)
    cases n with
    | zero => exact f
    | succ k => exact (step m _ _ _).2 (.inl f)
  | ask q l r il ir =>
    by_cases non : ∃ w, w ∈ d
    · obtain ⟨w,hw⟩ := non
      obtain ⟨hq,hc,a,c⟩ := (ask_iff m d w hw _ _ _ _).mp ok
      by_cases cut : splitAtQ m d q = true
      · cases n with
        | zero =>
          have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
          simp [e] at hw
        | succ k =>
          obtain ⟨x,y⟩ := sizes m cut size
          exact (step m _ _ _).2 (.inr ⟨q,hq,cut,hc,il _ _ _ x a,ir _ _ _ y c⟩)
      · by_cases yes : ∃ x ∈ d, m.read x q = true
        · have allY : ∀ x ∈ d, m.read x q = true := by
            intro x hx
            cases e : m.read x q with
            | true => rfl
            | false => exact False.elim (cut ((split_iff m _ _).2 ⟨⟨x,hx,e⟩,yes⟩))
          rw [branch_all m allY] at a
          exact il d n b size (relax m a (Nat.sub_le _ _))
        · have allN : ∀ x ∈ d, m.read x q = false := by
            intro x hx
            cases e : m.read x q with
            | false => rfl
            | true => exact False.elim (yes ⟨x,hx,e⟩)
          rw [branch_all m allN] at c
          exact ir d n b size (relax m c (Nat.sub_le _ _))
    · have f := (flat_iff m d).2 (fun x hx => False.elim (non ⟨x,hx⟩))
      cases n with
      | zero => exact f
      | succ k => exact (step m _ _ _).2 (.inl f)

def can (d : List W) (b : Nat) := win m d.length d b

theorem certified [Inhabited V] (d : List W) (b : Nat) :
    can m d b = true ↔ attainable m d b :=
  ⟨sound m _ _ _,fun ⟨p,h⟩ => complete m p d _ b (Nat.le_refl _) h⟩

def optimum (d : List W) (b : Nat) :=
  attainable m d b ∧ ∀ a, attainable m d a → b ≤ a

theorem adjacent [Inhabited V] (d : List W) (b : Nat) :
    optimum m d b ↔ can m d b = true ∧ (b = 0 ∨ can m d (b-1) = false) := by
  constructor
  · rintro ⟨ok,lo⟩
    refine ⟨(certified m _ _).2 ok,?_⟩
    by_cases z : b = 0
    · exact .inl z
    right
    cases e : can m d (b-1) with
    | false => rfl
    | true => have := lo _ ((certified m _ _).1 e); omega
  · rintro ⟨ok,no⟩
    refine ⟨(certified m _ _).1 ok,?_⟩
    rintro a ⟨p,h⟩
    by_cases ge : b ≤ a
    · exact ge
    have e := (certified m d (b-1)).2 ⟨p,relax m h (by omega)⟩
    rcases no with z|bad
    · omega
    · simp [e] at bad
end Policy
