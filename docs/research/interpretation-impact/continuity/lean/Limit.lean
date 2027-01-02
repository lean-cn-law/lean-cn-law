import Solve

namespace Policy
variable {W Q V : Type} (m : Model W Q V)

theorem indistinguishable (p : Plan Q V) (x y : W)
    (ok : legal m x p) (e : ∀ q ∈ m.menu, m.read x q = m.read y q) :
    run m x p = run m y p := by
  induction p with
  | stop v => rfl
  | ask q l r il ir =>
    rw [legal] at ok
    obtain ⟨hq,k⟩ := ok
    rw [run,run,← e q hq]
    cases t : m.read x q with
    | true => simp [t] at k; exact il k
    | false => simp [t] at k; exact ir k

theorem must_separate (d : List W) (p : Plan Q V)
    (h : ∀ w ∈ d, good m p w) : separates m d := by
  intro x hx y hy diff
  apply Classical.byContradiction
  intro none
  apply diff
  rw [← (h x hx).2,← (h y hy).2]
  apply indistinguishable m p x y (h x hx).1
  intro q hq
  exact Classical.byContradiction fun ne => none ⟨q,hq,ne⟩

theorem restrict_sep {d e : List W} (s : separates m d) (sub : e ⊆ d) :
    separates m e :=
  fun x hx y hy => s x (sub hx) y (sub hy)

variable [DecidableEq V]

theorem cut_exists (d : List W) (s : separates m d) (f : flat m d ≠ true) :
    ∃ q ∈ m.menu, splitAtQ m d q = true := by
  apply Classical.byContradiction
  intro no
  apply f
  apply (flat_iff m d).2
  intro x hx y hy
  apply Classical.byContradiction
  intro ne
  obtain ⟨q,hq,neq⟩ := s x hx y hy ne
  refine no ⟨q,hq,(split_iff m d q).2 ?_⟩
  cases a : m.read x q <;> cases b : m.read y q
  · simp [a,b] at neq
  · exact ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩
  · exact ⟨⟨y,hy,b⟩,⟨x,hx,a⟩⟩
  · simp [a,b] at neq

theorem cap (c : Nat) (bound : ∀ q ∈ m.menu, m.price q ≤ c)
    (n : Nat) (d : List W) (b : Nat) (sz : d.length ≤ n)
    (fund : n*c ≤ b) (s : separates m d) : win m n d b = true := by
  induction n generalizing d b with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero sz)
    simp [e,win,flat]
  | succ k ih =>
    apply (step m d k b).2
    by_cases f : flat m d = true
    · exact .inl f
    obtain ⟨q,hq,cut⟩ := cut_exists m d s f
    have le := bound q hq
    rw [Nat.succ_mul] at fund
    obtain ⟨l,r⟩ := sizes m cut sz
    have rest : k*c ≤ b - m.price q := by omega
    exact .inr ⟨q,hq,cut,by omega,
      ih _ _ l rest (restrict_sep m s (branch_sub m)),
      ih _ _ r rest (restrict_sep m s (branch_sub m))⟩

theorem boundary [Inhabited V] (d : List W) (c : Nat)
    (bound : ∀ q ∈ m.menu, m.price q ≤ c) :
    can m d (d.length * c) = true ↔ separates m d := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (certified m _ _).1 h
    exact must_separate m _ _ fun w hw => (hp w hw).1
  · exact cap m c bound _ _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem impossible [Inhabited V] (d : List W) (c : Nat)
    (bound : ∀ q ∈ m.menu, m.price q ≤ c) :
    (¬ ∃ b, attainable m d b) ↔
      ∃ x ∈ d, ∃ y ∈ d, m.target x ≠ m.target y ∧
        ∀ q ∈ m.menu, m.read x q = m.read y q := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨_,(certified m _ _).1 ((boundary m d c bound).2 ?_)⟩
    intro x hx y hy ne
    apply Classical.byContradiction
    intro same
    exact bad ⟨x,hx,y,hy,ne,fun q hq =>
      Classical.byContradiction fun diff => same ⟨q,hq,diff⟩⟩
  · rintro ⟨x,hx,y,hy,diff,e⟩ ⟨b,p,hp⟩
    obtain ⟨q,hq,neq⟩ := must_separate m d p (fun w hw => (hp w hw).1) x hx y hy diff
    exact neq (e q hq)
end Policy
