namespace Alias33
open Core33
variable {W K I : Type}
def Mixed (D N : W → Prop) (key : W → K) :=
  ∃ x y, D x ∧ D y ∧ key x = key y ∧ N x ∧ ¬N y
def Exact (D N : W → Prop) (key : W → K) (e : K → Prop) :=
  ∀ x, D x → (e (key x) ↔ N x)
def Lower (D N : W → Prop) (key : W → K) (k : K) :=
  (∃ x, D x ∧ key x = k) ∧ (∀ x, D x → key x = k → N x)
def Upper (D N : W → Prop) (key : W → K) (k : K) :=
  ∃ x, D x ∧ key x = k ∧ N x
theorem sandwich (D N : W → Prop) (key : W → K) (x : W) (d : D x) :
    (Lower D N key (key x) → N x) ∧ (N x → Upper D N key (key x)) :=
  ⟨fun h => h.2 x d rfl,fun n => ⟨x,d,rfl,n⟩⟩
theorem strongest (D N : W → Prop) (key : W → K) (e : K → Prop)
    (ok : ∀ x, D x → e (key x) → N x) (x : W) (d : D x) (h : e (key x)) :
    Lower D N key (key x) :=
  ⟨⟨x,d,rfl⟩,fun y dy eq => ok y dy (eq.symm ▸ h)⟩
theorem weakest (D N : W → Prop) (key : W → K) (e : K → Prop)
    (ok : ∀ x, D x → N x → e (key x)) (k : K) (h : Upper D N key k) : e k := by
  obtain ⟨x,d,rfl,n⟩ := h
  exact ok x d n

theorem clash (D N : W → Prop) (key : W → K) :
    Mixed D N key ↔ ∃ k, Upper D N key k ∧ ¬ Lower D N key k := by
  constructor
  · rintro ⟨x,y,a,b,h,n,m⟩
    exact ⟨key x,⟨x,a,rfl,n⟩,fun l => m (l.2 y b h.symm)⟩
  · rintro ⟨k,⟨x,a,rfl,n⟩,p⟩
    apply Classical.byContradiction
    intro no
    apply p
    exact ⟨⟨x,a,rfl⟩,fun y b h => Classical.byContradiction fun m => no ⟨x,y,a,b,h.symm,n,m⟩⟩
theorem identifiable (D N : W → Prop) (key : W → K) :
    (∃ e, Exact D N key e) ↔ ¬Mixed D N key := by
  constructor
  · rintro ⟨e,g⟩ ⟨x,y,a,b,h,n,m⟩
    exact m ((g y b).mp (h ▸ ((g x a).mpr n)))
  · intro no
    refine ⟨Upper D N key,fun x a => ⟨?_,fun n => ⟨x,a,rfl,n⟩⟩⟩
    rintro ⟨y,b,h,n⟩
    exact Classical.byContradiction fun m => no ⟨y,x,b,a,h,n,m⟩
def Opp (D N : W → Prop) (p : W × W) := D p.1 ∧ D p.2 ∧ N p.1 ∧ ¬N p.2
def Agrees (obs : I → W → Bool) (p : W × W) (i : I) := obs i p.1 = obs i p.2
def Read (obs : I → W → Bool) (s : List I) (x : W) := fun i => i ∈ s ∧ obs i x = true
theorem equalKey (obs : I → W → Bool) (s : List I) (x y : W) :
    Read obs s x = Read obs s y ↔ ∀ i ∈ s, Agrees obs (x,y) i := by
  constructor
  · intro e i m
    have z := congrFun e i
    change (i ∈ s ∧ obs i x = true) = (i ∈ s ∧ obs i y = true) at z
    simp [m] at z
    exact z
  · intro h
    funext i
    apply propext
    exact ⟨fun ⟨m,a⟩ => ⟨m,(h i m).symm.trans a⟩,fun ⟨m,a⟩ => ⟨m,(h i m).trans a⟩⟩
theorem noAlias (D N : W → Prop) (obs : I → W → Bool) (s : List I) :
    (∃ e, Exact D N (Read obs s) e) ↔ Bad (Opp D N) (Agrees obs) s := by
  rw [identifiable]
  constructor
  · rintro no ⟨⟨x,y⟩,⟨a,b,n,m⟩,h⟩
    exact no ⟨x,y,a,b,(equalKey obs s x y).mpr h,n,m⟩
  · rintro no ⟨x,y,a,b,h,n,m⟩
    exact no ⟨(x,y),⟨a,b,n,m⟩,(equalKey obs s x y).mp h⟩
theorem keyCatalogue (D N : W → Prop) (obs : I → W → Bool)
    (test : List I → Bool) (ok : ∀ xs, test xs = true ↔ Bad (Opp D N) (Agrees obs) xs)
    (pool s : List I) (sub : s.Sublist pool) :
    (∃ e, Exact D N (Read obs s) e) ↔ ∃ t ∈ generate test pool, t.Sublist s :=
  (noAlias D N obs s).trans (exactCover _ _ _ ok _ _ sub)
theorem twoCompletions (D : W → Prop) (N P : W → Prop) (key : W → K)
    (x : W) (d : D x) (n : N x) (p : ¬P x) :
    ¬∃ e, Exact D N key e ∧ Exact D P key e := by
  rintro ⟨_,h,k⟩
  exact p ((k x d).mp ((h x d).mpr n))
end Alias33

#print axioms Alias33.sandwich
#print axioms Alias33.strongest
#print axioms Alias33.weakest
#print axioms Alias33.clash
#print axioms Alias33.identifiable
#print axioms Alias33.equalKey
#print axioms Alias33.noAlias
#print axioms Alias33.keyCatalogue
#print axioms Alias33.twoCompletions
