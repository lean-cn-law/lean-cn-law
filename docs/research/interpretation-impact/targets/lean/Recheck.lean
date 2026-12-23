import Std

/- A world here is a *jointly feasible pair* of states; the chosen target of
   comparison is fixed before deciding whether its value is preserved. -/
namespace Recheck
variable {W K Q : Type} (ok : W → Prop) (key : W → K) (keep : W → Bool)

def Seen (k : K) (b : Bool) : Prop :=
  ∃ x, ok x ∧ key x = k ∧ keep x = b

def Safe (k : K) : Prop :=
  (∃ x, ok x ∧ key x = k) ∧ ∀ x, ok x → key x = k → keep x = true

def Mixed (k : K) : Prop :=
  Seen ok key keep k true ∧ Seen ok key keep k false

theorem safe_iff (k : K) :
    Safe ok key keep k ↔ Seen ok key keep k true ∧ ¬ Seen ok key keep k false := by
  constructor
  · rintro ⟨⟨x,hx,ex⟩,all⟩
    refine ⟨⟨x,hx,ex,all x hx ex⟩,?_⟩
    rintro ⟨y,hy,ey,ny⟩
    exact Bool.noConfusion ((all y hy ey).symm.trans ny)
  · rintro ⟨⟨x,hx,ex,_⟩,n⟩
    refine ⟨⟨x,hx,ex⟩,?_⟩
    intro y hy ey
    cases t : keep y with
    | true => rfl
    | false => exact False.elim (n ⟨y,hy,ey,t⟩)

theorem safe_on_subset (narrow : W → Prop) (sub : ∀ x, narrow x → ok x)
    (k : K) (live : ∃ x, narrow x ∧ key x = k) (s : Safe ok key keep k) :
    Safe narrow key keep k :=
  ⟨live, fun x hx ex => s.2 x (sub x hx) ex⟩

theorem mixed_of_diff (x y : W) (hx : ok x) (hy : ok y)
    (eq : key x = key y) (d : keep x ≠ keep y) : Mixed ok key keep (key x) := by
  cases a : keep x <;> cases b : keep y
  · exact False.elim (d (a.trans b.symm))
  · exact ⟨⟨y,hy,eq.symm,b⟩,⟨x,hx,rfl,a⟩⟩
  · exact ⟨⟨x,hx,rfl,a⟩,⟨y,hy,eq.symm,b⟩⟩
  · exact False.elim (d (a.trans b.symm))

variable (probe : W → Q)
-- Exact two-sided identification for a fixed optional observation.
def Exact (ask : K → Prop) : Prop :=
  ∀ x, ok x → ∀ y, ok y → key x = key y →
    (ask (key x) → probe x = probe y) → keep x = keep y

theorem exact_iff (ask : K → Prop) :
    Exact ok key keep probe ask ↔
      Exact ok key keep probe (fun _ => True) ∧
        ∀ k, Mixed ok key keep k → ask k := by
  constructor
  · intro h
    refine ⟨fun x hx y hy e p => h x hx y hy e (fun _ => p trivial),?_⟩
    rintro k ⟨⟨x,hx,kx,tx⟩,⟨y,hy,ky,fy⟩⟩
    apply Classical.byContradiction
    intro n
    have d := h x hx y hy (kx.trans ky.symm) (fun a => (n (kx ▸ a)).elim)
    exact Bool.noConfusion (tx.symm.trans (d.trans fy))
  · rintro ⟨enough,needed⟩ x hx y hy e p
    apply Classical.byContradiction
    intro ne
    exact ne (enough x hx y hy e (fun _ => p (needed _ (mixed_of_diff ok key keep x y hx hy e ne))))

theorem least_exact (full : Exact ok key keep probe (fun _ => True)) :
    Exact ok key keep probe (Mixed ok key keep) ∧
    ∀ ask, Exact ok key keep probe ask → ∀ k, Mixed ok key keep k → ask k :=
  ⟨(exact_iff ok key keep probe _).mpr ⟨full,fun _ m => m⟩,
   fun ask h => ((exact_iff ok key keep probe ask).mp h).2⟩

theorem impossible (x y : W) (hx : ok x) (hy : ok y) (eq : key x = key y)
    (p : probe x = probe y) (d : keep x ≠ keep y) :
    ¬ ∃ ask, Exact ok key keep probe ask := by
  rintro ⟨_,h⟩
  exact d (h x hx y hy eq (fun _ => p))

def seenB [DecidableEq K] (xs : List W) (k : K) (b : Bool) :=
  xs.any fun x => decide (key x = k ∧ keep x = b)

theorem seenB_iff [DecidableEq K] (xs : List W) (k : K) (b : Bool) :
    seenB key keep xs k b = true ↔ Seen (fun x => x ∈ xs) key keep k b := by
  simp [seenB,Seen,List.any_eq_true]

def exactB [DecidableEq K] [DecidableEq Q] (xs : List W) (ask : K → Bool) :=
  xs.all fun x => xs.all fun y =>
    decide (key x = key y → (ask (key x) = true → probe x = probe y) → keep x = keep y)

theorem exactB_iff [DecidableEq K] [DecidableEq Q] (xs : List W) (ask : K → Bool) :
    exactB key keep probe xs ask = true ↔
      Exact (fun x => x ∈ xs) key keep probe (fun k => ask k = true) := by
  simp only [exactB,Exact,List.all_eq_true,decide_eq_true_eq]

structure Row where
  coarse : Bool
  same : Bool
  extra : Bool
  deriving DecidableEq, Repr

-- A closed vocabulary of directions from R09. Additional routes are not admitted.
def admin (firstAnnul affirm : Bool) : Row :=
  ⟨firstAnnul == !affirm, firstAnnul == (firstAnnul && affirm), affirm⟩

def adminRows := [admin true false, admin true false, admin true true, admin false true]

def inBand (lo hi cut : Nat) : Bool := decide (lo ≤ cut ∧ cut ≤ hi)
def band (l h l' h' cut : Nat) : Row :=
  ⟨h == h', inBand l h cut == inBand l' h' cut, l == l'⟩
def termRows := [band 144 228 144 240 150, band 144 228 168 228 150,
  band 144 240 168 228 150]

def support (rows : List Row) (k : Bool) :=
  (seenB Row.coarse Row.same rows k true, seenB Row.coarse Row.same rows k false)

def check (rows : List Row) := exactB Row.coarse Row.same Row.extra rows

theorem closed_admin (a b c d : Bool)
    (k : (admin a b).coarse = (admin c d).coarse)
    (q : (admin a b).extra = (admin c d).extra) :
    (admin a b).same = (admin c d).same := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [admin]

theorem admin_replay :
    support adminRows true = (true,true) ∧ support adminRows false = (true,false) ∧
    check adminRows id = true ∧ check adminRows (fun _ => false) = false := by decide

theorem term_replay :
    support termRows false = (true,true) ∧ support termRows true = (false,true) ∧
    check termRows (fun k => !k) = true ∧ check termRows (fun _ => false) = false := by decide

theorem empty_rejected (k : Bool) :
    ¬ Safe (fun x => x ∈ ([] : List Row)) Row.coarse Row.same k := by
  simp [Safe]

-- Counterexample to extrapolating a probe proved sufficient on a finite sample.
def wide := [band 100 140 100 160 150, band 100 160 100 170 150]

theorem split_fails :
    ¬ ∃ ask, Exact (fun x => x ∈ wide) Row.coarse Row.same Row.extra ask := by
  exact impossible _ _ _ _ (band 100 140 100 160 150) (band 100 160 100 170 150)
    (by decide) (by decide) rfl rfl (by decide)

theorem threshold (l h l' h' t : Nat) (a : t ≤ h) (b : t ≤ h') :
    (band l h l' h' t).same = true ↔ (l ≤ t ↔ l' ≤ t) := by
  simp [band,inBand,a,b]

theorem joint_projection {A B : Type} (x y : A × B) :
    x = y ↔ x.1 = y.1 ∧ x.2 = y.2 := by
  exact ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun h => Prod.ext h.1 h.2⟩

theorem same_answer_different_basis :
    ((true,false) : Bool × Bool).1 = (true,true).1 ∧
    ((true,false) : Bool × Bool) ≠ (true,true) := by decide

end Recheck

#print axioms Recheck.safe_iff
#print axioms Recheck.safe_on_subset
#print axioms Recheck.mixed_of_diff
#print axioms Recheck.exact_iff
#print axioms Recheck.least_exact
#print axioms Recheck.impossible
#print axioms Recheck.seenB_iff
#print axioms Recheck.exactB_iff
#print axioms Recheck.closed_admin
#print axioms Recheck.admin_replay
#print axioms Recheck.term_replay
#print axioms Recheck.empty_rejected
#print axioms Recheck.split_fails
#print axioms Recheck.threshold
#print axioms Recheck.joint_projection
#print axioms Recheck.same_answer_different_basis
