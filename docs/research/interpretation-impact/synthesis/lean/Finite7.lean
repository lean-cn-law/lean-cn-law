import Fuse7

/- Executable checker for finite blocker lists. Repeated rows represent
   a single semantic constraint. No sortedness or uniqueness hypothesis. -/
namespace S7.Finite
open S7.System
abbrev Row := List String
abbrev Bank := List Row
def holds (r : Row) (e : String) := e ∈ r
def bank (a : Bank) : System String := ⟨fun r => ∃ q ∈ a, r = holds q⟩
def within (q r : Row) := q.all fun e => r.contains e
def marked (s r : Row) := r.any fun e => s.contains e
def check (a : Bank) (s : Row) := a.all (marked s)
def prior (a : Bank) (r : Row) := a.any fun q => within q r
def selected (a b : Bank) (r : Row) :=
  !prior a r && b.all (fun q => !within q r || within r q)
def reduce (a b : Bank) := b.filter (selected a b)

theorem sub (q r : Row) :
    within q r = true ↔ ∀ e, holds q e → holds r e := by
  simp [within,holds]
theorem found (s r : Row) :
    marked s r = true ↔ hit (holds s) (holds r) := by
  simp [marked,hit,holds,and_comm]
theorem checked (a : Bank) (s : Row) :
    check a s = true ↔ (bank a).safe (holds s) := by
  rw [check,List.all_eq_true]
  constructor
  · rintro pass q ⟨v,m,rfl⟩
    exact (found _ _).mp (pass _ m)
  · intro pass q m
    exact (found _ _).mpr (pass _ ⟨q,m,rfl⟩)

theorem priorPassed (a : Bank) (r : Row) :
    prior a r = true ↔ (bank a).inherited (holds r) := by
  simp only [prior,List.any_eq_true,sub]
  constructor
  · rintro ⟨q,m,c⟩
    exact ⟨_,⟨q,m,rfl⟩,c⟩
  · rintro ⟨_,⟨q,m,rfl⟩,c⟩
    exact ⟨q,m,c⟩

theorem keep (a b : Bank) (r : Row) (y : r ∈ b) :
    selected a b r = true ↔ (bank a).essential (bank b) (holds r) := by
  have notOld : (!prior a r) = true ↔ ¬(bank a).inherited (holds r) := by
    rw [←priorPassed]
    cases prior a r <;> decide
  rw [selected,Bool.and_eq_true,notOld,List.all_eq_true]
  constructor
  · rintro ⟨neg,k⟩
    refine ⟨⟨⟨r,y,rfl⟩,neg⟩,?_⟩
    rintro _ ⟨⟨q,u,rfl⟩,_⟩ l
    have x := k q u
    rw [(sub _ _).mpr l] at x
    have g : within r q = true := x
    exact funext fun i => propext ⟨l i,(sub _ _).mp g i⟩
  · rintro ⟨⟨_,neg⟩,k⟩
    refine ⟨neg,?_⟩
    intro q u
    cases t : within q r with
    | false => rfl
    | true =>
      have l := (sub _ _).mp t
      have n : ¬(bank a).inherited (holds q) := by
        rintro ⟨v,m,j⟩
        exact neg ⟨v,m,fun i w => l i (j i w)⟩
      have e := k (holds q) ⟨⟨q,u,rfl⟩,n⟩ l
      have g : within r q = true := (sub _ _).mpr (by rw [e]; exact fun _ x => x)
      simp [g]

theorem computes (a b : Bank) :
    bank (reduce a b) = (bank a).basis (bank b) := by
  have h : (bank (reduce a b)).row = ((bank a).basis (bank b)).row := by
    funext r
    apply propext
    constructor
    · rintro ⟨q,m,rfl⟩
      obtain ⟨u,v⟩ := List.mem_filter.mp m
      exact (keep a b q u).mp v
    · intro p
      obtain ⟨q,m,rfl⟩ := p.1.1
      exact ⟨q,List.mem_filter.mpr ⟨m,(keep a b q m).mpr p⟩,rfl⟩
  exact congrArg System.mk h

-- Finite tables already suffice even though String itself is infinite.
-- Use a roster containing only the IDs in these tables for descent.
theorem finiteRows (a b : Bank) : (bank a).wellBased (bank b) := by
  intro r p
  let below := fun n => ∃ q, (bank a).extra (bank b) q ∧
    (∀ i, q i → r i) ∧ weight q b.flatten = n
  have init : below (weight r b.flatten) := ⟨r,p,fun _ x => x,rfl⟩
  have least : ∀ n, below n → ∃ j, below j ∧ ∀ k, below k → j ≤ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ok
      by_cases less : ∃ k, below k ∧ k < n
      · obtain ⟨k,w,v⟩ := less
        exact ih k v w
      exact ⟨n,ok,fun k w => Nat.le_of_not_gt fun x => less ⟨k,w,x⟩⟩
  obtain ⟨j,⟨q,m,u,rfl⟩,lo⟩ := least _ init
  refine ⟨q,⟨m,?_⟩,u⟩
  intro z nz t
  funext e
  apply propext
  refine ⟨t _,?_⟩
  intro y
  have l := lo (weight z b.flatten) ⟨z,nz,fun k f => u k (t k f),rfl⟩
  have mem : e ∈ b.flatten := by
    obtain ⟨v,vb,e0⟩ := m.1
    rw [e0] at y
    exact List.mem_flatten.mpr ⟨v,vb,y⟩
  exact Classical.byContradiction fun no =>
    Nat.not_le_of_lt (strict z q t e no y b.flatten mem) l

theorem dynamic (a b : Bank) (s : Row) (prev : check a s = true) :
    check b s = check (reduce a b) s := by
  have h := (checked a s).mp prev
  apply Bool.eq_iff_iff.mpr
  rw [checked,checked,computes]
  exact ⟨fun o r y => o r y.1.1, ((bank a).basisLeast (bank b) (finiteRows a b)).1 _ h⟩

theorem asSmallAsPossible (a b z : Bank)
    (part : ∀ r, (bank z).row r → (bank b).row r)
    (enough : (bank a).refinementTarget (bank b) (bank z)) :
    ∀ q, (bank (reduce a b)).row q → (bank z).row q := by
  rw [computes]
  exact ((bank a).basisLeast (bank b) (finiteRows a b)).2 _ part enough
end S7.Finite
