import Std

namespace Fiber58

universe u v w
variable {X : Type u} {K : Type v} {Y : Type w}

-- X contains only legal facts. An edge listed in either order permits a step.
inductive Reach (adj : X → X → Prop) (key : X → K) : X → X → Prop where
  | stay (x : X) : Reach adj key x x
  | hop {x y : X} : adj x y → key x = key y → Reach adj key x y
  | back {x y : X} : Reach adj key x y → Reach adj key y x
  | chain {x y z : X} : Reach adj key x y → Reach adj key y z → Reach adj key x z

def EdgeOK (adj : X → X → Prop) (key : X → K) (out : X → Y) : Prop :=
  ∀ x y, adj x y → key x = key y → out x = out y

def KeyOK (key : X → K) (out : X → Y) : Prop :=
  ∀ x y, key x = key y → out x = out y

def Connected (adj : X → X → Prop) (key : X → K) : Prop :=
  ∀ x y, key x = key y → Reach adj key x y

variable {adj : X → X → Prop} {key : X → K} {out : X → Y}

theorem along (he : EdgeOK adj key out) {x y : X}
    (p : Reach adj key x y) : out x = out y := by
  induction p with
  | stay _ => rfl
  | hop ha hk => exact he _ _ ha hk
  | back _ ih => exact ih.symm
  | chain _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem reachKey {x y : X} (p : Reach adj key x y) : key x = key y :=
  along (out := key) (fun _ _ _ hk => hk) p

theorem sufficient (hc : Connected adj key) (he : EdgeOK adj key out) :
    KeyOK key out :=
  fun x y hk => along he (hc x y hk)

-- The indicator is a logical witness even without decidable reachability.
theorem component (adj : X → X → Prop) (key : X → K) (root : X) :
    ∃ f : X → Bool, EdgeOK adj key f ∧
      ∀ y, f y = true ↔ Reach adj key root y := by
  classical
  let bit : Prop → Bool := fun p => if p then true else false
  refine ⟨fun y => bit (Reach adj key root y), ?_, ?_⟩
  · intro y z ha hk
    have e : Reach adj key y z := .hop ha hk
    have same : Reach adj key root y ↔ Reach adj key root z :=
      ⟨fun q => .chain q e, fun q => .chain q (.back e)⟩
    exact congrArg bit (propext same)
  · intro y
    by_cases h : Reach adj key root y <;> simp [bit, h]

theorem allIff (adj : X → X → Prop) (key : X → K) :
    (∀ f : X → Bool, EdgeOK adj key f → KeyOK key f) ↔ Connected adj key := by
  constructor
  · intro test x y hk
    obtain ⟨f, he, spec⟩ := component adj key x
    have hx : f x = true := (spec x).mpr (.stay x)
    exact (spec y).mp ((test f he x y hk).symm.trans hx)
  · intro hc f he
    exact sufficient hc he

-- A certificate can list a smaller same-key neighbor for each positive rank.
def Descends (adj : X → X → Prop) (key : X → K) (rank : X → Nat) : Prop :=
  ∀ x, rank x ≠ 0 → ∃ y, rank y < rank x ∧ key x = key y ∧ (adj x y ∨ adj y x)

variable {rank : X → Nat}

theorem toRoot (hd : Descends adj key rank) (x : X) :
    ∃ r, rank r = 0 ∧ Reach adj key x r := by
  have aux (n : Nat) : ∀ v, rank v ≤ n → ∃ r, rank r = 0 ∧ Reach adj key v r := by
    induction n with
    | zero =>
      intro v hv
      exact ⟨v, Nat.le_antisymm hv (Nat.zero_le _), .stay v⟩
    | succ n ih =>
      intro v hv
      by_cases hz : rank v = 0
      · exact ⟨v, hz, .stay v⟩
      obtain ⟨w, hw, hk, ha⟩ := hd v hz
      have hn : rank w ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hw hv)
      obtain ⟨r, hr, p⟩ := ih w hn
      have q : Reach adj key v w := by
        cases ha with
        | inl a => exact .hop a hk
        | inr a => exact .back (.hop a hk.symm)
      exact ⟨r, hr, .chain q p⟩
  exact aux (rank x) x (Nat.le_refl _)

theorem rankConnected (hd : Descends adj key rank)
    (unique : ∀ r s, rank r = 0 → rank s = 0 → key r = key s → r = s) :
    Connected adj key := by
  intro x y hk
  obtain ⟨r, hr, px⟩ := toRoot hd x
  obtain ⟨s, hs, py⟩ := toRoot hd y
  have eq : r = s := unique r s hr hs ((reachKey px).symm.trans (hk.trans (reachKey py)))
  subst s
  exact .chain px (.back py)

-- When several roots remain, only the comparisons among same-key roots are missing.
theorem checkRoots (hd : Descends adj key rank) (he : EdgeOK adj key out) :
    KeyOK key out ↔
      ∀ r s, rank r = 0 → rank s = 0 → key r = key s → out r = out s := by
  constructor
  · exact fun h r s _ _ hk => h r s hk
  · intro h x y hk
    obtain ⟨r, hr, px⟩ := toRoot hd x
    obtain ⟨s, hs, py⟩ := toRoot hd y
    have hrs : key r = key s := (reachKey px).symm.trans (hk.trans (reachKey py))
    exact (along he px).trans ((h r s hr hs hrs).trans (along he py).symm)

-- Four Boolean fields. Only rows with a = b are legal.
structure Fact where
  k : Bool
  a : Bool
  b : Bool
  c : Bool
  sync : a = b

def row (k t c : Bool) : Fact := ⟨k, t, t, c, rfl⟩

def answer (x : Fact) : Bool := x.k == x.a

def oneEdit (x y : Fact) : Prop :=
  (x.k ≠ y.k ∧ x.a = y.a ∧ x.b = y.b ∧ x.c = y.c) ∨
  (x.k = y.k ∧ x.a ≠ y.a ∧ x.b = y.b ∧ x.c = y.c) ∨
  (x.k = y.k ∧ x.a = y.a ∧ x.b ≠ y.b ∧ x.c = y.c) ∨
  (x.k = y.k ∧ x.a = y.a ∧ x.b = y.b ∧ x.c ≠ y.c)

theorem hasEdit (x : Fact) :
    ∃ y, oneEdit x y ∧ x.k = y.k ∧ x.c ≠ y.c := by
  have hc : x.c ≠ Bool.not x.c := by cases x.c <;> simp
  exact ⟨⟨x.k, x.a, x.b, Bool.not x.c, x.sync⟩,
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hc⟩)), rfl, hc⟩

theorem editsPass : EdgeOK oneEdit Fact.k answer := by
  intro x y he hk
  have ha : x.a = y.a := by
    rcases he with h | h | h | h
    · exact h.2.1
    · exact x.sync.trans (h.2.2.1.trans y.sync.symm)
    · exact h.2.1
    · exact h.2.1
  unfold answer
  rw [hk, ha]

theorem jointFlip (k c : Bool) :
    answer (row k false c) ≠ answer (row k true c) ∧
    ¬ Reach oneEdit Fact.k (row k false c) (row k true c) := by
  have diff : answer (row k false c) ≠ answer (row k true c) := by
    cases k <;> simp [answer, row]
  exact ⟨diff, fun p => diff (along editsPass p)⟩

theorem deletion :
    KeyOK (fun x : Fact => (x.k, x.a)) answer ∧
    KeyOK (fun x : Fact => (x.k, x.b)) answer ∧
    ¬ KeyOK Fact.k answer := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact congrArg (fun p : Bool × Bool => p.1 == p.2) h
  · intro x y h
    unfold answer
    rw [x.sync, y.sync]
    exact congrArg (fun p : Bool × Bool => p.1 == p.2) h
  · intro h
    exact (jointFlip false false).1 (h (row false false false) (row false true false) rfl)

end Fiber58

#print axioms Fiber58.along
#print axioms Fiber58.reachKey
#print axioms Fiber58.sufficient
#print axioms Fiber58.component
#print axioms Fiber58.allIff
#print axioms Fiber58.toRoot
#print axioms Fiber58.rankConnected
#print axioms Fiber58.checkRoots
#print axioms Fiber58.hasEdit
#print axioms Fiber58.editsPass
#print axioms Fiber58.jointFlip
#print axioms Fiber58.deletion
