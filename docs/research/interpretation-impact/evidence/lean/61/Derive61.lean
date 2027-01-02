import Std

namespace Derive61

variable {A G : Type}

/-- 一条规则包含带真值的直接条件，以及有限个导出前提。 -/
structure Rule (A G : Type) where
  tests : List (A × Bool)
  n : Nat
  sub : Fin n → G

/-- 同一结论允许有任意多个规范依据。 -/
abbrev Norm (A G : Type) := G → Rule A G → Prop

/-- 独立规范语义，不引用证明树、路径或提取条件。 -/
inductive Derives (R : Norm A G) (x : A → Bool) : G → Prop where
  | step {g : G} {r : Rule A G} (h : R g r)
      (ok : ∀ l ∈ r.tests, x l.1 = l.2)
      (kids : ∀ i : Fin r.n, Derives R x (r.sub i)) :
      Derives R x g

/-- 只记录规范依据及其子树，与事实赋值无关。 -/
inductive Tree (R : Norm A G) : G → Type where
  | node {g : G} {r : Rule A G} (h : R g r)
      (kids : ∀ i : Fin r.n, Tree R (r.sub i)) :
      Tree R g

/-- 从根沿子前提编号下降，到达实际要求该条件的规则。 -/
inductive Path {R : Norm A G} (l : A × Bool) :
    {g : G} → Tree R g → List Nat → Prop where
  | here {g : G} {r : Rule A G} {h : R g r}
      {k : ∀ i : Fin r.n, Tree R (r.sub i)}
      (m : l ∈ r.tests) :
      Path l (.node h k) []
  | down {g : G} {r : Rule A G} {h : R g r}
      {k : ∀ i : Fin r.n, Tree R (r.sub i)}
      (i : Fin r.n) {p : List Nat}
      (below : Path l (k i) p) :
      Path l (.node h k) (i.val :: p)

variable {R : Norm A G} {g : G} {x y : A → Bool}

/-- 提取条件以带定位信息的关系表示。 -/
def Fits (v : A → Bool) (t : Tree R g) : Prop :=
  ∀ l p, Path l t p → v l.1 = l.2

/-- 从独立推导证明中提取一棵所有条件均已满足的树。 -/
theorem extract (d : Derives R x g) :
    ∃ t : Tree R g, Fits x t := by
  induction d with
  | step h ok _ ih =>
    refine ⟨.node h (fun i => Classical.choose (ih i)), ?_⟩
    intro l p hp
    cases hp with
    | here m => exact ok l m
    | down i below =>
      exact (Classical.choose_spec (ih i)) l _ below

/-- 从整棵树提取的条件，重新构造独立规范推导。 -/
theorem build (t : Tree R g) :
    Fits x t → Derives R x g := by
  induction t with
  | node h _ ih =>
    intro ok
    apply Derives.step h
    · intro l m
      exact ok l [] (.here m)
    · intro i
      apply ih i
      intro l p hp
      exact ok l _ (.down i hp)

/-- 规范可导性与存在一棵条件满足的证明树精确等价。 -/
theorem characterize :
    Derives R x g ↔ ∃ t : Tree R g, Fits x t := by
  constructor
  · exact extract
  · rintro ⟨t, ok⟩
    exact build t ok

/-- 另一事实只需在该树实际读取的原子上保持相同。 -/
theorem replay (t : Tree R g) (ok : Fits x t)
    (same : ∀ l p, Path l t p → x l.1 = y l.1) :
    Derives R y g := by
  apply build t
  intro l p hp
  exact (same l p hp).symm.trans (ok l p hp)

/-- 不可导当且仅当每棵候选树均有一条失败路径。 -/
theorem blocked :
    ¬ Derives R y g ↔
      ∀ t : Tree R g, ∃ (l : A × Bool) (p : List Nat),
        Path l t p ∧ y l.1 ≠ l.2 := by
  constructor
  · intro hn t
    apply Classical.byContradiction
    intro noFailure
    apply hn
    apply build t
    intro l p hp
    exact Classical.byContradiction
      (fun ne => noFailure ⟨l, p, hp, ne⟩)
  · intro failures d
    obtain ⟨t, ok⟩ := extract d
    obtain ⟨l, p, hp, ne⟩ := failures t
    exact ne (ok l p hp)

/-- 已保留的条件均未改变，但结论丢失。
    每一棵原先成立的树都能定位一个遗漏且翻转的条件。 -/
theorem missing (t : Tree R g) (ok : Fits x t)
    (hn : ¬ Derives R y g)
    (keep : A → Prop)
    (same : ∀ a, keep a → x a = y a) :
    ∃ (l : A × Bool) (p : List Nat),
      Path l t p ∧ ¬ keep l.1 ∧
      x l.1 = l.2 ∧ y l.1 ≠ l.2 := by
  obtain ⟨l, p, hp, ne⟩ := blocked.mp hn t
  refine ⟨l, p, hp, ?_, ok l p hp, ne⟩
  intro hk
  exact ne ((same _ hk).symm.trans (ok l p hp))

/-- 自由布尔事实域上的必要条件判据。
    仅量化至少在一个赋值下成立的树。 -/
theorem necessary (a : A) (b : Bool) :
    (∀ v : A → Bool, Derives R v g → v a = b) ↔
      ∀ (t : Tree R g) (v : A → Bool),
        Fits v t → ∃ p, Path (a, b) t p := by
  constructor
  · intro must t v ok
    classical
    let w : A → Bool := fun u =>
      if u = a then !b else v u
    have hn : ¬ Derives R w g := by
      intro d
      have ne : (!b) ≠ b := by
        cases b <;> decide
      have hw : w a = !b := by simp [w]
      exact ne (hw.symm.trans (must w d))
    obtain ⟨l, p, hp, hu, hc, _⟩ :=
      missing t ok hn (fun z => z ≠ a)
        (fun z hz => by simp [w, hz])
    have eu : l.1 = a := Classical.byContradiction hu
    have ec : l.2 = b :=
      hc.symm.trans ((congrArg v eu).trans (must v (build t ok)))
    have he : l = (a, b) := Prod.ext eu ec
    exact ⟨p, he ▸ hp⟩
  · intro everyTree v d
    obtain ⟨t, ok⟩ := extract d
    obtain ⟨p, hp⟩ := everyTree t v ok
    exact ok _ p hp

/-! 缺条件反例。原子与结论各自使用 Bool 编号。 -/

inductive Demo : Bool → Rule Bool Bool → Prop where
  | base :
      Demo false ⟨[(false, false)], 0, fun _ => false⟩
  | primary :
      Demo true ⟨[(true, true)], 1, fun _ => false⟩
  | backup :
      Demo true ⟨[(true, false)], 0, fun _ => false⟩

def primaryTree : Tree Demo true :=
  .node Demo.primary
    (fun _ => .node Demo.base (fun i => Fin.elim0 i))

def high (_ : Bool) : Bool := true

theorem counterexample :
    Derives Demo id true ∧
    (∀ a : Bool, a = true → id a = high a) ∧
    Path (false, false) primaryTree [0] ∧
    id false ≠ high false ∧
    ¬ Derives Demo high true ∧
    Derives Demo Bool.not true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .step Demo.primary (by simp)
      (fun _ => .step Demo.base (by simp)
        (fun i => Fin.elim0 i))
  · intro a ha
    exact ha
  · unfold primaryTree
    refine Path.down (h := Demo.primary) (k := fun _ => .node Demo.base (fun i => Fin.elim0 i))
      (0 : Fin 1) (p := []) ?_
    exact Path.here (by simp)
  · decide
  · intro d
    cases d with
    | step h ok kids =>
      cases h with
      | primary =>
        have db : Derives Demo high false := kids (0 : Fin 1)
        cases db with
        | step r tests _ =>
          cases r with
          | base =>
            have bad : true = false :=
              tests (false, false) (by simp)
            cases bad
      | backup =>
        have bad : true = false := ok (true, false) (by simp)
        cases bad
  · exact .step Demo.backup (by simp) (fun i => Fin.elim0 i)

end Derive61
