import Std

namespace Chain61

universe u v w

abbrev Pairs (X : Type u) := X → X → Prop

/-- 由指定事实对生成的有限无向链，允许零步。 -/
inductive Chain {X : Type u} (E : Pairs X) : X → X → Prop where
  | stay (x : X) : Chain E x x
  | step {x y : X} : E x y → Chain E x y
  | back {x y : X} : Chain E x y → Chain E y x
  | link {x y z : X} :
      Chain E x y → Chain E y z → Chain E x z

variable {X : Type u} {C : Type v} {Y : Type w}

/-- 观察结果在指定事实对上相等。 -/
def Agrees (E : Pairs X) (a : X → Y) : Prop :=
  ∀ x y, E x y → a x = a y

/-- 每个目标事实对都能通过受检事实对连接。 -/
def Covers (E R : Pairs X) : Prop :=
  ∀ x y, R x y → Chain E x y

/-- 对所有给定输出类型的观察，局部检查与整体要求等价。 -/
def ExactFor (E R : Pairs X) (B : Type w) : Prop :=
  ∀ a : X → B, Agrees E a ↔ Agrees R a

/-! 第一部分　任意观察与任意事实对关系 -/

/-- 相等性沿有限无向链传递，无须限制输出类型。 -/
theorem along {E : Pairs X} {a : X → Y} {x y : X}
    (h : Agrees E a) (p : Chain E x y) :
    a x = a y := by
  induction p with
  | stay _ => rfl
  | step he => exact h _ _ he
  | back _ ih => exact ih.symm
  | link _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- 任一缺失的目标连接都产生反例。
    把 x 所在连通分量赋值为 s，其余分量赋值为 t。 -/
theorem gap_witness {E R : Pairs X} {x y : X}
    (r : R x y) (gap : ¬ Chain E x y)
    (s t : Y) (hne : s ≠ t) :
    ∃ a : X → Y,
      Agrees E a ∧ a x ≠ a y ∧ ¬ Agrees R a := by
  classical
  let a : X → Y := fun z => if Chain E x z then s else t
  have diff : a x ≠ a y := by
    have hx : Chain E x x := .stay x
    simpa only [a, ite_eq_left hx, ite_eq_right gap] using hne
  refine ⟨a, ?_, diff, fun h => diff (h x y r)⟩
  intro p q hpq
  have same : Chain E x p ↔ Chain E x q :=
    ⟨fun h => .link h (.step hpq),
     fun h => .link h (.back (.step hpq))⟩
  simp only [a, same]

/-- 单向推断的充要条件。
    输出类型只需拥有两个不同的值。 -/
theorem force_iff (E R : Pairs X) (s t : Y) (hne : s ≠ t) :
    (∀ a : X → Y, Agrees E a → Agrees R a) ↔
      Covers E R := by
  constructor
  · intro h x y r
    apply Classical.byContradiction
    intro gap
    obtain ⟨a, ha, _, bad⟩ :=
      gap_witness (E := E) (R := R) r gap s t hne
    exact bad (h a ha)
  · intro h a ha x y r
    exact along ha (h x y r)

/-- 双向覆盖对任意输出均充分。 -/
theorem exact_of_covers {E R : Pairs X}
    (h₁ : Covers E R) (h₂ : Covers R E) :
    ExactFor E R Y := by
  intro a
  constructor
  · intro ha x y r
    exact along ha (h₁ x y r)
  · intro ha x y e
    exact along ha (h₂ x y e)

/-- 任意两个事实对关系的普遍判定充要条件。 -/
theorem exact_iff (E R : Pairs X) (s t : Y) (hne : s ≠ t) :
    ExactFor E R Y ↔ Covers E R ∧ Covers R E := by
  constructor
  · intro h
    exact
      ⟨(force_iff E R s t hne).mp (fun a => (h a).mp),
       (force_iff R E s t hne).mp (fun a => (h a).mpr)⟩
  · intro h
    exact exact_of_covers h.1 h.2

/-- Bool 已足以检验普遍有效性。 -/
theorem bool_suffices {E R : Pairs X}
    (h : ExactFor E R Bool) :
    ExactFor E R Y := by
  have k := (exact_iff E R false true (by decide)).mp h
  exact exact_of_covers k.1 k.2

/-- 退化输出类型无法辨别任何事实对。 -/
theorem trivial_output (E R : Pairs X) [Subsingleton Y] :
    ExactFor E R Y := by
  intro a
  constructor
  · intro _ x y _
    exact Subsingleton.elim _ _
  · intro _ x y _
    exact Subsingleton.elim _ _

/-- 用受检链替换另一条链中的每一步。 -/
theorem reroute {E A : Pairs X} {x y : X}
    (h : Covers E A) (p : Chain A x y) :
    Chain E x y := by
  induction p with
  | stay x => exact .stay x
  | step he => exact h _ _ he
  | back _ ih => exact .back ih
  | link _ _ ih₁ ih₂ => exact .link ih₁ ih₂

/-! 第二部分　可行域、分类与受检相邻事实对 -/

/-- 两个事实均可行并且分类相同。 -/
def fiber (D : X → Prop) (c : X → C) : Pairs X :=
  fun x y => D x ∧ D y ∧ c x = c y

/-- 只保留可行、同类且被选中的事实对。 -/
def tested (D : X → Prop) (c : X → C)
    (S : Pairs X) : Pairs X :=
  fun x y => fiber D c x y ∧ S x y

/-- 固定分类的核心充要条件。
    D 可以任意不规则，S 可以不对称。 -/
theorem fixed_iff (D : X → Prop) (c : X → C)
    (S : Pairs X) :
    ExactFor (tested D c S) (fiber D c) Bool ↔
      Covers (tested D c S) (fiber D c) := by
  constructor
  · intro h
    exact
      ((exact_iff (tested D c S) (fiber D c)
        false true (by decide)).mp h).1
  · intro connected
    exact exact_of_covers connected
      (fun _ _ e => .step e.1)

/-- 固定分类，任意输出的充分性。 -/
theorem fixed_sound {D : X → Prop} {c : X → C}
    {S : Pairs X}
    (connected : Covers (tested D c S) (fiber D c))
    (a : X → Y) :
    Agrees (tested D c S) a ↔ Agrees (fiber D c) a :=
  exact_of_covers connected (fun _ _ e => .step e.1) a

/-- 固定分类，对任意至少有两个值的输出类型刻画充要条件。 -/
theorem fixed_output_iff (D : X → Prop) (c : X → C)
    (S : Pairs X) (s t : Y) (hne : s ≠ t) :
    ExactFor (tested D c S) (fiber D c) Y ↔
      Covers (tested D c S) (fiber D c) := by
  constructor
  · intro h
    exact
      ((exact_iff (tested D c S) (fiber D c)
        s t hne).mp h).1
  · intro connected
    exact fun a => fixed_sound connected a

/-- 分类内部缺失任意一条必要连接时的通用 Bool 反例。 -/
theorem fixed_counterexample {D : X → Prop} {c : X → C}
    {S : Pairs X} {x y : X}
    (same : fiber D c x y)
    (gap : ¬ Chain (tested D c S) x y) :
    ∃ a : X → Bool,
      Agrees (tested D c S) a ∧
      a x ≠ a y ∧
      ¬ Agrees (fiber D c) a :=
  gap_witness (E := tested D c S) (R := fiber D c)
    same gap false true (by decide)

/-- A 为允许的邻接关系，S 为选中的候选对。 -/
def sampled (D : X → Prop) (c : X → C)
    (A S : Pairs X) : Pairs X :=
  tested D c (fun x y => A x y ∧ S x y)

/-- 稀疏检查的充要条件分解。
    第一项检查完整邻接图能否连接同类可行事实。
    第二项检查抽样能否替代每条允许的同类可行邻接边。 -/
theorem sparse_iff (D : X → Prop) (c : X → C)
    (A S : Pairs X) :
    ExactFor (sampled D c A S) (fiber D c) Bool ↔
      Covers (tested D c A) (fiber D c) ∧
      Covers (sampled D c A S) (tested D c A) := by
  have sub : Covers (tested D c A) (sampled D c A S) := by
    intro x y e
    exact .step ⟨e.1, e.2.1⟩
  have core :
      ExactFor (sampled D c A S) (fiber D c) Bool ↔
        Covers (sampled D c A S) (fiber D c) :=
    fixed_iff D c (fun x y => A x y ∧ S x y)
  constructor
  · intro h
    have k := core.mp h
    constructor
    · intro x y r
      exact reroute sub (k x y r)
    · intro x y e
      exact k x y e.1
  · intro h
    apply core.mpr
    intro x y r
    exact reroute h.2 (h.1 x y r)

/-- 若完整邻接图已经断开，则任何抽样都无法补救。 -/
theorem no_sample_can_fix {D : X → Prop} {c : X → C}
    {A : Pairs X}
    (gap : ¬ Covers (tested D c A) (fiber D c))
    (S : Pairs X) :
    ¬ ExactFor (sampled D c A S) (fiber D c) Bool := by
  intro h
  exact gap ((sparse_iff D c A S).mp h).1

/-- 每类选一个共同代表，连接到代表即可。
    允许经过其他同类可行事实到达代表。 -/
theorem via_representative {D : X → Prop} {c : X → C}
    {S : Pairs X}
    (root : C → X)
    (h : ∀ x, D x → Chain (tested D c S) x (root (c x))) :
    Covers (tested D c S) (fiber D c) := by
  intro x y r
  have px := h x r.1
  have py := h y r.2.1
  have eq : c x = c y := r.2.2
  rw [eq] at px
  exact .link px (.back py)

/-! 第三部分　同一批候选对要适用于所有分类 -/

/-- 任意两个不同的可行事实至少有一个方向被选择。 -/
def CompleteOn (D : X → Prop) (S : Pairs X) : Prop :=
  ∀ x y, D x → D y → x ≠ y → S x y ∨ S y x

theorem complete_suffices {D : X → Prop} {S : Pairs X}
    (full : CompleteOn D S) (c : X → C) :
    ExactFor (tested D c S) (fiber D c) Y := by
  apply bool_suffices
  apply (fixed_iff D c S).mpr
  intro x y r
  by_cases eq : x = y
  · subst y
    exact .stay x
  · rcases full x y r.1 r.2.1 eq with e | e
    · exact .step ⟨r, e⟩
    · exact .back
        (.step ⟨⟨r.2.1, r.1, r.2.2.symm⟩, e⟩)

/-- 即使只要求适用于所有 Bool 分类和 Bool 观察，
    固定候选对也必须覆盖每一对不同的可行事实。 -/
theorem all_classifiers_iff (D : X → Prop) (S : Pairs X) :
    (∀ c : X → Bool,
      ExactFor (tested D c S) (fiber D c) Bool) ↔
    CompleteOn D S := by
  classical
  constructor
  · intro h x y dx dy hxy
    apply Classical.byContradiction
    intro absent
    let c : X → Bool :=
      fun z => if z = x ∨ z = y then true else false
    let a : X → Bool :=
      fun z => if z = x then true else false
    have one :
        ∀ p q : X, c p = c q →
          (S p q ∨ S q p) → p = x → q = x := by
      intro p q eq edge px
      subst p
      by_cases qx : q = x
      · exact qx
      · by_cases qy : q = y
        · subst q
          exact (absent edge).elim
        · simp [c, qx, qy] at eq
    have ha : Agrees (tested D c S) a := by
      intro p q e
      have eq : c p = c q := e.1.2.2
      have same : p = x ↔ q = x :=
        ⟨one p q eq (.inl e.2),
         one q p eq.symm (.inr e.2)⟩
      simp only [a, same]
    have r : fiber D c x y :=
      ⟨dx, dy, by simp [c]⟩
    have bad : a x = a y := (h c a).mp ha x y r
    simp [a, Ne.symm hxy] at bad
  · intro full c
    exact complete_suffices full c

/-! 第四部分　不规则可行域的非空检查反例 -/

namespace Hole

abbrev Point := Bool × Bool × Bool

/-- 前两位必须相等，第三位自由。 -/
def feasible (x : Point) : Prop :=
  x.1 = x.2.1

def tag (_ : Point) : Unit := ()

/-- 恰好改变一位。 -/
def adjacent (x y : Point) : Prop :=
  x ≠ y ∧
    (x.2 = y.2 ∨
     (x.1 = y.1 ∧ x.2.2 = y.2.2) ∨
     (x.1 = y.1 ∧ x.2.1 = y.2.1))

def answer (x : Point) : Bool := x.1

/-- 存在真正被检查的不同事实。 -/
theorem actual_check :
    tested feasible tag adjacent
      (false, false, false) (false, false, true) := by
  exact ⟨⟨rfl, rfl, rfl⟩, by decide, .inr (.inr ⟨rfl, rfl⟩)⟩

/-- 全部同类可行邻接边都通过检查。 -/
theorem passes :
    Agrees (tested feasible tag adjacent) answer := by
  intro x y e
  have dx : x.1 = x.2.1 := e.1.1
  have dy : y.1 = y.2.1 := e.1.2.1
  rcases e.2.2 with h | h | h
  · exact dx.trans ((congrArg Prod.fst h).trans dy.symm)
  · exact h.1
  · exact h.1

/-- 同一分类内仍有不同答案。 -/
theorem fails :
    ¬ Agrees (fiber feasible tag) answer := by
  intro h
  have eq : false = true :=
    h (false, false, false) (true, true, false)
      ⟨rfl, rfl, rfl⟩
  cases eq

/-- 完整邻接图在该可行域内已经断开。 -/
theorem disconnected :
    ¬ Covers (tested feasible tag adjacent)
      (fiber feasible tag) := by
  intro h
  exact fails (fun x y r => along passes (h x y r))

/-- 任意进一步抽样均无法取得普遍判定能力。 -/
theorem every_sample_fails (S : Pairs Point) :
    ¬ ExactFor (sampled feasible tag adjacent S)
        (fiber feasible tag) Bool :=
  no_sample_can_fix disconnected S

end Hole

end Chain61
