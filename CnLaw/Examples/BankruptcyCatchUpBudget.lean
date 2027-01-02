import CnLaw.Semantics.CivilCommercial.Bankruptcy.PlanDistribution

/-!
企业破产法第 93 条第 2、3 款，复核线索 db18654231f3 的资金压力测试。
固定一人的受偿额，对完整同顺位名单中的其他人只增不减、至多补足原债权。
按整分计，比较既有两种候选解释在补差后的比例门槛。只检验一次性账面可行性，
不规定实际分配方案、舍入顺序或中途每一步的受偿资格。
-/
namespace CnLaw.Examples.BankruptcyCatchUpBudget

open CnLaw.Allocation CnLaw.Semantics.Bankruptcy.PlanDistribution

/-- 输入为既有模型未约分的“累计受偿额 / 原债权额”，均以分计。 -/
def gapFen (target row : ExactRat) : Nat :=
  ceilDiv (target.num * row.den) target.den - row.num

/-- 名单按债权逐笔计入。比例相同的两笔仍分别占用资金。 -/
def requiredFen (target : ExactRat) (others : List ExactRat) : Nat :=
  (others.map (gapFen target)).sum

/-- 每笔保留原分母，只增加清偿额。 -/
def updated (p : ExactRat × Nat) : ExactRat :=
  ⟨p.1.num + p.2, p.1.den, p.1.denPos⟩

/-- 逐笔一一对应，不删人、不超额，总支出不超可用资金。 -/
def affordable (others : List ExactRat) (budgetFen : Nat) (plan : List (ExactRat × Nat)) : Prop :=
  plan.map Prod.fst = others ∧ (∀ p ∈ plan, p.1.num + p.2 ≤ p.1.den) ∧
    (plan.map Prod.snd).sum ≤ budgetFen

theorem gap_le_iff (t r : ExactRat) (extraFen : Nat) :
    gapFen t r ≤ extraFen ↔ t.le (updated (r, extraFen)) := by
  unfold gapFen ExactRat.le
  change _ ↔ t.num * r.den ≤ (r.num + extraFen) * t.den
  rw [Nat.sub_le_iff_le_add, ceilDiv_le_iff t.denPos, Nat.add_comm, Nat.mul_comm t.den]

theorem gap_zero_iff (t r : ExactRat) :
    gapFen t r = 0 ↔ t.le r := by
  simpa [updated] using gap_le_iff t r 0

theorem gap_capped (t r : ExactRat) (ht : t.num ≤ t.den) (hr : r.num ≤ r.den) :
    r.num + gapFen t r ≤ r.den := by
  have h : ceilDiv (t.num * r.den) t.den ≤ r.den :=
    (ceilDiv_le_iff t.denPos).2 (Nat.mul_le_mul_right _ ht)
  unfold gapFen
  omega

/-- 只能向上补时，恰好等比还要求原比例未超出目标，且目标金额是整分。 -/
theorem exact_gap_iff (t r : ExactRat) :
    t.eqv (updated (r, gapFen t r)) ↔ r.le t ∧ t.den ∣ t.num * r.den := by
  constructor
  · intro h
    change t.num * r.den = (r.num + gapFen t r) * t.den at h
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.le_of_eq h.symm),
      ⟨r.num + gapFen t r, h.trans (Nat.mul_comm _ _)⟩⟩
  · rintro ⟨hle, k, hk⟩
    have hk' : t.num * r.den = k * t.den := hk.trans (Nat.mul_comm _ _)
    have lo : r.num ≤ k := Nat.le_of_mul_le_mul_right (hk' ▸ hle : r.num * t.den ≤ k * t.den) t.denPos
    have upper : gapFen t r ≤ k - r.num := by
      apply (gap_le_iff _ _ _).2
      change t.num * r.den ≤ (r.num + (k - r.num)) * t.den
      rw [Nat.add_sub_of_le lo, hk']; exact Nat.le_refl _
    have lower := (gap_le_iff t r (gapFen t r)).1 (Nat.le_refl _)
    change t.num * r.den ≤ (r.num + gapFen t r) * t.den at lower
    change t.num * r.den = (r.num + gapFen t r) * t.den
    exact Nat.le_antisymm lower (by rw [hk']; exact Nat.mul_le_mul_right _ (by omega))

private theorem cost_bound (t : ExactRat) (ps : List (ExactRat × Nat))
    (h : ∀ p ∈ ps, t.le (updated p)) :
    requiredFen t (ps.map Prod.fst) ≤ (ps.map Prod.snd).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [requiredFen, List.map_cons, List.sum_cons]
    exact Nat.add_le_add ((gap_le_iff _ _ _).2 (h p (by simp)))
      (ih fun q hq => h q (by simp [hq]))

private theorem cheapest (t : ExactRat) (xs : List ExactRat) (b : Nat)
    (ht : t.num < t.den) (valid : ∀ r ∈ xs, r.num ≤ r.den)
    (funded : requiredFen t xs ≤ b) :
    affordable xs b (xs.map (fun r => (r, gapFen t r))) := by
  refine ⟨by simp [Function.comp_def], ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact gap_capped t r (Nat.le_of_lt ht) (valid r hr)
  · simpa [Function.comp_def, requiredFen] using funded

/-- 允许达到或超过目标比例时，逐笔差额之和既是必要下界，也是可达到的支出。 -/
theorem catch_up_budget_iff (t : ExactRat) (xs : List ExactRat) (b : Nat) :
    (∃ ps, affordable xs b ps ∧ catchUp.expected (t :: ps.map updated) t) ↔
      t.num < t.den ∧ (∀ r ∈ xs, r.num ≤ r.den) ∧ requiredFen t xs ≤ b := by
  constructor
  · rintro ⟨ps, ⟨rfl, cap, cost⟩, ht, _, gate⟩
    refine ⟨ht, ?_, Nat.le_trans (cost_bound t ps ?_) cost⟩
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact Nat.le_trans (Nat.le_add_right _ _) (cap p hp)
    · intro p hp
      exact gate (updated p) (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
  · rintro ⟨ht, valid, funded⟩
    refine ⟨_, cheapest t xs b ht valid funded, ht, by simp, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ExactRat.le_refl _
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    exact (gap_le_iff _ _ _).1 (Nat.le_refl _)

/-- 全员恰好等比时，资金充足仍可能因已有高比例者或分以下余数而不可行。 -/
theorem exact_budget_iff (t : ExactRat) (xs : List ExactRat) (b : Nat) :
    (∃ ps, affordable xs b ps ∧ equalGate.expected (t :: ps.map updated) t) ↔
      t.num < t.den ∧ (∀ r ∈ xs, r.le t ∧ t.den ∣ t.num * r.den) ∧
        requiredFen t xs ≤ b := by
  constructor
  · rintro ⟨ps, ⟨rfl, _, cost⟩, ht, _, gate⟩
    have he : ∀ p ∈ ps, t.eqv (updated p) :=
      fun p hp => gate (updated p) (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
    refine ⟨ht, ?_, Nat.le_trans (cost_bound t ps (fun p hp => Nat.le_of_eq (he p hp))) cost⟩
    intro r hr
    obtain ⟨⟨row, extra⟩, hp, rfl⟩ := List.mem_map.mp hr
    have h : t.num * row.den = (row.num + extra) * t.den := he _ hp
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_of_eq h.symm),
      ⟨row.num + extra, h.trans (Nat.mul_comm _ _)⟩⟩
  · rintro ⟨ht, feasible, funded⟩
    have valid : ∀ r ∈ xs, r.num ≤ r.den := by
      intro r hr
      have h := Nat.le_trans (feasible r hr).1 (Nat.mul_le_mul_right r.den (Nat.le_of_lt ht))
      rw [Nat.mul_comm t.den] at h
      exact Nat.le_of_mul_le_mul_right h t.denPos
    refine ⟨_, cheapest t xs b ht valid funded, ht, by simp, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ExactRat.eqv_refl _
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact (exact_gap_iff t r).2 (feasible r hr)

/-- 重排名单不改变最低支出。 -/
theorem same_cost_of_perm (t : ExactRat) (xs ys : List ExactRat) (h : xs.Perm ys) :
    requiredFen t xs = requiredFen t ys :=
  by
    unfold requiredFen
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- 预算为零时，补差后的可行性还原到原名单的等待条件。 -/
theorem zero_budget_iff (t : ExactRat) (xs : List ExactRat)
    (valid : ∀ r ∈ xs, r.num ≤ r.den) :
    (∃ ps, affordable xs 0 ps ∧ catchUp.expected (t :: ps.map updated) t) ↔
      catchUp.expected (t :: xs) t := by
  have noGap : requiredFen t xs = 0 ↔ ∀ r ∈ xs, t.le r := by
    clear valid
    induction xs with
    | nil => simp [requiredFen]
    | cons r rs ih =>
      change gapFen t r + requiredFen t rs = 0 ↔ _
      simp [gap_zero_iff, ih]
  rw [catch_up_budget_iff]
  simp [noGap, catchUp, ExactRat.le_refl]
  exact fun _ _ => valid

/-- 三笔原债权各 100 元，本人已收 20 元，其余已收 10 元和 0 元。
补 30 元恰好追平，少 1 分即使放宽为至少追平也不能通过。 -/
theorem one_fen_short :
    let t : ExactRat := ⟨2000, 10000, by decide⟩
    let xs : List ExactRat := [⟨1000, 10000, by decide⟩, ⟨0, 10000, by decide⟩]
    requiredFen t xs = 3000 ∧
    (∃ ps, affordable xs 3000 ps ∧ equalGate.expected (t :: ps.map updated) t) ∧
    ¬ (∃ ps, affordable xs 2999 ps ∧ catchUp.expected (t :: ps.map updated) t) := by
  simp only [exact_budget_iff, catch_up_budget_iff, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true]
  decide +kernel

/-- 本人比例 1/3，另两笔各 100 元、均未受偿。每笔最低需要 33.34 元。
合并后向上取整只得 66.67 元，少 1 分。固定本人比例时，再多资金也不能恰好等比。 -/
theorem separate_rounding (b : Nat) :
    let t : ExactRat := ⟨10000, 30000, by decide⟩
    let r : ExactRat := ⟨0, 10000, by decide⟩
    let xs := [r, r]
    ceilDiv (t.num * (r.den + r.den)) t.den = 6667 ∧
    requiredFen t xs = 6668 ∧
    ((∃ ps, affordable xs b ps ∧ catchUp.expected (t :: ps.map updated) t) ↔ 6668 ≤ b) ∧
    ¬ (∃ ps, affordable xs b ps ∧ equalGate.expected (t :: ps.map updated) t) := by
  simp only [exact_budget_iff, catch_up_budget_iff, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true]
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have he : requiredFen ⟨10000, 30000, by decide⟩
        [⟨0, 10000, by decide⟩, ⟨0, 10000, by decide⟩] = 6668 := by decide +kernel
    simp [he]
  · intro h
    have hn : ¬ 30000 ∣ 10000 * 10000 := by decide +kernel
    exact hn h.2.1.1.2

end CnLaw.Examples.BankruptcyCatchUpBudget
