import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Criminal.Sentencing.PenaltyCombination
import CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBridgesAndSpecialStatutes
import CnLaw.Findings.NationalAudit.CriminalProcedural

/-!
复核 eeb82cd763e3。刑法第 42、45、69、99 条，2023 年修正，2024 年 3 月 1 日施行。
判决宣告前的数罪，比较整月拘役组与增加普通有期徒刑组后的执行区间。
各罪宣告刑给定。只比较决定执行的月数，羁押折抵、刑种轻重和减刑制度另核。
-/

namespace CnLaw.Findings.NationalAudit.CustodyRanges

open CnLaw.Semantics.CriminalLaw CnLaw.Semantics.CriminalPenaltyCombination
open CnLaw.Semantics.Criminal.GeneralProvisions.SentencingBridgesAndSpecialStatutes
open CnLaw.Findings.NationalAudit.CriminalProcedural

def inside (r : SentenceRange) (x : Nat) : Prop := r.lowerMonths ≤ x ∧ x ≤ r.upperMonths

/-- 复核意见中的区间弱序，两个端点都不下降。 -/
def endpoints (a b : SentenceRange) : Prop :=
  a.lowerMonths ≤ b.lowerMonths ∧ a.upperMonths ≤ b.upperMonths

/-- 区间强序，原区间任意取值都不超过新区间任意取值。 -/
def separated (a b : SentenceRange) : Prop := a.upperMonths ≤ b.lowerMonths

theorem reversal_iff (a b : SentenceRange) (ha : a.lowerMonths ≤ a.upperMonths)
    (hb : b.lowerMonths ≤ b.upperMonths) :
    (∃ x y, inside a x ∧ inside b y ∧ y < x) ↔ ¬ separated a b := by
  unfold inside separated
  constructor
  · rintro ⟨x, y, hx, hy, hlt⟩
    omega
  · intro h
    exact ⟨a.upperMonths, b.lowerMonths, ⟨ha, Nat.le_refl _⟩, ⟨Nat.le_refl _, hb⟩, by omega⟩

/-- 每个旧取值都可在新范围找到不小于它的值，且每个新取值都能找到不大于它的旧值。 -/
theorem endpoints_iff (a b : SentenceRange) (ha : a.lowerMonths ≤ a.upperMonths)
    (hb : b.lowerMonths ≤ b.upperMonths) :
    endpoints a b ↔
      (∀ x, inside a x → ∃ y, inside b y ∧ x ≤ y) ∧
      (∀ y, inside b y → ∃ x, inside a x ∧ x ≤ y) := by
  unfold endpoints inside
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨fun x hx => ⟨b.upperMonths, ⟨hb, Nat.le_refl _⟩, by omega⟩,
      fun y hy => ⟨a.lowerMonths, ⟨Nat.le_refl _, ha⟩, by omega⟩⟩
  · rintro ⟨f, g⟩
    obtain ⟨y, _, _⟩ := f a.upperMonths ⟨ha, Nat.le_refl _⟩
    obtain ⟨x, _, _⟩ := g b.lowerMonths ⟨Nat.le_refl _, hb⟩
    omega

/-- 固定区间内同一相对位置，交叉相乘比较，无舍入。 -/
theorem fixed_position (a b : SentenceRange) (h : endpoints a b)
    (numerator denominator : Nat) (hp : numerator ≤ denominator) :
    (denominator - numerator) * a.lowerMonths + numerator * a.upperMonths ≤
      (denominator - numerator) * b.lowerMonths + numerator * b.upperMonths := by
  have hHi := Nat.mul_le_mul_left numerator h.2
  cases Nat.exists_eq_add_of_le hp with
  | intro n hn =>
    subst denominator
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.add_le_add (Nat.mul_le_mul_left n h.1) hHi)

/-- 从原始各罪列表读取两个已有模型。空组、单罪月数不合范围时不作比较。 -/
def compareBands (ds fs : List Nat) : Option (SentenceRange × SentenceRange) := do
  let (lo, hi) ← art69DetentionBand.expected ds
  if !(fs.all singleFixedTermValid.expected) then none else
    let newer ← boundedRange fs art69CapMonths
    return (⟨lo,hi⟩, newer)

def admissible (ds fs : List Nat) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 6) ∧ fs ≠ [] ∧ (∀ f ∈ fs, 6 ≤ f ∧ f ≤ 180)

def oldBand (ds : List Nat) : SentenceRange := ⟨ds.foldr Nat.max 0, min ds.sum 12⟩

def newBand (fs : List Nat) : SentenceRange :=
  ⟨fs.foldr Nat.max 0, min fs.sum (art69CapMonths fs.sum)⟩

theorem compare_iff (ds fs : List Nat) (a b : SentenceRange) :
    compareBands ds fs = some (a,b) ↔ admissible ds fs ∧ a = oldBand ds ∧ b = newBand fs := by
  cases ds <;> cases fs <;>
    simp [compareBands, admissible, art69DetentionBand, singleDetentionValid, singleFixedTermValid,
      boundedRange, oldBand, newBand, List.all_eq_true] <;> split <;> simp_all <;> grind

theorem unsupported_iff (ds fs : List Nat) :
    compareBands ds fs = none ↔ ¬ admissible ds fs := by
  constructor
  · intro h ha
    have := (compare_iff ds fs _ _).mpr ⟨ha, rfl, rfl⟩
    rw [h] at this
    contradiction
  · intro h
    cases he : compareBands ds fs with
    | none => rfl
    | some p =>
      obtain ⟨a,b⟩ := p
      exact (h ((compare_iff ds fs a b).mp he).1).elim

/-- 与第 69 条原有有期徒刑组决定刑检验逐点一致。 -/
theorem fixed_choices (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) (n : Nat) :
    inside b n ↔ art69FixedTermDecisionValid.expected fs n = true := by
  obtain ⟨⟨_, _, hf, hvalid⟩, rfl, rfl⟩ := (compare_iff ds fs a b).mp h
  have all : fs.all singleFixedTermValid.expected = true := by
    simpa [List.all_eq_true, singleFixedTermValid] using hvalid
  simp [art69FixedTermDecisionValid, hf, all, inside, newBand, art69FixedTermCap, art69CapMonths]
  exact (decide_eq_true_iff).symm

/-- 原主刑执行计划的列表输入。给每一罪保留独立刑种和月数。 -/
theorem execution_plans (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    principalPlan (ds.map Principal.detention) = .finite (some (.detention a)) none ∧
    principalPlan (ds.map Principal.detention ++ fs.map Principal.fixed) =
      .finite (some (.fixed b)) none := by
  obtain ⟨⟨hd, _, hf, _⟩, rfl, rfl⟩ := (compare_iff ds fs a b).mp h
  obtain ⟨d,ds,rfl⟩ := List.exists_cons_of_ne_nil hd
  obtain ⟨f,fs,rfl⟩ := List.exists_cons_of_ne_nil hf
  simp only [principalPlan, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hn : ds.filterMap (fun _ => (none : Option Nat)) = [] :=
    List.filterMap_eq_nil_iff.mpr (by intros; rfl)
  simp [boundedRange, oldBand, newBand, hn]

/-- 原下限不会超过六个月，新下限不会低于六个月。两组区间均非空。 -/
theorem bounds (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    a.lowerMonths ≤ a.upperMonths ∧ a.upperMonths ≤ 12 ∧
      a.lowerMonths ≤ 6 ∧ 6 ≤ b.lowerMonths ∧ b.lowerMonths ≤ b.upperMonths := by
  obtain ⟨⟨_, hd, hf, hv⟩, rfl, rfl⟩ := (compare_iff ds fs a b).mp h
  obtain ⟨f,mem⟩ := List.exists_mem_of_ne_nil fs hf
  have hu := (longest_le_iff ds 6).mpr (fun n hn => (hd n hn).2)
  have hvu := (longest_le_iff fs 180).mpr (fun n hn => (hv n hn).2)
  have hlo : f ≤ fs.foldr Nat.max 0 :=
    (longest_le_iff fs _).mp (Nat.le_refl _) f mem
  have := (hv f mem).1
  have hds := longest_le_sum ds
  have hfs := longest_le_sum fs
  have hc : 240 ≤ art69CapMonths fs.sum := by
    unfold art69CapMonths
    split <;> decide
  simp only [oldBand, newBand]
  omega

/-- 增加两项以上普通有期徒刑时，总和至少十二个月，第 69 条分档上限也至少十二个月。 -/
theorem multiple_terms (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) (hm : 2 ≤ fs.length) :
    12 ≤ b.upperMonths := by
  obtain ⟨⟨_, _, _, hv⟩, rfl, rfl⟩ := (compare_iff ds fs a b).mp h
  match fs with
  | [] | [_] => simp at hm
  | x :: y :: ys =>
    have hx := (hv x (by simp)).1
    have hy := (hv y (by simp)).1
    have hc : 240 ≤ art69CapMonths (x + (y + ys.sum)) := by
      unfold art69CapMonths
      split <;> decide
    simp only [newBand, List.sum_cons]
    omega

/-- 任意多项、无需等长的拘役。上限下降恰发生在新增一项有期徒刑，且该项
既短于拘役总和又短于十二个月时。 -/
theorem ceiling_falls_iff (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    b.upperMonths < a.upperMonths ↔ ∃ f, fs = [f] ∧ f < ds.sum ∧ f < 12 := by
  match fs with
  | [] =>
    have hn := ((compare_iff _ _ a b).mp h).1.2.2.1
    contradiction
  | [f] =>
    obtain ⟨⟨_, _, _, hv⟩, rfl, rfl⟩ := (compare_iff _ _ a b).mp h
    have := (hv f (by simp)).2
    simp [oldBand, newBand, art69CapMonths, show f < 420 by omega]
    omega
  | x :: y :: ys =>
    have ha := (bounds _ _ _ _ h).2.1
    have hb := multiple_terms _ _ _ _ h (by simp)
    simp
    omega

theorem weak_failure_iff (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    ¬ endpoints a b ↔ ∃ f, fs = [f] ∧ f < ds.sum ∧ f < 12 := by
  rw [← ceiling_falls_iff ds fs a b h]
  have := bounds _ _ _ _ h
  unfold endpoints
  omega

/-- 上限最多下降六个月，并刻画何时取等。 -/
theorem maximum_drop (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    a.upperMonths ≤ b.upperMonths + 6 ∧
      (a.upperMonths = b.upperMonths + 6 ↔ 12 ≤ ds.sum ∧ fs = [6]) := by
  have hb := bounds _ _ _ _ h
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    obtain ⟨f, rfl, _, _⟩ := (ceiling_falls_iff _ _ _ _ h).mp (by omega)
    obtain ⟨⟨_, _, _, hv⟩, rfl, rfl⟩ := (compare_iff _ _ a b).mp h
    have hl := (hv f (by simp)).1
    simp [oldBand, newBand, art69CapMonths, show f < 420 by omega] at he
    simp
    omega
  · rintro ⟨hs, rfl⟩
    obtain ⟨_, rfl, rfl⟩ := (compare_iff _ _ a b).mp h
    simp [oldBand, newBand, art69CapMonths, Nat.min_eq_right hs]

/-- 比较可选月数的两个例子。第一组丢失了原先可选的九个月。
第二组虽能挑出十一与十的逆序，但两个端点都没下降。 -/
theorem examples :
    compareBands [6,6] [6] = some (⟨6,12⟩,⟨6,6⟩) ∧
    compareBands [4,3,5] [6,6] = some (⟨5,12⟩,⟨6,12⟩) ∧
    compareBands [6,6] [180,180,59] = some (⟨6,12⟩,⟨180,240⟩) ∧
    compareBands [6,6] [180,180,60] = some (⟨6,12⟩,⟨180,300⟩) ∧
    compareBands [0,6] [6] = none ∧ compareBands [6] [181] = none := by
  decide +kernel

theorem chosen_months :
    inside ⟨6,12⟩ 9 ∧ ¬ inside ⟨6,6⟩ 9 ∧
    criminalArt69ExecutedMonths 9 (some 6) = 6 ∧
    inside ⟨5,12⟩ 11 ∧ inside ⟨6,12⟩ 10 ∧
    endpoints ⟨5,12⟩ ⟨6,12⟩ ∧ ¬ separated ⟨5,12⟩ ⟨6,12⟩ := by
  simp [inside, endpoints, separated, criminalArt69ExecutedMonths]


/-- 旧范围中至少有一个月数，在新范围内仍能找到不更短的取值。 -/
theorem not_every_choice_shortens (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    ∃ x y, inside a x ∧ inside b y ∧ x ≤ y := by
  have hb := bounds _ _ _ _ h
  refine ⟨a.lowerMonths, b.lowerMonths, ⟨Nat.le_refl _, hb.1⟩,
    ⟨Nat.le_refl _, hb.2.2.2.2⟩, ?_⟩
  omega

/-- 新上限下降，恰好等于旧范围中存在一个月数，比新范围内每种选择都长。 -/
theorem lost_choice_iff (ds fs : List Nat) (a b : SentenceRange)
    (h : compareBands ds fs = some (a,b)) :
    (∃ x, inside a x ∧ ∀ y, inside b y → y < x) ↔ ¬ endpoints a b := by
  have hb := bounds _ _ _ _ h
  rw [weak_failure_iff ds fs a b h, ← ceiling_falls_iff ds fs a b h]
  constructor
  · rintro ⟨x, hx, hall⟩
    have hu := hall b.upperMonths ⟨hb.2.2.2.2, Nat.le_refl _⟩
    exact Nat.lt_of_lt_of_le hu hx.2
  · intro hlt
    exact ⟨a.upperMonths, ⟨hb.1, Nat.le_refl _⟩, fun _ hy => Nat.lt_of_le_of_lt hy.2 hlt⟩

/-- 修订意见的算术对照。给定两组已选定的期限及适用上限，传入前统一计量单位。
下限复用旧建议取较长者，上限允许在合计与封顶值中取较小者。 -/
def draftBand (d f cap : Nat) : SentenceRange :=
  ⟨criminalArt69PatchedExecutedMonths d (some f), min (d + f) cap⟩

structure DraftCase where
  detention : Nat
  fixedTerm : Nat
  ceiling : Nat
  selected : Nat

def draft : CnLaw.Interpretation.Candidate DraftCase :=
  { id := "art69-group-aggravation-proposal"
    provisionId := "cn_08_001#69.2"
    methods := [.custom "两组先各自定刑，再按相同单位对照"]
    basis := ⟨.counterfactualOrDraft, "分组后限制加重的修法建议", "线索 eeb82cd763e3",
      none, none, "给定可比期限和封顶值。日数换算、封顶口径及具体量刑另核。"⟩
    status := .counterfactual
    applies := fun c => 0 < c.detention ∧ 0 < c.fixedTerm ∧
      c.detention ≤ c.ceiling ∧ c.fixedTerm ≤ c.ceiling
    holds := fun c => inside (draftBand c.detention c.fixedTerm c.ceiling) c.selected }

theorem draft_not_current (c : DraftCase) (day : Nat) : ¬ draft.eligibleAt day c := by
  intro h
  exact Bool.false_ne_true h.1

theorem draft_limits (c : DraftCase) :
    (draft.holds c ↔ c.detention ≤ c.selected ∧ c.fixedTerm ≤ c.selected ∧
      c.selected ≤ c.detention + c.fixedTerm ∧ c.selected ≤ c.ceiling) ∧
    (draft.applies c → ∃ n, draft.holds {c with selected := n}) := by
  simp only [draft, draftBand, inside, criminalArt69PatchedExecutedMonths]
  constructor
  · omega
  · intro h
    exact ⟨max c.detention c.fixedTerm, by omega⟩

theorem draft_endpoints (d₁ f₁ cap₁ d₂ f₂ cap₂ : Nat)
    (hd : d₁ ≤ d₂) (hf : f₁ ≤ f₂) (hc : cap₁ ≤ cap₂) :
    endpoints (draftBand d₁ f₁ cap₁) (draftBand d₂ f₂ cap₂) := by
  simp only [endpoints, draftBand, criminalArt69PatchedExecutedMonths]
  omega

theorem draft_overlap :
    draftBand 6 6 240 = ⟨6,12⟩ ∧ draftBand 9 6 240 = ⟨9,15⟩ ∧
    draft.holds ⟨6,6,240,11⟩ ∧ draft.holds ⟨9,6,240,10⟩ ∧
    endpoints (draftBand 6 6 240) (draftBand 9 6 240) ∧
    ¬ separated (draftBand 6 6 240) (draftBand 9 6 240) := by
  simp [draftBand, draft, inside, endpoints, separated, criminalArt69PatchedExecutedMonths]

end CnLaw.Findings.NationalAudit.CustodyRanges
