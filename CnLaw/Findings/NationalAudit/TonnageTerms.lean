import CnLaw.Findings.NationalAudit.Economic
import CnLaw.Kernel.TimePeriod

/-!
# 《船舶吨税法》小额免征与期限选择（经济法第 25 项）

2018-10-26 修正，第三至六条、第八至十条、第二十一条及所附《吨税税目税率表》首档。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193036/content.html （文末附件）
仅比较不超过 2000 净吨、证载整数净吨位、非折算且非减半的应税船舶。
类别由船籍、协定等决定。假定吨位、税率不变，无其他免征或延期，连续在港，
各期均可办理且每期分别适用第九条第一款第一项。此处不推定零税后必能发照、续领。
-/

namespace CnLaw.Findings.NationalAudit.TonnageTerms
open CnLaw.TimePeriod
open CnLaw.Findings.NationalAudit.Economic

inductive Rate where
  | ordinary
  | preferential
  deriving DecidableEq

inductive Term where
  | days30
  | days90
  | year
  deriving DecidableEq

/-- 附表首档，分/净吨。 -/
def unitFen : Rate → Term → Nat
  | .ordinary, .days30 => 210
  | .ordinary, .days90 => 420
  | .ordinary, .year => 1260
  | .preferential, .days30 => 150
  | .preferential, .days90 => 300
  | .preferential, .year => 900

/-- 仅在首档内使用此算式。越界交由 quote 处理。 -/
def payableFen (r : Rate) (t : Term) (n : Nat) : Nat :=
  let raw := unitFen r t * n
  if raw ≤ 5000 then 0 else raw

/-- 没有正整数首档报价时不返回免税零额。 -/
def quote (r : Rate) (t : Term) (n : Nat) : Option Nat :=
  if 1 ≤ n ∧ n ≤ 2000 then some (payableFen r t n) else none

theorem no_quote_iff (r : Rate) (t : Term) (n : Nat) :
    quote r t n = none ↔ n = 0 ∨ 2000 < n := by
  unfold quote
  split <;> simp <;> omega

theorem ordinary_agrees (n : Nat) :
    payableFen .ordinary .days30 n = tonnageTax30DayPayableFen n ∧
    payableFen .ordinary .year n = tonnageTax1YearPayableFen n := by
  exact ⟨rfl, rfl⟩

/-- 全部六档免征端点。零吨和超过首档的输入均不产生零额报价。 -/
theorem exempt_iff (r : Rate) (t : Term) (n : Nat) :
    quote r t n = some 0 ↔ 1 ≤ n ∧ n ≤
      (match r, t with
       | .ordinary, .days30 => 23
       | .ordinary, .days90 => 11
       | .ordinary, .year => 3
       | .preferential, .days30 => 33
       | .preferential, .days90 => 16
       | .preferential, .year => 5) := by
  cases r <;> cases t <;> simp [quote, payableFen, unitFen] <;> grind

/-- 一个 90 日窗口内三期短照与一期长照比较，按免征后的金额作差（分）。
有符号数保留两种方向。 -/
def difference (r : Rate) (n : Nat) : Int :=
  3 * (payableFen r .days30 n : Int) - payableFen r .days90 n

/-- 对任意个完整窗口，包括零窗口，按期合计等于单窗口差额的倍数。 -/
theorem same_duration (r : Rate) (n blocks : Nat) :
    ((3 * (blocks : Int)) * payableFen r .days30 n -
      (blocks : Int) * payableFen r .days90 n) = (blocks : Int) * difference r n := by
  unfold difference
  rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (blocks : Int) 3]

/-- 对每个正整数首档吨位，短照由双免、独免转为更贵的完整区间。 -/
theorem difference_bands (r : Rate) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2000) :
    let lastBoth := if r = .ordinary then 11 else 16
    let lastShort := if r = .ordinary then 23 else 33
    (difference r n = 0 ↔ n ≤ lastBoth) ∧
    (difference r n < 0 ↔ lastBoth < n ∧ n ≤ lastShort) ∧
    (0 < difference r n ↔ lastShort < n) ∧
    quote r .days90 n = some (payableFen r .days90 n) ∧
    quote r .days30 n = some (payableFen r .days30 n) := by
  cases r <;> simp [difference, quote, lo, hi, payableFen, unitFen] <;>
    grind

/-- 360 日（四个窗口）首个反转点两侧。 -/
theorem reversal_witnesses :
    4 * difference .ordinary 23 = -38640 ∧
    4 * difference .ordinary 24 = 20160 ∧
    4 * difference .preferential 33 = -39600 ∧
    4 * difference .preferential 34 = 20400 := by
  decide

/-- 从元旦起连续覆盖整个公历年且无延期，期数包含首期。 -/
theorem calendar_coverage_iff (year periods : Nat) :
    daysInYear year ≤ 30 * periods ↔ 13 ≤ periods := by
  unfold daysInYear
  split <;> omega

theorem twelve_periods_gap (year : Nat) :
    daysInYear year - 12 * 30 = if isLeapYear year then 6 else 5 := by
  unfold daysInYear
  split <;> rfl

end CnLaw.Findings.NationalAudit.TonnageTerms
