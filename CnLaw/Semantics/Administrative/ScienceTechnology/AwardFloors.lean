import CnLawNational.S.Administrative.S028

/-!
# 职务科技成果转化的奖励和报酬下限

《促进科技成果转化法》（2015 年修正）第 44、45 条，国发〔2016〕16 号第（六）项。
以已转化的职务科技成果为限，受奖人员与转化方式由外部核定。金额按分计，
股份或出资比例按共同的精确最小单位计。只比较提取下限，不决定归属或个人分配比例。
-/
namespace CnLaw.Semantics.AwardFloors

open CnLawNational.S.Administrative.S028

theorem sources_live :
    ([⟨s_44, "1", some 0⟩, ⟨s_44, "2", some 1⟩, ⟨s_45, "1", some 0⟩,
      ⟨s_45, "2", some 1⟩] : List Loc).all Loc.inForce = true := by decide

/-- 第 44 条第 2 款。单位制定规定时，听取意见和在本单位公开缺一不可。
两项核验不直接决定该规定的效力。 -/
def proceduresMet (madeRules consulted disclosed : Bool) : Bool :=
  !madeRules || (consulted && disclosed)

theorem procedures_missing_iff (m c d) :
    proceduresMet m c d = false ↔ m = true ∧ (c = false ∨ d = false) := by
  cases c <;> simp [proceduresMet]

/-- absent 指单位既未规定也未约定方式和数额。仅涉及部分事项或效力待核时用 unresolved。 -/
inductive Terms where
  | absent | established | unresolved
  deriving DecidableEq, Repr

inductive Standard where
  | statutory | consultTerms | review
  deriving DecidableEq, Repr

/-- 第 45 条第 1、2 款。publicRD 仅指国家设立的研究开发机构、高等院校。 -/
def standard (publicRD : Bool) (t : Terms) : Standard :=
  if publicRD then .statutory
  else match t with
    | .absent => .statutory
    | .established => .consultTerms
    | .unresolved => .review

theorem statutory_iff (publicRD t) :
    standard publicRD t = .statutory ↔ publicRD = true ∨ t = .absent := by
  cases publicRD <;> cases t <;> decide

theorem consult_iff (publicRD t) :
    standard publicRD t = .consultTerms ↔ publicRD = false ∧ t = .established := by
  cases publicRD <;> cases t <;> decide

theorem review_iff (publicRD t) :
    standard publicRD t = .review ↔ publicRD = false ∧ t = .unresolved := by
  cases publicRD <;> cases t <;> decide

/-- 股份或出资比例仅限该项成果形成的部分，净收入只取本次转让或许可对应的数额。 -/
inductive Basis where
  | transfer (netFen : Nat)
  | licence (netFen : Nat)
  | investment (equityUnits : Nat)
  deriving Repr

def Basis.units : Basis → Nat
  | .transfer n | .licence n | .investment n => n

/-- 在给定的不可再分单位上能达到比例下限的最小整数。 -/
def half (n : Nat) : Nat := (n + 1) / 2

def minimum (publicRD : Bool) (t : Terms) (b : Basis) : Option Nat :=
  if standard publicRD t = .statutory then some (half b.units) else none

theorem half_le_iff (n proposed : Nat) : half n ≤ proposed ↔ n ≤ 2 * proposed := by
  unfold half
  omega

theorem minimum_iff (publicRD t b proposed) :
    (∃ m, minimum publicRD t b = some m ∧ m ≤ proposed) ↔
      (publicRD = true ∨ t = .absent) ∧ b.units ≤ 2 * proposed := by
  unfold minimum
  rw [← statutory_iff]
  split <;> simp_all [half_le_iff]

/-- 国发〔2016〕16 号第（六）项。限同一笔可核对的奖励池，第二层分母是实际奖励总额。
principal 是主要贡献人员合计，不能超过奖池。 -/
def allocation (b : Basis) (pool principal : Nat) : Bool :=
  decide (b.units ≤ 2 * pool ∧ pool ≤ 2 * principal ∧ principal ≤ pool)

theorem allocation_iff (b pool principal) :
    allocation b pool principal = true ↔
      half b.units ≤ pool ∧ half pool ≤ principal ∧ principal ≤ pool := by
  simp [allocation, half_le_iff]

/-- 在两个比例约束和子集关系下，最小可行总奖池与其中的最小可行份额能同时达到。 -/
theorem joint_minimum (b : Basis) :
    allocation b (half b.units) ((b.units + 3) / 4) = true ∧
    ∀ pool principal, allocation b pool principal = true →
      half b.units ≤ pool ∧ (b.units + 3) / 4 ≤ principal := by
  simp only [allocation_iff, half]
  constructor
  · omega
  · intro p q h
    omega

/-- 总奖池提高时，四分之一的静态下限未必够。 -/
theorem larger_pool (k : Nat) :
    allocation (.licence (4 * k + 4)) (2 * k + 2) (k + 1) = true ∧
    allocation (.licence (4 * k + 4)) (2 * k + 3) (k + 1) = false := by
  simp [allocation, Basis.units] <;> omega

/-- 自行或合作实施。投产后的年度划分已经核实，第一期编号为 1。
利润可为负或待定，不用自然数截断替代认定。 -/
structure Entry where
  period : Nat
  profitFen : Option Int
  awardFen : Nat

inductive AnnualResult where
  | checkWindow | checkProfit | shortfall | meetsFloor
  deriving DecidableEq, Repr

def usable (e : Entry) : Bool := e.profitFen.any (fun p => decide (0 ≤ p))

def enough (e : Entry) : Bool :=
  e.profitFen.any (fun p => decide (p ≤ 20 * (e.awardFen : Int)))

/-- 所选考察期的完整账册。核对从第一期起的连续性，三至五期逐年比较。 -/
def annual (book : List Entry) : AnnualResult :=
  if 3 ≤ book.length ∧ book.length ≤ 5 ∧
      book.map Entry.period = (List.range book.length).map (· + 1) then
    if !book.all usable then .checkProfit
    else if book.all enough then .meetsFloor
    else .shortfall
  else .checkWindow

theorem window_iff (book) :
    annual book ≠ .checkWindow ↔ 3 ≤ book.length ∧ book.length ≤ 5 ∧
      book.map Entry.period = (List.range book.length).map (· + 1) := by
  unfold annual
  split
  · rename_i h
    simp only [h]
    split
    · decide
    · split <;> decide
  · simp_all

theorem profit_review_iff (book) (hw : annual book ≠ .checkWindow) :
    annual book = .checkProfit ↔
      ∃ e ∈ book, e.profitFen = none ∨ ∃ p, e.profitFen = some p ∧ p < 0 := by
  have h (e : Entry) : usable e = false ↔
      e.profitFen = none ∨ ∃ p, e.profitFen = some p ∧ p < 0 := by
    cases hp : e.profitFen <;> simp [usable, hp]
  simp only [← h]
  unfold annual
  have w := (window_iff _).mp hw
  simp [w, List.all_eq_false] <;> grind

theorem yearly_iff (book) :
    annual book = .meetsFloor ↔ annual book ≠ .checkWindow ∧
      ∀ e ∈ book, ∃ p, e.profitFen = some p ∧ 0 ≤ p ∧ p ≤ 20 * (e.awardFen : Int) := by
  have h (e : Entry) : (usable e = true ∧ enough e = true) ↔
      ∃ p, e.profitFen = some p ∧ 0 ≤ p ∧ p ≤ 20 * (e.awardFen : Int) := by
    cases hp : e.profitFen <;> simp [usable, enough, hp]
  simp only [← h]
  unfold annual
  split
  · cases hu : book.all usable <;> cases he : book.all enough <;>
      simp <;> grind [List.all_eq_true]
  · simp

/-- 连续三期，每期营业利润 20(n+1) 分。前两期少一分和多一分恰好抵消，
总奖励精确达到三期利润的 5%，仍然未达到逐年下限。 -/
theorem no_offset (n : Nat) :
    let p := (20 : Int) * (n + 1)
    20 * ((n : Int) + (n + 2) + (n + 1)) = p + p + p ∧
    annual [⟨1, some p, n⟩, ⟨2, some p, n + 2⟩, ⟨3, some p, n + 1⟩] = .shortfall := by
  dsimp
  constructor
  · omega
  · simp [annual, usable, enough, List.range_succ]
    split
    · omega
    · split
      · omega
      · rfl

private def year (i : Nat) : Entry := ⟨i, some 20, 1⟩

example : proceduresMet true true false = false := by decide
example : standard false .unresolved = .review := by decide
example : minimum false .established (.transfer 101) = none := by decide
example : minimum true .established (.transfer 101) = some 51 := by decide
example : minimum false .absent (.licence 0) = some 0 := by decide
example : minimum false .absent (.investment 3) = some 2 := by decide
example : allocation (.transfer 101) 51 25 = false := by decide
example : allocation (.transfer 101) 51 26 = true := by decide
example : allocation (.transfer 101) 53 26 = false := by decide
example : allocation (.transfer 101) 53 27 = true := by decide
example : allocation (.transfer 101) 53 54 = false := by decide
example : annual [] = .checkWindow := by decide
example : annual [year 1, year 2] = .checkWindow := by decide
example : annual [year 1, year 2, year 3] = .meetsFloor := by decide
example : annual [year 1, year 2, year 3, year 4] = .meetsFloor := by decide
example : annual [year 2, year 3, year 4] = .checkWindow := by decide
example : annual [year 1, year 3, year 4] = .checkWindow := by decide
example : annual [year 1, year 2, year 2] = .checkWindow := by decide
example : annual [year 1, year 2, year 3, year 4, year 5] = .meetsFloor := by decide
example : annual [year 1, year 2, year 3, year 4, year 5, year 6] = .checkWindow := by decide
example : annual [year 1, year 2, ⟨3, none, 0⟩] = .checkProfit := by decide
example : annual [year 1, year 2, ⟨3, some (-1), 0⟩] = .checkProfit := by decide
example : annual [year 1, year 2, ⟨3, some 0, 0⟩] = .meetsFloor := by decide
example : annual [year 1, year 2, ⟨3, some 21, 1⟩] = .shortfall := by decide

end CnLaw.Semantics.AwardFloors
