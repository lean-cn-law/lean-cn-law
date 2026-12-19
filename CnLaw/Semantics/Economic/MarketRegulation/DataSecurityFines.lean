import CnLawNational.S.Economic.S061

/-!
# 数据安全法两组分档罚款与相邻责任的界限

《数据安全法》（2021 年 9 月 1 日施行）第 45、48 条。分别对每个已经认定的
违法构成验算本条规定的罚款，不将数项罚款相加。金额为分。此处不认定违法事实、
直接责任人员身份、竞合或适用行政处罚一般规则后的个案结果。
-/

namespace CnLaw.Semantics.DataSecurityFines

open CnLawNational.S.Economic.S061

theorem source_locations :
    [Loc.mk s_45 "1" (some 0), ⟨s_45, "2", some 1⟩,
     ⟨s_48, "1", some 0⟩, ⟨s_48, "2", some 1⟩].all Loc.inForce = true := by
  decide

/-- 分两档的构成。保护义务限第 27、29、30 条，向境外机构提供数据限违反第 36 条。 -/
inductive Track where
  | safeguards
  | foreignProvision
  deriving DecidableEq

inductive Role where
  | actor
  | personnel
  deriving DecidableEq

structure Band where
  optional : Bool
  lo : Nat
  hi : Nat
  deriving DecidableEq

/-- none 表示该项未处罚款。some 0 表示具体填报零分，和未处罚款分开。 -/
def permits (b : Band) : Option Nat → Bool
  | none => b.optional
  | some n => decide (b.lo ≤ n ∧ n ≤ b.hi)

/-- 接受的数值必须在所选档的闭区间内。 -/
theorem amount_iff (b n) :
    permits b (some n) = true ↔ b.lo ≤ n ∧ n ≤ b.hi := by simp [permits]

/-- 第 45 条第 1 款和第 48 条第 2 款的加重条件不同。 -/
def upperTier : Track → Bool → Bool → Bool
  | .safeguards, refusedCorrection, serious => refusedCorrection || serious
  | .foreignProvision, _, serious => serious

theorem trigger_diff_iff (refused serious : Bool) :
    upperTier .safeguards refused serious ≠ upperTier .foreignProvision refused serious ↔
      refused = true ∧ serious = false := by
  cases refused <;> cases serious <;> decide

def band : Track → Role → Bool → Band
  | .safeguards, .actor, false => ⟨true, 5_000_000, 50_000_000⟩
  | .safeguards, .actor, true => ⟨false, 50_000_000, 200_000_000⟩
  | .foreignProvision, .actor, false => ⟨true, 10_000_000, 100_000_000⟩
  | .foreignProvision, .actor, true => ⟨false, 100_000_000, 500_000_000⟩
  | _, .personnel, false => ⟨true, 1_000_000, 10_000_000⟩
  | .safeguards, .personnel, true => ⟨false, 5_000_000, 20_000_000⟩
  | .foreignProvision, .personnel, true => ⟨false, 5_000_000, 50_000_000⟩

/-- 对一个已核定构成，查询本款是否单列该角色的罚款及其区间。 -/
inductive Breach where
  | graded (track : Track) (refusedCorrection serious : Bool)
  | coreHarm
  | noncooperation

def statedBand : Breach → Role → Option Band
  | .graded t r s, role => some (band t role (upperTier t r s))
  | .coreHarm, .actor => some ⟨false, 200_000_000, 1_000_000_000⟩
  | .coreHarm, .personnel => none
  | .noncooperation, .actor => some ⟨false, 5_000_000, 50_000_000⟩
  | .noncooperation, .personnel => some ⟨false, 1_000_000, 10_000_000⟩

/-- 外层 none 表示本款没有单列此角色的罚款，不推出免罚。 -/
def check (x : Breach) (role : Role) (proposal : Option Nat) : Option Bool :=
  (statedBand x role).map fun b => permits b proposal

theorem unlisted_iff (x role proposal) :
    check x role proposal = none ↔ x = .coreHarm ∧ role = .personnel := by
  cases x <;> cases role <;> simp [check, statedBand]

theorem core_amount_iff (n) :
    check .coreHarm .actor (some n) = some true ↔ 200_000_000 ≤ n ∧ n ≤ 1_000_000_000 := by
  simp [check, statedBand, amount_iff]

/-- 第 48 条第 1 款拒不配合依法调取，无一般档的可不并罚选项。 -/
theorem noncooperation_iff (role proposal) :
    check .noncooperation role proposal = some true ↔
      ∃ n, proposal = some n ∧
        (if role = .actor then 5_000_000 ≤ n ∧ n ≤ 50_000_000
         else 1_000_000 ≤ n ∧ n ≤ 10_000_000) := by
  cases role <;> cases proposal <;> simp [check, statedBand, permits]

theorem omission_iff (t role r s) :
    check (.graded t r s) role none = some true ↔
      s = false ∧ (t = .foreignProvision ∨ r = false) := by
  cases t <;> cases role <;> cases r <;> cases s <;> decide

theorem zero_never_accepted (x role) : check x role (some 0) ≠ some true := by
  cases x with
  | graded t r s => cases t <;> cases role <;> cases r <;> cases s <;> decide
  | _ => cases role <;> decide

/-- 两组的两类主体，上下端点均有严格提高。 -/
theorem endpoints_increase (t role) :
    (band t role false).lo < (band t role true).lo ∧
    (band t role false).hi < (band t role true).hi := by
  cases t <;> cases role <;> decide

/-- 同组的行为人两档至多共享一个端点。 -/
theorem actor_intersection_iff (t n) :
    (permits (band t .actor false) (some n) = true ∧
     permits (band t .actor true) (some n) = true) ↔
      n = (if t = .safeguards then 50_000_000 else 100_000_000) := by
  cases t <;> simp [amount_iff, band] <;> omega

theorem actor_order (t low high)
    (hl : permits (band t .actor false) (some low) = true)
    (hh : permits (band t .actor true) (some high) = true) :
    low ≤ high := by
  cases t <;> simp [amount_iff, band] at hl hh <;> omega

/-- 数值重叠只刻画区间，不推断两个实际案件的裁量结果。 -/
theorem personnel_intersection_iff (t n) :
    (permits (band t .personnel false) (some n) = true ∧
     permits (band t .personnel true) (some n) = true) ↔
      5_000_000 ≤ n ∧ n ≤ 10_000_000 := by
  cases t <;> simp [amount_iff, band] <;> omega

/-- 两档都实际选取金额时，普通档高出加重档的差额至多五万元，且等号条件唯一。 -/
theorem personnel_gap (t low high)
    (hl : permits (band t .personnel false) (some low) = true)
    (hh : permits (band t .personnel true) (some high) = true) :
    low ≤ high + 5_000_000 ∧
    (low = high + 5_000_000 ↔ low = 10_000_000 ∧ high = 5_000_000) := by
  cases t <;> simp [amount_iff, band] at hl hh <;> omega

/-- 对任一组，所有 0 至五万元的整分差额均可由两档端点以内的金额实现。 -/
theorem attainable_gap_iff (t : Track) (gap : Nat) :
    (∃ low high, permits (band t .personnel false) (some low) = true ∧
      permits (band t .personnel true) (some high) = true ∧ low = high + gap) ↔
      gap ≤ 5_000_000 := by
  constructor
  · rintro ⟨low, high, hl, hh, h⟩
    have := (personnel_gap t low high hl hh).1
    omega
  · intro h
    refine ⟨5_000_000 + gap, 5_000_000, ?_, ?_, rfl⟩
    · simp [amount_iff, band]; omega
    · cases t <;> decide

example : check (.graded .safeguards false false) .personnel none = some true := by decide
example : check (.graded .safeguards true false) .personnel none = some false := by decide
example : check (.graded .foreignProvision true false) .personnel none = some true := by decide
example : check (.graded .foreignProvision false true) .personnel none = some false := by decide
example : check (.graded .safeguards false true) .personnel (some 4_999_999) = some false := by decide
example : check (.graded .safeguards false true) .personnel (some 5_000_000) = some true := by decide
example : check (.graded .safeguards false false) .personnel (some 10_000_000) = some true := by decide
example : check (.graded .safeguards false false) .personnel (some 10_000_001) = some false := by decide
example : check (.graded .safeguards true true) .personnel (some 20_000_001) = some false := by decide
example : check (.graded .foreignProvision false true) .personnel (some 50_000_000) = some true := by decide
example : check (.graded .foreignProvision false true) .actor (some 100_000_000) = some true := by decide
example : check .noncooperation .actor none = some false := by decide
example : check .noncooperation .personnel (some 1_000_000) = some true := by decide
example : check .coreHarm .actor (some 200_000_000) = some true := by decide
example : check .coreHarm .personnel (some 0) = none := by decide

end CnLaw.Semantics.DataSecurityFines
