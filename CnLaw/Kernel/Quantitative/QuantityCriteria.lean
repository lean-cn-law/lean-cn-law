import CnLaw.Kernel.Logic.FactStatus
import CnLaw.Kernel.Quantitative.NumericBounds

/-!
# 精确数量与开放数量条件

精确界值复用 `Bound`；开放数量由调用法律的解释提供独立认定证据。
本模块不为“大量”“适当”等词规定统一数字，也不认定输入具有法律权威。
调用方仍须绑定法源、解释、计数口径及认定证据；数值相同而单位或口径不同
时不能混用。缺少条件或认定时保留既有 `FactStatus.undetermined`。
-/
namespace CnLaw.Quantitative

open CnLaw.Organization

/-- A source explicitly leaves a quantity unspecified. This is an
indefinite cardinal expression, not a numerical threshold or a case
observation, and it supplies no invented bound. The counting unit is
a separate actual source dependency. -/
inductive IndefiniteCardinality where
  | unspecified
  deriving DecidableEq, BEq, Repr

@[legal_auxiliary "跨法数量输入，实际单位和计数口径由调用法律解释确定"]
structure QuantitySample where
  amount : Nat
  unit : Unit
  basis : Basis
  caseKey : String
  deriving DecidableEq, BEq, Repr

/-- 外部认定所指向的事项或群组、数量及计数口径必须完整保留。
本记录不自行证明认定来源、适用解释或权威。 -/
@[legal_auxiliary "带明确数量对象的外部认定，不代表已获法律采纳"]
structure QuantityFinding where
  sample : QuantitySample
  result : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "通用数量条件，开放标准不在公共组件中确定"]
inductive QuantityCriterion where
  | exact (bound : Bound)
  | qualitative (unit : Unit) (basis : Basis)
  deriving DecidableEq, BEq

@[legal_auxiliary "取得数量条件声明的单位，不推断术语含义"]
def QuantityCriterion.unit : QuantityCriterion → Unit
  | .exact b => b.unit
  | .qualitative u _ => u

@[legal_auxiliary "取得调用方声明的计数口径"]
def QuantityCriterion.basis : QuantityCriterion → Basis
  | .exact b => b.basis
  | .qualitative _ b => b

/-- 认定必须与本次事项或群组、人数、单位和口径一致。未注明事项身份
或错用另一份认定时待定；来源权威及解释适用性仍由调用方审核。 -/
@[legal_auxiliary "核对外部认定的完整数量对象，不验证法律解释权威"]
def reportedQuantity (sample : QuantitySample) (finding : Option QuantityFinding) : FactStatus :=
  if sample.caseKey.isEmpty then .undetermined else
  match finding with
  | none => .undetermined
  | some assessed => if assessed.sample = sample then assessed.result else .undetermined

/-- 一次判断只使用同一单位、同一口径的输入。开放认定的适用来源由调用方
审核，函数存在本身并不表示解释已获采纳或事实已经证实。 -/
@[legal_auxiliary "通用数量判断，缺条件或口径不匹配保持未决"]
def assessQuantity (criterion : Option (QuantityCriterion))
    (sample : QuantitySample) (finding : Option QuantityFinding) : FactStatus :=
  match criterion with
  | none => .undetermined
  | some c =>
      if sample.unit = c.unit ∧ sample.basis = c.basis then
        match c with
        | .exact b => .ofBool (b.holds sample.amount)
        | .qualitative _ _ => reportedQuantity sample finding
      else .undetermined

@[legal_auxiliary "通用数量组合的性质，不选择法定标准或认定事实"]
theorem reportedQuantity_mismatched (sample : QuantitySample) (finding : QuantityFinding)
    (different : finding.sample ≠ sample) :
    reportedQuantity sample (some finding) = .undetermined := by
  by_cases empty : sample.caseKey.isEmpty = true <;> simp [reportedQuantity,empty,different]

@[legal_auxiliary "通用数量组合的性质，不选择法定标准或认定事实"]
theorem assessQuantity_missing (sample : QuantitySample) (facts : Option QuantityFinding) :
    assessQuantity none sample facts = .undetermined := rfl

@[legal_auxiliary "通用数量组合的性质，不选择法定标准或认定事实"]
theorem assessQuantity_mismatch (c : QuantityCriterion) (sample : QuantitySample)
    (facts : Option QuantityFinding) (h : sample.unit ≠ c.unit ∨ sample.basis ≠ c.basis) :
    assessQuantity (some c) sample facts = .undetermined := by
  rcases h with h | h <;> simp [assessQuantity,h]

@[legal_auxiliary "通用数量组合的性质，不选择法定标准或认定事实"]
theorem assessQuantity_exact (b : Bound) (amount : Nat) (caseKey : String) (facts : Option QuantityFinding) :
    assessQuantity (some (.exact b)) ⟨amount,b.unit,b.basis,caseKey⟩ facts = .ofBool (b.holds amount) := by
  simp [assessQuantity,QuantityCriterion.unit,QuantityCriterion.basis]

@[legal_auxiliary "通用数量组合的性质，不选择法定标准或认定事实"]
theorem assessQuantity_qualitative (u : Unit) (b : Basis)
    (amount : Nat) (caseKey : String) (facts : Option QuantityFinding) :
    assessQuantity (some (.qualitative u b)) ⟨amount,u,b,caseKey⟩ facts = reportedQuantity ⟨amount,u,b,caseKey⟩ facts := by
  simp [assessQuantity,QuantityCriterion.unit,QuantityCriterion.basis]


/-- Assess the actual case's own sample, not an independently supplied sample
for another member. The authorized finding remains external. -/
def QuantityCriterion.assessFor (criterion : QuantityCriterion) (caseKey : String)
    (sample : QuantitySample) (finding : Option QuantityFinding) : FactStatus :=
  if caseKey.isEmpty || sample.caseKey != caseKey then .undetermined
  else assessQuantity (some criterion) sample finding

theorem QuantityCriterion.assessFor_other_case (criterion : QuantityCriterion)
    (caseKey : String) (sample : QuantitySample) (finding : Option QuantityFinding)
    (different : sample.caseKey ≠ caseKey) :
    criterion.assessFor caseKey sample finding = .undetermined := by
  simp [QuantityCriterion.assessFor, different]

end CnLaw.Quantitative
