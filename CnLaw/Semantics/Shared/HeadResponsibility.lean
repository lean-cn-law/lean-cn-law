import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 首长负责制度的指定关系

表示某类机关的首长负责职务范围，与“向其他机关负责”、报告义务、
任职事实及具体行权资格分开。调用法律须以原文和解释给出机关及职务。
本组件只表达指定关系及其必要归属事实，不定义所有负责制度的具体内容，
也不从“负责制”授予任意权力。组织法中的决策、程序和责任内容须另行建模。
-/
namespace CnLaw.Semantics.Shared.HeadResponsibility
open CnLaw.Organization

@[legal_auxiliary "通用首长负责职务指定关系，实际机关和职务由调用法源给出"]
structure Policy (Body Office : Type) where
  body : Body
  principals : List Office
  deriving DecidableEq

/-- 仅本制度指定的机关及职务可进入核验；是否确属同一具体机关须另证。
未明列对象在本依据下未决，不据此否定其他法源可能规定的制度。 -/
@[legal_auxiliary "核对制度指定对象，不认定任职、实际履行或无限授权"]
def applies [DecidableEq Body] [DecidableEq Office] (policy : Policy Body Office)
    (body : Body) (office : Office) (belongsToBody : FactStatus) : FactStatus :=
  if body = policy.body ∧ office ∈ policy.principals then belongsToBody else .undetermined

@[legal_auxiliary "指定关系保留实际归属证据的通用性质"]
theorem listed_preserves_evidence [DecidableEq Body] [DecidableEq Office]
    (policy : Policy Body Office) (office : Office) (evidence : FactStatus)
    (listed : office ∈ policy.principals) :
    applies policy policy.body office evidence = evidence := by
  simp [applies,listed]

@[legal_auxiliary "指定首长也不能以缺失归属证据产生肯定结论"]
theorem missing_relation [DecidableEq Body] [DecidableEq Office]
    (policy : Policy Body Office) (body : Body) (office : Office) :
    applies policy body office .undetermined = .undetermined := by
  unfold applies
  split <;> rfl
end CnLaw.Semantics.Shared.HeadResponsibility
