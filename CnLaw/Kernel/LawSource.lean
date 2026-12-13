import CnLaw.Kernel.Basic

/-! 法源定位与模型绑定的纯类型：可在没有规范抽取、核验工具及法域专属数据时使用。
绑定记录模型与法源的关联，不证明抽取一致、法律解释或个案适用。 -/
namespace CnLaw.LawSource

/-- 已登记法律标识与作者自定义待登记键分开。自定义键即使等于正式编号也不自动确认。
正式法名用于候选提示，不证明版别对应。 -/
inductive LawIdentity where
  | registered (id : String)
  | pending (customKey officialTitle : String)
  deriving DecidableEq, Repr

/-- 精确的版本及条款位置。版别日的语义由来源元数据确定。 -/
structure Provision where
  law : LawIdentity
  edition : String
  article : ArticleId
  paragraph : String
  deriving DecidableEq, Repr

/-- 先于法律模型声明的法源对象。此对象只定位原文，不要求已有抽取 Norm。 -/
structure SourceText where
  provision : Provision
  quotation : String

/-- 面向模型作者的适用范围声明：版本条款、原文及由法律模型导出的类型化范围。
此接口不要求填写抽取字段。 -/
structure ScopeBinding (α : Type) where
  provision : Provision
  quotation : String
  expected : List α

/-- 将已声明的原文与模型导出的类型化范围关联。 -/
def ScopeBinding.ofSource (source : SourceText) (expected : List α) : ScopeBinding α :=
  ⟨source.provision, source.quotation, expected⟩

/-- 面向作者的单值声明，如法定届期。比较配置由审核方提供。 -/
structure ValueBinding (α : Type) where
  provision : Provision
  quotation : String
  expected : α
  /-- 明确列出的配套法源；关联并不自动证明适用。 -/
  supporting : List SourceText := []

/-- 将已声明的原文与模型导出的单值关联。 -/
def ValueBinding.ofSource (source : SourceText) (expected : α) : ValueBinding α :=
  ⟨source.provision, source.quotation, expected, []⟩

/-- 声明待核对的配套法源，不能代替适用范围判断。 -/
def ValueBinding.ofSources (source : SourceText) (supporting : List SourceText) (expected : α) : ValueBinding α :=
  ⟨source.provision, source.quotation, expected, supporting⟩

end CnLaw.LawSource
