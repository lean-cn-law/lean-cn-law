import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Interpretation

/-! 具体法律模型的解释关联，及迁移期间的核验适配类型。
不加载全国抽取，也不判断解释的法律权威。 -/
namespace CnLaw

/-- 法律模型通过具体解释关联版本化法源，类型为实际模型判断而非抽取字段。 -/
structure LegalModel (α : Type) where
  reading : CnLaw.Interpretation.Reading LawSource.SourceText
  expected : α

namespace LegalModel
open LawSource

/-- 解释说明的锚点必须与供下游核验的来源一致。 -/
private def readingMatches (r : CnLaw.Interpretation.Reading SourceText) (p : Provision) (q : String) (supporting : List SourceText) : Bool :=
  r.described && decide (r.source.provision = p ∧ r.source.quotation = q ∧
    r.supporting.map (·.source) = supporting)

/-- 下游定位从解释的法源派生，不在作者模型中另填一份。 -/
def provision (m : LegalModel α) : Provision := m.reading.source.provision
def quotation (m : LegalModel α) : String := m.reading.source.quotation
def supporting (m : LegalModel α) : List SourceText := m.reading.supporting.map (·.source)
def readingCompleteness (m : LegalModel α) : Option Bool := some m.reading.described

/-- 旧范围核验的迁移适配。新作者直接用 LegalModel (List α)，比较方式由审核方选择。 -/
structure ScopeBinding (α : Type) where
  provision : Provision
  quotation : String
  expected : List α
  supporting : List SourceText := []
  /-- 旧绑定迁移期间缺解释须明示为待迁移，不算已解释绑定。 -/
  reading : Option (CnLaw.Interpretation.Reading SourceText) := none

/-- 将已声明的原文与模型导出的类型化范围关联。 -/
def ScopeBinding.ofSource (source : SourceText) (expected : List α) : ScopeBinding α :=
  ⟨source.provision, source.quotation, expected, [], none⟩

/-- 解释绑定的适用范围模型。 -/
def ScopeBinding.ofModel (model : LegalModel (List α)) : ScopeBinding α :=
  ⟨model.reading.source.provision, model.reading.source.quotation, model.expected,
    model.reading.supporting.map (·.source), some model.reading⟩

/-- 旧单值核验的迁移适配，如法定届期。新作者直接用 LegalModel α。 -/
structure ValueBinding (α : Type) where
  provision : Provision
  quotation : String
  expected : α
  /-- 明确列出的配套法源；关联并不自动证明适用。 -/
  supporting : List SourceText := []
  reading : Option (CnLaw.Interpretation.Reading SourceText) := none

/-- 将已声明的原文与模型导出的单值关联。 -/
def ValueBinding.ofSource (source : SourceText) (expected : α) : ValueBinding α :=
  ⟨source.provision, source.quotation, expected, [], none⟩

/-- 声明待核对的配套法源，不能代替适用范围判断。 -/
def ValueBinding.ofSources (source : SourceText) (supporting : List SourceText) (expected : α) : ValueBinding α :=
  ⟨source.provision, source.quotation, expected, supporting, none⟩


/-- 解释绑定的单值或函数模型。 -/
def ValueBinding.ofModel (model : LegalModel α) : ValueBinding α :=
  ⟨model.reading.source.provision, model.reading.source.quotation, model.expected,
    model.reading.supporting.map (·.source), some model.reading⟩


/-- 三态只表示解释是否已声明且锚点一致，不是法律解释正确性。 -/
def ScopeBinding.readingCompleteness (b : ScopeBinding α) : Option Bool :=
  b.reading.map fun r => readingMatches r b.provision b.quotation b.supporting

def ValueBinding.readingCompleteness (b : ValueBinding α) : Option Bool :=
  b.reading.map fun r => readingMatches r b.provision b.quotation b.supporting


end LegalModel
end CnLaw
