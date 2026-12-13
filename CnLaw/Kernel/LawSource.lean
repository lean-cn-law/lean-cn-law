import CnLaw.Kernel.Basic
import CnLaw.Kernel.Interpretation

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
  deriving DecidableEq

/-- 配套证据的用途不能仅由它的出现推断。 -/
inductive SupportRole where
  | relatedProvision | companionNorm | authoritativeInterpretation | historicalText
  deriving DecidableEq, Repr

structure InterpretiveSupport where
  source : SourceText
  role : SupportRole
  scopeNote : String

/-- 作者对从原文到形式化判断的明确解释。状态及方法仅为声明，不是法律审核结论。
建模约定与需要外部认定的事实分别列明，不伪装成法条明文。 -/
structure Reading where
  source : SourceText
  methods : List CnLaw.Interpretation.Method
  status : CnLaw.Interpretation.CandidateStatus
  conclusion : String
  scopeNote : String
  supporting : List InterpretiveSupport := []
  assumptions : List String := []
  externalFacts : List String := []

/-- 仅检查说明完整性；不据此确认解释是否正确、是否有权或是否适用于个案。 -/
def Reading.described (r : Reading) : Bool :=
  !r.methods.isEmpty && !r.conclusion.trimAscii.isEmpty && !r.scopeNote.trimAscii.isEmpty &&
  r.supporting.all (fun s => !s.scopeNote.trimAscii.isEmpty) &&
  r.assumptions.all (fun s => !s.trimAscii.isEmpty) &&
  r.externalFacts.all (fun s => !s.trimAscii.isEmpty)

/-- 解释说明的锚点必须与供下游核验的来源一致。 -/
def Reading.matches (r : Reading) (p : Provision) (q : String) (supporting : List SourceText) : Bool :=
  r.described && decide (r.source.provision = p ∧ r.source.quotation = q ∧
    r.supporting.map (·.source) = supporting)

/-- 法律模型通过具体解释关联版本化法源，类型为实际模型判断而非抽取字段。 -/
structure LegalModel (α : Type) where
  reading : Reading
  expected : α

/-- 面向模型作者的适用范围声明：版本条款、原文及由法律模型导出的类型化范围。
此接口不要求填写抽取字段。 -/
structure ScopeBinding (α : Type) where
  provision : Provision
  quotation : String
  expected : List α
  supporting : List SourceText := []
  /-- 旧绑定迁移期间缺解释须明示为待迁移，不算已解释绑定。 -/
  reading : Option Reading := none

/-- 将已声明的原文与模型导出的类型化范围关联。 -/
def ScopeBinding.ofSource (source : SourceText) (expected : List α) : ScopeBinding α :=
  ⟨source.provision, source.quotation, expected, [], none⟩

/-- 解释绑定的适用范围模型。 -/
def ScopeBinding.ofModel (model : LegalModel (List α)) : ScopeBinding α :=
  ⟨model.reading.source.provision, model.reading.source.quotation, model.expected,
    model.reading.supporting.map (·.source), some model.reading⟩

/-- 面向作者的单值声明，如法定届期。比较配置由审核方提供。 -/
structure ValueBinding (α : Type) where
  provision : Provision
  quotation : String
  expected : α
  /-- 明确列出的配套法源；关联并不自动证明适用。 -/
  supporting : List SourceText := []
  reading : Option Reading := none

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
def ScopeBinding.readingStatus (b : ScopeBinding α) : Option Bool :=
  b.reading.map fun r => r.matches b.provision b.quotation b.supporting

def ValueBinding.readingStatus (b : ValueBinding α) : Option Bool :=
  b.reading.map fun r => r.matches b.provision b.quotation b.supporting

end CnLaw.LawSource
