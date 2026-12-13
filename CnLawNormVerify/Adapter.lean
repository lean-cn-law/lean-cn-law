import CnLawNormVerify.Comparison

/-! 经人工核对的抽取记录与语义值之间的有限映射。法源、版本及释义由调用方提供。
完全相同的证据记录有多种映射时返回待定，不选取第一条。 -/
namespace CnLawNormVerify
open CnLaw

structure EvidenceRow (α : Type) where
  record : Norm
  meaning : α

/-- 单条记录的严格适配。包含引句、条件、例外、时间、数量、范围及引用。
用于已核定的表达；更宽的等价关系由各比较方面另行证明。 -/
def decodeReviewed (evidence : List (EvidenceRow α)) (rules : List Norm) : Option α := do
  let [r] := rules | none
  let [entry] := evidence.filter (fun e => e.record == r) | none
  return entry.meaning

/-- 比较明列项，允许顺序不同，同时保留重复次数。词项的切分和已核定的释义由调用方提供。 -/
def compareEnumeration [DecidableEq α] (tokens : List String) (decode : String → Option α)
    (expected : List α) : Option Bool := do
  let actual ← tokens.mapM decode
  return decide (actual.Perm expected)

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

/-- 由审核方提供已辨认的主体范围表达；其他字段须与审核记录完整一致。
未知表达、引句偏差、未读或非唯一记录返回待定。 -/
def compareReviewedScope [DecidableEq α] (binding : ScopeBinding α)
    (template : Norm) (phrases : List (String × List α)) (source : Lookup) : Option Bool := do
  guard (template.quote == binding.quotation)
  let actual ← source.decode (decodeReviewed (phrases.map fun (phrase, meaning) =>
    ⟨{template with who := phrase}, meaning⟩))
  return decide (actual.Perm binding.expected)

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

def compareReviewedValue [DecidableEq α] (binding : ValueBinding α)
    (evidence : List (EvidenceRow α)) (source : Lookup) : Option Bool := do
  let actual ← source.decode (decodeReviewed (evidence.filter (fun e => e.record.quote == binding.quotation)))
  return decide (actual = binding.expected)

end CnLawNormVerify
