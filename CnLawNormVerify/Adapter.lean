import CnLawNormVerify.Comparison
import CnLaw.Kernel.LegalModel

/-! 经人工核对的抽取记录与语义值之间的有限映射。法源、版本及释义由调用方提供。
完全相同的证据记录有多种映射时返回待定，不选取第一条。 -/
namespace CnLawNormVerify
open CnLaw CnLaw.LawSource CnLaw.LegalModel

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

/-- 通用明列动作投影。词语、切分、类型化解码及期望均由相应来源模型提供；
未审阅的其他结构字段返回待定，不把表面相同当作整个规范一致。
引文及版本由调用方独立检查。 -/
def compareEnumeratedRecord [DecidableEq α] (r : Norm) (kind : NKind) (actor : String)
    (conditions : List String) (decode : String → Option (List α))
    (expected : List α) : Option Bool := do
  guard (r.cond == conditions && r.exc.isEmpty && r.when.isEmpty &&
    r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let actual ← decode r.what
  return r.kind == kind && r.who == actor && decide (actual.Perm expected)

/-- 由审核方提供已辨认的主体范围表达；其他字段须与审核记录完整一致。
未知表达、引句偏差、未读或非唯一记录返回待定。 -/
def compareReviewedScope [DecidableEq α] (binding : LegalModel (List α))
    (template : Norm) (phrases : List (String × List α)) (source : Lookup) : Option Bool := do
  guard (template.quote == binding.quotation)
  let actual ← source.decode (decodeReviewed (phrases.map fun (phrase, meaning) =>
    ⟨{template with who := phrase}, meaning⟩))
  return decide (actual.Perm binding.expected)

def compareReviewedValue [DecidableEq α] (binding : LegalModel α)
    (evidence : List (EvidenceRow α)) (source : Lookup) : Option Bool := do
  let actual ← source.decode (decodeReviewed (evidence.filter (fun e => e.record.quote == binding.quotation)))
  return decide (actual = binding.expected)

end CnLawNormVerify
