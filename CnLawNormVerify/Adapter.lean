import CnLawNormVerify.Comparison
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.OrganizationIdentity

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
    (conditions exceptions : List String) (decode : String → Option (List α))
    (expected : List α) : Option Bool := do
  guard (r.cond == conditions && r.exc == exceptions && r.when.isEmpty &&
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

private def relationKind : EnumerationRelation → NKind
  | .authority => .power
  | .procedure => .procedure
  | .composition => .definition
  | .duty => .duty
  | .permission => .permission
  | .other => .other

private def projectionQuote (model : LegalModel (List α))
    (projection : LegalModel.EnumerationProjection model) : String :=
  if projection.joinPrintedLines then String.join (model.quotation.splitOn "\n") else model.quotation

private def projectionRows (model : LegalModel (List α))
    (projection : LegalModel.EnumerationProjection model) (snapshot : Snapshot) : Option (List Norm) :=
  let sourceQuote := projectionQuote model projection
  (lookup model.provision snapshot).decode (fun rs =>
    if rs.length == 1 || String.join (rs.map Norm.quote) == sourceQuote then some rs
    else
      match rs.filter (·.quote == sourceQuote) with
      | [r] => some [r]
      | _ => none)

private def projectionRecord (model : LegalModel (List α))
    (projection : LegalModel.EnumerationProjection model) (snapshot : Snapshot) : Option Norm := do
  let rs ← projectionRows model projection snapshot
  guard (decide ((rs.map Norm.kind).Perm (projection.paragraphRelations.map relationKind)))
  let [r] := rs.filter (fun r => r.kind == relationKind projection.relation) | none
  return r

/-- 独立抽取回归。语句改写和主体反例由类型化专题描述供给；
额外不受支持的范围、缺失前提和缺失快照统一检查。 -/
def enumerationProjectionRegressions [DecidableEq α] (model : LegalModel (List α))
    (projection : LegalModel.EnumerationProjection model) (snapshot : Snapshot) : List Bool :=
  let kind := relationKind projection.relation
  let sourceQuote := projectionQuote model projection
  let scopedRows := projectionRows model projection snapshot
  let rows := projectionRecord model projection snapshot
  let compare (edit : Norm → Norm) : Option Bool := do
    let r ← rows
    compareEnumeratedRecord (edit r) kind projection.actor projection.prerequisites projection.exceptions
      projection.decode model.expected
  -- Exact quotation evidence is an independent first result, distinct from
  -- the typed structured comparison and its mutations.
  let quoteMatches (edit : Norm → Norm) :=
    scopedRows.map (fun rs => String.join (rs.map (fun r => (edit r).quote))) == some sourceQuote
  [quoteMatches id, compare id == some true,
    compare (fun r => {r with scope := "synthetic-unsupported-scope"}) == none,
    (lookup model.provision {snapshot with items := []}).decode some == none] ++
  (if projection.joinPrintedLines then
    [model.quotation != sourceQuote,
      !quoteMatches (fun r => {r with quote := r.quote ++ "。" })]
    else []) ++
  (if projection.prerequisites.isEmpty then [] else
    [compare (fun r => {r with cond := []}) == none]) ++
  (if projection.exceptions.isEmpty then [] else
    [compare (fun r => {r with exc := []}) == none]) ++
  (if projection.auditModelOmissions then
    model.expected.map fun value =>
      let omitted := model.expected.filter (fun x => decide (x ≠ value))
      (rows.bind fun record => compareEnumeratedRecord record kind projection.actor
        projection.prerequisites projection.exceptions projection.decode omitted) == some false
    else []) ++
  (projection.variants.map fun (edit, expected) =>
    let changed := rows.any (fun r => edit r.what != r.what)
    changed && compare (fun r => {r with what := edit r.what}) == expected) ++
  (projection.wrongActors.map fun actor => compare (fun r => {r with who := actor}) == some false)

/-- 只比较经核实的主体名称；多个不同的已知身份或未知名称均保留待定。
完整规范的行为、条件、效力和授权需另行核验。 -/
def compareOrganizationActor [DecidableEq α] (expected : α)
    (terms : List (String × α)) (quotation : String) (record : Norm) : Option Bool := do
  guard (record.quote == quotation)
  let [actual] := ((terms.filter (·.1 == record.who)).map Prod.snd).eraseDups | none
  return actual == expected

/-- 自动装配实际主法源对应的主体名称映射检查；不把被设立或提及的机关
误作主体。真实版本和完整引句由独立 Lookup 确定。 -/
def organizationActorRegressions [DecidableEq α] (model : LegalModel α)
    (mapping : CnLaw.Organization.IdentityNames model) (snapshot : Snapshot) : List Bool :=
  let terms := mapping.names.map (fun name => (name, model.expected))
  let row := (lookup model.provision snapshot).decode fun rows =>
    match rows.filter (·.quote == model.quotation) with
    | [record] => some record
    | _ => none
  let agrees (edit : Norm → Norm) : Option Bool :=
    row.bind (fun record => compareOrganizationActor model.expected terms model.quotation (edit record))
  [mapping.sourceSubject, agrees id == some true,
    agrees (fun r => {r with who := ""}) == none,
    agrees (fun r => {r with quote := ""}) == none,
    (lookup model.provision {snapshot with edition := ""}).decode some == none] ++
    mapping.names.map (fun name => agrees (fun r => {r with who := name}) == some true)

/-- Synthetic controls: known different identity vs unknown expression;
no choice is made by name order when a spelling has competing meanings. -/
example : compareOrganizationActor 1 [("a",1),("b",2)] "source"
    ⟨.definition,"b","",[],[],"","","",[],"source"⟩ = some false := by decide
example : compareOrganizationActor 1 [("a",1),("a",2)] "source"
    ⟨.definition,"a","",[],[],"","","",[],"source"⟩ = none := by decide

/-- Exact quote of a uniquely located compiled item, independent of projection. -/
def quotationRegressions (source : SourceText) (snapshot : Snapshot) : List Bool :=
  [((lookup source.provision snapshot).decode (fun rs => some (String.join (rs.map Norm.quote)))) ==
    some source.quotation]

/-- Historical raw-text witness: exact paragraph under explicit article heading.
This is deliberately not a historical Norm comparison. -/
def historicalQuotationRegressions (witness : HistoricalQuotation) (text : String) : List Bool :=
  let allLines := text.splitOn "\n"
  let lines := allLines.dropWhile (!·.startsWith witness.heading)
  let result : Option String := do
    guard ((allLines.filter (·.startsWith witness.heading)).length == 1)
    match witness.source.provision.paragraph.splitOn "." with
    | [path] =>
        let paragraph ← path.toNat?
        if paragraph == 0 then none
        else if paragraph == 1 then lines.head?.map (fun s => (s.drop witness.heading.length).toString)
        else lines[paragraph - 1]?
    | ["1", item] =>
        let ordinal ← item.toNat?
        let [line] := lines.filter (fun line => NormSemanticsPilot.printedItemOrdinal? line == some ordinal) | none
        return line
    | _ => none
  [result == some witness.source.quotation]

def unavailableExtractionRegressions (source : SourceText) (snapshot : Snapshot) : List Bool :=
  [(lookup source.provision snapshot).decode some == none]

/-! ## 实际抽取记录的范围账本

标引引句、主体对照及结构化枚举是不同范围。即使整条所有实际抽取记录
都有投影，也不等价于原文完整或法律解释正确。未抽取的原文另行核查。
-/

inductive RecordAspect where
  | quotation | subject | enumeration
  deriving DecidableEq, Repr

structure RecordEvidence where
  source : Provision
  record : Norm
  aspect : RecordAspect

/-- 仅在精确版本及位置的原文锚中确认引句。此证据不是语义对照。 -/
def quotationEvidence (source : SourceText) (snapshot : Snapshot) : List RecordEvidence :=
  ((lookup source.provision snapshot).decode fun rs =>
    if String.join (rs.map Norm.quote) == source.quotation then some rs
    else match rs.filter (·.quote == source.quotation) with
      | [r] => some [r]
      | _ => none).getD [] |>.map (fun r => ⟨source.provision,r,.quotation⟩)

/-- 仅当真实结构化输入及引文都与声明的投影一致，才记录其实际范围。
同款其他记录不会因为共用引文而自动取得此标记。 -/
def enumerationEvidence [DecidableEq α] (model : LegalModel (List α))
    (projection : LegalModel.EnumerationProjection model) (snapshot : Snapshot) : List RecordEvidence :=
  let checked := do
    let rows ← projectionRows model projection snapshot
    guard (String.join (rows.map Norm.quote) == projectionQuote model projection)
    let r ← projectionRecord model projection snapshot
    guard (compareEnumeratedRecord r (relationKind projection.relation) projection.actor
      projection.prerequisites projection.exceptions projection.decode model.expected == some true)
    return (⟨model.provision,r,.enumeration⟩ : RecordEvidence)
  checked.toList

def subjectEvidence [DecidableEq α] (model : LegalModel α)
    (mapping : CnLaw.Organization.IdentityNames model) (snapshot : Snapshot) : List RecordEvidence :=
  let checked := do
    guard mapping.sourceSubject
    let [r] := (quotationEvidence model.reading.source snapshot).map RecordEvidence.record | none
    let terms := mapping.names.map (fun name => (name,model.expected))
    guard (compareOrganizationActor model.expected terms model.quotation r == some true)
    return (⟨model.provision,r,.subject⟩ : RecordEvidence)
  checked.toList

inductive RecordCoverage where
  | unread | emptyExtraction | noDiscoveredEvidence | quotationOnly | subjectOnly | enumerationProjection
  deriving DecidableEq, Repr

structure RecordCoverageRow where
  path : String
  quote : String
  coverage : RecordCoverage
  deriving DecidableEq, Repr

private def evidenceAt (item : Item) (record : Norm) (snapshot : Snapshot)
    (evidence : RecordEvidence) : Bool :=
  evidence.source.law == .registered snapshot.law &&
  evidence.source.edition == snapshot.edition &&
  evidence.source.article == item.loc.sec.articleId &&
  evidence.record == record &&
  (evidence.source.paragraph == item.loc.path ||
    (NormSemanticsPilot.singlePrintedItem? record.quote).any
      (fun n => evidence.source.paragraph == item.loc.path ++ "." ++ toString n))

/-- 罗列指定版别条文的实际规范记录。未读和空抽取独立列出，不能当成已覆盖；
未知历史版不构造空通过结果。 -/
def articleRecordCoverage (snapshot : Snapshot) (article : ArticleId)
    (evidence : List RecordEvidence) : List RecordCoverageRow :=
  (snapshot.items.filter (fun i => i.loc.valid && i.loc.sec.lawId == snapshot.law &&
    i.loc.sec.articleId == article)).flatMap fun item =>
      if !item.read then [⟨item.loc.path,"",.unread⟩]
      else if item.rules.isEmpty then [⟨item.loc.path,"",.emptyExtraction⟩]
      else item.rules.map fun record =>
        let aspects := (evidence.filter (evidenceAt item record snapshot)).map (·.aspect)
        let status := if aspects.contains .enumeration then .enumerationProjection
          else if aspects.contains .subject then .subjectOnly
          else if aspects.contains .quotation then .quotationOnly
          else .noDiscoveredEvidence
        ⟨item.loc.path,record.quote,status⟩

/-- 统计范围明确为实际抽取记录，不给整条原文打完整覆盖率。 -/
def recordCoverageSummary (rows : List RecordCoverageRow) : String :=
  let count (status : RecordCoverage) := (rows.filter (fun r => r.coverage == status)).length
  s!"rows={rows.length}; enumeration={count .enumerationProjection}; subject-only={count .subjectOnly}; quotation-only={count .quotationOnly}; no-evidence={count .noDiscoveredEvidence}; unread={count .unread}; empty={count .emptyExtraction}"

-- 合成位置：主体投影只覆盖第一条记录；同号错版和同款其他记录不能继承状态。
private def coverageFixture : Sec :=
  { id := "fixture#art1", lawId := "fixture", articleNo := 1, status := .inForce,
    subs := [("1",.inForce)] }

private def coverageRecordA : Norm := {kind := .definition, who := "A", what := "B", quote := "a"}
private def coverageRecordB : Norm := {kind := .duty, who := "A", what := "C", quote := "b"}

example :
    let snap : Snapshot := ⟨"fixture","v1",[⟨⟨coverageFixture,"1",some 0⟩,
      [coverageRecordA,coverageRecordB],true⟩]⟩
    let claims : List RecordEvidence :=
      [⟨⟨.registered "fixture","v1",1,"1"⟩,coverageRecordA,.subject⟩,
       ⟨⟨.registered "fixture","v2",1,"1"⟩,coverageRecordB,.enumeration⟩]
    (articleRecordCoverage snap 1 claims).map RecordCoverageRow.coverage =
      [.subjectOnly,.noDiscoveredEvidence] := by decide

end CnLawNormVerify
