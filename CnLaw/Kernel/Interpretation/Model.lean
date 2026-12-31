import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Interpretation.Core
import CnLaw.Kernel.Temporal.TemporalValidity
import CnLaw.Kernel.Temporal.Edition.Prepared

/-! 具体法律模型的解释关联。
不加载全国抽取，也不判断解释的法律权威。 -/
namespace CnLaw

/-- 法律模型通过具体解释关联版本化法源，类型为实际模型判断而非抽取字段。 -/
structure LegalModel (α : Type) where
  reading : CnLaw.Interpretation.Reading LawSource.SourceText
  expected : α

namespace LegalModel
open LawSource

/-- 下游定位从解释的法源派生，不在作者模型中另填一份。 -/
def provision (m : LegalModel α) : Provision := m.reading.source.provision
def quotation (m : LegalModel α) : String := m.reading.source.quotation
def supporting (m : LegalModel α) : List SourceText := m.reading.supporting.map (·.source)
/-- 核验可从模型取得唯一且精确的辅助法源，而不要求专题另声明裸法源。
无对应端点或重复端点均不猜测。 -/
def supportingSource? (m : LegalModel α) (location : Provision) : Option SourceText :=
  match m.supporting.filter (·.provision == location) with
  | [source] => some source
  | _ => none

def supportingSource (m : LegalModel α) (location : Provision)
    (unique : (m.supportingSource? location).isSome = true := by decide) : SourceText :=
  (m.supportingSource? location).get unique

def readingCompleteness (m : LegalModel α) : Option Bool := some (m.reading.described && !m.quotation.trimAscii.isEmpty &&
    m.supporting.all (fun s => !s.quotation.trimAscii.isEmpty))

/-- 竞争解释所必需的同法同版语境。一般参考材料不使用这个类型。
原文沿用不证明此语境沿用；若是另一版，须先独立登记该版的语境。 -/
structure RequiredEditionContext where
  source : SourceText
  window : CnLaw.TemporalValidity.RecordedWindow

/-- Cite an already modeled sentence rather than copy its source text. -/
def RequiredEditionContext.fromModel (model : LegalModel α)
    (window : CnLaw.TemporalValidity.RecordedWindow) : RequiredEditionContext :=
  ⟨model.reading.source, window⟩

/-- Default source window of the exact statute edition, before any clause-specific override. -/
def editionWindowUsing (lookup : CnLaw.Edition.Reference → Option CnLaw.TemporalValidity.RecordedWindow)
    (provision : Provision) : Option CnLaw.TemporalValidity.RecordedWindow :=
  match provision.law with
  | .registered instrument => lookup ⟨instrument, provision.edition⟩
  | _ => none

def editionWindowFor? [DecidableEq β] [clock : TemporalValidity.BoundaryClock Time]
    (family : CnLaw.Edition.Family β) (evidence : List (CnLaw.Edition.WindowEvidence β Time))
    (provision : Provision) : Option CnLaw.TemporalValidity.RecordedWindow :=
  editionWindowUsing (fun ref => (family.windowForOn? clock evidence ref).bind clock.recordedWindow?) provision

def preparedEditionWindowFor? [DecidableEq β] [Hashable β]
    (lookup : CnLaw.Edition.PreparedWindowLookup β Time) (provision : Provision) :
    Option CnLaw.TemporalValidity.RecordedWindow :=
  editionWindowUsing (fun ref => (lookup.windowForReference? ref).bind lookup.clock.recordedWindow?) provision

/-- The cited provision selects an exact registered edition window.
A missing witness cannot default to the version date. -/
def registeredEditionWindow [DecidableEq β] [TemporalValidity.BoundaryClock Time]
    (defaults : Edition.ArticleDefaults β Time) (provision : Provision)
    (witnessed : (editionWindowFor? defaults.family defaults.windows provision).isSome = true := by decide) :
    TemporalValidity.RecordedWindow :=
  (editionWindowFor? defaults.family defaults.windows provision).get witnessed

/-- 精确匹配法、版别以及已登记的出处与引文，不接受仅条款号相同。 -/
def RequiredEditionContext.admittedIn (context : RequiredEditionContext)
    (target : SourceText) (registered : List SourceText) : Bool :=
  decide (context.source.provision.law = target.provision.law ∧
    context.source.provision.edition = target.provision.edition) &&
    decide (context.source ∈ registered)

/-- 审阅候选并不改变法源效力；查询仍须位于必要语境的效力范围。 -/
def RequiredEditionContext.activeOn (context : RequiredEditionContext)
    (day : CnLaw.TemporalValidity.Day) : Bool :=
  context.window.statusAtBoundary? (.date day) == some .inForce

example (context : RequiredEditionContext) (target : SourceText) :
    context.admittedIn target [] = false := by simp [RequiredEditionContext.admittedIn]

example (context : RequiredEditionContext) (target : SourceText) (registered : List SourceText)
    (wrongEdition : context.source.provision.edition ≠ target.provision.edition) :
    context.admittedIn target registered = false := by
  simp [RequiredEditionContext.admittedIn, wrongEdition]

example (context : RequiredEditionContext) (target : SourceText) (registered : SourceText)
    (wrongText : registered ≠ context.source) :
    context.admittedIn target [registered] = false := by
  simp [RequiredEditionContext.admittedIn, Ne.symm wrongText]

/-- 按统一版别身份查询这一组实际绑定的规则。只读取模型主法源，
不把解释的历史背景、配套法或其他辅助引文当作适用版本；同版多条候选不自动择一。
未建模、未登记和重复规则均不进入唯一结果；解释完整性及证据由既有独立检查处理。 -/
def ruleAtEdition? [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) (edition : β) : Option (LegalModel α) := do
  let ref ← family.reference? edition
  let [rule] := rules.filter (fun model =>
    model.provision.law == .registered ref.instrument &&
      model.provision.edition == ref.key) | none
  return rule

/-- 从实际绑定且唯一的规则派生可调用版本；不要求作者重复写版本名单。 -/
def supportedEditions [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) : List β :=
  family.registered.filterMap (fun (edition, _) =>
    if (ruleAtEdition? family rules edition).isSome then some edition else none)

/-- 受限版别的成员证明同时保证存在唯一规则；无须提供默认模型值。 -/
theorem supportedEdition_hasRule [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) (edition : β)
    (member : edition ∈ supportedEditions family rules) :
    (ruleAtEdition? family rules edition).isSome = true := by
  unfold supportedEditions at member
  obtain ⟨⟨version, named⟩, _, hit⟩ := List.mem_filterMap.mp member
  by_cases existsRule : (ruleAtEdition? family rules version).isSome = true
  · simp [existsRule] at hit
    subst edition
    exact existsRule
  · simp [existsRule] at hit

/-- 类型已限定实际绑定版别时，直接取得对应模型及其解释。 -/
def ruleAtSupportedEdition [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α))
    (edition : CnLaw.Edition.Selection (supportedEditions family rules)) : LegalModel α :=
  (ruleAtEdition? family rules edition.val).get
    (supportedEdition_hasRule family rules edition.val edition.property)

/-- 已限定版别的模型值，不需要默认值。 -/
def expectedAtSupportedEdition [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α))
    (edition : CnLaw.Edition.Selection (supportedEditions family rules)) : α :=
  (ruleAtSupportedEdition family rules edition).expected

/-- 外层 none 表示未取得唯一绑定；内层模型本身的未知或不适用值保留原义。 -/
def expectedAtEdition? [DecidableEq β] (family : CnLaw.Edition.Family β)
    (rules : List (LegalModel α)) (edition : β) : Option α :=
  (ruleAtEdition? family rules edition).map (·.expected)

/-- 经登记的效力条款，一处来源可同时承载整体和局部效力事件。 -/
structure ReviewedValidity where
  source : SourceText
  expected : CnLaw.TemporalValidity.Directive
  effectOnly : Bool

/-- 法源及解释与登记效力相连；实际值只从登记对象取得。
作者不另行提供施行日期、效力窗口或重复比较函数。 -/
def validity (reading : CnLaw.Interpretation.Reading SourceText)
    (registered : ReviewedValidity) (_ : reading.source = registered.source) :
    LegalModel CnLaw.TemporalValidity.Directive :=
  ⟨reading, registered.expected⟩

/-- 既有版别事件中的一组条文变迁与前后原文。前后各为列表；
已登记的新增或删除可有单侧空表，未知变迁不构造本对象。 -/
structure ReviewedProvisionChange where
  event : CnLaw.Edition.Event
  change : CnLaw.Edition.Change
  before : List PositionedSource
  after : List PositionedSource
  recorded : change ∈ event.changes
  beforeMatches : before.map PositionedSource.position = change.before
  afterMatches : after.map PositionedSource.position = change.after
  addressesMatch : (before ++ after).all PositionedSource.addressMatches = true
  hasEndpoint : !(before ++ after).isEmpty = true

/-- 每个变迁端点的原文都进入解释证据，而不是只写两个条号。
这记录条文对应关系，不自动声称法律效果等价或修正适用于某个案件。 -/
def provisionChange (registered : ReviewedProvisionChange)
    (primary : Fin (registered.before ++ registered.after).length)
    (methods : List CnLaw.Interpretation.Method) (conclusion scopeNote : String) :
    LegalModel CnLaw.Edition.Change :=
  ⟨{ source := ((registered.before ++ registered.after).get primary).source,
      methods := methods,
      conclusion := conclusion,
      scopeNote := scopeNote,
      supporting := registered.before.map (fun s =>
        ⟨s.source, .historicalText, "登记的变迁前端点"⟩) ++
        registered.after.map (fun s =>
        ⟨s.source, .relatedProvision, "登记的变迁后端点"⟩) },
    registered.change⟩

/-- Compare the complete registered event, change group and pinned endpoint sources.
Proof-irrelevant fields need not be compared. -/
def ReviewedProvisionChange.sameRegistration (a b : ReviewedProvisionChange) : Bool :=
  a.event == b.event && a.change == b.change &&
    (a.before.map (fun p => (p.position,p.source))) ==
      (b.before.map (fun p => (p.position,p.source))) &&
    (a.after.map (fun p => (p.position,p.source))) ==
      (b.after.map (fun p => (p.position,p.source)))

/-- 验证登记沿革至少有一个精确端点属于该组实际规则的主法源，
或主法源同版的组成条文；历史辅助材料不能独自建立此关系。
跨法编纂的另一侧可以是外部法律，不会因此成为本组可调用版本。 -/
private def sameSourcePosition (a b : SourceText) (exact : Bool) : Bool :=
  if exact then a == b else a.provision == b.provision

def ReviewedProvisionChange.touchesRules (change : ReviewedProvisionChange)
    (rules : List (LegalModel α)) (exact : Bool := false) : Bool :=
  (change.before ++ change.after).any fun endpoint =>
    rules.any fun model =>
      sameSourcePosition endpoint.source model.reading.source exact ||
      model.reading.supporting.any fun s =>
        s.role == .relatedProvision &&
        s.source.provision.law == model.provision.law &&
        s.source.provision.edition == model.provision.edition &&
        sameSourcePosition endpoint.source s.source exact

/-- Each recorded change is connected to the actual model by a chain of
exact pinned endpoints. Intermediate or repealed editions need not have models.
Unrelated change groups are not silently attached. -/
private def ReviewedProvisionChange.endpoints (change : ReviewedProvisionChange) : List TextPosition :=
  change.change.before ++ change.change.after

private def ReviewedProvisionChange.reachable (seeds : List TextPosition)
    (changes : List ReviewedProvisionChange) : List TextPosition :=
  (List.range changes.length).foldl (fun known _ =>
    (known ++ changes.flatMap (fun change =>
      if change.endpoints.any known.contains then change.endpoints else [])).eraseDups) seeds.eraseDups

def ReviewedProvisionChange.lineageConnected (rules : List (LegalModel α))
    (changes : List ReviewedProvisionChange) (exact : Bool := false) : Bool :=
  let seeds := (changes.filter (fun change => change.touchesRules rules exact)).flatMap (·.endpoints)
  let reachable := ReviewedProvisionChange.reachable seeds changes
  changes.all (fun change => change.endpoints.any reachable.contains)

/-- Different printed addresses in one versioned problem need an explicit
registered chain joining their exact primary sources. Same-address cases still
require independent interpretation review; this is not a semantic equivalence test. -/
def ReviewedProvisionChange.coherentGroup (rules : List (LegalModel α))
    (changes : List ReviewedProvisionChange) (exact : Bool := false) : Bool :=
  let sources := rules.map (·.reading.source)
  let position (source : SourceText) := changes.flatMap (fun change =>
    (change.before ++ change.after).filterMap (fun endpoint =>
      if sameSourcePosition endpoint.source source exact then some endpoint.position else none))
  let connected (a b : SourceText) :=
    (a.provision.article == b.provision.article && a.provision.paragraph == b.provision.paragraph) ||
    (position b).any (ReviewedProvisionChange.reachable (position a) changes).contains
  let adjacent (i j : Nat) :=
    match sources[i]?, sources[j]? with
    | some a, some b => connected a b
    | _, _ => false
  let indices := List.range sources.length
  let reached := indices.foldl (fun known _ =>
    (known ++ indices.filter (fun i => known.any (adjacent i))).eraseDups) [0]
  !sources.isEmpty && indices.all reached.contains

/-- 一个版本化法律问题的统一模型。各规则通过主法源定位实际版本，
同一问题不能为一个版本提供多个相互竞争的规则而不说明选择依据。 -/
structure Versioned (β α : Type) [DecidableEq β] where
  family : CnLaw.Edition.Family β
  rules : List (LegalModel α)
  registeredUnique : (supportedEditions family rules).length = rules.length
  nonempty : rules.isEmpty = false
  /-- 已登记的条文级对应。空列表只是未提供沿革，不证明未继承。 -/
  lineage : List ReviewedProvisionChange
  connectedLineage : ReviewedProvisionChange.lineageConnected rules lineage = true
  coherentGroup : ReviewedProvisionChange.coherentGroup rules lineage = true
  /-- Optional case names solely for existing public projections. New declarations use generated names. -/
  projectionNames : List String
  validProjectionNames : projectionNames.isEmpty = true ∨ projectionNames.length = rules.length

/-- Names are optional public aliases selected by actual registered edition,
not by the ordinal of a case in an authored list. -/
def Versioned.namedProjectionMatchesReference (reference : Option CnLaw.Edition.Reference)
    (reading : Interpretation.Reading SourceText) : Bool :=
  reference.any fun ref =>
    reading.source.provision.law == .registered ref.instrument &&
    reading.source.provision.edition == ref.key

def Versioned.namedProjectionMatches [DecidableEq β] (family : CnLaw.Edition.Family β)
    (reading : Interpretation.Reading SourceText) (edition : β) : Bool :=
  namedProjectionMatchesReference (family.reference? edition) reading

def Versioned.namedProjectionValid [DecidableEq β] (family : CnLaw.Edition.Family β)
    (readings : List (Interpretation.Reading SourceText)) (names : List (β × String)) : Bool :=
  decide ((names.map Prod.fst).Nodup) && decide ((names.map Prod.snd).Nodup) &&
    names.all (fun pair => !pair.2.isEmpty &&
      readings.any (fun reading => namedProjectionMatches family reading pair.1))

def Versioned.namesByEdition [DecidableEq β] (family : CnLaw.Edition.Family β)
    (readings : List (Interpretation.Reading SourceText)) (names : List (β × String)) : List String :=
  readings.map fun reading =>
    ((names.find? (fun pair => namedProjectionMatches family reading pair.1)).map Prod.snd).getD ""

/-- 各版只写自己的解释及变化参数；一个公共函数负责计算所有版本的实际模型。
参数可为任意类型，包括包含多层条件、分支和共用规则的结构。 -/
def Versioned.ofCases [DecidableEq β] (family : CnLaw.Edition.Family β)
    (evaluate : δ → α) (cases : List (Interpretation.Reading SourceText × δ))
    (registeredUnique :
      (supportedEditions family (cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩)).length =
        cases.length := by decide)
    (nonempty : cases.isEmpty = false := by decide)
    (lineage : List ReviewedProvisionChange := [])
    (connectedLineage : ReviewedProvisionChange.lineageConnected
      (cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩) lineage = true := by decide)
    (coherentGroup : ReviewedProvisionChange.coherentGroup
      (cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩) lineage = true := by decide)
    (projectionNames : List String := [])
    (validProjectionNames : projectionNames.isEmpty = true ∨ projectionNames.length = cases.length := by decide)
    (namedProjections : List (β × String) := [])
    (_validNamedProjections : Versioned.namedProjectionValid family (cases.map Prod.fst) namedProjections = true ∧
      (namedProjections.isEmpty = true ∨ projectionNames.isEmpty = true) := by decide) :
    Versioned β α :=
  { family := family
    rules := cases.map fun (reading, inputs) => ⟨reading, evaluate inputs⟩
    registeredUnique := by simpa only [List.length_map] using registeredUnique
    nonempty := by simpa only [List.isEmpty_map] using nonempty
    lineage := lineage
    connectedLineage := connectedLineage
    coherentGroup := coherentGroup
    projectionNames := if namedProjections.isEmpty then projectionNames
      else Versioned.namesByEdition family (cases.map Prod.fst) namedProjections
    validProjectionNames := by
      split
      · simpa only [List.length_map] using validProjectionNames
      · right
        simp [Versioned.namesByEdition] }

/-- 作者只填写版别构造子、条款定位和原文。家族由整个模型声明给定；
解释函数接收内核构造的法源，不能另行改写主法源。 -/
structure Versioned.EditionCase (family : CnLaw.Edition.Family β) (δ : Type)
    [DecidableEq β] where
  /-- 同文、同规则参数的明确版别集合；不是日期区间或默认向后继承。 -/
  editions : List β
  article : ArticleId
  paragraph : String
  quotation : String
  describe : SourceText → Interpretation.Reading SourceText
  parameters : δ
  nonempty : editions.isEmpty = false
  registered : editions.all (fun edition => (family.reference? edition).isSome) = true

def Versioned.EditionCase.at [DecidableEq β] {family : CnLaw.Edition.Family β}
    (edition : β) (article : ArticleId) (paragraph quotation : String)
    (describe : SourceText → Interpretation.Reading SourceText) (parameters : δ)
    (registered : (family.reference? edition).isSome = true := by decide) :
    Versioned.EditionCase family δ :=
  ⟨[edition], article, paragraph, quotation, describe, parameters, by rfl, by simpa using registered⟩

/-- 只写一次未变的原文、解释和参数。必须明确列出已核对的保留版别；
每版依然生成自己的法源和规则投影，后续核验各版原文。不增加未核对版别，
也不证明实际机构存续或由旧法自动转移权力。 -/
def Versioned.EditionCase.retained [DecidableEq β] {family : CnLaw.Edition.Family β}
    (editions : List β) (article : ArticleId) (paragraph quotation : String)
    (describe : SourceText → Interpretation.Reading SourceText) (parameters : δ)
    (nonempty : editions.isEmpty = false := by decide)
    (registered : editions.all (fun edition => (family.reference? edition).isSome) = true := by decide) :
    Versioned.EditionCase family δ :=
  ⟨editions,article,paragraph,quotation,describe,parameters,nonempty,registered⟩

/-- AI: Retain the declared reading across the supplied evidenced editions.
No dummy legal model or independently authored copy of the reading is needed. -/
def Versioned.readingsForRetainedSource [DecidableEq β] (family : CnLaw.Edition.Family β)
    (editions : List β) (reading : Interpretation.Reading SourceText)
    (_sameLaw : reading.source.provision.law = .registered family.instrument := by decide)
    (registered : editions.all (fun edition => (family.reference? edition).isSome) = true := by decide) :
    List (Interpretation.Reading SourceText) :=
  editions.attach.map fun e =>
    let evidence := List.all_eq_true.mp registered e.val e.property
    let source := SourceText.fromFamily family e.val reading.source.provision.article
      reading.source.provision.paragraph reading.source.quotation evidence
    { reading with source := source }

/-- Reuse a typed sentence in explicitly verified editions, deriving address, text and interpretation
from the sentence itself. Retention does not extend to unlisted editions. -/
def Versioned.EditionCase.fromModel [DecidableEq β] {family : CnLaw.Edition.Family β}
    (editions : List β) (model : LegalModel α)
    (_sameLaw : model.provision.law = .registered family.instrument := by decide)
    (nonempty : editions.isEmpty = false := by decide)
    (registered : editions.all (fun edition => (family.reference? edition).isSome) = true := by decide) :
    Versioned.EditionCase family α :=
  .retained editions model.provision.article model.provision.paragraph model.quotation
    (fun source => { model.reading with source }) model.expected nonempty registered

def Versioned.EditionCase.inputs [DecidableEq β] {family : CnLaw.Edition.Family β}
    (c : Versioned.EditionCase family δ) : List (Interpretation.Reading SourceText × δ) :=
  c.editions.attach.map fun e =>
    let registered := List.all_eq_true.mp c.registered e.val e.property
    let source := SourceText.fromFamily family e.val c.article c.paragraph c.quotation registered
    ({ c.describe source with source := source }, c.parameters)

/-- Project only the readings from a retained case. Address, quotation and all interpretation
fields come from the same authored model, as they do for the rule projection. -/
def Versioned.EditionCase.readings [DecidableEq β] {family : CnLaw.Edition.Family β}
    (c : Versioned.EditionCase family δ) : List (Interpretation.Reading SourceText) :=
  c.inputs.map Prod.fst

/-- 只声明一次家族；各版案例在同一模型内直接引用版别。 -/
def Versioned.fromEditions [DecidableEq β] (family : CnLaw.Edition.Family β)
    (evaluate : δ → α) (cases : List (Versioned.EditionCase family δ))
    (lineage : List ReviewedProvisionChange := [])
    (registeredUnique :
      (supportedEditions family ((cases.flatMap Versioned.EditionCase.inputs).map fun (reading, inputs) =>
        ⟨reading, evaluate inputs⟩)).length = (cases.flatMap Versioned.EditionCase.inputs).length := by decide)
    (nonempty : (cases.flatMap Versioned.EditionCase.inputs).isEmpty = false := by decide)
    (connectedLineage : ReviewedProvisionChange.lineageConnected
      ((cases.flatMap Versioned.EditionCase.inputs).map fun (reading, inputs) => ⟨reading, evaluate inputs⟩)
      lineage = true := by decide)
    (coherentGroup : ReviewedProvisionChange.coherentGroup
      ((cases.flatMap Versioned.EditionCase.inputs).map fun (reading, inputs) => ⟨reading, evaluate inputs⟩)
      lineage = true := by decide)
    (projectionNames : List String := [])
    (validProjectionNames : projectionNames.isEmpty = true ∨
      projectionNames.length = (cases.flatMap Versioned.EditionCase.inputs).length := by decide)
    (namedProjections : List (β × String) := [])
    (validNamedProjections : Versioned.namedProjectionValid family
      ((cases.flatMap Versioned.EditionCase.inputs).map Prod.fst) namedProjections = true ∧
      (namedProjections.isEmpty = true ∨ projectionNames.isEmpty = true) := by decide) : Versioned β α :=
  Versioned.ofCases family evaluate (cases.flatMap Versioned.EditionCase.inputs)
    registeredUnique nonempty lineage connectedLineage coherentGroup projectionNames validProjectionNames
    namedProjections validNamedProjections

/-- 供核验自动投影的已登记规则；不生成其他法律判断。 -/
def Versioned.caseAt [DecidableEq β] (v : Versioned β α) (i : Nat)
    (h : i < v.rules.length := by decide) : LegalModel α := v.rules[i]

/-- Native evidence check: compare full pinned source quotations as well as
the typed position proofs. This is checked independently of the model value. -/
def Versioned.exactLineageValid [DecidableEq β] (v : Versioned β α) : Bool :=
  let endpoints := v.lineage.flatMap (fun change => change.before ++ change.after)
  let agrees (source : SourceText) :=
    let candidates := endpoints.filter (fun ep => ep.source.provision == source.provision)
    candidates.isEmpty || candidates.any (fun ep => ep.source == source)
  ReviewedProvisionChange.lineageConnected v.rules v.lineage true &&
    ReviewedProvisionChange.coherentGroup v.rules v.lineage true &&
    v.rules.all (fun model => agrees model.reading.source &&
      model.reading.supporting.all (fun s =>
        if s.role == .relatedProvision && s.source.provision.law == model.provision.law &&
          s.source.provision.edition == model.provision.edition then agrees s.source else true))

/-- Number of automatically exposed case bindings. -/
def Versioned.ruleCount [DecidableEq β] (v : Versioned β α) : Nat := v.rules.length

def Versioned.supported [DecidableEq β] (v : Versioned β α) : List β :=
  supportedEditions v.family v.rules

/-- 汇集同一法律家族中实际绑定的版别；不同问题仍保持独立规则，
并且不接受同名版本构造子对应另一法源的模型。 -/
def Versioned.supportedAcross [DecidableEq β] (family : CnLaw.Edition.Family β)
    (models : List (Versioned β α)) : List β :=
  family.registered.filterMap fun (edition, named) =>
    if models.any (fun m => m.family.reference? edition == some named.reference &&
        (ruleAtEdition? m.family m.rules edition).isSome) then some edition else none

def Versioned.ruleAt? [DecidableEq β] (v : Versioned β α) (edition : β) : Option (LegalModel α) :=
  ruleAtEdition? v.family v.rules edition

def Versioned.expectedAt? [DecidableEq β] (v : Versioned β α) (edition : β) : Option α :=
  expectedAtEdition? v.family v.rules edition

/-- An author who needs the actual evidence or rule selects its registered
edition, rather than relying on its position in the versioned declaration. -/
def Versioned.ruleAt [DecidableEq β] (v : Versioned β α)
    (edition : CnLaw.Edition.Selection v.supported) : LegalModel α :=
  ruleAtSupportedEdition v.family v.rules edition

def Versioned.expectedAt [DecidableEq β] (v : Versioned β α)
    (edition : CnLaw.Edition.Selection v.supported) : α :=
  expectedAtSupportedEdition v.family v.rules edition

/-- 一个连续原文片段及其类型化解释。说明不属于引文。 -/
structure ReviewScopeFacet where
  label : String
  description : String
  deriving BEq

structure SourceComponent (α : Type u) where
  text : String
  category : String
  explanation : String
  value : α
  scopeFacets : List ReviewScopeFacet := []
  aiFields : List CnLaw.Interpretation.ReviewAuthoredField := []

/-- 时变概念沿用通用解释；不另设一份含义文本、定义模板或法律判据。 -/
abbrev ConceptReading := CnLaw.Interpretation.Reading LawSource.SourceText

/-- 效力窗口由法源解析器提供；没有已核实的窗口时不推出适用。 -/
def sourceInForce (validity : LawSource.Provision → Option TemporalValidity.RecordedWindow)
    (day : TemporalValidity.Day) (source : LawSource.SourceText) : Bool :=
  match validity source.provision with
  | some window => window.statusAtBoundary? (.date day) == some .inForce
  | none => false

def sourceInForceAt (validity : LawSource.Provision → Option TemporalValidity.RecordedWindow)
    (clock : TemporalValidity.EditionClock Instant) (instant : Instant) (source : LawSource.SourceText) : Bool :=
  match validity source.provision with
  | some window => window.statusAt? clock instant == some .inForce
  | none => false

/-- 同一个概念保留稳定的身份，含义直接由既有解释对象提供。 -/
structure TemporalConcept (Key : Type) where
  id : Key
  readings : List ConceptReading

/-- 概念的解释查询不限制时间的表示或精度。 -/
def TemporalConcept.readingsAt (concept : TemporalConcept Key)
    (applies : ConceptReading → Instant → Bool) (instant : Instant) : List ConceptReading :=
  concept.readings.filter (fun reading => applies reading instant)

/-- 保留当日命中的所有解释，不在此决定解释的权威或优先顺位。 -/
def TemporalConcept.meaningAt (concept : TemporalConcept Key)
    (validity : LawSource.Provision → Option TemporalValidity.RecordedWindow)
    (day : TemporalValidity.Day) : List ConceptReading :=
  concept.readingsAt (fun reading date => sourceInForce validity date reading.source) day

def TemporalConcept.meaningAtInstant (concept : TemporalConcept Key)
    (validity : LawSource.Provision → Option TemporalValidity.RecordedWindow)
    (clock : TemporalValidity.EditionClock Instant) (instant : Instant) : List ConceptReading :=
  concept.readingsAt (fun reading t => sourceInForceAt validity clock t reading.source) instant

/-- Interpretation evidence is independent of a case's facts and of selecting a reading. -/
structure ReadingEvidence (Key : Type) where
  readings : Key → List ConceptReading
  validity : Provision → Option TemporalValidity.RecordedWindow

def ReadingEvidence.concept (evidence : ReadingEvidence Key) (key : Key) : TemporalConcept Key :=
  ⟨key, evidence.readings key⟩

def ReadingEvidence.meaningsAt (evidence : ReadingEvidence Key) (key : Key)
    (day : TemporalValidity.Day) : List ConceptReading :=
  (evidence.concept key).meaningAt evidence.validity day

example (concept : TemporalConcept Key) (day : TemporalValidity.Day) :
    concept.meaningAt (fun _ => none) day = [] := by
  simp [TemporalConcept.meaningAt, TemporalConcept.readingsAt, sourceInForce]

example (id : Key) (left right : ConceptReading) (window : TemporalValidity.RecordedWindow)
    (day : TemporalValidity.Day)
    (active : window.statusAtBoundary? (.date day) = some .inForce) :
    (TemporalConcept.mk id [left, right]).meaningAt (fun _ => some window) day =
      [left, right] := by
  simp [TemporalConcept.meaningAt, TemporalConcept.readingsAt, sourceInForce, active]

/-- 明示的解释与依赖其内容的判据；查询不要求其他同期解释不存在。 -/
structure SelectedReading (Criterion : ConceptReading → Type) where
  reading : ConceptReading
  classification : Criterion reading

/-- 使用调用方明示的解释，分别核对该解释和它的归类判据。
解释可并存；没有选定解释或可用判据时，不生成判断。 -/
def SelectedReading.holdsFor {Criterion : ConceptReading → Type}
    (choice : Option (SelectedReading Criterion)) (meanings : List ConceptReading)
    (classifications : (reading : ConceptReading) → List (Criterion reading))
    (criterionActive : (reading : ConceptReading) → Criterion reading → Bool)
    (judgment : SelectedReading Criterion → Prop) : Prop :=
  ∃ selected : SelectedReading Criterion,
    choice = some selected ∧ selected.reading ∈ meanings ∧
    selected.classification ∈ classifications selected.reading ∧
    criterionActive selected.reading selected.classification = true ∧ judgment selected

/-- 把缺失证据保留为有类型的要求；调用方不能把它当作已成立。 -/
inductive ScopeCondition (Requirement : Type) where
  | established | excluded | requires (fact : Requirement)

def ScopeCondition.establishedP : ScopeCondition Requirement → Prop
  | .established => True
  | _ => False

def ScopeCondition.afterEvidence (proofOf : Requirement → Prop) : ScopeCondition Requirement → Prop
  | .established => True
  | .excluded => False
  | .requires requirement => proofOf requirement

structure ConditionalApplicability (Requirement : Type) where
  otherConditions : Prop
  identityCondition : ScopeCondition Requirement

def ConditionalApplicability.established (r : ConditionalApplicability Requirement) : Prop :=
  r.otherConditions ∧ r.identityCondition.establishedP

example (needed : Requirement) (preconditions : Prop) :
    ¬ (ConditionalApplicability.mk preconditions (.requires needed)).established :=
  fun status => status.2

/-- 对象状态的时间范围可以用任何时间类型表示；不强制日历粒度或排序。 -/
structure PropertyPeriod (Instant : Type) where
  contains : Instant → Bool

/-- 使用日历日的法源可选这个半开区间；时刻模型无需使用它。 -/
def PropertyPeriod.ofDays (begins : TemporalValidity.Day) (endsBefore : Option TemporalValidity.Day) :
    PropertyPeriod TemporalValidity.Day :=
  ⟨fun day => decide (begins ≤ day) &&
    match endsBefore with
    | none => true
    | some stop => decide (day < stop)⟩

/-- 直接有据与依解释成立都受支持，不为直接记录生成虚构解释。 -/
inductive PropertyBasis (Source : Type) where
  | recorded (source : Source)
  | interpreted (reading : CnLaw.Interpretation.Reading Source)

def PropertyBasis.isApplicable (basis : PropertyBasis Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (day : Instant) : Bool :=
  match basis with
  | .recorded _ => true
  | .interpreted reading => readingApplies reading day

/-- 有时效及法源的关系：主体和右端由一个有类型的关系键连接。
字段名保留原查询接口的用词；`key` 是关系种类，`value` 是右端，
不是写在主体对象上的字段。缺少边不等于明确否定。 -/
structure TemporalFactRelation (Instant Subject Key Value Source : Type) where
  subject : Subject
  key : Key
  value : Value
  period : PropertyPeriod Instant
  basis : PropertyBasis Source

/-- Select temporal observations through their identity predicate, actual
period and interpretation basis. The canonical atom and compatibility
views share this single pass; a recorded observation remains subject to
the caller's separate source verification when requested. -/
@[inline] def TemporalFactRelation.entriesAtUsing (rows : List Row)
    (matching : Row → Bool) (period : Row → PropertyPeriod Instant)
    (basis : Row → PropertyBasis Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (instant : Instant) : List Row :=
  rows.filter fun row => matching row && (period row).contains instant &&
    (basis row).isApplicable readingApplies instant

@[simp] theorem TemporalFactRelation.entriesAtUsing_eq_filter
    (rows : List Row) (matching : Row → Bool) (period : Row → PropertyPeriod Instant)
    (basis : Row → PropertyBasis Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (instant : Instant) :
    TemporalFactRelation.entriesAtUsing rows matching period basis readingApplies instant =
      rows.filter (fun row => matching row && (period row).contains instant &&
        (basis row).isApplicable readingApplies instant) := rfl

/-- 查询使用的属性视图，而非事实存储。它回答的是「按这个判据、在所查时点，
这个对象取什么值」；关系有记录不代表另一解释会给出同一属性。
不得把此视图作为事实库的行写回或缓存成第二份事实。 -/
structure TemporalProperty (Instant Subject Key Value Source : Type) where
  subject : Subject
  key : Key
  value : Value
  period : PropertyPeriod Instant
  basis : PropertyBasis Source

/-- AI: Read a property on another time axis using an explicit projection.
Only the period is transported; the identity, value and source are unchanged. -/
def TemporalProperty.reindex (property : TemporalProperty Time Subject Key Value Source)
    (project : Instant → Time) : TemporalProperty Instant Subject Key Value Source :=
  ⟨property.subject, property.key, property.value,
    ⟨fun instant => property.period.contains (project instant)⟩, property.basis⟩

/-- 按对象、属性、日期取全部适用记录，保留记录各自的依据。 -/
def TemporalProperty.entriesAt [DecidableEq Subject] [DecidableEq Key]
    (entries : List (TemporalProperty Instant Subject Key Value Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (subject : Subject) (key : Key) (day : Instant) :
    List (TemporalProperty Instant Subject Key Value Source) :=
  TemporalFactRelation.entriesAtUsing entries
    (fun entry => decide (entry.subject = subject ∧ entry.key = key))
    (·.period) (·.basis) readingApplies day

/-- A unique observed value requires at least one observation, and
agreement of every further observation. Repeated equal evidence is not
a conflict; distinct values are unresolved. This does not build a set
of distinct values merely to ask whether all observations agree. -/
def agreedValue? [DecidableEq Value] : List Value → Option Value
  | [] => none
  | first :: rest =>
    if rest.all (fun value => decide (value = first)) then some first else none

theorem agreedValue_eq_eraseDups [DecidableEq Value] (values : List Value) :
    agreedValue? values =
      (match values.eraseDups with
      | [value] => some value
      | _ => none) := by
  cases values with
  | nil => rfl
  | cons first rest =>
    rw [List.eraseDups_cons]
    by_cases h : rest.all (fun value => decide (value = first)) = true
    · have hfilter : rest.filter (fun b => !b == first) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have heq := List.all_eq_true.mp h b hb
        simp at heq
        simp [heq]
      simp [agreedValue?, hfilter, h]
    · have hfilter : rest.filter (fun b => !b == first) ≠ [] := by
        intro hn
        apply h
        apply List.all_eq_true.mpr
        intro b hb
        have heq := List.filter_eq_nil_iff.mp hn b hb
        simpa using heq
      cases hv : rest.filter (fun b => !b == first) with
      | nil => exact False.elim (hfilter hv)
      | cons a tail =>
        simp [agreedValue?, h, List.eraseDups_cons]

/-- Absence remains distinct from disagreement for callers that need to
consider inferred evidence only when no direct observation exists. -/
theorem eraseDups_isEmpty_eq [DecidableEq Value] (values : List Value) :
    values.eraseDups.isEmpty = values.isEmpty := by
  cases values <;> simp [List.eraseDups_cons]

/-- 仅当证据支持唯一属性值时返回；重复记录同值不视为冲突。 -/
def TemporalProperty.uniqueValueAt [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (entries : List (TemporalProperty Instant Subject Key Value Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (subject : Subject) (key : Key) (day : Instant) : Option Value :=
  agreedValue? ((entriesAt entries readingApplies subject key day).map (·.value))

/-- 不变是模型可假设或可证明的命题，仅针对给定对象、属性和时间范围；
    每个有效日期都须有同一确定值，缺记录不能用来证明不变。 -/
def TemporalProperty.ConstantOn [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (entries : List (TemporalProperty Instant Subject Key Value Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (subject : Subject) (key : Key) (period : PropertyPeriod Instant) (value : Value) : Prop :=
  ∀ day, period.contains day = true →
    uniqueValueAt entries readingApplies subject key day = some value

-- 下列均为合成记录，验证边界和依据互不替代。
private def propertyFixture : TemporalProperty TemporalValidity.Day Nat Nat String Nat :=
  ⟨1, 2, "first", PropertyPeriod.ofDays 10 (some 20), .recorded 42⟩

example : TemporalProperty.uniqueValueAt [propertyFixture] (fun _ _ => false) 1 2 9 = none := by decide
example : TemporalProperty.uniqueValueAt [propertyFixture] (fun _ _ => false) 1 2 10 =
    some "first" := by decide
example : TemporalProperty.uniqueValueAt [propertyFixture] (fun _ _ => false) 1 2 20 = none := by decide
example : TemporalProperty.uniqueValueAt [propertyFixture, propertyFixture] (fun _ _ => false)
    1 2 12 = some "first" := by decide
example : TemporalProperty.uniqueValueAt [propertyFixture, {propertyFixture with value := "other"}]
    (fun _ _ => false) 1 2 12 = none := by decide
example (reading : CnLaw.Interpretation.Reading Nat) :
    TemporalProperty.uniqueValueAt [{propertyFixture with basis := .interpreted reading}]
      (fun _ _ => false) 1 2 12 = none := rfl
example (reading : CnLaw.Interpretation.Reading Nat) :
    TemporalProperty.uniqueValueAt [{propertyFixture with basis := .interpreted reading}]
      (fun _ _ => true) 1 2 12 = some "first" := rfl
example : ¬ TemporalProperty.ConstantOn (Source := Nat) [] (fun _ _ => false)
    (1 : Nat) (2 : Nat) (PropertyPeriod.ofDays 10 none) "first" := by
  intro constant
  have impossible := constant 10 rfl
  contradiction

/-- 属性视图只由读出的一条关系生成，不写回事实库。 -/
def TemporalFactRelation.asProperty (edge : TemporalFactRelation Instant Subject Key Value Source) :
    TemporalProperty Instant Subject Key Value Source :=
  ⟨edge.subject, edge.key, edge.value, edge.period, edge.basis⟩

/-- 显式兼容旧输入，仅用于迁移已有记录。 -/
def TemporalProperty.toRelation (view : TemporalProperty Instant Subject Key Value Source) :
    TemporalFactRelation Instant Subject Key Value Source :=
  ⟨view.subject, view.key, view.value, view.period, view.basis⟩

def TemporalFactRelation.entriesAt [DecidableEq Subject] [DecidableEq Key]
    (edges : List (TemporalFactRelation Instant Subject Key Value Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (subject : Subject) (key : Key) (instant : Instant) :
    List (TemporalFactRelation Instant Subject Key Value Source) :=
  TemporalFactRelation.entriesAtUsing edges
    (fun edge => decide (edge.subject = subject ∧ edge.key = key))
    (·.period) (·.basis) readingApplies instant

/-- The legacy property selection retains exactly the old source rows and
their order; it neither verifies missing recorded sources nor changes time. -/
theorem TemporalProperty.entriesAt_eq_filter [DecidableEq Subject] [DecidableEq Key]
    (entries : List (TemporalProperty Instant Subject Key Value Source))
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (subject : Subject) (key : Key) (instant : Instant) :
    TemporalProperty.entriesAt entries readingApplies subject key instant =
      entries.filter (fun entry => decide (entry.subject = subject ∧ entry.key = key) &&
        entry.period.contains instant && entry.basis.isApplicable readingApplies instant) := rfl

theorem TemporalFactRelation.asProperty_toRelation (edge : TemporalFactRelation Instant Subject Key Value Source) :
    edge.asProperty.toRelation = edge := by cases edge <;> rfl

/-- 事实层只保存带时效、依据的关系；主体不是一份内置的属性表。
同一关系可供不同判据查询。解释若是结论的前提，必须由查询明确给出，
不能从关系键或字段同名推定。没有记录或记录冲突不等于否定。
不得将 `Facts` 改回属性视图列表；查询结果不写回。 -/
abbrev Facts (Instant Subject Key Value : Type) :=
  List (TemporalFactRelation Instant Subject Key Value SourceText)

namespace Facts

/-- 保留真实时点和每条记录的依据；只有所问对象、属性、时点及出处均匹配才命中。 -/
def verifiedAt [DecidableEq Subject] [DecidableEq Key]
    (facts : Facts Instant Subject Key Value) (sourceValid : SourceText → Instant → Bool)
    (subject : Subject) (key : Key) (instant : Instant) : Facts Instant Subject Key Value :=
  (TemporalFactRelation.entriesAt facts (fun reading t => sourceValid reading.source t)
    subject key instant).filter fun record =>
      match record.basis with
      | .recorded source => sourceValid source instant
      | .interpreted _ => true

/-- 多条命中须另行核对，不推定彼此冲突或相同；值也不必具有可判定相等。 -/
inductive Result (Record : Type) where
  | missing
  | unique (record : Record)
  | multiple (first second : Record) (rest : List Record)

/-- 兼容属性形态的读取接口。先按时点与依据核验关系，再生成属性视图；
原记录的时段与来源随视图返回，不另立事实，也不默认选择其他解释。
多条命中保留为多条，不能据此宣布同源或冲突。 -/
def readAt [DecidableEq Subject] [DecidableEq Key]
    (facts : Facts Instant Subject Key Value) (sourceValid : SourceText → Instant → Bool)
    (subject : Subject) (key : Key) (instant : Instant) :
    Result (TemporalProperty Instant Subject Key Value SourceText) :=
  match facts.verifiedAt sourceValid subject key instant with
  | [] => .missing
  | [record] => .unique record.asProperty
  | first :: second :: rest => .multiple first.asProperty second.asProperty (rest.map TemporalFactRelation.asProperty)

/-- 兼容只读取单条有据值的接口，不把缺记录或多条记录当作否定。 -/
def Result.unique? : Result Record → Option Record
  | .unique record => some record
  | _ => none

/-- AI: Read the value of exactly one applicable record, even when values
such as sets cannot be compared for equality. Missing or multiple records
remain unresolved. -/
def uniqueRecordedValueAt [DecidableEq Subject] [DecidableEq Key]
    (facts : Facts Instant Subject Key Value) (sourceValid : SourceText → Instant → Bool)
    (subject : Subject) (key : Key) (instant : Instant) : Option Value :=
  ((facts.readAt sourceValid subject key instant).unique?).map (·.value)

-- AI: A set-valued or other non-decidably comparable value does not require value equality.
example (source : SourceText) :
    let record : TemporalFactRelation Nat Nat Nat (Nat → Prop) SourceText :=
      ⟨1, 2, (· = 3), ⟨(· == 4)⟩, .recorded source⟩
    uniqueRecordedValueAt ([record] : Facts Nat Nat Nat (Nat → Prop))
        (fun _ _ => true) 1 2 4 = some (· = 3) ∧
      uniqueRecordedValueAt ([record, record] : Facts Nat Nat Nat (Nat → Prop))
        (fun _ _ => true) 1 2 4 = none ∧
      uniqueRecordedValueAt ([record] : Facts Nat Nat Nat (Nat → Prop))
        (fun _ _ => false) 1 2 4 = none := ⟨rfl, rfl, rfl⟩

example (source : SourceText) :
    let am : TemporalFactRelation (Nat × Nat) Nat Nat Bool SourceText :=
      ⟨1, 2, true, ⟨fun t => t.2 == 9⟩, .recorded source⟩
    let pm := { am with value := false, period := ⟨fun t => t.2 == 10⟩ }
    readAt [am, pm] (fun _ _ => true) 1 2 (1, 9) = .unique am.asProperty ∧
    readAt [am, pm] (fun _ _ => true) 1 2 (1, 10) = .unique pm.asProperty ∧
    readAt [am, am] (fun _ _ => true) 1 2 (1, 9) = .multiple am.asProperty am.asProperty [] ∧
    readAt [am] (fun _ _ => false) 1 2 (1, 9) = .missing := ⟨rfl, rfl, rfl, rfl⟩

/-- 可判定相等的值允许去除重复同值证据；不同值不任取。 -/
def uniqueVerifiedValueAt [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (facts : Facts Instant Subject Key Value) (sourceValid : SourceText → Instant → Bool)
    (subject : Subject) (key : Key) (instant : Instant) : Option Value :=
  agreedValue? ((facts.verifiedAt sourceValid subject key instant).map (·.value))

end Facts

/-- 稳定身份只关联解释与有据关系。属性视图由查询生成，不在对象上持久化；
日期精度由调用者选择。 -/
structure TemporalObject (Instant Subject Key Value Source : Type) where
  id : Subject
  readings : List (CnLaw.Interpretation.Reading Source)
  relations : List (TemporalFactRelation Instant Subject Key Value Source)

def TemporalObject.meaningsAt (obj : TemporalObject Instant Subject Key Value Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (instant : Instant) : List (CnLaw.Interpretation.Reading Source) :=
  obj.readings.filter (fun reading => readingApplies reading instant)

def TemporalObject.attributesAt [DecidableEq Subject] [DecidableEq Key]
    (obj : TemporalObject Instant Subject Key Value Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (key : Key) (instant : Instant) : List (TemporalProperty Instant Subject Key Value Source) :=
  (TemporalFactRelation.entriesAt obj.relations readingApplies obj.id key instant).map
    TemporalFactRelation.asProperty

def TemporalObject.uniqueAttributeAt [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (obj : TemporalObject Instant Subject Key Value Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (key : Key) (instant : Instant) : Option Value :=
  agreedValue? ((TemporalFactRelation.entriesAt obj.relations readingApplies obj.id key instant).map
    (·.value))

/-- Verify a property source at the same instant as the recorded fact. -/
def TemporalObject.sourceVerifiedAttributesAtUsing [DecidableEq Subject] [DecidableEq Key]
    (obj : TemporalObject Instant Subject Key Value SourceText)
    (sourceValid : SourceText → Instant → Bool) (key : Key)
    (instant : Instant) : List (TemporalProperty Instant Subject Key Value SourceText) :=
  (Facts.verifiedAt obj.relations sourceValid obj.id key instant).map TemporalFactRelation.asProperty

/-- The existing day-precision API is a specialization, not another evidence rule. -/
def TemporalObject.sourceVerifiedAttributesAt [DecidableEq Subject] [DecidableEq Key]
    (obj : TemporalObject TemporalValidity.Day Subject Key Value SourceText)
    (validity : Provision → Option TemporalValidity.RecordedWindow)
    (key : Key) (day : TemporalValidity.Day) : List (TemporalProperty TemporalValidity.Day Subject Key Value SourceText) :=
  obj.sourceVerifiedAttributesAtUsing (fun source t => sourceInForce validity t source) key day

def TemporalObject.uniqueSourceVerifiedAttributeAt [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (obj : TemporalObject TemporalValidity.Day Subject Key Value SourceText)
    (validity : Provision → Option TemporalValidity.RecordedWindow)
    (key : Key) (day : TemporalValidity.Day) : Option Value :=
  agreedValue? ((obj.sourceVerifiedAttributesAt validity key day).map (·.value))

example (source : SourceText) (day : TemporalValidity.Day) :
    (TemporalObject.mk (1 : Nat) [] [⟨1, (2 : Nat), "known only if sourced", ⟨fun _ => true⟩, .recorded source⟩]).uniqueSourceVerifiedAttributeAt (fun _ => none) 2 day = none := rfl

def TemporalObject.constantAttributeOn [DecidableEq Subject] [DecidableEq Key] [DecidableEq Value]
    (obj : TemporalObject Instant Subject Key Value Source)
    (readingApplies : CnLaw.Interpretation.Reading Source → Instant → Bool)
    (key : Key) (period : PropertyPeriod Instant) (value : Value) : Prop :=
  ∀ instant, period.contains instant = true →
    obj.uniqueAttributeAt readingApplies key instant = some value

-- 测试时间点是「日 × 日内序号」，同日不同时间可得不同值。
private def subDayFixture : TemporalObject (Nat × Nat) Nat Nat String Nat :=
  ⟨1, [], [
    ⟨1, 2, "am", ⟨fun t => t.1 == 10 && t.2 < 12⟩, .recorded 41⟩,
    ⟨1, 2, "pm", ⟨fun t => t.1 == 10 && 12 ≤ t.2⟩, .recorded 42⟩]⟩

example : subDayFixture.uniqueAttributeAt (fun _ _ => false) 2 (10, 11) = some "am" := by decide
example : subDayFixture.uniqueAttributeAt (fun _ _ => false) 2 (10, 12) = some "pm" := by decide

/-- 面向复核的条件示例，须给出实际可由 Lean 检查的陈述及证明。 -/
structure ReviewExample where
  summary : String
  statement : Prop
  proof : statement

/-- Optional type evidence on a source component. The author supplies a real
    term, referent resolver, or dated predicate; clients do not guess from punctuation. -/
inductive ReviewTypeBinding where
  /-- AI: A tree supplies this value before export; an unresolved slot is an export error. -/
  | fromSyntax
  | term {α : Type} (value : α)
  /-- 通过真实声明展示包含类型参数的签名；不是把声明路径充当类型。 -/
  | polymorphicTerm (declaration : Lean.Name)
  /-- AI: An inline typed value at an arbitrary instant type, without a helper declaration. -/
  | termAtType {α : Type → Type} (value : (Instant : Type) → α Instant)
  /-- AI: Show a computed structural projection, rather than its forwarding declaration. -/
  | reducedTerm {α : Type} (value : α)
  | reducedTermAtType {α : Type → Type} (value : (Instant : Type) → α Instant)
  | polymorphicTermWithExamples (declaration : Lean.Name) (examples : List ReviewExample)
  | alternativePolymorphicTerm (declaration : Lean.Name)
  | termWithExamples {α : Type} (value : α) (examples : List ReviewExample)
  | termInContext {Context α : Type} (value : Context → α)
  | referent {Context α : Type} (resolve : Context → Option α)
  | clauseEnd {Context : Type} (holdsAt : Context → TemporalValidity.Day → Prop)

/-- 同一法源绑定下按原文次序解释相邻片段。位置由前缀长度决定，
    所以重复的助词也能分别解释，不按词面猜测或重绑法源。 -/
structure OrderedSourceMapping {α : Type} (model : LegalModel α) (β : Type u) where
  components : List (SourceComponent β)
  nonempty : components.all (fun c => !c.text.isEmpty) = true := by decide
  exactQuotation : String.join (components.map SourceComponent.text) = model.quotation := by decide

/-- Carry typed review fields over only when the target has provably identical quotation text. -/
def OrderedSourceMapping.onSameText {α γ : Type} {β : Type u}
    {base : LegalModel α} {target : LegalModel γ} (mapping : OrderedSourceMapping base β)
    (same : target.quotation = base.quotation) : OrderedSourceMapping target β :=
  ⟨mapping.components, mapping.nonempty, mapping.exactQuotation.trans same.symm⟩

/-- 明列模型的原文术语与类型化值精确对应。映射关联实际模型声明（包括版别），
正面表内的每个词组非空、互不重复，且它们的值恰好覆盖模型明列集合。
这不声称原文解释已经获得审定；同义词、未列项和开放列举须另有解释。 -/
structure EnumerationMapping (model : LegalModel (List α)) where
  entries : List (String × List α)
  termsPresent : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true := by decide
  distinctTerms : (entries.map Prod.fst).Nodup := by decide
  distinctValues : (entries.flatMap Prod.snd).Nodup := by decide
  complete : (entries.flatMap Prod.snd).Perm model.expected := by decide

/-- 相同的解释集合可复用映射表；新版引句仍须独立核验词组是否存在。 -/
def EnumerationMapping.rebind {model target : LegalModel (List α)}
    (mapping : EnumerationMapping model) (sameValues : target.expected = model.expected) :
    EnumerationMapping target :=
  { entries := mapping.entries
    termsPresent := mapping.termsPresent
    distinctTerms := mapping.distinctTerms
    distinctValues := mapping.distinctValues
    complete := by simpa only [sameValues] using mapping.complete }

/-- Canonical words must be readable in this exact source quotation, not
invented from a different edition. Explicit supporting paragraphs of that same
law and edition may supply an item. Alternative expressions remain a separate
interpretive question; this is a structural check only. -/
def EnumerationMapping.sourceTermsPresent {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) : Bool :=
  mapping.entries.all (fun e =>
    !e.1.trimAscii.isEmpty &&
      (model.quotation.contains e.1 || model.supporting.any (fun source =>
        decide (source.provision.law = model.provision.law ∧
          source.provision.edition = model.provision.edition) && source.quotation.contains e.1)))

/-- 用于审阅文本覆盖的实际已登记词项，而非对法律文字的自动词性识别。 -/
def EnumerationMapping.terms {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) : List String :=
  mapping.entries.map Prod.fst

/-- 仅解码该版本已声明的明列词组；未知词组不猜测。 -/
def EnumerationMapping.decode {α : Type} {model : LegalModel (List α)} (mapping : EnumerationMapping model) (text : String) : Option (List α) :=
  (mapping.entries.find? (fun e => e.1 == text)).map Prod.snd

/-- 由专题提供经解释确认的明列项语法。开放尾标不是普通枚举项：
它出现则独立映射为残余语义，缺失时不偷偷补回。全部词项必须能解码。
内核不认定任何具体法律词汇，也不推断哪个标记在法律上意味着开放。 -/
structure EnumerationSyntax (α : Type) where
  leading : String
  trailing : String
  separator : String
  residualMarker : String
  residualValue : α

def EnumerationSyntax.decode {α : Type} (form : EnumerationSyntax α)
    (decodeItem : String → Option (List α)) (text : String) : Option (List α) := do
  guard (!form.separator.isEmpty && !form.residualMarker.isEmpty)
  let prefixed ← text.dropPrefix? form.leading
  let body ← prefixed.toString.dropSuffix? form.trailing
  let body := body.toString
  let hasResidual := body.endsWith form.residualMarker
  let explicit := if hasResidual then (body.dropEnd form.residualMarker.length).toString else body
  let items ← (explicit.splitOn form.separator).mapM fun token => do
    let values ← decodeItem token
    guard (!values.isEmpty)
    return values
  return items.flatten ++ if hasResidual then [form.residualValue] else []

/-- 每个实际分句都留下对应的解码结果；未知分句可单独报告。
全量解码不会将未知分句或空结果从原始输入默默过滤掉。 -/
def decodeCoveredClauses {α : Type} (separator : String) (decode : String → Option (List α))
    (text : String) : Option (List α) := do
  guard (!separator.isEmpty)
  let pieces ← (text.splitOn separator).mapM fun clause => do
    let values ← decode clause
    guard (!values.isEmpty)
    return values
  return pieces.flatten

/-- 对照的法律行为类别；不暴露抽取记录的内部结构。 -/
inductive EnumerationRelation where | authority | procedure | composition | duty | permission | prohibition | purpose | right | exemption | other | penalty | effect
  deriving DecidableEq

/-- 类型化枚举可见于行为事项，也可见于被规定的主体/职务。
后者明确保留实际行为语句，不把主体词表塞进事项解码。 -/
inductive EnumerationFocus where
  | statement
  | subject (statement : String)
  deriving DecidableEq

/-- 专题作者只声明所解释的主体、前提、原文语句及类型化解码。
正反语句改写为可审查的例子，不直接操作 Norm。 -/
structure EnumerationProjection (model : LegalModel (List α)) where
  relation : EnumerationRelation
  /-- 单一记录默认沿用该关系；只有多记录组成才需明确登记完整关系列表。 -/
  paragraphRelations : List EnumerationRelation := [relation]
  actor : String := ""
  focus : EnumerationFocus := .statement
  prerequisites : List String := []
  exceptions : List String := []
  /-- 本专题已核实的法律地域范围及时间／程序状态限定。无声明时不接受
  抽取中出现的额外结构字段；声明时精确核验，不将地域词猜作权力范围。 -/
  territorialScope : Option String := none
  proceduralTiming : Option String := none
  /-- 已核实数量、单位或期间比较的原文表达。实际数值/比较含义仍由
  类型化模型和解码给出，不从此字符串单独推出法律计算。 -/
  quantityConstraint : Option String := none
  decode : String → Option (List α)
  variants : List ((String → String) × Option Bool) := []
  wrongActors : List String := []
  wrongStatements : List String := []
  /-- 只用于列举的统领句：明确声明主体后面表示各项共同法律行为类别的原文字样。
  实际抽取若仅记录子项，核验还须逐项确认其主体与行为类别，不能由此
  核验任何子项的事项或条件。含额外条件的统领句不用此入口。 -/
  introductionSuffix : Option String := none
  /-- 固定原文中的印刷换行在抽取记录中被连接时，显式选择这一格式表示。
  不删除空格、标点或文字；模型仍保存固定原文的完整换行。 -/
  joinPrintedLines : Bool := false
  /-- 已核印刷标点在两个抽取记录之间未保留时，明确登记原文分隔符。
  核验器只允许标点，不得借此补入任何实质文字。 -/
  recordSeparators : List String := []
  /-- 检验从期望模型删除实际已解码项时是否产生分歧；适用于完全覆盖投影。 -/
  auditModelOmissions : Bool := false
  /-- AI: Exact quotation and independently extracted structure are checked, but no
  typed field is certified unless independent value evidence exists. -/
  sourceStructureOnly : Bool := false

/-- AI: Assemble a structural comparison with no author-supplied value decoder. -/
def EnumerationProjection.sourceComposition (model : LegalModel (List α))
    (subject : String) : EnumerationProjection model :=
  { relation := .composition, actor := subject, prerequisites := [],
    decode := fun _ => none, sourceStructureOnly := true }

-- 单记录默认值和旧显式写法定义等价；多记录不得折叠为单记录。
example (model : LegalModel (List α)) (decode : String → Option (List α)) :
    ({ relation := .procedure, paragraphRelations := [.procedure], prerequisites := [], decode := decode } :
      EnumerationProjection model) =
      { relation := .procedure, prerequisites := [], decode := decode } := rfl

example (model : LegalModel (List α)) (decode : String → Option (List α)) :
    ({ relation := .penalty, prerequisites := [], decode := decode } :
      EnumerationProjection model) =
      { relation := .penalty, decode := decode } := rfl

example (model : LegalModel (List α)) (decode : String → Option (List α)) :
    ({ relation := .procedure, paragraphRelations := [.procedure,.duty],
       prerequisites := [], decode := decode } : EnumerationProjection model).paragraphRelations =
      [.procedure,.duty] := rfl

/-- 正文版别见证使用已核对的条号标题（包含原文分隔空格）。 -/
structure HistoricalQuotation where
  source : SourceText
  heading : String

/-- 独立历史正文的核验请求来自实际法律模型的原文；不创建旧版 Norm。
可直接从版本化模型各规则及其辅助法源派生，不重复填写引文或条号。 -/
structure HistoricalQuotationProjection where
  sources : List SourceText

def HistoricalQuotationProjection.ofModels (rules : List (LegalModel α)) : HistoricalQuotationProjection :=
  ⟨(rules.flatMap (fun model => model.reading.source :: model.supporting)).eraseDups⟩

def HistoricalQuotationProjection.witnessAt (projection : HistoricalQuotationProjection) (index : Nat)
    (heading : String) (valid : index < projection.sources.length := by decide) : HistoricalQuotation :=
  ⟨projection.sources[index], heading⟩

/-- 安全读取已登记的历史引句；未知索引显式返回 none，
不要求调用方对大型模型的列表长度另做递归归约证明。 -/
def HistoricalQuotationProjection.witnessAt? (projection : HistoricalQuotationProjection)
    (index : Nat) (heading : String) : Option HistoricalQuotation := do
  return ⟨← projection.sources[index]?, heading⟩

end LegalModel
end CnLaw
