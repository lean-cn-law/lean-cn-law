import CnLaw.Kernel.Temporal.Edition.Core

/-! 法源身份、版本定位与原文。只记录来源，不承载模型或法律解释判断。 -/
namespace CnLaw.LawSource

/-- 已登记法律标识与作者自定义待登记键分开。自定义键即使等于正式编号也不自动确认。
正式法名用于候选提示，不证明版别对应。 -/
inductive LawIdentity where
  | registered (id : String)
  | pending (customKey officialTitle : String)
  deriving DecidableEq, BEq, Repr

/-- 精确的版本及条款位置。版别日的语义由来源元数据确定。 -/
structure Provision where
  law : LawIdentity
  edition : String
  article : ArticleId
  paragraph : String
  deriving DecidableEq, Repr

/-- AI: Candidate and review keys use the registered law, edition and exact position.
A pending law never receives a registered key, even if it uses the same spelling. -/
def Provision.registeredKey? (p : Provision) : Option String := do
  let .registered law := p.law | none
  return s!"{law}:{p.edition}:{p.article.key}:{p.paragraph}"

/-- AI: A caller with a registered source need not copy its serialized key. -/
def Provision.registeredKey (p : Provision) (registered : p.registeredKey?.isSome = true := by decide) :
    String :=
  p.registeredKey?.get registered

/-- AI: Cite either numbering state without upgrading a pending local key.
This is a display/reference locator; identity checks still compare the typed provision. -/
def Provision.referenceKey (p : Provision) : String :=
  p.registeredKey?.getD (s!"{repr p.law}:{p.edition}:{p.article.key}:{p.paragraph}")

/-- A position inside one printed article. An empty position refers to the
article, a paragraph can be cited on its own, and descendants of a sentence
retain the sentence ordinal as part of their address. -/
inductive ArticlePosition where
  | article
  | paragraph (label : String)
  | sentence (paragraph : String) (ordinal : Nat) (nodes : List Nat := [])
  deriving BEq, DecidableEq, Repr

def ArticlePosition.key : ArticlePosition → String
  | .article => ""
  | .paragraph label => label
  | .sentence label ordinal nodes =>
    s!"{label}[{ordinal}]" ++ String.join (nodes.map fun node => s!".{node}")

private def positiveOrdinal? (raw : String) : Option Nat := do
  let value ← raw.toNat?
  if value == 0 || toString value != raw then none else some value

/-- Parse an address declared in the formal tree. This uses no corpus, and a
malformed or unqualified address never falls back to another paragraph. -/
def ArticlePosition.parse? (raw : String) : Option ArticlePosition := do
  if raw.isEmpty then return .article
  let validParagraph := fun paragraph : String =>
    !paragraph.isEmpty && !(paragraph.toList.any fun c => c == '.' || c == '[' || c == ']')
  match raw.splitOn "[" with
  | [label] => if validParagraph label then some (.paragraph label) else none
  | [label, tail] =>
    guard (validParagraph label)
    let [ordinal, children] := tail.splitOn "]" | none
    let line ← positiveOrdinal? ordinal
    let "" :: fragments := children.splitOn "." | none
    let nodes ← fragments.mapM positiveOrdinal?
    return .sentence label line nodes
  | _ => none

/-- Refine an address inside the same sentence without duplicating the
article, paragraph or sentence numbers on a child node. -/
def ArticlePosition.child? (parent : ArticlePosition) (ordinal : Nat) : Option ArticlePosition :=
  match parent with
  | .sentence label line nodes =>
    if ordinal == 0 then none else some (.sentence label line (nodes ++ [ordinal]))
  | _ => none

/-- 先于法律模型声明的法源对象。此对象只定位原文，不要求已有抽取 Norm。 -/
structure SourceText where
  provision : Provision
  quotation : String
  deriving DecidableEq

/-- 法源引用明确版别，不从当前日期推定最新版本。 -/
def SourceText.inEdition (edition : CnLaw.Edition.Reference) (article : ArticleId)
    (paragraph : String) (quotation : String) : SourceText :=
  ⟨⟨.registered edition.instrument, edition.key, article, paragraph⟩, quotation⟩

/-- AI: Sentence addresses derived from archived, complete editions. A source
index binds edition, article, wording, and printed address as data rather than
letting an arbitrary locator invent an address from the query input. -/
structure PrintedSentenceIndex where
  instrument : String
  rows : List (ArticleId × List (String × List (List String × String)))

def PrintedSentenceIndex.find? (index : PrintedSentenceIndex) (edition : Edition.Reference)
    (article : ArticleId) (quotation : String) : Option SourceText := do
  if edition.instrument != index.instrument || edition.key.isEmpty || quotation.isEmpty then none else
    let [(_, sentences)] := index.rows.filter (fun row => row.1 == article) | none
    let locations := sentences.flatMap fun (text, places) =>
      if text == quotation then
        places.filterMap fun (editions, paragraph) =>
          if editions.contains edition.key then some paragraph else none
      else []
    match locations with
    | [paragraph] => if paragraph.isEmpty then none else
        some (SourceText.inEdition edition article paragraph quotation)
    | _ => none

/-- AI: A pending catalog cannot construct a registered law identity. -/
structure PendingEditionCatalog (key : String) (Time : Type := CnLaw.Edition.Day) where
  title : String
  rows : List (CnLaw.Edition.CatalogRow key Time)
  uniqueVersions : (rows.map (·.key)).Nodup
  windows : List (CnLaw.Edition.WindowEvidence (CnLaw.Edition.Key key) Time)

def PendingEditionCatalog.source {key : String} (table : PendingEditionCatalog key Time)
    (version : CnLaw.Edition.Key key) (article : ArticleId) (paragraph quotation : String)
    (_member : table.rows.any (fun row => row.key == version) = true := by decide) : SourceText :=
  ⟨⟨.pending key table.title, version.value, article, paragraph⟩, quotation⟩

/-- 同一法源版别中的另一条、款或项。只复用法律及版别身份，不证明
新的位置、引文或解释正确；由独立法源核验检查这些字段。 -/
def SourceText.atPosition (source : SourceText) (article : ArticleId)
    (paragraph quotation : String) : SourceText :=
  ⟨{ source.provision with article := article, paragraph := paragraph },quotation⟩

example (source : SourceText) (article : ArticleId) (paragraph quote : String) :
    (source.atPosition article paragraph quote).provision.law = source.provision.law ∧
    (source.atPosition article paragraph quote).provision.edition = source.provision.edition := by
  constructor <;> rfl

/-- 从已登记家族及类型化版本取得条款定位；未登记版本不能构造此法源。 -/
def Provision.fromFamily [DecidableEq α] (family : CnLaw.Edition.Family α)
    (version : α) (article : ArticleId) (paragraph : String)
    (registered : (family.reference? version).isSome = true := by decide) : Provision :=
  let edition := (family.reference? version).get registered
  ⟨.registered edition.instrument, edition.key, article, paragraph⟩

/-- 作者直接引用统一的版本登记，无须重写法律编号或版别字符串。 -/
def SourceText.fromFamily [DecidableEq α] (family : CnLaw.Edition.Family α)
    (version : α) (article : ArticleId) (paragraph quotation : String)
    (registered : (family.reference? version).isSome = true := by decide) : SourceText :=
  ⟨Provision.fromFamily family version article paragraph registered, quotation⟩

/-- 从指定法源列表取得已登记版别身份。只证明法源定位；实际模型支持范围使用 LegalModel.supportedEditions。 -/
def SourceText.boundEditions (family : CnLaw.Edition.Family α)
    (sources : List SourceText) : List α :=
  family.registered.filterMap (fun (version, named) =>
    if sources.any (fun s => s.provision.law == .registered named.reference.instrument &&
        s.provision.edition == named.reference.key) then some version else none)

/-- 版本正文中的已固定定位和对应原文。版本键、语料快照及条内路径
是不同信息；生成端核对快照后才可作为已登记的条文沿革证据。 -/
structure PositionedSource where
  position : TextPosition
  source : SourceText

/-- 检查条号和条内位置没有因绑定而改变。空路径表示全文，不是第一款。 -/
def PositionedSource.addressMatches (s : PositionedSource) : Bool :=
  s.source.provision.article == s.position.article &&
  s.source.provision.paragraph == (if s.position.path.isEmpty then "0"
    else String.intercalate "." (s.position.path.map toString))

end CnLaw.LawSource


namespace CnLaw.Edition

/-- 已登记法律家族提供简洁的法源绑定入口。版别必须有正式身份；
条款定位与引文仍须由独立证据核验。 -/
def Family.source [DecidableEq α] (family : Family α)
    (version : α) (article : ArticleId) (paragraph quotation : String)
    (registered : (family.reference? version).isSome = true := by decide) :
    CnLaw.LawSource.SourceText :=
  CnLaw.LawSource.SourceText.fromFamily family version article paragraph quotation registered

end CnLaw.Edition
