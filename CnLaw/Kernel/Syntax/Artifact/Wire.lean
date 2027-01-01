import Std.Data.HashSet.Basic
import CnLaw.Kernel.Syntax.Tree.Data
import CnLaw.Kernel.Syntax.Source.Program

namespace CnLaw.Syntax.Static.Artifact

open CnLaw.Syntax.Static

deriving instance DecidableEq for TimedRow
deriving instance DecidableEq for Sentence

/-! Compact literal constructors for compiler reflection. These are plain
reducible constructors of the existing typed records, not decoders or
semantic operations. Keep the calls in native code so every article need
not compile the same default-field initialization instructions. -/

/-- The exact identity-only binding already produced by the source reader.
Share construction of its two present and two absent fields; this does
not resolve a declaration, cast a category, or infer missing identity. -/
@[noinline] def literalIdentityBinding (declaration : Lean.Name)
    (identity : CnLaw.Objects.ObjectId) : SourcePayloadBinding :=
  ⟨some declaration, some identity, none, none⟩

def literalAttachment : Attachment := {}

@[noinline] def literalLabel (category : PhraseStructure.Cat)
    (dependency : Option UD.DepRel) (adjunction : Bool)
    (distribution : AdjunctDistribution) : Label :=
  { category, dependency, adjunction, distribution, details := literalAttachment }

@[noinline] def literalRow {G V : Type} (shape : Shape) (grammar : G)
    (names : List Lean.Name) (value : Option V) : Row G V :=
  { shape, grammar, names, value }

@[noinline] def literalTimed {G V : Type} (row : Row G V) : TimedRow G V :=
  { row }

@[noinline] def literalTimedRow {G V : Type} (shape : Shape) (grammar : G)
    (names : List Lean.Name) (value : Option V) : TimedRow G V :=
  { row := literalRow shape grammar names value }

@[noinline] def literalBareTimedRow {G V : Type} (shape : Shape) (grammar : G) : TimedRow G V :=
  { row := literalRow shape grammar [] none }

/-- Share native initialization of consecutive typed list cells. This is
ordinary List.cons, with no decoding or interpretation of the element. -/
@[noinline] def literalList4 {α : Type} (a b c d : α) (tail : List α) : List α :=
  a :: b :: c :: d :: tail

/-- Serialize only actual immutable source data; the shared registered
ordinal domain and its runtime indexes are reconstructed once. -/
structure ArticleData where
  instrument : String
  name : Lean.Name
  scope : Interval
  sentences : List (Sentence Label Bindings)
  symbols : Lean.Name
  deriving DecidableEq

structure Packet where
  schema : Nat
  instrument : String
  editions : List CnLaw.Edition.Reference
  articles : List ArticleData
  deriving DecidableEq

/-- Version 4 keeps exact structural endpoint names on their actual
occurrences, in addition to version 3's typed constructor origins.
Earlier packets cannot establish this distinction and are rejected. -/
-- Version 5 carries the typed reading-declaration family in one source link.
-- Version 6 preserves explicit omitted-argument and deadline source links.
-- Version 7 preserves documentary deadline alternatives and their common period policy.
def schemaVersion : Nat := 7

def ArticleData.ofArticle (a : Article E Label Bindings) : ArticleData :=
  ⟨a.instrument,a.name,a.scope,a.sentences,a.symbols⟩

def ArticleData.toArticle (a : ArticleData) (domain : CnLaw.Edition.EditionOrdinals E) :
    Article E Label Bindings :=
  { instrument := a.instrument, name := a.name, domain,
    scope := a.scope, sentences := a.sentences, symbols := a.symbols }

theorem articleData_roundtrip (a : Article E Label Bindings) :
    (ArticleData.ofArticle a).toArticle a.domain = a := by cases a; rfl

/-- The checked domain contains no per-article or historical tree data.
Only the actual registered order and reference mapping can prepare it. -/
structure PacketDomain where
  private mk ::
  instrument : String
  editions : List CnLaw.Edition.Reference

def PacketDomain.prepare (instrument : String) (domain : CnLaw.Edition.EditionOrdinals E)
    (reference : E → Option CnLaw.Edition.Reference) : Except String PacketDomain := do
  let some refs := domain.editions.mapM reference | throw "edition registry incomplete"
  let mut seen : Std.HashSet CnLaw.Edition.Reference := {}
  for ref in refs do
    if ref.instrument != instrument || seen.contains ref then
      throw "edition registry instrument or uniqueness mismatch"
    seen := seen.insert ref
  if refs.isEmpty then throw "edition registry instrument or uniqueness mismatch"
  return ⟨instrument,refs⟩

/-- Both the typed compiler and the independent formal exporter pack the
same data. Neither computes an intermediate family of edition trees. -/
def PacketDomain.pack (d : PacketDomain) (data : List ArticleData) : Except String Packet := do
  unless !data.isEmpty && data.all (·.instrument == d.instrument) do
    throw "article instrument or edition domain mismatch"
  return ⟨schemaVersion,d.instrument,d.editions,data⟩

/-- Pack one registered instrument's immutable data. The reference mapping is
supplied by its existing edition registry, not synthesized from names. -/
def Packet.fromArticles (instrument : String) (domain : CnLaw.Edition.EditionOrdinals E)
    (reference : E → Option CnLaw.Edition.Reference) (articles : List (Article E Label Bindings)) :
    Except String Packet := do
  let sameDomain (a : Article E Label Bindings) := (letI := domain.equal; a.domain.editions == domain.editions)
  let d ← PacketDomain.prepare instrument domain reference
  unless articles.all sameDomain do throw "article instrument or edition domain mismatch"
  d.pack (articles.map ArticleData.ofArticle)

/-- Recover typed source data for the existing registry. This is not legal
authority: the caller must independently authenticate source and edition data. -/
def Packet.toArticles (packet : Packet) (instrument : String) (domain : CnLaw.Edition.EditionOrdinals E)
    (reference : E → Option CnLaw.Edition.Reference) : Except String (List (Article E Label Bindings)) := do
  let d ← PacketDomain.prepare instrument domain reference
  unless packet.schema == schemaVersion && packet.instrument == instrument && packet.editions == d.editions &&
      !packet.articles.isEmpty && packet.articles.all (·.instrument == instrument) do
    throw "artifact instrument or edition registry mismatch"
  return packet.articles.map (·.toArticle domain)

end CnLaw.Syntax.Static.Artifact
