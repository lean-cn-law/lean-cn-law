import CnLawTools.StaticBatch
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Generated.Corpus.Constitution

/-! Trusted domain adapter. The caller generates only the owner catalog, not syntax or meaning. -/
namespace CnLawTools.Constitution
open Lean CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact
open CnLaw.Semantics.Constitution

def basicImports : Array Import := #[
  {module := `Init}, {module := `Init, isMeta := true},
  {module := `CnLaw.Kernel.Syntax.Article},
  {module := `CnLaw.Semantics.Constitution.Editions}]

def input (file : String) (ns name : Name) (opened : List Name)
    (compiled : Option (String × ArticleData) := none) : Batch.Input :=
  ⟨⟨file,ns,name,basicImports,opened⟩,compiled⟩

abbrev Source := Article CnLaw.Semantics.Constitution.Edition Label Bindings

def pack (articles : List Source) : Except String Packet :=
  Packet.fromArticles articlePreparedWindows.family.instrument articleOrdinals
    articlePreparedWindows.referenceFor? articles

/-- Same independent-corpus gate for the static and fully compiled paths. -/
def audit (articles : List Source) : Except String Unit :=
  (Corpus.auditRegistered CnLaw.Generated.Corpus.Constitution.archive
    articlePreparedWindows.referenceFor? articles).mapError (fun reason => s!"source audit: {repr reason}")

def policy (items : Array Batch.Input) : Batch.Policy where
  ordinals := ``CnLaw.Semantics.Constitution.articleOrdinals
  editionType := ``CnLaw.Semantics.Constitution.Edition
  imports := basicImports
  inputs := items
  domain := PacketDomain.prepare articlePreparedWindows.family.instrument articleOrdinals
    articlePreparedWindows.referenceFor?
  audit data := audit (data.map (·.toArticle articleOrdinals))

unsafe def start (items : Array Batch.Input) (args : List String) : IO Unit := do
  let (dir,watch) ← match args with
    | [dir] => pure (dir,false)
    | [dir,"--watch"] => pure (dir,true)
    | _ => throw <| IO.userError "expected fresh staging directory [--watch]"
  if (← Lean.searchPathRef.get).isEmpty then Lean.initSearchPath (← Lean.findSysroot)
  let staged := items.map fun item =>
    let file := (System.FilePath.mk dir / "sealed" / item.plan.path).toString
    { item with plan := { item.plan with path := file } }
  Batch.run (policy staged) dir watch

end CnLawTools.Constitution
