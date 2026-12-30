import CnLawTools.StaticBatch
import CnLaw.Semantics.Constitution.History

/-! Trusted domain adapter. The caller generates only the owner catalog, not syntax or meaning. -/
namespace CnLawTools.Constitution
open Lean CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact
open CnLaw.Semantics.Constitution

def basicImports : Array Import := #[
  {module := `Init}, {module := `Init, isMeta := true},
  {module := `CnLaw.Kernel.Syntax.Article},
  {module := `CnLaw.Semantics.Constitution.EditionRegistry}]

def input (file : String) (ns name : Name) (opened : List Name)
    (compiled : Option (String × ArticleData) := none) : Batch.Input :=
  ⟨⟨file,ns,name,basicImports,opened⟩,compiled⟩

abbrev Source := Article CnLaw.Semantics.Constitution.Edition Label Bindings

def pack (articles : List Source) : Except String Packet :=
  Packet.fromArticles articlePreparedWindows.family.instrument articleOrdinals
    articlePreparedWindows.referenceFor? articles

/-- Unique sentence keys are checked by registryFor. Also reject two owners
of the same printed article in an active edition, independently of module names.
A retained provision may change number. Disjoint ownership windows are legal. -/
def audit (articles : List Source) : Except String Unit := do
  let .ok db := History.registryFor articles | throw "history registry rejected"
  for e in History.supportedEditions do
    let some i := articleOrdinals.ordinal? e | throw "missing edition"
    let mut seen : Std.HashMap Nat (List CnLaw.ArticleId) := {}
    for a in articles do
      unless a.instrument == articlePreparedWindows.family.instrument do throw "wrong instrument"
      if !a.scope.contains i then continue
      let some s := a.sentences.find? (fun s => s.scope.contains i) | throw "no active source"
      let [(_, number)] := s.numbers.filter (fun w => w.1.contains i)
        | throw "unresolved printed article number"
      let bucket := seen.getD number.base []
      if bucket.contains number then throw s!"duplicate printed owner {repr number}"
      seen := seen.insert number.base (number :: bucket)
  for a in articles do
    if let .error err := a.auditHistory db then throw s!"{a.name}: {repr err}"

def policy (items : Array Batch.Input) : Batch.Policy where
  ordinals := ``CnLaw.Semantics.Constitution.articleOrdinals
  editionType := ``CnLaw.Semantics.Constitution.Edition
  imports := basicImports
  inputs := items
  pack data := pack (data.map (·.toArticle articleOrdinals))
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
