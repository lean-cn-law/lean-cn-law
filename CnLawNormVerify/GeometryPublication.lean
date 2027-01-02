import CnLawNormVerify.GeometryRegression
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Kernel.Syntax.Artifact.Codec

namespace CnLawNormVerify.GeometryPublication
open CnLaw CnLaw.Syntax.Static CnLaw.Syntax.Static.Artifact
open CnLawNormVerify.GeometryRegression

structure Report where
  compared : Nat := 0
  unknown : Nat := 0
  structuralPairs : Nat := 0
  violations : List (Edition.Reference × Site × Finding) := []

private abbrev Coordinate := String × List Nat
private abbrev CutPair := String × Nat × String × Nat × String
private def coordinate (s : Site) : Coordinate := (s.position.article.key,s.position.path)

private def sites [DecidableEq E] (archive : Corpus.CorpusData E)
    (articles : List (Article E Label Bindings)) (e : E) : Except Failure (Std.HashMap Coordinate Site) := do
  let mut result : Std.HashMap Coordinate Site := {}
  for article in articles do
    let some rows := Corpus.indexed archive article e | throw .wrongSource
    for site in rows do
      let key := coordinate site
      if result.contains key then throw .conflict
      result := result.insert key site
  return result

/-- Exact source metadata for each edition; prepare and inspect only distinct
local structural cut pairs. The trusted caller authenticates both packets. -/
def compare [DecidableEq E] (archive : Corpus.CorpusData E)
    (reference : E → Option Edition.Reference) (domain : Edition.EditionOrdinals E)
    (instrument : String) (prior current : Packet) : Except String Report := do
  let old ← prior.toArticles instrument domain reference
  let new ← current.toArticles instrument domain reference
  let .ok before := Corpus.registryFor archive reference old | throw "baseline registry"
  let .ok after := Corpus.registryFor archive reference new | throw "candidate registry"
  let mut result : Report := {}
  let mut checked : Std.HashMap CutPair (List Finding) := {}
  for e in archive.editions do
    let some ref := reference e | throw "unregistered edition"
    unless (archive.metadata e).any (fun m => m.1 == ref) do throw "archive edition mismatch"
    let .ok previous := sites archive old e | throw "baseline source coordinates"
    let .ok next := sites archive new e | throw "candidate source coordinates"
    for (position,site) in next.toList do
      let some earlier := previous[position]? |
        result := {result with unknown := result.unknown + 1}
        continue
      unless earlier.matches earlier.identity ref && site.matches site.identity ref &&
          earlier.position.article == site.position.article && earlier.position.path == site.position.path &&
          earlier.source == site.source && earlier.address == site.address do
        result := {result with unknown := result.unknown + 1}
        continue
      let .ok oldCut := before.segmentStart earlier.identity e | throw "baseline structural cut"
      let .ok newCut := after.segmentStart site.identity e | throw "candidate structural cut"
      let key : CutPair := (earlier.identity.key,oldCut,site.identity.key,newCut,site.source.quotation)
      let findings ← match checked[key]? with
        | some priorFindings => pure priorFindings
        | none => do
          let .ok lhs := before.atEdition earlier.identity e | throw "baseline selection"
          let .ok rhs := after.atEdition site.identity e | throw "candidate selection"
          unless lhs.record.site == earlier && rhs.record.site == site do throw "source selection mismatch"
          let some fs := regressions lhs rhs | throw "incomparable selected source"
          pure fs
      if !checked.contains key then
        checked := checked.insert key findings
        result := {result with structuralPairs := result.structuralPairs + 1}
      let violations := findings.map (fun f => (ref,site,f)) ++ result.violations
      result := {result with compared := result.compared + 1, violations := violations}
    for (position,_) in previous.toList do
      if !next.contains position then result := {result with unknown := result.unknown + 1}
  return result

end CnLawNormVerify.GeometryPublication
