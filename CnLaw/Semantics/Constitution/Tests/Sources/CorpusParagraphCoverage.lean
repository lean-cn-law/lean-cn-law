-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

namespace CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
open CnLaw CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

/-- Independently verify exactly one printed paragraph of any document in every
supported edition. The registered whole-document audit additionally rejects
missing or duplicated physical shards across all author files. -/
def checks (article : Article Edition Label Bindings) (document : ArticleId) (paragraph : Nat) : Bool := Id.run do
  let some allSites := checkedSites [article] article | return false
  let some groups := archive.rows document | return false
  return supportedEditions.all fun e => (show Option Bool from do
    let (ref,_,_) ← archive.metadata e
    let expected := ((groups.filter (fun w => w.1.contains e)).flatMap (·.2)).filter
      (fun row => row.paragraph == paragraph)
    let sites := allSites.filter fun site =>
      site.source.provision.law == .registered ref.instrument && site.source.provision.edition == ref.key
    guard (!expected.isEmpty && sites.length == expected.length)
    return expected.all fun row => (sites.filter fun site =>
      site.position.article == document && site.position.path == [row.paragraph,row.sentence] &&
      site.source.quotation == row.quotation).length == 1) == some true

end CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
