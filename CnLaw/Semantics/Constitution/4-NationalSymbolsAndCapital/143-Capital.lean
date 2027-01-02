import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article article143
  retained_from .enacted1982
  source 138 retained_from .enacted1982 through .amended2004
  source 143 retained_from .amended2018
  where
  | S capital source "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "首都" export_term capitalTerm => model role : ObjectId := ⟨"cn.prc.capital"⟩
    | AUX "是" .cop
    | PROPN "北京" export_term beijingTerm => model city : ObjectId := ⟨"cn.city.beijing"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalSymbolsAndCapital

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«141-NationalFlagAndAnthem»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«142-NationalEmblem»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«143-Capital»

namespace CheckCapital
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def db := registryFor [article1,article141,article142,article143]
private def chapterAt (e : Edition) : Option Bool := do
  let registry ← db.toOption
  let modern := e == .amended2018
  let selectedCapital ← (registry.atEdition (article143.key `capital) e).toOption
  guard (selectedCapital.record.site.source.provision.article == ArticleId.ordinary (if modern then 143 else 138))
  let root ← (query selectedCapital `capital).toOption
  let [capital] ← root.cursor.copularPredications.toOption | none
  let subject ← capital.subject
  let head ← subject.nominalHead.toOption
  guard (head.objectId.toOption == some ⟨"cn.prc.capital"⟩ && capital.head.objectId.toOption == some ⟨"cn.city.beijing"⟩ && capital.copula.modality.isNone)
  return true

#guard supportedEditions.all fun edition => chapterAt edition == some true
#guard (checkedSites [article1,article141,article142,article143] article143).any (·.length == 6)

-- Physical article 143 is absent from earlier editions, while the same
-- legal text genuinely occupied article 138. Missing or forged source
-- coordinates do not establish coverage.
#guard supportedEditions.all fun e =>
  let modern := e == .amended2018
  let physical : ArticleId := .ordinary (if modern then 143 else 138)
  Corpus.coversDocument archive [article143] e physical &&
    (Corpus.coversDocument archive [] e (.ordinary 143) == !modern)

#guard Id.run do
  let [sentence] := article143.sentences | return false
  let all := Interval.ofBounds article143.domain (some .enacted1982) none
  let forged := {article143 with sentences := [{sentence with numbers := [(all,.ordinary 143)]}]}
  return !(Corpus.indexed archive forged .enacted1982).isSome &&
    !(Corpus.coversDocument archive [forged] .enacted1982 (.ordinary 143))
end CheckCapital
CNLAW-END-TESTS -/
