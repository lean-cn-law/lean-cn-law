import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw CnLaw.Syntax CnLaw.Objects

/-! The legal designations only; the separate national-symbol statutes govern use. -/
formalized_article article141
  retained_from .enacted1982
  source 136 retained_from .enacted1982 through .amended2004
  source 141 retained_from .amended2018
  where
  | S nationalFlag source "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "国旗" export_term flagTerm =>
          model flag : ObjectId := ⟨"cn.national-symbol.flag"⟩
    | AUX "是" .cop
    | PROPN "五星红旗" export_term flagDesignationTerm =>
        model designation : ObjectId := ⟨"cn.symbol.five-star-red-flag"⟩
    | PUNCT "。"

  | S nationalAnthem source "2" retained_from .amended2004
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "国歌" export_term anthemTerm =>
          model anthem : ObjectId := ⟨"cn.national-symbol.anthem"⟩
    | AUX "是" .cop
    | PROPN
      | PUNCT "《"
      | PROPN "义勇军进行曲" export_term anthemDesignationTerm =>
          model designation : ObjectId := ⟨"cn.symbol.march-of-the-volunteers"⟩
      | PUNCT "》"
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalSymbolsAndCapital

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«141-NationalFlagAndAnthem»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«142-NationalEmblem»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«143-Capital»

namespace CheckNationalFlagAndAnthem
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def db := registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article141,article142,article143]
private def chapterAt (e : Edition) : Option Bool := do
  let registry ← db.toOption
  let modern := e == .amended2018
  let hasAnthem := modern || e == .amended2004
  let selectedFlag ← (registry.atEdition (article141.key `nationalFlag) e).toOption
  guard (selectedFlag.record.site.source.provision.article == ArticleId.ordinary (if modern then 141 else 136))
  let flagRoot ← (query selectedFlag `nationalFlag).toOption
  let [flag] ← flagRoot.cursor.copularPredications.toOption | none
  let flagSubject ← flag.subject
  let flagHead ← flagSubject.nominalHead.toOption
  guard (flagHead.objectId.toOption == some ⟨"cn.national-symbol.flag"⟩ &&
    flag.head.objectId.toOption == some ⟨"cn.symbol.five-star-red-flag"⟩ && flag.copula.modality.isNone)
  let country ← (query selectedFlag `nationalFlag.country).toOption
  guard (country.cursor.objectId.toOption == some ⟨"cn-prc"⟩)
  if hasAnthem then
    let selected ← (registry.atEdition (article141.key `nationalAnthem) e).toOption
    guard (selected.record.site.source.provision.article == ArticleId.ordinary (if modern then 141 else 136) &&
      selected.record.site.source.provision.paragraph == "2")
    let root ← (query selected `nationalAnthem).toOption
    let [anthem] ← root.cursor.copularPredications.toOption | none
    let subject ← anthem.subject
    let head ← subject.nominalHead.toOption
    guard (head.objectId.toOption == some ⟨"cn.national-symbol.anthem"⟩ &&
      anthem.head.objectId.toOption == some ⟨"cn.symbol.march-of-the-volunteers"⟩ && anthem.copula.modality.isNone)
  else
    guard ((registry.atEdition (article141.key `nationalAnthem) e).toOption.isNone)
  return true

#guard supportedEditions.all fun edition => chapterAt edition == some true
#guard (checkedSites [article1,article141,article142,article143] article141).any (·.length == 8)
end CheckNationalFlagAndAnthem
CNLAW-END-TESTS -/
