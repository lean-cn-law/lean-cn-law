import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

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

namespace CheckNationalSymbols
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def db := registryFor [article1,article141,article142,article143]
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
  let selectedEmblem ← (registry.atEdition (article142.key `nationalEmblem) e).toOption
  guard (selectedEmblem.record.site.source.provision.article == ArticleId.ordinary (if modern then 142 else 137))
  let topic ← (query selectedEmblem `nationalEmblem.emblemTopic).toOption
  let topicHead ← topic.cursor.nominalHead.toOption
  guard (topicHead.objectId.toOption == some ⟨"cn.national-symbol.emblem"⟩ && topic.cursor.node.row.grammar.dependency == some .dislocated)
  let central ← (query selectedEmblem `nationalEmblem.center).toOption
  let perimeter ← (query selectedEmblem `nationalEmblem.perimeter).toOption
  let [center] ← central.cursor.copularPredications.toOption | none
  let [outer] ← perimeter.cursor.copularPredications.toOption | none
  let centralSubject ← center.subject
  let outerSubject ← outer.subject
  guard (centralSubject.objectId.toOption == some ⟨"cn.national-symbol.emblem.center"⟩ &&
    outerSubject.objectId.toOption == some ⟨"cn.national-symbol.emblem.perimeter"⟩ &&
    center.head.objectId.toOption == some ⟨"cn.landmark.tiananmen"⟩ &&
    center.copula.modality.isNone && outer.copula.modality.isNone)
  let peripheralGroup ← outer.nominal.projectedGroup
  guard (peripheralGroup.members.mapM (fun node => node.objectId.toOption) == some [⟨"cn.national-symbol.emblem.grain-ears"⟩,⟨"cn.national-symbol.emblem.cogwheel"⟩])
  let modifier ← (query selectedEmblem `nationalEmblem.illuminated).toOption
  let enclosing ← modifier.cursor.parent?
  guard (enclosing.id == center.nominal.id && modifier.cursor.node.row.grammar.dependency == some .nmod)
  let selectedCapital ← (registry.atEdition (article143.key `capital) e).toOption
  guard (selectedCapital.record.site.source.provision.article == ArticleId.ordinary (if modern then 143 else 138))
  let root ← (query selectedCapital `capital).toOption
  let [capital] ← root.cursor.copularPredications.toOption | none
  let subject ← capital.subject
  let head ← subject.nominalHead.toOption
  guard (head.objectId.toOption == some ⟨"cn.prc.capital"⟩ && capital.head.objectId.toOption == some ⟨"cn.city.beijing"⟩ && capital.copula.modality.isNone)
  return true

#guard supportedEditions.all fun edition => chapterAt edition == some true
#guard (checkedSites [article1,article141,article142,article143] article141).any (·.length == 8)
#guard (checkedSites [article1,article141,article142,article143] article142).any (·.length == 6)
#guard (checkedSites [article1,article141,article142,article143] article143).any (·.length == 6)
end CheckNationalSymbols
CNLAW-END-TESTS -/
