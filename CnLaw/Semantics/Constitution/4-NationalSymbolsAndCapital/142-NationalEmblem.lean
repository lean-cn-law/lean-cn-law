import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw CnLaw.Syntax CnLaw.Objects

/-! The emblem's overt topic and its two explicitly located components. -/
formalized_article article142
  retained_from .enacted1982
  source 137 retained_from .enacted1982 through .amended2004
  source 142 retained_from .amended2018
  where
  | S nationalEmblem source "1"
    | NOUN .dislocated as emblemTopic
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country
      | NOUN "国徽" export_term emblemTerm =>
          model emblem : ObjectId := ⟨"cn.national-symbol.emblem"⟩
    | PUNCT "，"
    | S as center
      | NOUN "中间" .nsubj => model centralPart : ObjectId := ⟨"cn.national-symbol.emblem.center"⟩
      | AUX "是" .cop
      | NOUN
        | NOUN .adjunction .nmod as illuminated
          | S
            | NOUN "五星" .nsubj => model stars : ObjectId := ⟨"cn.national-symbol.emblem.five-stars"⟩
            | VERB "照耀" => model illuminate : ObjectId := ⟨"cn.action.illuminate"⟩
          | ADP "下" .case => model illuminationContext : PredicativeNominalContent := .underEventContext
          | PART "的" .case
        | PROPN "天安门" => model gate : ObjectId := ⟨"cn.landmark.tiananmen"⟩
    | PUNCT "，"
    | S .conj as perimeter
      | NOUN "周围" .nsubj => model outerPart : ObjectId := ⟨"cn.national-symbol.emblem.perimeter"⟩
      | AUX "是" .cop
      | NOUN as peripheralItems
        | NOUN "谷穗" => model grain : ObjectId := ⟨"cn.national-symbol.emblem.grain-ears"⟩
        | CCONJ "和"
        | NOUN "齿轮" .conj => model gear : ObjectId := ⟨"cn.national-symbol.emblem.cogwheel"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NationalSymbolsAndCapital

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«141-NationalFlagAndAnthem»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«142-NationalEmblem»
import CnLaw.Semantics.Constitution.«4-NationalSymbolsAndCapital».«143-Capital»

namespace CheckNationalEmblem
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.NationalSymbolsAndCapital
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def db := registryFor [article1,article141,article142,article143]
private def chapterAt (e : Edition) : Option Bool := do
  let registry ← db.toOption
  let modern := e == .amended2018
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
  let [clause,postposition,suffix] ← modifier.cursor.children | none
  let [stars,illuminate] ← clause.children | none
  guard (clause.node.row.grammar.category == .S && stars.node.row.grammar.dependency == some .nsubj &&
    illuminate.actionIdentity.toOption == some ⟨"cn.action.illuminate"⟩ &&
    postposition.spelling == "下" && postposition.node.row.grammar.category == .lex .ADP &&
    postposition.node.row.grammar.dependency == some .case &&
    suffix.spelling == "的" && suffix.node.row.grammar.category == .lex .PART &&
    suffix.node.row.grammar.dependency == some .case &&
    suffix.objectReference.toOption.isNone && suffix.modality.isNone)
  let context ← (query selectedEmblem `nationalEmblem.illuminationContext).toOption
  let scene ← context.cursor.clausalNominalContext.toOption
  guard (context.id == postposition.id && scene.figure.id == center.head.id &&
    scene.attachment.id == modifier.id && scene.marker.id == postposition.id &&
    scene.suffix.id == suffix.id && scene.ground.clause.id == clause.id &&
    scene.ground.predicate.id == illuminate.id && scene.ground.subject.map Cursor.id == some stars.id &&
    scene.ground.object.isNone && context.cursor.modality.isNone &&
    context.cursor.objectReference.toOption.isNone &&
    suffix.clausalNominalContext.toOption.isNone && outer.head.clausalNominalContext.toOption.isNone)
  return true

#guard supportedEditions.all fun edition => chapterAt edition == some true
#guard (checkedSites [article1,article141,article142,article143] article142).any (·.length == 6)
end CheckNationalEmblem
CNLAW-END-TESTS -/
