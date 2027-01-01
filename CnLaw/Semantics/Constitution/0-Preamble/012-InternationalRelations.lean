import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph12
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph12.sentence1 source "12[1]" retained_from .enacted1982 through .amended2004
    | NOUN "中国革命和建设的成就" .nsubj => model nationalAchievements : ObjectId := ⟨"cn.preamble.revolutionConstructionAchievements"⟩
    | AUX "是" .cop
    | ADP .adjunction .obl
      | ADP "同"
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "世界人民" => model worldPeople : ObjectId := ⟨"cn.preamble.worldPeople"⟩
          | PART "的" .case
        | NOUN "支持" => model worldSupport : ObjectId := ⟨"cn.preamble.supportFromWorldPeople"⟩
    | ADJ "分不开" => model inseparable : ObjectId := ⟨"cn.preamble.inseparableFromWorldSupport"⟩
    | PART "的" .discourse
    | PUNCT "。"

  | S paragraph12.sentence1 source "12[1]" retained_from .amended2018
    | NOUN "中国革命、建设、改革的成就" .nsubj => model nationalAchievements : ObjectId := ⟨"cn.preamble.revolutionConstructionReformAchievements"⟩
    | AUX "是" .cop
    | ADP .adjunction .obl
      | ADP "同"
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "世界人民" => model worldPeople : ObjectId := ⟨"cn.preamble.worldPeople"⟩
          | PART "的" .case
        | NOUN "支持" => model worldSupport : ObjectId := ⟨"cn.preamble.supportFromWorldPeople"⟩
    | ADJ "分不开" => model inseparable : ObjectId := ⟨"cn.preamble.inseparableFromWorldSupport"⟩
    | PART "的" .discourse
    | PUNCT "。"

  | S paragraph12.sentence2 source "12[2]"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | PROPN "中国" => use_term preamble.paragraph5.sentence1.prcTerm as china
        | PART "的" .case
      | NOUN "前途" => model chinaFuture : ObjectId := ⟨"cn.preamble.chinaFuture"⟩
    | AUX "是" .cop
    | ADP .adjunction .obl
      | ADP "同"
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "世界" export_term worldTerm => model world : ObjectId := ⟨"cn.geography.world"⟩
          | PART "的" .case
        | NOUN "前途" => model worldFuture : ObjectId := ⟨"cn.preamble.worldFuture"⟩
    | VERB
      | ADV "紧密地" .advmod => model closeAssociation : LexicalPredicateModifier := .closeAssociation
      | VERB "联系" => model connectFutures : ObjectId := ⟨"cn.preamble.connectChinaWorldFutures"⟩
      | NOUN "在一起" .obl => model togetherOrientation : CnLaw.Syntax.RelationClaims.Orientation := .symmetric
      | PART "的" .discourse
    | PUNCT "。"

  | S paragraph12.sentence3 source "12[3]" retained_from .enacted1982 through .amended2004
    | PROPN "中国" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as state
    | VERB
      | VERB
        | VERB "坚持" => model maintainIndependentForeignPolicy : ObjectId := ⟨"cn.preamble.maintainIndependentForeignPolicy"⟩
        | NOUN "独立自主的对外政策" .obj => model independentForeignPolicy : ObjectId := ⟨"cn.preamble.independentForeignPolicy"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainFivePrinciples : ObjectId := ⟨"cn.preamble.maintainFivePrinciples"⟩
        | NOUN "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则" .obj => model peacefulCoexistence : ObjectId := ⟨"cn.preamble.fivePrinciplesPeacefulCoexistence"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "发展" => model developForeignRelationsExchange : ObjectId := ⟨"cn.preamble.developForeignRelationsExchange"⟩
        | NOUN "同各国的外交关系和经济、文化的交流" .obj => model foreignExchange : ObjectId := ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩
      | PUNCT "；"
      | VERB .conj
        | VERB "坚持" => model continueOpposition : ObjectId := ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩
        | VERB "反对" .xcomp => model opposeImperialismHegemonyColonialism : ObjectId := ⟨"cn.preamble.opposeImperialismHegemonyColonialism"⟩
        | NOUN "帝国主义、霸权主义、殖民主义" .obj => model opposedIdeologies : ObjectId := ⟨"cn.preamble.imperialismHegemonyColonialism"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "加强" => model strengthenInternationalSolidarity : ObjectId := ⟨"cn.preamble.strengthenInternationalSolidarity"⟩
        | NOUN "同世界各国人民的团结" .obj => model internationalSolidarity : ObjectId := ⟨"cn.preamble.internationalSolidarity"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "支持" => model supportSelfDeterminationStruggle : ObjectId := ⟨"cn.preamble.supportSelfDeterminationStruggle"⟩
        | NOUN "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争" .obj => model supportedStruggle : ObjectId := ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩
      | PUNCT "，"
      | VERB .conj
        | NOUN "为维护世界和平和促进人类进步事业" .obl => model peaceProgressGoals : ObjectId := ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩
        | CCONJ "而" => model purposeLink : Clause.Linking := .purpose
        | VERB "努力" => model striveForGoals : ObjectId := ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩
    | PUNCT "。"

  | S paragraph12.sentence3 source "12[3]" retained_from .amended2018
    | PROPN "中国" .nsubj => use_term preamble.paragraph5.sentence1.prcTerm as state
    | VERB
      | VERB
        | VERB "坚持" => model maintainIndependentForeignPolicy : ObjectId := ⟨"cn.preamble.maintainIndependentForeignPolicy"⟩
        | NOUN "独立自主的对外政策" .obj => model independentForeignPolicy : ObjectId := ⟨"cn.preamble.independentForeignPolicy"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainFivePrinciples : ObjectId := ⟨"cn.preamble.maintainFivePrinciples"⟩
        | NOUN "互相尊重主权和领土完整、互不侵犯、互不干涉内政、平等互利、和平共处的五项原则" .obj => model peacefulCoexistence : ObjectId := ⟨"cn.preamble.fivePrinciplesPeacefulCoexistence"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainPeacefulDevelopmentRoad : ObjectId := ⟨"cn.preamble.maintainPeacefulDevelopmentRoad"⟩
        | NOUN "和平发展道路" .obj => model peacefulDevelopmentRoad : ObjectId := ⟨"cn.preamble.peacefulDevelopmentRoad"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "坚持" => model maintainMutualBenefitOpening : ObjectId := ⟨"cn.preamble.maintainMutualBenefitOpening"⟩
        | NOUN "互利共赢开放战略" .obj => model mutualBenefitOpening : ObjectId := ⟨"cn.preamble.mutualBenefitOpening"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "发展" => model developForeignRelationsExchange : ObjectId := ⟨"cn.preamble.developForeignRelationsExchange"⟩
        | NOUN "同各国的外交关系和经济、文化交流" .obj => model foreignExchange : ObjectId := ⟨"cn.preamble.foreignRelationsCulturalEconomicExchange"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "推动" => model promoteSharedFutureCommunity : ObjectId := ⟨"cn.preamble.promoteSharedFutureCommunity"⟩
        | NOUN "构建人类命运共同体" .obj => model humanCommunity : ObjectId := ⟨"cn.preamble.buildingSharedFutureCommunity"⟩
      | PUNCT "；"
      | VERB .conj
        | VERB "坚持" => model continueOpposition : ObjectId := ⟨"cn.preamble.maintainOppositionToImperialismHegemonyColonialism"⟩
        | VERB "反对" .xcomp => model opposeImperialismHegemonyColonialism : ObjectId := ⟨"cn.preamble.opposeImperialismHegemonyColonialism"⟩
        | NOUN "帝国主义、霸权主义、殖民主义" .obj => model opposedIdeologies : ObjectId := ⟨"cn.preamble.imperialismHegemonyColonialism"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "加强" => model strengthenInternationalSolidarity : ObjectId := ⟨"cn.preamble.strengthenInternationalSolidarity"⟩
        | NOUN "同世界各国人民的团结" .obj => model internationalSolidarity : ObjectId := ⟨"cn.preamble.internationalSolidarity"⟩
      | PUNCT "，"
      | VERB .conj
        | VERB "支持" => model supportSelfDeterminationStruggle : ObjectId := ⟨"cn.preamble.supportSelfDeterminationStruggle"⟩
        | NOUN "被压迫民族和发展中国家争取和维护民族独立、发展民族经济的正义斗争" .obj => model supportedStruggle : ObjectId := ⟨"cn.preamble.selfDeterminationEconomicDevelopmentStruggle"⟩
      | PUNCT "，"
      | VERB .conj
        | NOUN "为维护世界和平和促进人类进步事业" .obl => model peaceProgressGoals : ObjectId := ⟨"cn.preamble.worldPeaceHumanProgressGoals"⟩
        | CCONJ "而" => model purposeLink : Clause.Linking := .purpose
        | VERB "努力" => model striveForGoals : ObjectId := ⟨"cn.preamble.striveForWorldPeaceHumanProgress"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph12

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.«0-Preamble».«012-InternationalRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph12.preamble (.ordinary 0) 12
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

-- The same source geometry keeps the actual oblique with either adjective
-- or verbal complement. It is not an object or a nominal class edge.
#guard (show Option Bool from do
  let article := Preamble.Paragraph12.preamble
  let db ← (registryFor [Preamble.Paragraph05.preamble,article]).toOption
  for e in supportedEditions do
    for name in [`paragraph12.sentence1,`paragraph12.sentence2] do
      let selected ← (db.atEdition (article.key name) e).toOption
      let root ← Cursor.at? selected (selected.record.tree.index.nodes.size - 1)
      let [content] ← root.copularContents.toOption | none
      let layout := content.layout
      let subject ← layout.subject
      let [oblique] := layout.modifiers.filter (·.node.row.grammar.dependency == some .obl) | none
      let (head,target) ← oblique.adposition .obl
      guard (layout.copula.spelling == "是" && layout.copula.modality.isNone &&
        head.spelling == "同" && target.id != subject.id && root.copularPredications.toOption.isNone)
      if name == `paragraph12.sentence1 then
        guard (layout.kind == .adjectival && layout.complement.spelling == "分不开" &&
          target.spelling == "世界人民的支持")
      else
        guard (layout.kind == .verbal && target.spelling == "世界的前途")
      let predicate ← content.predicateContent.toOption
      guard (predicate.subject.any (·.id == subject.id) && predicate.object.isNone &&
        predicate.obliques.any (·.id == oblique.id) && predicate.modal.isNone)
  return true).getD false
open CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
-- These are distinct source concepts, a descriptive connection and the
-- observed relation in an independent case. No national identity or
-- reciprocal legal duty is inferred from the connection marker.
private def connectedFutures12 (e : Edition) : Option Bool := do
  let article := Preamble.Paragraph12.preamble
  let db ← (registryFor [Preamble.Paragraph05.preamble,article]).toOption
  let s ← (db.atEdition (article.key `paragraph12.sentence2) e).toOption
  let root ← (query s `paragraph12.sentence2).toOption
  let [copular] ← root.cursor.copularContents.toOption | none
  let frame ← copular.predicateContent.toOption
  let actual ← frame.orientedRelation.toOption
  let first ← (query s `paragraph12.sentence2.chinaFuture).toOption
  let second ← (query s `paragraph12.sentence2.worldFuture).toOption
  let predicate ← (query s `paragraph12.sentence2.connectFutures).toOption
  let marker ← (query s `paragraph12.sentence2.togetherOrientation).toOption
  let secondHead ← actual.complement.nominalHead.toOption
  guard (actual.subjectSource.id == first.id && secondHead.id == second.id &&
    actual.subject != actual.reference && actual.predicate.id == predicate.id &&
    marker.id == actual.marker.id && marker.cursor.spelling == "在一起" &&
    marker.cursor.objectReference.toOption.isNone && marker.cursor.modality.isNone &&
    actual.orientation == .symmetric && frame.modal.isNone && frame.object.isNone)
  let reading : ConceptReading := {
    source := s.record.site.source
    methods := [.literal]
    conclusion := "fixture observed connection"
    scopeNote := "fixture" }
  let record (reverse answer : Bool) (key other : ObjectId) :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    let endpoints := [(⟨"role.subject"⟩,if reverse then other else actual.subject),
      (⟨"role.reference"⟩,if reverse then actual.subject else other)]
    let id : ObjectId := ⟨"fixture.observation"⟩
    ⟨fun role => endpoints.lookup role, ⟨id,[],[⟨id,key,answer,
      ⟨fun time => time == 1⟩,.recorded reading.source⟩]⟩⟩
  let evidence : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
    ⟨1,[⟨actual.relation,[reading],[]⟩],[],fun _ _ => true⟩
  let yes := record false true actual.relation actual.reference
  let no := record false false actual.relation actual.reference
  let reverse := record true true actual.relation actual.reference
  let evaluate := fun rows => actual.assessAt {evidence with records := rows}
  guard (evaluate [] == .undetermined && evaluate [yes] == .established &&
    evaluate [reverse] == .established && evaluate [no] == .negated &&
    evaluate [yes,no,reverse] == .undetermined &&
    evaluate [record true true ⟨"fixture.different-relation"⟩ actual.reference] == .undetermined &&
    evaluate [record true true actual.relation ⟨"fixture.different-reference"⟩] == .undetermined &&
    actual.assessAt {evidence with instant := 2,records := [reverse]} == .undetermined)
  let unrelated ← (db.atEdition (article.key `paragraph12.sentence1) e).toOption
  let otherRoot ← (query unrelated `paragraph12.sentence1).toOption
  let [other] ← otherRoot.cursor.copularContents.toOption | none
  let otherFrame ← other.predicateContent.toOption
  return otherFrame.orientedRelation.toOption.isNone
#guard supportedEditions.all fun e => connectedFutures12 e == some true
-- The modifiers identify two distinct sources of a future, not a second
-- national identity, a legal relationship or membership in a world state.
#guard (show Option Bool from do
  let a := Preamble.Paragraph12.preamble
  let first := Preamble.Paragraph05.preamble
  let db ← (registryFor [first,a]).toOption
  let absent ← (registryFor [a]).toOption
  for e in supportedEditions do
    let s ← (db.atEdition (a.key `paragraph12.sentence2) e).toOption
    let china ← (query s `paragraph12.sentence2.china).toOption
    let world ← (query s `paragraph12.sentence2.world).toOption
    let cite ← (china.cursor.resolve `preamble.paragraph5.sentence1.prcTerm).toOption
    let term ← (s.term `paragraph12.sentence2.worldTerm).toOption
    guard (cite.targetKey == first.key `paragraph5.sentence1 &&
      cite.target.ref == s.ref && china.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
      china.cursor.spelling == "中国" && world.cursor.spelling == "世界" &&
      world.id == term.origin.id && world.cursor.objectId.toOption == some ⟨"cn.geography.world"⟩ &&
      china.cursor.modality.isNone && world.cursor.modality.isNone)
    let wrong ← (absent.atEdition (a.key `paragraph12.sentence2) e).toOption
    let unbound ← (query wrong `paragraph12.sentence2.china).toOption
    let .error .missingEvidence := unbound.cursor.objectReference | none
  return true) == some true
CNLAW-END-TESTS -/
