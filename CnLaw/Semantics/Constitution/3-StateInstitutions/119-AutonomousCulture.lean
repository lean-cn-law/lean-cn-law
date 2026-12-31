import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article119
  retained_from .enacted1982
  source 119
  where
  | S culturalAutonomy source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place => { syntaxRef := some `agencyArea }
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | VERB model managementKind : NKind := .power
      | ADV "自主地" .advmod => model autonomousDetermination : LexicalPredicateModifier := .autonomousDetermination
      | VERB "管理" => model manage : ObjectId := ⟨"cn.constitution.art119.manage"⟩
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "本地方" => model ownArea : ReferentConstraint := (.sameFromSource `agencyArea)
          | PART "的"
        | NOUN .compound
          | NOUN "教育" => model education : ObjectId := ⟨"cn.constitution.art119.education"⟩
          | PUNCT "、"
          | NOUN "科学" .conj => model science : ObjectId := ⟨"cn.constitution.art119.science"⟩
          | PUNCT "、"
          | NOUN "文化" .conj => model culture : ObjectId := ⟨"cn.constitution.art119.culture"⟩
          | PUNCT "、"
          | NOUN "卫生" .conj => model health : ObjectId := ⟨"cn.constitution.art119.health"⟩
          | PUNCT "、"
          | NOUN "体育" .conj => model sport : ObjectId := ⟨"cn.constitution.art119.sport"⟩
        | NOUN "事业" => model undertaking : ObjectId := ⟨"cn.constitution.art119.undertaking"⟩
    | PUNCT "，"
    | VERB .conj model heritageKind : NKind := .procedure
      | VERB
        | VERB "保护" => model protect : ObjectId := ⟨"cn.constitution.art119.protectHeritage"⟩
        | CCONJ "和"
        | VERB "整理" .conj => model arrange : ObjectId := ⟨"cn.constitution.art119.arrangeHeritage"⟩
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "民族" => use_term ethnicEquality.communityTerm as heritageCommunity
          | PART "的" .case
        | NOUN "文化遗产" => model heritage : ObjectId := ⟨"cn.constitution.art119.heritage"⟩
    | PUNCT "，"
    | VERB .conj model developmentKind : NKind := .procedure
      | VERB
        | VERB "发展" => model develop : ObjectId := ⟨"cn.constitution.art119.developCulture"⟩
        | CCONJ "和"
        | VERB "繁荣" .conj => model flourish : ObjectId := ⟨"cn.constitution.art119.flourishCulture"⟩
      | NOUN "民族文化" .obj => model ethnicCulture : ObjectId := ⟨"cn.constitution.art119.ethnicCulture"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«119-AutonomousCulture»
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article119] article119).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def ownArea119 (e : Edition) : Option Bool := do
  let db ← (registryFor [article119]).toOption
  let selected ← (db.atEdition (article119.key `culturalAutonomy) e).toOption
  let hit ← (query selected `culturalAutonomy.ownArea).toOption
  let actual ← (query selected `culturalAutonomy.agencyArea).toOption
  let target ← (selected.syntaxEndpoint `agencyArea).toOption
  let value ← hit.cursor.bound.toOption
  return hit.cursor.spelling == "本地方" && value.meaning == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    value.identity.isNone && value.referent.isNone && target.id == actual.id &&
    target.id < hit.id && target.spelling == "民族自治地方" &&
    (selected.syntaxEndpoint `agency).toOption.isNone
#guard supportedEditions.all fun e => ownArea119 e == some true

private def discretionary119 (e : Edition) : Option Bool := do
  let db ← (registryFor [article119]).toOption
  let selected ← (db.atEdition (article119.key `culturalAutonomy) e).toOption
  let expected ← (query selected `culturalAutonomy.autonomousDetermination).toOption
  let host ← expected.cursor.parent?
  for name in [`culturalAutonomy.manage] do
    let action ← (query selected name).toOption
    let frame ← (action.cursor.predicateContentFor none).toOption
    let [marker] ← frame.lexicalModifiers.toOption | none
    guard (marker.marker.id == expected.id && marker.host.id == host.id &&
      marker.meaning == .lexicalModifier .autonomousDetermination &&
      marker.marker.modality.isNone && frame.predicate.id == action.id)
  return true
#guard supportedEditions.all fun e => discretionary119 e == some true
private def heritageCommunity119 (e : Edition) : Option Bool := do
  let db ← (registryFor [article119,EthnicRelations.article4]).toOption
  let selected ← (db.atEdition (article119.key `culturalAutonomy) e).toOption
  let actual ← (query selected `culturalAutonomy.heritageCommunity).toOption
  let head ← (query selected `culturalAutonomy.heritage).toOption
  let reference ← (actual.cursor.resolve `ethnicEquality.communityTerm).toOption
  let source ← (db.atEdition (EthnicRelations.article4.key `ethnicEquality) e).toOption
  let origin ← (source.term `ethnicEquality.communityTerm).toOption
  let host ← actual.cursor.parent?
  let nominal ← host.parent?
  let (governor,modifiers) ← nominal.nominalStructure.toOption
  guard (governor.id == head.id && modifiers.any (·.id == host.id) &&
    actual.cursor.spelling == "民族" && actual.cursor.modality.isNone &&
    reference.targetKey == EthnicRelations.article4.key `ethnicEquality &&
    reference.origin.id == origin.origin.id && reference.target.ref == selected.ref &&
    actual.cursor.objectReference.toOption == origin.origin.objectReference.toOption)
  let missing ← (registryFor [article119]).toOption
  let without ← (missing.atEdition (article119.key `culturalAutonomy) e).toOption
  let unresolved ← (query without `culturalAutonomy.heritageCommunity).toOption
  return (unresolved.cursor.resolve `ethnicEquality.communityTerm).toOption.isNone
#guard supportedEditions.all fun e => heritageCommunity119 e == some true
CNLAW-END-TESTS -/
