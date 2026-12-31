import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article116
  retained_from .enacted1982
  source 116
  where
  | S legislativeAuthority source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place => { syntaxRef := some `agencyArea }
        | PART "的" .case
      | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as congress
    | VERB
      | AUX "有权" .aux => model mode : NKind := .power
      | ADP .adjunction .obl
        | ADP "依照"
        | NOUN .obl
          | NOUN .adjunction .nmod
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "当地" .nmod => model localArea : ReferentConstraint := (.sameFromSource `agencyArea)
                | NOUN "民族" => use_term ethnicEquality.communityTerm as localEthnicCommunity
              | PART "的" .case
            | NOUN
              | NOUN "政治" => model politicalDomain := CnLaw.Semantics.Constitution.Education.widerEducation.politics
              | PUNCT "、"
              | NOUN "经济" .conj => model economicDomain := CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.economicDomain
              | CCONJ "和"
              | NOUN "文化" .conj => model culturalDomain := CnLaw.Semantics.Constitution.CultureAndHeritage.developCulture.culturalDomain
            | PART "的"
          | NOUN "特点" => model ethnicFeatures : ObjectId := ⟨"cn.subject.ethnicCharacteristics"⟩
      | PUNCT "，"
      | VERB "制定" => model enact : ObjectId := ⟨"cn.constitution.art116.enact"⟩
      | NOUN .obj
        | NOUN "自治条例" export_term autonomyOrdinanceTerm => model autonomyOrdinance : ObjectId := ⟨"cn.constitution.art116.autonomyOrdinance"⟩
        | CCONJ "和"
        | NOUN "单行条例" .conj export_term separateOrdinanceTerm => model separateOrdinance : ObjectId := ⟨"cn.constitution.art116.separateOrdinance"⟩
    | PUNCT "。"
  | S regionApproval source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        , { adjunctDistribution := .distributive }
        | NOUN "自治区" => use_term divisionOutline.autonomousRegionTerm as originRegion
        | PART "的" .case
      | NOUN
        | NOUN "自治条例" => use_term legislativeAuthority.autonomyOrdinanceTerm as autonomy
        | CCONJ "和"
        | NOUN "单行条例" .conj => use_term legislativeAuthority.separateOrdinanceTerm as separate
    | PUNCT "，"
    | VERB model mode : NKind := .procedure
      | VERB "报" => model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩
      | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as recipient
      | VERB "批准" => model approve : ObjectId := ⟨"cn.action.approve"⟩
      | ADP "后" => model order : ObjectId := ⟨"relation.time.after"⟩
      | VERB "生效" => model effect : ObjectId := ⟨"cn.constitution.art116.enterIntoForce"⟩
    | PUNCT "。"
  | S lowerApproval source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        , { adjunctDistribution := .distributive }
        | NOUN
          | NOUN "自治州" => use_term divisionOutline.autonomousPrefectureTerm as originPrefecture
          | PUNCT "、"
          | NOUN "自治县" .conj => use_term divisionOutline.autonomousCountyTerm as originCounty
        | PART "的" .case
      | NOUN
        | NOUN "自治条例" => use_term legislativeAuthority.autonomyOrdinanceTerm as autonomy
        | CCONJ "和"
        | NOUN "单行条例" .conj => use_term legislativeAuthority.separateOrdinanceTerm as separate
    | PUNCT "，"
    | VERB model mode : NKind := .procedure
      | VERB "报" => model submit := regionApproval.submit
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN .any
            | NOUN "省" => model province := divisionOutline.kindProvince
            | CCONJ "或者" .any
            | NOUN "自治区" .conj => use_term divisionOutline.autonomousRegionTerm as regionKind
          | PART "的" .case
        | NOUN "人民代表大会常务委员会" => use_term localStanding.localCommitteeTerm as committee
      | VERB "批准" => model approve := regionApproval.approve
      | ADP "后" => model order := regionApproval.order
      | VERB "生效" => model effect := regionApproval.effect
    | PUNCT "，"
    | VERB .conj model filingKind : NKind := .procedure
      | CCONJ "并" => model additionLink : Clause.Linking := .unorderedAddition
      | VERB "报" => model filingSubmit := regionApproval.submit
      | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as recipient
      | VERB "备案" => model file : ObjectId := ⟨"cn.action.fileForRecord"⟩ => { explanation := "备案不是批准。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«116-AutonomousLegislation»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«022-CultureAndHeritage»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article116] article116).any fun rows => rows.length == 18 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

-- A neutral shared definition does not import the originating legal rule.
private def sharedDomains116 (e : Edition) : Option Bool := do
  let db ← (registryFor [article116,EconomicSystem.article6,CultureAndHeritage.article22,Education.article19]).toOption
  let missing ← (registryFor [article116]).toOption
  let rows : List (Lean.Name × Lean.Name × String × Article Edition Label Bindings × Lean.Name × Lean.Name × String × String) := [
    (`legislativeAuthority, `legislativeAuthority.politicalDomain, "政治", Education.article19, `widerEducation, `widerEducation.politics, "政治", "cn.constitution.art19.politics"),
    (`legislativeAuthority, `legislativeAuthority.economicDomain, "经济", EconomicSystem.article6, `publicOwnershipFoundation, `publicOwnershipFoundation.economicDomain, "经济", "cn.constitution.art6.economicDomain"),
    (`legislativeAuthority, `legislativeAuthority.culturalDomain, "文化", CultureAndHeritage.article22, `developCulture, `developCulture.culturalDomain, "文化", "cn.constitution.art22.culturalDomain")]
  for (owner,field,word,origin,originOwner,originField,originWord,expected) in rows do
    let selected ← (db.atEdition (article116.key owner) e).toOption
    let source ← (db.atEdition (origin.key originOwner) e).toOption
    let hit ← (query selected field).toOption
    let original ← (query source originField).toOption
    let [trace] ← hit.cursor.semanticPayloadsWithOrigin.toOption | none
    let [value] ← hit.cursor.semanticPayloads.toOption | none
    guard (hit.cursor.spelling == word && original.cursor.spelling == originWord &&
      trace.value == value && value.identity == some ⟨expected⟩ && value.meaning.isNone &&
      trace.steps.any (fun step => step.owner == origin.key originOwner &&
        step.evidence == some (evidence original)) &&
      selected.record.site.identity != source.record.site.identity)
    let without ← (missing.atEdition (article116.key owner) e).toOption
    let unbound ← (query without field).toOption
    guard unbound.cursor.semanticPayloads.toOption.isNone
  return true
#guard supportedEditions.all fun e => sharedDomains116 e == some true

private def additive116 (e : Edition) : Option Bool := do
  let db ← (registryFor [article116]).toOption
  let selected ← (db.atEdition (article116.key `lowerApproval) e).toOption
  let marker ← (query selected `lowerApproval.additionLink).toOption
  let link ← marker.cursor.clauseLinkSource.toOption
  let branch ← marker.cursor.parent?
  let scope ← branch.parent?
  let [actual] := link.right | none
  return link.marker.id == marker.id && marker.cursor.spelling == "并" &&
    link.linking == .unorderedAddition && link.scope.id == scope.id && actual.id == branch.id &&
    !link.left.isEmpty && link.left.all (fun c => c.node.stop ≤ branch.node.first) &&
    branch.node.row.grammar.dependency == some .conj && marker.cursor.modality.isNone
#guard supportedEditions.all fun e => additive116 e == some true
private def localEthnicity116 (e : Edition) : Option Bool := do
  let db ← (registryFor [article116,EthnicRelations.article4]).toOption
  let selected ← (db.atEdition (article116.key `legislativeAuthority) e).toOption
  let area ← (query selected `legislativeAuthority.agencyArea).toOption
  let qualified ← (query selected `legislativeAuthority.localArea).toOption
  let actual ← (selected.syntaxEndpoint `agencyArea).toOption
  let group ← (query selected `legislativeAuthority.localEthnicCommunity).toOption
  let term ← (group.cursor.resolve `ethnicEquality.communityTerm).toOption
  let source ← (db.atEdition (EthnicRelations.article4.key `ethnicEquality) e).toOption
  let origin ← (source.term `ethnicEquality.communityTerm).toOption
  let value ← qualified.cursor.bound.toOption
  guard (area.id == actual.id && actual.id < qualified.id && qualified.cursor.spelling == "当地" &&
    value.meaning == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    value.identity.isNone && value.referent.isNone && group.cursor.spelling == "民族" &&
    term.targetKey == EthnicRelations.article4.key `ethnicEquality && term.origin.id == origin.origin.id &&
    term.target.ref == selected.ref && group.cursor.objectReference.toOption == origin.origin.objectReference.toOption &&
    qualified.cursor.parent?.map Cursor.id == group.cursor.parent?.map Cursor.id)
  let missing ← (registryFor [article116]).toOption
  let without ← (missing.atEdition (article116.key `legislativeAuthority) e).toOption
  let unresolved ← (query without `legislativeAuthority.localEthnicCommunity).toOption
  return (unresolved.cursor.resolve `ethnicEquality.communityTerm).toOption.isNone
#guard supportedEditions.all fun e => localEthnicity116 e == some true
private def territorialAlternative116 (e : Edition) : Option Bool := do
  let db ← (registryFor [article116]).toOption
  let selected ← (db.atEdition (article116.key `lowerApproval) e).toOption
  let province ← (query selected `lowerApproval.province).toOption
  let region ← (query selected `lowerApproval.regionKind).toOption
  let group ← province.cursor.parent?
  let [first,second] ← group.nominalSelections.toOption | none
  let host ← group.parent?
  let [body,suffix] ← host.children | none
  return first.head.id == province.id && second.head.id == region.id &&
    first.head.id != second.head.id && body.id == group.id &&
    group.node.row.group == some .any && suffix.spelling == "的" &&
    suffix.node.row.grammar.dependency == some .case &&
    group.children.any (fun children => children.any (·.spelling == "或者"))
#guard supportedEditions.all fun e => territorialAlternative116 e == some true
-- Existing ethnic-characteristics concept, not a factual finding about
-- the local community or a grant of unconstrained legislative power.
private def features116 (e : Edition) : Option Bool := do
  let db ← (registryFor [article116]).toOption
  let selected ← (db.atEdition (article116.key `legislativeAuthority) e).toOption
  let features ← (query selected `legislativeAuthority.ethnicFeatures).toOption
  let community ← (query selected `legislativeAuthority.localEthnicCommunity).toOption
  let politics ← (query selected `legislativeAuthority.politicalDomain).toOption
  let economy ← (query selected `legislativeAuthority.economicDomain).toOption
  let culture ← (query selected `legislativeAuthority.culturalDomain).toOption
  let nominal ← features.cursor.parent?
  let [scope] ← (nominal.nominalDependents (· == .nmod)).toOption | none
  return features.cursor.objectId.toOption == some ⟨"cn.subject.ethnicCharacteristics"⟩ &&
    [community.id,politics.id,economy.id,culture.id].all (fun id => scope.node.start ≤ id && id ≤ scope.id) &&
    features.id != community.id && features.cursor.modality.isNone
#guard supportedEditions.all fun e => features116 e == some true
CNLAW-END-TESTS -/
