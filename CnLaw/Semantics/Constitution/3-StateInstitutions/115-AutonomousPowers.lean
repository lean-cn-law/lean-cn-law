import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article115
  retained_from .enacted1982
  source 115
  where
  | S autonomyPowers source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "自治区" => use_term divisionOutline.autonomousRegionTerm as regionKind
        | PUNCT "、"
        | NOUN "自治州" .conj => use_term divisionOutline.autonomousPrefectureTerm as prefectureKind
        | PUNCT "、"
        | NOUN "自治县" .conj => use_term divisionOutline.autonomousCountyTerm as countyKind
        | PART "的"
        , { syntaxRef := some `agencyArea }
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | VERB model ordinaryKind : NKind := .power
      | VERB "行使" => model exerciseOrdinary : ObjectId := ⟨"cn.constitution.art115.exerciseLocalPowers"⟩
      | NOUN .obj
        | S .adjunction .acl
          | NOUN "宪法第三章第五节" .nsubj => model citedPart : ObjectId := ⟨"cn.constitution.chapter3.section5"⟩ => { explanation := "指向本宪法规定的地方国家机关职权。" }
          | VERB "规定" => model ordinaryPrescription := CnLaw.Semantics.Constitution.StateCouncilPowers.powers.prescribeBinding5
          | PART "的"
        | NOUN
          | NOUN .adjunction .nmod
            | NOUN
              | NOUN "地方" .nmod => model ordinaryLocalLevel : ObjectId := ⟨"cn.constitution.localLevel"⟩
              | NOUN "国家机关" => model ordinaryOrgans : ObjectId := ⟨"cn.category.stateOrgans"⟩
            | PART "的" .case
          | NOUN "职权" => model ordinaryAuthority : ObjectId := ⟨"cn.constitution.authority"⟩
    | PUNCT "，"
    | VERB .conj model autonomyKind : NKind := .power
      | ADV "同时" .advmod => model parallelApplication : LexicalModifier := .parallelApplication
      | ADP .adjunction .obl
        | ADP "依照"
        | NOUN .obl
          | S .adjunction .acl
            | NOUN .nsubj
              | NOUN "宪法" => use_term constitutionStatus.constitutionTerm as constitution
              | PUNCT "、"
              | NOUN "民族区域自治法" .conj => model regionalAutonomyLaw : LawSource.LawIdentity := (.registered "cn_02_009")
              | CCONJ "和"
              | NOUN .conj
                | DET "其他" .det => model otherLawKind : ObjectId := ⟨"cn.qualifier.otherLaws"⟩
                | NOUN "法律" => use_term constitutionalSupremacy.nationalLawTerm as otherLaw
            | VERB "规定" => model autonomyPrescription := CnLaw.Semantics.Constitution.StateCouncilPowers.powers.prescribeBinding5
            | PART "的"
          | NOUN "权限" => model autonomyCompetence : ObjectId := ⟨"cn.scope.competence"⟩
      | VERB "行使" => model exerciseAutonomy : ObjectId := ⟨"cn.constitution.art115.exerciseAutonomy"⟩
      | NOUN "自治权" .obj => use_term regionalAutonomy.autonomyPowerTerm as autonomyPower
    | PUNCT "，"
    | VERB .conj model implementationKind : NKind := .duty
      | ADP .adjunction .obl
        | ADP "根据"
        | NOUN .obl
          | NOUN "本地方" .nmod => model ownArea : ReferentConstraint := (.sameFromSource `agencyArea)
          | NOUN "实际情况" => model actualCircumstances : ObjectId := ⟨"cn.subject.actualCircumstances"⟩
      | VERB "贯彻执行" => model implement : ObjectId := ⟨"cn.constitution.art115.implementStateRules"⟩
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "国家" => use_term preamble.paragraph5.sentence1.prcTerm as prescribingState
          | PART "的" .case
        | NOUN
          | NOUN "法律" => use_term constitutionalSupremacy.nationalLawTerm as law
          | PUNCT "、"
          | NOUN "政策" .conj => model policy : ObjectId := ⟨"cn.subject.policy"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«115-AutonomousPowers»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLawNational.S.Constitutional.S009
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article115] article115).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
private def sourceFocus115 (e : Edition) : Option Bool := do
  let db ← (registryFor [article115]).toOption
  let selected ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let expected ← (query selected `autonomyPowers.parallelApplication).toOption
  let act ← (query selected `autonomyPowers.exerciseAutonomy).toOption
  let host ← expected.cursor.parent?
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [marker] ← frame.lexicalModifiers.toOption | none
  guard (marker.marker.id == expected.id && marker.host.id == host.id &&
    marker.meaning == .lexicalModifier .parallelApplication && expected.cursor.spelling == "同时" &&
    expected.cursor.modality.isNone && expected.cursor.objectReference.toOption.isNone)
  let unrelated ← (query selected `autonomyPowers.exerciseOrdinary).toOption
  let other ← (unrelated.cursor.predicateContentFor none).toOption
  guard (other.lexicalModifiers.toOption.any (fun rows =>
    !rows.any (·.meaning == .lexicalModifier .parallelApplication)))
  return true
#guard supportedEditions.all fun e => sourceFocus115 e == some true
-- Shared lexical action identity is not shared authority, prescribed
-- subject matter or legal source. Each actual clause is kept distinct.
private def prescriptionSources115 (e : Edition) : Option Bool := do
  let prior := CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble
  let db ← (registryFor [article115,StateCouncilPowers.article89,prior]).toOption
  let selected ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let source ← (db.atEdition (StateCouncilPowers.article89.key `powers) e).toOption
  let canonical ← (query source `powers.prescribeBinding5).toOption
  let first ← (query selected `autonomyPowers.ordinaryPrescription).toOption
  let second ← (query selected `autonomyPowers.autonomyPrescription).toOption
  guard (first.id != second.id && first.cursor.parent?.map Cursor.id != second.cursor.parent?.map Cursor.id)
  for actual in [first.cursor,second.cursor] do
    let [trace] ← actual.semanticPayloadsWithOrigin.toOption | none
    guard (actual.spelling == "规定" && trace.value.identity == some ⟨"cn.action.prescribe"⟩ &&
      trace.value.meaning.isNone &&
      trace.steps.any (fun step => step.owner == StateCouncilPowers.article89.key `powers &&
        step.evidence == some (evidence canonical)))
  let nation ← (query selected `autonomyPowers.prescribingState).toOption
  let reference ← (nation.cursor.resolve `preamble.paragraph5.sentence1.prcTerm).toOption
  let stateSource ← (db.atEdition (prior.key `paragraph5.sentence1) e).toOption
  let state ← (stateSource.term `paragraph5.sentence1.prcTerm).toOption
  guard (nation.cursor.spelling == "国家" && reference.targetKey == prior.key `paragraph5.sentence1 &&
    reference.origin.id == state.origin.id && reference.target.ref == selected.ref &&
    nation.cursor.objectId.toOption == some ⟨"cn-prc"⟩)
  let missing ← (registryFor [article115]).toOption
  let without ← (missing.atEdition (article115.key `autonomyPowers) e).toOption
  let absent ← (query without `autonomyPowers.ordinaryPrescription).toOption
  let absentState ← (query without `autonomyPowers.prescribingState).toOption
  return absent.cursor.semanticPayloads.toOption.isNone &&
    (absentState.cursor.resolve `preamble.paragraph5.sentence1.prcTerm).toOption.isNone
#guard supportedEditions.all fun e => prescriptionSources115 e == some true
-- Ordinary local organs' powers and the competence that limits exercise
-- of autonomy are different actual nominal arguments, not transferable
-- grants of power to a concrete institution.
private def authoritySources115 (e : Edition) : Option Bool := do
  let db ← (registryFor [article115]).toOption
  let s ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let ordinary ← (query s `autonomyPowers.ordinaryAuthority).toOption
  let organs ← (query s `autonomyPowers.ordinaryOrgans).toOption
  let level ← (query s `autonomyPowers.ordinaryLocalLevel).toOption
  let competence ← (query s `autonomyPowers.autonomyCompetence).toOption
  let ordinaryAction ← (query s `autonomyPowers.exerciseOrdinary).toOption
  let autonomyAction ← (query s `autonomyPowers.exerciseAutonomy).toOption
  let first ← (ordinaryAction.cursor.predicateContentFor none).toOption
  let second ← (autonomyAction.cursor.predicateContentFor none).toOption
  let obj ← first.object
  let ordinaryNominal ← ordinary.cursor.parent?
  let possessive ← (ordinaryNominal.children.getD []).find? (fun c =>
    c.node.row.grammar.adjunction && c.node.row.grammar.dependency == some .nmod)
  let orgNominal ← organs.cursor.parent?
  let competenceNominal ← competence.cursor.parent?
  let [scope] := second.obliques | none
  let (_,actualBasis) ← scope.adposition .obl
  return obj.node.start ≤ ordinary.id && ordinary.id ≤ obj.id &&
    possessive.node.start ≤ organs.id && organs.id ≤ possessive.id &&
    (orgNominal.children.getD []).any (fun c => c.id == level.id && c.node.row.grammar.dependency == some .nmod) &&
    ordinary.cursor.objectId.toOption == some ⟨"cn.constitution.authority"⟩ &&
    organs.cursor.objectId.toOption == some ⟨"cn.category.stateOrgans"⟩ &&
    level.cursor.objectId.toOption == some ⟨"cn.constitution.localLevel"⟩ &&
    competence.cursor.objectId.toOption == some ⟨"cn.scope.competence"⟩ &&
    actualBasis.id == competenceNominal.id && ordinary.id != competence.id &&
    !(obj.node.start ≤ competence.id && competence.id ≤ obj.id)
#guard supportedEditions.all fun e => authoritySources115 e == some true
-- The named law is an instrument reference in all six Constitution
-- editions; no edition of that law or concrete authority is manufactured.
private def namedInstrument115 (e : Edition) : Option Bool := do
  let db ← (registryFor [article115]).toOption
  let selected ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let constitution ← (query selected `autonomyPowers.constitution).toOption
  let instrument ← (query selected `autonomyPowers.regionalAutonomyLaw).toOption
  let other ← (query selected `autonomyPowers.otherLaw).toOption
  let residual ← (query selected `autonomyPowers.otherLawKind).toOption
  let group ← instrument.cursor.parent?
  let right ← other.cursor.parent?
  let [first,_,named,_,last] ← group.children | none
  let id := CnLawNational.S.Constitutional.S009.s_1.lawId
  return first.id == constitution.id && named.id == instrument.id && last.id == right.id &&
    instrument.cursor.binding.bind (·.meaning) == some (.lawIdentity (.registered id)) &&
    instrument.cursor.objectReference.toOption.isNone && instrument.cursor.modality.isNone &&
    (right.children.getD []).any (fun c => c.id == residual.id && c.node.row.grammar.dependency == some .det) &&
    residual.cursor.objectId.toOption == some ⟨"cn.qualifier.otherLaws"⟩ &&
    other.cursor.node.row.grammar.references.contains (.exported `constitutionalSupremacy.nationalLawTerm)
#guard supportedEditions.all fun e => namedInstrument115 e == some true
#guard (LawSource.LawIdentity.pending CnLawNational.S.Constitutional.S009.s_1.lawId "待核法律" !=
  .registered CnLawNational.S.Constitutional.S009.s_1.lawId)

-- Laws and policies are distinct actual objects, not identified
-- applicable instruments or an assertion of fulfilled implementation.
private def policySource115 (e : Edition) : Option Bool := do
  let db ← (registryFor [article115]).toOption
  let s ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let policy ← (query s `autonomyPowers.policy).toOption
  let law ← (query s `autonomyPowers.law).toOption
  let nation ← (query s `autonomyPowers.prescribingState).toOption
  let action ← (query s `autonomyPowers.implement).toOption
  let frame ← (action.cursor.predicateContentFor none).toOption
  let obj ← frame.object
  let group ← policy.cursor.parent?
  let [first,separator,second] ← group.children | none
  return first.id == law.id && separator.spelling == "、" && second.id == policy.id &&
    policy.cursor.node.row.grammar.dependency == some .conj &&
    policy.cursor.objectId.toOption == some ⟨"cn.subject.policy"⟩ &&
    policy.cursor.binding.bind (·.meaning) == none && policy.cursor.modality.isNone &&
    law.cursor.node.row.grammar.references.contains (.exported `constitutionalSupremacy.nationalLawTerm) &&
    obj.node.start ≤ nation.id && nation.id ≤ obj.id &&
    obj.node.start ≤ policy.id && policy.id ≤ obj.id
#guard supportedEditions.all fun e => policySource115 e == some true
-- Local circumstances qualify implementation, not the other branches.
private def implementationBasis115 (e : Edition) : Option Bool := do
  let db ← (registryFor [article115]).toOption
  let s ← (db.atEdition (article115.key `autonomyPowers) e).toOption
  let area ← (query s `autonomyPowers.ownArea).toOption
  let circumstance ← (query s `autonomyPowers.actualCircumstances).toOption
  let subjectArea ← (s.syntaxEndpoint `agencyArea).toOption
  let region ← (query s `autonomyPowers.regionKind).toOption
  let prefecture ← (query s `autonomyPowers.prefectureKind).toOption
  let county ← (query s `autonomyPowers.countyKind).toOption
  let act ← (query s `autonomyPowers.implement).toOption
  let other ← (query s `autonomyPowers.exerciseAutonomy).toOption
  let frame ← (act.cursor.predicateContentFor none).toOption
  let otherFrame ← (other.cursor.predicateContentFor none).toOption
  let subject ← frame.subject
  let [scope] := frame.obliques | none
  let (marker,body) ← scope.adposition .obl
  let (head,[qualification]) ← body.nominalStructure.toOption | none
  let payload ← area.cursor.bound.toOption
  return subject.node.start ≤ subjectArea.id && subjectArea.id ≤ subject.id &&
    [region.id,prefecture.id,county.id].all (fun id =>
      subjectArea.node.start ≤ id && id ≤ subjectArea.id) &&
    area.cursor.spelling == "本地方" && payload.meaning ==
      some (.referentConstraint (.sameFromSource `agencyArea)) &&
    payload.identity.isNone && payload.referent.isNone &&
    subjectArea.id != area.id && qualification.id == area.id &&
    marker.spelling == "根据" && head.id == circumstance.id &&
    circumstance.cursor.spelling == "实际情况" &&
    circumstance.cursor.objectId.toOption == some ⟨"cn.subject.actualCircumstances"⟩ &&
    circumstance.cursor.modality.isNone && area.cursor.modality.isNone &&
    !otherFrame.obliques.any (·.id == scope.id) &&
    (s.syntaxEndpoint `ordinaryAuthority).toOption.isNone
#guard supportedEditions.all fun e => implementationBasis115 e == some true
CNLAW-END-TESTS -/
