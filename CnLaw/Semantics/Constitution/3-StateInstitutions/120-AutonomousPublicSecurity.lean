import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article120
  retained_from .enacted1982
  source 120
  where
  | S securityForce source "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN "民族自治地方" => model agencyArea := autonomousAreas.place => { syntaxRef := some `agencyArea }
        | PART "的" .case
      | NOUN "自治机关" => model agency := autonomousComposition.autonomyOrganRole
    | ADP .adjunction .obl
      | ADP "依照"
      | NOUN .obl .all
        | NOUN model militarySystem : ObjectId := ⟨"cn.constitution.art120.militarySystem"⟩
          | NOUN .adjunction .nmod
            | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as militaryState
            | PART "的" .case
          | NOUN "军事制度"
        | CCONJ "和"
        | NOUN .conj model localNeed : ObjectId := ⟨"cn.constitution.art120.localNeed"⟩
          | NOUN .adjunction .nmod
            | NOUN "当地" => model needLocality : ReferentConstraint := (.sameFromSource `agencyArea)
            | PART "的" .case
          | ADJ "实际" .amod => model actualNeedQualifier : ObjectId := ⟨"cn.qualifier.actual"⟩
          | NOUN "需要"
    | PUNCT "，"
    | S .adjunction .advcl condition
      | ADP "经"
      | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as council
      | VERB "批准" => model approval : ObjectId := ⟨"cn.action.approve"⟩
    | PUNCT "，"
    | VERB
      | AUX "可以" .aux => model mode : NKind := .permission
      | VERB "组织" => model organize : ObjectId := ⟨"cn.constitution.art120.organizeForce"⟩
      | NOUN .obj
        | S .adjunction .acl
          | NOUN "本地方" .nmod => model ownArea : ReferentConstraint := (.sameFromSource `agencyArea)
          | VERB "维护" => model maintain : ObjectId := ⟨"cn.constitution.art120.maintainOrder"⟩
          | NOUN "社会治安" .obj => model publicSecurity := CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.publicSecurity
          | PART "的"
        | NOUN "公安部队" => model force : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.autonomous_area.public_security_force"⟩) => { explanation := "限定地方社会治安，不由此推定已成立或一般军事权限。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«120-AutonomousPublicSecurity»
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article120] article120).any fun rows => rows.length == 6 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6

private def ownArea120 (e : Edition) : Option Bool := do
  let db ← (registryFor [article120]).toOption
  let selected ← (db.atEdition (article120.key `securityForce) e).toOption
  let hit ← (query selected `securityForce.ownArea).toOption
  let actual ← (query selected `securityForce.agencyArea).toOption
  let target ← (selected.syntaxEndpoint `agencyArea).toOption
  let value ← hit.cursor.bound.toOption
  return hit.cursor.spelling == "本地方" && value.meaning == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    value.identity.isNone && value.referent.isNone && target.id == actual.id &&
    target.id < hit.id && target.spelling == "民族自治地方" &&
    (selected.syntaxEndpoint `agency).toOption.isNone
#guard supportedEditions.all fun e => ownArea120 e == some true

private def conditions120 (e : Edition) : Option Bool := do
  let units := [Preamble.Paragraph05.preamble,GeneralPrinciple.article1,
    EthnicRelations.article4,article120]
  let db ← (registryFor units).toOption
  let selected ← (db.atEdition (article120.key `securityForce) e).toOption
  let military ← (query selected `securityForce.militarySystem).toOption
  let need ← (query selected `securityForce.localNeed).toOption
  let state ← (query selected `securityForce.militaryState).toOption
  let locality ← (query selected `securityForce.needLocality).toOption
  let real ← (query selected `securityForce.actualNeedQualifier).toOption
  let area ← (selected.syntaxEndpoint `agencyArea).toOption
  let cite ← (state.cursor.resolve `protectionAndRelations.stateActorTerm).toOption
  let [militaryOwner,militaryHead] ← military.cursor.children | none
  let [needOwner,actual,needHead] ← need.cursor.children | none
  let [country,stateCase] ← militaryOwner.children | none
  let [place,localCase] ← needOwner.children | none
  guard (military.cursor.spelling == "国家的军事制度" && need.cursor.spelling == "当地的实际需要" &&
    military.cursor.objectId.toOption == some ⟨"cn.constitution.art120.militarySystem"⟩ &&
    need.cursor.objectId.toOption == some ⟨"cn.constitution.art120.localNeed"⟩ &&
    militaryOwner.node.row.grammar.dependency == some .nmod &&
    needOwner.node.row.grammar.dependency == some .nmod &&
    militaryHead.spelling == "军事制度" && needHead.spelling == "需要" &&
    country.id == state.id && place.id == locality.id && actual.id == real.id &&
    stateCase.node.row.grammar.dependency == some .case && localCase.node.row.grammar.dependency == some .case &&
    real.cursor.node.row.grammar.dependency == some .amod &&
    real.cursor.objectId.toOption == some ⟨"cn.qualifier.actual"⟩ &&
    cite.targetKey == EthnicRelations.article4.key `protectionAndRelations &&
    cite.target.edition == e && state.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    (← locality.cursor.bound.toOption).meaning == some (.referentConstraint (.sameFromSource `agencyArea)) &&
    area.id < locality.id)
  let root ← (query selected `securityForce).toOption
  let formula ← (interpretFormula root).toOption
  let militaryInput := `securityForce.militarySystem
  let needInput := `securityForce.localNeed
  let approvalInput := `securityForce.approval
  return formula == (.conjunction (.conjunction (.atom militaryInput) (.atom needInput)) (.atom approvalInput),
    [militaryInput,needInput,approvalInput])
#guard supportedEditions.all fun e => conditions120 e == some true
CNLAW-END-TESTS -/
