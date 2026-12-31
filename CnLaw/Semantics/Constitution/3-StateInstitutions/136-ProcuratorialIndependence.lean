import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.ProcuratorialIndependence
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article136
  retained_from .enacted1982
  source 131 retained_from .enacted1982 through .amended2004
  source 136 retained_from .amended2018
  where
  | S procuratorateIndependence source "1"
    | NOUN .nsubj model protectedTheme : ArgumentStructure.ThetaRole := .theme
      | NOUN "人民检察院" => model institution := stateOrganAccountability.procuratorate
    | VERB as independentFrames
      | VERB model exercisePower : NKind := .power
        | ADP .adjunction .advmod
          | ADP "依照" => model legalBasis : NormativeBasis := .sourceRequired
          | NOUN .obl
            | NOUN "法律" => use_term constitutionalSupremacy.nationalLawTerm as statute
            | NOUN "规定" .compound => model prescriptionKind : ObjectId := ⟨"cn.qualifier.statutoryRule"⟩
        | ADV "独立" .advmod => model independent : ObjectId := ⟨"cn.constitution.independentExercise"⟩
        | VERB "行使" => model exercise : ObjectId := ⟨"cn.action.exercise"⟩
        | NOUN .obj export_term authorityTerm model power : ObjectId := ⟨"cn.constitution.procuratorialPower"⟩
          | NOUN "检察" .compound export_term workTerm => model work : ObjectId := ⟨"cn.constitution.procuratorialWork"⟩
          | NOUN "权" => model authority : NKind := .power
      | PUNCT "，"
      | VERB .conj
        | AUX "不" .aux => model prohibition : NKind := .prohibition
        | VERB "受" => model affected : ObjectId := ⟨"cn.action.receive"⟩
        | NOUN .obj
          | NOUN .adjunction .nmod model interferingAgent : ArgumentStructure.ThetaRole := .agent
            | NOUN
              | NOUN "行政机关" => model administration := stateOrganAccountability.administration
              | PUNCT "、"
              | NOUN "社会团体" .conj => model socialGroup : ObjectRef := (.category ⟨"cn.classification.organization"⟩ ⟨"prc.constitution.social_group"⟩)
              | CCONJ "和"
              | NOUN "个人" .conj => model individual : ObjectRef := (.category ⟨"classification.identity"⟩ ⟨"cn.constitution.individual"⟩)
            | PART "的" .case
          | NOUN "干涉" => model interference : ObjectId := ⟨"cn.action.interfere"⟩
      , { description := "独立行权以法律为依据；禁止外部干涉是另一项规范，不排除依法监督，也不把欠缺依法行权证据当作干涉合法。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ProcuratorialIndependence

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Safeguard
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«136-ProcuratorialIndependence»

namespace CheckArticle136
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple ProcuratorialIndependence
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article136] article136 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 136 else 131))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,article136]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article136.key `procuratorateIndependence) e).toOption
    let h0 ← (query s0 `procuratorateIndependence.work).toOption
    guard (h0.cursor.identity == some ⟨"cn.constitution.procuratorialWork"⟩)
    guard ((query s0 `procuratorateIndependence.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article136.key `procuratorateIndependence) e).toOption
    let h1 ← (query s1 `procuratorateIndependence.interference).toOption
    guard (h1.cursor.identity == some ⟨"cn.action.interfere"⟩)
    guard ((query s1 `procuratorateIndependence.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
-- One shared lawful-passive model also applies to this actual organ.
-- Dated actor/class/authority evidence is synthetic and independent.
private def lawfulPassiveControl : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,RuleOfLaw.article5,article136]).toOption
  for edition in supportedEditions do
    let selected ← (db.atEdition (article136.key `procuratorateIndependence) edition).toOption
    let exercise ← (query selected `procuratorateIndependence.exercise).toOption
    let receive ← (query selected `procuratorateIndependence.affected).toOption
    let composite ← (query selected `procuratorateIndependence.power).toOption
    let scope ← (exercise.cursor.lawfulPassiveScope receive.cursor).toOption
    let prescription ← (query selected `procuratorateIndependence.prescriptionKind).toOption
    let statuteWord ← (query selected `procuratorateIndependence.statute).toOption
    let (legalMarker,nominal) ← scope.law.adposition .obl
    let head ← nominal.nominalHead.toOption
    guard (prescription.cursor.objectId.toOption == some ⟨"cn.qualifier.statutoryRule"⟩ &&
      prescription.cursor.node.row.grammar.dependency == some .compound &&
      (nominal.children.getD []).any (·.id == prescription.id) && head.id == statuteWord.id &&
      legalMarker.binding.bind (·.meaning) == some (.legalBasis .sourceRequired))
    guard (composite.cursor.identity == some ⟨"cn.constitution.procuratorialPower"⟩)
    let window ← articlePreparedWindows.windowForReference? selected.ref
    let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.case"⟩,window.begins⟩
    let holder : ObjectId := ⟨"fixture.holder"⟩
    let actor : ObjectId := ⟨"fixture.actor"⟩
    let statute : LawSource.Provision := ⟨.registered "fixture.law","v1",.ordinary 1,"1"⟩
    let refs : List ObjectRef := [
      .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩,
      .category ⟨"cn.classification.organization"⟩ ⟨"prc.constitution.social_group"⟩,
      .category ⟨"classification.identity"⟩ ⟨"cn.constitution.individual"⟩]
    let demands ← refs.mapM fun ref => (scope.demands event holder actor ref statute).toOption
    let states := [FactStatus.established,.negated,.undetermined]
    let reading : CnLaw.LegalModel.ConceptReading := {source := selected.record.site.source,
      methods := [.literal],conclusion := "synthetic membership evidence",scopeNote := "test only"}
    let basis := CnLaw.LegalModel.PropertyBasis.recorded reading.source
    let period : CnLaw.LegalModel.PropertyPeriod Nat := ⟨fun t => t == event.instant⟩
    let life := fun who => CnLaw.Objects.RelationClaims.existenceRecord who who period basis true
    for (ref,demand) in refs.zip demands do
      let .category system kind := ref | none
      let .category holderSystem holderKind := demand.holderClass | none
      let evidence : CnLaw.Syntax.RelationClaims.EvidenceAt Nat := ⟨event.instant,
        [⟨CnLaw.Objects.RelationClaims.classificationKey,[reading],[]⟩],
        [life holder,life actor,
          CnLaw.Objects.RelationClaims.classificationRecord holder holderSystem holder holderKind period basis true,
          CnLaw.Objects.RelationClaims.classificationRecord actor system actor kind period basis true],fun _ _ => true⟩
      let .statutoryPerformance _ _ actualHolder _ actualPower := demand.exercise.performance.role | none
      guard (actualHolder == holder && actualPower == ⟨"cn.constitution.procuratorialPower"⟩ &&
        demand.infringement.site == selected.record.site)
      let ask := demand.evaluate articlePreparedWindows evidence
      -- All four three-valued inputs preserved: only an established lawful
      -- exercise triggers this particular protection against interference.
      for authority in states do
        for applies in states do
          for performed in states do
            for infringement in states do
              let lawful := [(demand.exercise.authority,authority),(demand.exercise.applicability,applies),
                (demand.exercise.performance,performed)]
              let report ← ask lawful [(demand.infringement,infringement)]
              guard (report.interference == infringement && report.violation ==
                (if authority == .established && applies == .established && performed == .established then
                  infringement else .undetermined))
      let lawful := [(demand.exercise.authority,.established),(demand.exercise.applicability,.established),
        (demand.exercise.performance,.established)]
      let wrongCase := {demand.infringement with instanceId := {demand.infringement.instanceId with
        occurrence := {event with event := ⟨"fixture.otherCase"⟩}}}
      let wrongActor := {demand.infringement with instanceId := {demand.infringement.instanceId with actor := holder}}
      guard ([wrongCase,wrongActor].all (fun key => (ask lawful [(key,.established)]).any
        (fun report => report.violation == .undetermined)))
  return true

#guard lawfulPassiveControl == some true
end CheckArticle136
CNLAW-END-TESTS -/
