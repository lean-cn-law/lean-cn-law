-- @audit-tag native-scoped-predicate-evidence
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«014-EconomicDevelopment»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«008-CollectiveEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«021-HealthAndSports»

/-! Actual constitutional source coverage for scoped predicate and nominal qualification. -/

namespace NativeChoiceScopeEvidence
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.CollectiveEnterprise CnLaw.Semantics.Constitution.EconomicOrder
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.StateOwnershipEconomy
open CnLaw.Semantics.Constitution.StateEnterprise
open CnLaw.Semantics.Constitution.Tests.Sources CnLaw.Semantics.Constitution.EconomicDevelopment CnLaw.Semantics.Constitution.Education

private def inputs := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article4,article6,article7,article14,article15,article16,article17,article19]
private def newer (e : Edition) := ![Edition.enacted1982,.amended1988].contains e
private def actual17 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key `democraticGovernance) e).toOption
  let verbs ← [`democraticGovernance.manage, `democraticGovernance.elect,
    `democraticGovernance.remove, `democraticGovernance.decisionAction].mapM fun name =>
      return (← (query s name).toOption).cursor
  let [manage,elect,_remove,decision] := verbs | none
  let defa ← verbs.mapM fun v => (v.predicateContentFor none).toOption
  let [m,el,re,de] := defa | none
  guard (m.subject.isSome && m.modal.any (·.modality == some .duty) &&
    [el,re,de].all (fun p => p.subject.isNone && p.modal.isNone) &&
    el.object.map (·.id) == re.object.map (·.id) &&
    de.object.map (·.id) != el.object.map (·.id))
  guard ((elect.predicationFor none).toOption.isNone &&
    (manage.predicationFor (some `unknown)).toOption.isNone &&
    (elect.predicateContentFor none).toOption.any (fun p => !p.distributed.isEmpty) &&
    (elect.predicateContentFor (some `unknown)).toOption.isNone)
  if newer e then
    let [choice] ← s.attachments.toOption | none
    guard (choice.key == `personnelOnly)
    let alt ← verbs.mapM fun v => (v.predicateContentFor (some `personnelOnly)).toOption
    let [am,ae,ar,ad] := alt | none
    let hasScope := fun (p : PredicateContent s) => p.distributed.any (·.id == choice.host.id)
    let hasOblique := fun (p : PredicateContent s) => p.obliques.any (·.id == choice.host.id)
    guard (![m,am].any hasScope && [el,re,de,ae,ar].all hasScope && !hasScope ad &&
      [el,re,de,ae,ar].all hasOblique && !hasOblique ad && ![m,am].any hasOblique &&
      (am.subject.map (·.id)) == m.subject.map (·.id) &&
      alt.map (fun p => p.object.map (·.id)) == defa.map (fun p => p.object.map (·.id)) &&
      choice.host.spelling == "依照法律规定")
    -- Same-text substitution cannot be accepted as evidence of this selection.
    let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == choice.host.id then {row with grammar.dependency := some .obj} else row
    let damaged ← certify rows
    guard (damaged.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    -- The decision phrase is another genuine verb-group member. Giving it
    -- the original target name does not authenticate it as the source's
    -- declared target. Compare against the *original* selected record.
    let some decisionPhrase := decision.parent? | none
    let redirectedRows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == choice.target.id then {row with grammar.details.syntaxRefs := []}
      else if i == decisionPhrase.id then {row with grammar.details.syntaxRefs := [`personnelOperations]}
      else row
    let redirected ← certify redirectedRows
    guard (redirected.index.text == s.record.tree.index.text &&
      !validate s s.record.site redirectedRows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == article17.key `democraticGovernance && edition == e then .ok ⟨s.record.site,damaged⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition (article17.key `democraticGovernance) e).toOption
    let verb := (← (query chosen `democraticGovernance.elect).toOption).cursor
    guard ((verb.predicateContentFor (some `personnelOnly)).toOption.isNone)
  else
    guard ((elect.predicateContentFor (some `personnelOnly)).toOption.isNone &&
      (decision.predicateContentFor (some `personnelOnly)).toOption.isNone)
  return true).getD false
#guard HistoricalCorpus.supportedEditions.all actual17

private def actual15 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article15.key `establishSystem) e).toOption
  let verb := (← (query s `establishSystem.implement).toOption).cursor
  let frame ← (verb.predicationFor none).toOption
  guard ((← frame.subject.objectId.toOption) == ⟨"cn-prc"⟩ &&
    (verb.predicationFor (some `personnelOnly)).toOption.isNone)
  let targets ← frame.targets.toOption
  return !targets.isEmpty).getD false
#guard HistoricalCorpus.supportedEditions.all actual15
#guard (HistoricalCorpus.checkedSites inputs article15).any (·.length == 18)
#guard (HistoricalCorpus.checkedSites inputs article17).any (·.length == 12)


-- The actual Article 19 lexical region is an oblique of the relative
-- predicate, not an omitted object or a participant of the matrix verb.
private def obj19 (name : String) : ObjectId := ⟨"cn.constitution.art19." ++ name⟩
private def actual19 (e : Edition) (value : FactStatus) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `promotePutonghua) e).toOption
  let verb := (← (query s `promotePutonghua.promote).toOption).cursor
  let p ← verb.predication.toOption
  guard (p.modality == some .duty && (← p.subject.objectId.toOption) == ⟨"cn-prc"⟩)
  let [demand] ← (p.participationDemands (0 : Nat)).toOption | none
  let .participation detail := demand.role | none
  let [acl] := detail.relative | none
  let region := (← (query s `promotePutonghua.countrywide).toOption).cursor
  let embedded := (← (query s `promotePutonghua.commonUsage).toOption).cursor
  let [oblique] := acl.actual.obliques | none
  guard (detail.target.identity == .object (obj19 "putonghua") && acl.actual.predicate.identity == some (obj19 "commonUsage") &&
    acl.actual.predicate.occurrence == embedded.id && region.node.row.grammar.dependency == some .obl &&
    oblique.occurrence == region.id && oblique.adposition.isNone && oblique.members == [⟨region.id,.object (obj19 "countrywide")⟩])
  let wrong := {demand with role := .participation {detail with relative := [{acl with actual := {acl.actual with obliques := []}}]}}
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == region.id then {r with grammar.dependency := some .obj} else r
  let forged ← certify rows
  guard (forged.index.text == s.record.tree.index.text && !validate s s.record.site rows &&
    demand.read [(wrong,.established)] == .undetermined)
  return (← demand.participationReport .established [(demand,value)]).observed == value).getD false
#guard HistoricalCorpus.supportedEditions.all fun e => [FactStatus.established,.negated,.undetermined].all (actual19 e)

-- Bare lexical .acl remains the selected verb; it has no invented arguments,
-- modifiers or obliques. A different spelling cannot substitute the source.
private def bare14 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article14.key `developProductivity) e).toOption
  let c := (← (query s `developProductivity.enterpriseOperations).toOption).cursor
  let [p] ← c.relativePredications.toOption | none
  guard (c.node.row.grammar.dependency == some .acl && c.spelling == "经营" &&
    p.clause.id == c.id && p.predicate.id == c.id && p.subject.isNone && p.object.isNone &&
    p.modifiers.isEmpty && p.obliques.isEmpty)
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == c.id then {r with grammar.dependency := some .obj} else r
  let forged ← certify rows
  guard (forged.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let parent ← c.parent?
  guard (!parent.node.children.isEmpty && parent.relativePredications.toOption.isNone)
  let malformed := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == parent.id then {r with grammar.category := .lex .VERB, grammar.dependency := some .acl, grammar.adjunction := false} else r
  let tree ← certify malformed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site malformed)
  let record (key : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if key == article14.key `developProductivity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record key edition
  let changed : Registry Edition := {db with record}
  let bad ← (changed.atEdition (article14.key `developProductivity) e).toOption
  let badParent ← Cursor.at? bad parent.id
  return badParent.relativePredications.toOption.isNone).getD false
#guard HistoricalCorpus.supportedEditions.all bare14
end NativeChoiceScopeEvidence

namespace CnLaw.StaticActualNestedNominal
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.CollectiveEconomy
open CnLaw.Semantics.Constitution.CollectiveEnterprise CnLaw.Semantics.Constitution.Education CnLaw.Semantics.Constitution.HealthAndSports
open CnLaw.Semantics.Constitution.Tests.Sources
private def inputs := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,CnLaw.Semantics.Constitution.Preamble.Paragraph06.preamble,
  article1,article2,article4,article6,article8,article17,article19,article21]
private def cases := [FactStatus.established,.undetermined,.negated]
private def state : ObjectId := ⟨"cn-prc"⟩
private def checks19 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article19.key `developEducation) e).toOption
  let get := fun name => (query s name).toOption.map Hit.cursor
  let expansion ← get `developEducation.expansion
  let advance ← get `developEducation.advanceLiteracy
  let socialist ← get `developEducation.socialistEducationCharacter
  let educationDomain ← get `developEducation.educationDomain
  let education ← get `developEducation.education
  let people ← get `developEducation.people
  let country ← get `developEducation.countrywide
  let science ← get `developEducation.scienceAspect
  let culture ← get `developEducation.cultureAspect
  let literacy ← get `developEducation.literacy
  let [k1] ← ((← expansion.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let [k2] ← ((← advance.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let .participation p1 := k1.role | none
  let .participation p2 := k2.role | none
  guard (p1.target.occurrence == education.id && p2.target.occurrence == literacy.id &&
    p1.subject.identity == .object state && p2.subject.identity == .object state &&
    p1.nominalQualifications.map (fun edge => (edge.governor,edge.member.occurrence)) == [(education.id,socialist.id),(education.id,educationDomain.id)] &&
    p2.nominalQualifications.map (fun edge => (edge.governor,edge.member.occurrence)) == [(literacy.id,people.id),(people.id,country.id),(literacy.id,science.id),(literacy.id,culture.id)])
  let q1 ← k1.participationQualificationDemands
  let q2 ← k2.participationQualificationDemands
  guard (q1.length == 2 && q2.length == 4)
  for (key,other,qs,otherQs) in [(k1,k2,q1,q2),(k2,k1,q2,q1)] do
    for missing in qs do
      for status in cases do
        let obs := [(key,.established),(other,.established)] ++ (qs ++ otherQs).map (fun q => (q,if q == missing then status else .established))
        let a ← key.qualifiedParticipationReport .established state obs
        let b ← other.qualifiedParticipationReport .established state obs
        guard (a.observed == status && b.observed == .established)
  return true).getD false
#guard HistoricalCorpus.supportedEditions.all checks19
private def checks21 (e : Edition) : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs).toOption
  let s ← (db.atEdition (article21.key `promotePublicHealth) e).toOption
  let get := fun name => (query s name).toOption.map Hit.cursor
  let services ← get `promotePublicHealth.developServices
  let medicine ← get `promotePublicHealth.developMedicines
  let health ← get `promotePublicHealth.runHealthActivities
  let care ← get `promotePublicHealth.serviceCare
  let hygiene ← get `promotePublicHealth.serviceHygiene
  let modern ← get `promotePublicHealth.modern
  let domestic ← get `promotePublicHealth.domesticTradition
  let traditional ← get `promotePublicHealth.traditional
  let mass ← get `promotePublicHealth.massParticipation
  let activityHygiene ← get `promotePublicHealth.activityHygiene
  let [k1] ← ((← services.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let [k2,k3] ← ((← medicine.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let [k4] ← ((← health.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let .participation p1 := k1.role | none
  let .participation p2 := k2.role | none
  let .participation p3 := k3.role | none
  let .participation p4 := k4.role | none
  guard (p1.nominalQualifications.map (·.member.occurrence) == [care.id,hygiene.id] &&
    p2.nominalQualifications.map (·.member.occurrence) == [modern.id] &&
    p3.nominalQualifications.map (·.member.occurrence) == [domestic.id,traditional.id] &&
    p4.nominalQualifications.map (·.member.occurrence) == [mass.id,activityHygiene.id])
  let qs ← [k1,k2,k3,k4].mapM FactKey.participationQualificationDemands
  let all := qs.flatten
  for (key,own) in [k1,k2,k3,k4].zip qs do
    for missing in own do
      for status in cases do
        let obs := [k1,k2,k3,k4].map (fun k => (k,FactStatus.established)) ++ all.map (fun q => (q,if q == missing then status else .established))
        for check in [k1,k2,k3,k4] do
          let report ← check.qualifiedParticipationReport .established state obs
          guard (report.observed == (if check == key then status else .established))
  return true).getD false
#guard HistoricalCorpus.supportedEditions.all checks21
#guard (HistoricalCorpus.checkedSites inputs article19).any (·.length == 30)
#guard (HistoricalCorpus.checkedSites inputs article21).any (·.length == 12)
end CnLaw.StaticActualNestedNominal
