import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法第二章：退休制度和退休人员的生活保障

首句规定国家依法实行特定人员的退休制度；不直接确定退休年龄、
办理结果或待遇数额。第二句确认退休人员生活受国家和社会保障，
不把首句工作单位类型额外设为第二句的适用前提。
-/
namespace CnLaw.Semantics.Constitution.RetirementAndSupport
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article44
  retained_from .enacted1982
  where
  | S implementRetirement source 44 "1"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "实行退休制度的国家职责，不指定由哪一机关办理。" }
    | VERB as implementationFrame
      | ADP .adjunction .advmod
        | ADP "依照" =>
            model basisMarker : NormativeBasis := .sourceRequired =>
              { explanation := "把法律及其具体依据接到实行退休制度的条件；存在职责不证明已办妥退休。" }
        | NOUN .obl
          | NOUN "法律" .nmod =>
              use_term constitutionalSupremacy.nationalLawTerm as law =>
                { explanation := "退休制度的具体条件和程序由法律规定。" }
          | VERB "规定" =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art44.legalBasis"⟩ =>
                { explanation := "核对本次实行的制度是否有对应法律依据。" }
      | VERB "实行" =>
          model implementationModality : NKind := .duty =>
            { explanation := "国家有依法实行制度的职责，不能直接视为已经办妥退休。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN
            | NOUN
              | NOUN .adjunction .nmod
                | NOUN
                  | NOUN .adjunction .nmod
                    | NOUN "企业" =>
                        model enterprise : ObjectId := ⟨"cn.constitution.art44.enterprise"⟩ =>
                          { explanation := "没有「国有」限定；须核有关职工是否属于企业组织。" }
                    | NOUN "事业" .conj =>
                        model institution : ObjectId := ⟨"cn.constitution.art44.publicServiceInstitution"⟩ =>
                          { explanation := "事业组织与企业组织并列，不要求同时具有双重任职。" }
                  | NOUN "组织" =>
                      model organizationalScope : ObjectId := ⟨"cn.constitution.art44.employingOrganization"⟩ =>
                        { explanation := "企业与事业共用组织中心语。" }
                | PART "的",
                  { explanation := "两类组织共用职工这一中心词。" }
              | NOUN "职工" =>
                  model employees := supportRest.employee =>
                    { explanation := "职工须属于该类组织；与国家机关工作人员分列。" }
            | CCONJ "和",
              { explanation := "职工与机关工作人员都列入制度范围。" }
            | NOUN .conj
              | NOUN "国家机关" .nmod =>
                  model stateOrgan := oversight.criticizedOrgan =>
                    { explanation := "限定工作人员所在机关。" }
              | NOUN "工作人员" =>
                  model officials := oversight.criticizedOfficial =>
                    { explanation := "核受雇或任职于国家机关，不以职工分支同行为前提。" }
          | PART "的",
            { explanation := "退休制度覆盖前列两类人员。" }
        | NOUN export_term retirementSystemTerm
          | VERB "退休" .compound =>
              model retirement : ObjectId := ⟨"cn.constitution.art44.retirement"⟩ =>
                { explanation := "作为制度调整的退休状态，不带法定退休年龄假设。" }
          | NOUN "制度" =>
              model retirementSystem : ObjectId := ⟨"cn.constitution.art44.retirementSystem"⟩ =>
                { explanation := "两类对象共用退休制度这一中心语；不保证各类具体规定相同。" }
      , { description := "依法实行退休制度，职工与机关工作人员的任职情形分别核对。" }
    | PUNCT "。"
  | S protectRetiredLife source 44 "1" model protection
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN condition retiredPerson
          | VERB "退休" .acl =>
              model actualRetirement := implementRetirement.retirement =>
                { explanation := "须核此人的实际退休身份；不能只据曾属某类单位。" }
          | NOUN "人员" =>
              model retiredPerson : ObjectId := ⟨"cn.constitution.art44.retiredPerson"⟩ =>
                { explanation := "第二句的受保护者。" }
        | PART "的", { explanation := "保障对象是退休人员的生活。", value := .term protectRetiredLife.retiredPerson }
      | NOUN "生活" =>
          model livelihood : ObjectId := ⟨"cn.constitution.art44.livelihood"⟩ =>
            { explanation := "保障标的是退休人员生活，不在本条直接决定待遇数额。" }
    | VERB
      | VERB "受到" => model rightModality : NKind := .right =>
          { explanation := "退休人员生活受保障的权利，分别核对国家和社会的实际保障。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN
            | NOUN "国家" => model state := implementRetirement.state => { explanation := "保障的国家一方。" }
            | CCONJ "和", { explanation := "分别核对国家和社会的保障。", value := .term protectRetiredLife.support }
            | NOUN "社会" .conj =>
                model society : ObjectId := ⟨"cn.constitution.art44.society"⟩ =>
                  { explanation := "社会一方与国家并列；未指定某个组织承担具体款项。" }
          | PART "的", { explanation := "两个主体共享保障这一中心词。", value := .term protectRetiredLife.support }
        | NOUN "保障" =>
            model support : ObjectId := ⟨"cn.constitution.art44.supportForRetiredLife"⟩ =>
              { explanation := "保障是针对退休人员生活的行为，不预判任何一方已经履行。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RetirementAndSupport

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace VerifiedRight44
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence Tests RetirementAndSupport
private def inputsWithoutFirstSource := [GeneralPrinciple.article1,EthnicRelations.article4,RuleOfLaw.article5,
  StateEnterprise.article16,CivicSupervision.article41,RestAndLeave.article43,RetirementAndSupport.article44]
private def inputs : List (Article Edition Label Bindings) := registered_articles%
private def registry44 := (HistoricalCorpus.registryFor inputs).toOption

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let complete ← registry44
  let missing ← (HistoricalCorpus.registryFor inputsWithoutFirstSource).toOption
  let available ← (complete.atEdition (article44.key `implementRetirement) e).toOption
  let absent ← (missing.atEdition (article44.key `implementRetirement) e).toOption
  let actor ← (query available `implementRetirement.state).toOption
  let unavailable ← (query absent `implementRetirement.state).toOption
  return actor.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    unavailable.cursor.objectId.toOption.isNone &&
    available.record.site == absent.record.site).getD false

private def national := CnLawNational.N.Constitution.S001.i_104.rules
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article44] article44).getD []

private structure SystemEvidence where
  actor : ObjectId
  kind : NKind
  law : ObjectId
  basis : ObjectId
  system : ObjectId
  retirement : ObjectId
  roles : List (ObjectId × ObjectId × List ObjectId)

private def systemAt (e : Edition) : Option SystemEvidence := do
  let db ← registry44
  let s ← (db.atEdition (article44.key `implementRetirement) e).toOption
  let p ← (← loc s `implementRetirement.implementationModality).predication.toOption
  let adverb ← (← p.predicate.parent?).role .advmod
  let (prep,reference) ← adverb.adposition .obl
  guard ((← prep.binding).meaning == some (.legalBasis .sourceRequired))
  let [law,provision] ← reference.children | none
  let [.exported link] := law.node.row.grammar.references | none
  let source ← (law.resolve link).toOption
  guard (source.target.edition == e && source.term == `constitutionalSupremacy.nationalLawTerm &&
    law.node.row.grammar.dependency == some .nmod)
  let [possessor,system] ← p.object.children | none
  let term ← (s.term `implementRetirement.retirementSystemTerm).toOption
  guard (term.origin.id == system.id && term.spelling == "退休制度" &&
    possessor.node.row.grammar.dependency == some .nmod)
  let [workers,_] ← possessor.children | none
  let [employee,official] := pieces workers | none
  let [unit,_] ← (← employee.role .nmod).children | none
  let [orgs,head] ← unit.children | none
  let authority ← official.role .nmod
  let work ← system.role .compound
  guard (work.id == (← loc s `implementRetirement.retirement).id)
  return ⟨← idAt p.subject,← p.modality,← idAt law,← idAt provision,← idAt system,← idAt work,
    [(← idAt employee,← idAt head,← (pieces orgs).mapM idAt),
      (← idAt official,← idAt authority,[← idAt authority])]⟩

private structure RetiredLife where
  kind : NKind
  category : ObjectId
  retired : ObjectId
  livelihood : ObjectId
  providers : List ObjectId
  action : ObjectId
  plan : CompiledCondition Facts

private def retiredLife {db : Registry Edition} {k : ProvisionId} (s : Selected db k) : Option RetiredLife := do
  let p ← (← loc s `protectRetiredLife.rightModality).predication.toOption
  let [person,_] ← (← p.subject.role .nmod).children | none
  let condition ← person.role .acl
  guard (condition.id == (← loc s `protectRetiredLife.actualRetirement).id &&
    person.node.row.input == some `protectRetiredLife.retiredPerson &&
    (← person.nominalHead.toOption).id == (← loc s `protectRetiredLife.retiredPerson).id)
  let [providers,_] ← (← p.object.role .nmod).children | none
  let root ← (query s `protectRetiredLife).toOption
  return ⟨← p.modality,← idAt person,← idAt condition,← idAt p.subject,← (pieces providers).mapM idAt,
    ← idAt p.object,← (interpret root).toOption⟩

private def lifeAt (e : Edition) := do
  let db ← registry44
  retiredLife (← (db.atEdition (article44.key `protectRetiredLife) e).toOption)

private def implementationStatus44 (scope : FactStatus) (actor : ObjectId → FactStatus)
    (membership : ObjectId → ObjectId → ObjectId → FactStatus)
    (basis : ObjectId → ObjectId → FactStatus) : Option FactStatus := do

  let info ← systemAt .amended2018
  guard (info.kind == .duty)
  let candidates := info.roles.map fun (job,head,kinds) =>
    FactStatus.any (kinds.map fun kind => membership job kind head)
  return FactStatus.all [scope,actor info.actor,basis info.law info.basis,FactStatus.any candidates]
private def simpleImplementation44 (scope : FactStatus) (actor : ObjectId → FactStatus)
    (membership : ObjectId → ObjectId → FactStatus)
    (basis : ObjectId → ObjectId → FactStatus) : FactStatus :=
  (implementationStatus44 scope actor (fun job kind _ => membership job kind) basis).getD .undetermined

private def crossCheck (edition paragraph : String) : Option Bool := do
  let db ← registry44
  for e in HistoricalCorpus.supportedEditions do
    let s ← (db.atEdition (article44.key `implementRetirement) e).toOption
    if s.record.site.source.provision.edition != edition then continue
    let t ← (db.atEdition (article44.key `protectRetiredLife) e).toOption
    let act ← loc s `implementRetirement.retirement
    let linked ← loc t `protectRetiredLife.actualRetirement
    return s.ref == t.ref && t.record.site.source.provision.edition == edition &&
      s.record.site.source.provision.paragraph == paragraph &&
      (← idAt act) == (← idAt linked) && act.spelling == linked.spelling
  none
#guard
  [("1982-12-04", "1"), ("1988-04-12", "1"),
   ("1993-03-29", "1"), ("1999-03-15", "1"),
   ("2004-03-14", "1"), ("2018-03-11", "1")].all fun (edition, paragraph) =>

    crossCheck edition paragraph == some true
#guard (crossCheck "unregistered" "1").isNone
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard sentences.all (·.source.provision.paragraph == "1")

#guard HistoricalCorpus.supportedEditions.all fun e => (systemAt e).any fun x =>
  (lifeAt e).any fun y => national.map (·.kind) == [x.kind,y.kind]
private def actor (id : ObjectId) : FactStatus :=
  if id == (⟨"cn-prc"⟩ : ObjectId) then .established else .negated
private def membership (worker employer : ObjectId) (status : FactStatus := .established) :
    ObjectId → ObjectId → FactStatus :=
  fun a b => if a == worker && b == employer then status else .negated
private def law (kind prescription : ObjectId) : FactStatus :=
  if kind == (⟨"cn.legal.nationalLaw"⟩ : ObjectId) &&
    prescription == (⟨"cn.constitution.art44.legalBasis"⟩ : ObjectId)
  then .established else .negated
#guard simpleImplementation44 .established actor
  (membership (⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId) (⟨"cn.constitution.art44.enterprise"⟩ : ObjectId)) law == .established
#guard simpleImplementation44 .established actor
  (membership (⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId) (⟨"cn.constitution.art44.publicServiceInstitution"⟩ : ObjectId)) law == .established
#guard simpleImplementation44 .established actor
  (membership (⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId) (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId)) law == .established
#guard simpleImplementation44 .established actor
  (membership (⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId) (⟨"cn.constitution.art44.enterprise"⟩ : ObjectId)) law == .negated
#guard simpleImplementation44 .established actor
  (membership (⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId) (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId)) law == .negated
#guard simpleImplementation44 .established actor
  (membership (⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId) (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId)) (fun _ _ => .undetermined) == .undetermined

#guard HistoricalCorpus.supportedEditions.all fun e => (lifeAt e).any (·.kind == .right)
#guard HistoricalCorpus.supportedEditions.all fun e => (lifeAt e).any (·.livelihood == (⟨"cn.constitution.art44.livelihood"⟩ : ObjectId))
#guard HistoricalCorpus.supportedEditions.all fun e => (lifeAt e).any fun r =>
  r.action == (⟨"cn.constitution.art44.supportForRetiredLife"⟩ : ObjectId) &&
    r.providers == [(⟨"cn-prc"⟩ : ObjectId),(⟨"cn.constitution.art44.society"⟩ : ObjectId)]
private def retiree : ObjectId := ⟨"article44.case.retiree"⟩
private def otherRetiree : ObjectId := ⟨"article44.case.other"⟩
private def nativeProtection44 (who : ObjectId) (scope : FactStatus)
    (retirement : ObjectId → ObjectId → ObjectId → FactStatus)

    (observe : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : Option (FactStatus × List FactStatus) := do
  let r ← lifeAt .amended2018
  let due ← ScopeEvidence.observe r.plan scope [(`protectRetiredLife.retiredPerson,retirement who r.category r.retired)]
  return (due,r.providers.map fun p => observe who p r.livelihood r.action)
private def observedMeasures (subject : ObjectId) (retired stateStatus societyStatus : FactStatus) :=
  (nativeProtection44 subject .established
    (fun who kind action => if who == retiree && kind == (⟨"cn.constitution.art44.retiredPerson"⟩ : ObjectId) &&
      action == (⟨"cn.constitution.art44.retirement"⟩ : ObjectId) then retired else .undetermined)
    (fun who actor target action =>
      if who != retiree || target != (⟨"cn.constitution.art44.livelihood"⟩ : ObjectId) ||
        action != (⟨"cn.constitution.art44.supportForRetiredLife"⟩ : ObjectId) then .undetermined
      else if actor == (⟨"cn-prc"⟩ : ObjectId) then stateStatus
      else if actor == (⟨"cn.constitution.art44.society"⟩ : ObjectId) then societyStatus else .undetermined))
private def evidenceStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard evidenceStatuses.all fun retired => evidenceStatuses.all fun a => evidenceStatuses.all fun b =>
  observedMeasures retiree retired a b == some (retired, [a,b])
#guard observedMeasures otherRetiree .established .established .established ==
  some (.undetermined,[.undetermined,.undetermined])

private def active44 (inputs : FactStatus × FactStatus) := (lifeAt .amended2018).bind fun r =>
  ScopeEvidence.observe r.plan inputs.1 [(`protectRetiredLife.retiredPerson,inputs.2)]
#guard active44 (.established,.established) == some .established
#guard active44 (.established,.undetermined) == some .undetermined
#guard active44 (.established,.negated) == some .negated
#guard HistoricalCorpus.supportedEditions.all fun e => (systemAt e).isSome
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article44] article44 (fun site index =>
  if site.source.quotation.startsWith "国家依照" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun first =>
      geo.text first == "企业事业组织的职工" &&
      geo.positions.any (fun second =>
        geo.text second == "国家机关工作人员" && second.parent == first.parent)
  else true)).isSome
private def governanceEvidence (fact : FactStatus) (lawKey basisKey : ObjectId) : FactStatus :=
  simpleImplementation44 .established actor
    (membership (⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId) (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId))
    (fun l b => if l == lawKey && b == basisKey then fact else .undetermined)
#guard [.established, .negated, .undetermined].all (fun evidence =>
  governanceEvidence evidence (⟨"cn.legal.nationalLaw"⟩ : ObjectId) (⟨"cn.constitution.art44.legalBasis"⟩ : ObjectId) == evidence)
#guard governanceEvidence .established (⟨"cn.constitution.art44.legalBasis"⟩ : ObjectId) (⟨"cn.legal.nationalLaw"⟩ : ObjectId) == .undetermined

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article44] article44 (fun site index =>
  if site.source.quotation.startsWith "国家依照" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.markerUnder "依照法律规定" "依照" &&
    geo.markerUnder "企业事业组织的" "的" &&
    geo.markerUnder "企业事业组织的职工和国家机关工作人员" "和" &&
    geo.markerUnder "企业事业组织的职工和国家机关工作人员的" "的"
  else true)).isSome
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article44] article44 (fun site index =>
  if site.source.quotation.startsWith "退休人员的" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.markerUnder "退休人员的" "的" && geo.markerUnder "国家和社会" "和" &&
    geo.markerUnder "国家和社会的" "的"
  else true)).isSome

#print axioms implementationStatus44
open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article44] article44 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    let p := site.source.provision
    let pair := sentences.filter (·.source.provision.edition == p.edition)
    pair.length == 2 &&
      if site.source.quotation.startsWith "国家依照" then
        groups.contains ["依照", "法律规定"] && groups.contains ["企业", "事业"] &&
        groups.contains ["企业事业", "组织"] &&
        groups.contains ["企业事业组织的职工和国家机关工作人员的", "退休制度"]
      else groups.contains ["退休人员的", "生活"] && groups.contains ["国家", "和", "社会"]
)).isSome

#guard HistoricalCorpus.supportedEditions.all fun e => (systemAt e).any fun r =>
  r.law == (⟨"cn.legal.nationalLaw"⟩ : ObjectId) && r.basis == (⟨"cn.constitution.art44.legalBasis"⟩ : ObjectId)
private def event44 : ObjectId := ⟨"case"⟩
private def unit44 : ObjectId := ⟨"unit"⟩
private def system44 (e who employer role kind : ObjectId) (done : FactStatus) :=
  let member := (fun (event person unit job group head : ObjectId) =>
      if event != event44 || person != retiree || unit != unit44 then .undetermined
      else if job == role && group == kind &&
        head == (if role == (⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId) then (⟨"cn.constitution.art44.employingOrganization"⟩ : ObjectId)
          else (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId)) then .established else .negated)
  let basis := (fun (event system l b : ObjectId) => if event == event44 &&
    system == (⟨"cn.constitution.art44.retirementSystem"⟩ : ObjectId)
      then law l b else .undetermined)
  let performed := (fun (event g system : ObjectId) => if event == event44 && actor g == .established &&
      system == (⟨"cn.constitution.art44.retirementSystem"⟩ : ObjectId) then .established else .undetermined)
  let retired := (fun (event person action : ObjectId) => if event == event44 && person == retiree &&
      action == (⟨"cn.constitution.art44.retirement"⟩ : ObjectId) then done else .undetermined)
  ((do

    let info ← systemAt .amended2018
    let due ← implementationStatus44 .established actor (member e who employer) (basis e info.system)
    return (due,performed e info.actor info.system,retired e who info.retirement)) :
      Option (FactStatus × FactStatus × FactStatus)).getD (.undetermined,.undetermined,.undetermined)

#guard (⟨"cn.constitution.art44.enterprise"⟩ : ObjectId) != (⟨"cn.constitution.art44.publicServiceInstitution"⟩ : ObjectId) && (⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId) != (⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId) && (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId) != (⟨"cn.constitution.art44.enterprise"⟩ : ObjectId) && (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId) != (⟨"cn.constitution.art44.publicServiceInstitution"⟩ : ObjectId)
#guard evidenceStatuses.all fun done =>
  [((⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId), (⟨"cn.constitution.art44.enterprise"⟩ : ObjectId)),
    ((⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId),
    (⟨"cn.constitution.art44.publicServiceInstitution"⟩ : ObjectId)),
    ((⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId),
    (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId))].all fun (role, kind) =>
    let query := fun event person unit => system44 event person unit role kind done
    query event44 retiree unit44 == (.established, .established, done) &&
    query event44 otherRetiree unit44 == (.undetermined, .established, .undetermined) &&
    query unit44 retiree unit44 == (.undetermined, .undetermined, .undetermined) &&
    (query event44 retiree event44).1 == .undetermined
#guard [((⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId), (⟨"cn.constitution.art44.enterprise"⟩ : ObjectId)),
  ((⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId),
  (⟨"cn.constitution.art44.publicServiceInstitution"⟩ : ObjectId)),
  ((⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId),
  (⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId))].all fun (role, kind) =>
  (system44 event44 retiree unit44 role kind .established).1 == .negated
-- 保障只核退休人员身份，履行情况分别取自同一事件中对同一人的保障。
private def security44 (e who : ObjectId) (retired publicAid socialAid : FactStatus) :=
  (nativeProtection44 who .established
    (fun person k act => if e == event44 && person == retiree &&
      k == (⟨"cn.constitution.art44.retiredPerson"⟩ : ObjectId) &&
        act == (⟨"cn.constitution.art44.retirement"⟩ : ObjectId) then retired else .undetermined)
    (fun person g obj act => if e != event44 || person != retiree ||
      obj != (⟨"cn.constitution.art44.livelihood"⟩ : ObjectId) ||
        act != (⟨"cn.constitution.art44.supportForRetiredLife"⟩ : ObjectId) then .undetermined
      else if actor g == .established then publicAid
      else if g == (⟨"cn.constitution.art44.society"⟩ : ObjectId) then socialAid else .undetermined))
#guard evidenceStatuses.all fun r => evidenceStatuses.all fun a => evidenceStatuses.all fun b =>
  security44 event44 retiree r a b == some (r,[a,b])
#guard [(unit44, retiree), (event44, otherRetiree)].all fun (e,p) =>
  security44 e p .established .established .established ==
    some (.undetermined,[.undetermined,.undetermined])

#guard HistoricalCorpus.supportedEditions.all fun e => (lifeAt e).any fun r =>
  r.category == (⟨"cn.constitution.art44.retiredPerson"⟩ : ObjectId) &&
    r.retired == (⟨"cn.constitution.art44.retirement"⟩ : ObjectId)
#guard HistoricalCorpus.supportedEditions.all fun e => (lifeAt e).any fun r =>
  r.plan.inputs == [`protectRetiredLife.retiredPerson] && !r.plan.inputs.contains `protectRetiredLife.actualRetirement
#guard HistoricalCorpus.supportedEditions.all fun e => (do
  let db ← registry44
  let s ← (db.atEdition (article44.key `protectRetiredLife) e).toOption
  changedLabel (← loc s `protectRetiredLife.actualRetirement) (fun g => {g with dependency := some .obj})
    (fun edited => some (retiredLife edited).isSome) : Option Bool) == some true
#guard HistoricalCorpus.supportedEditions.all fun e => (systemAt e).any fun info =>
  info.kind == .duty && info.actor == (⟨"cn-prc"⟩ : ObjectId) &&
    info.law == (⟨"cn.legal.nationalLaw"⟩ : ObjectId) &&
  info.basis == (⟨"cn.constitution.art44.legalBasis"⟩ : ObjectId) &&
    info.system == (⟨"cn.constitution.art44.retirementSystem"⟩ : ObjectId) &&
  info.roles == [((⟨"cn.constitution.art16.congressWorkers"⟩ : ObjectId),(⟨"cn.constitution.art44.employingOrganization"⟩ : ObjectId),
    [(⟨"cn.constitution.art44.enterprise"⟩ : ObjectId),(⟨"cn.constitution.art44.publicServiceInstitution"⟩ : ObjectId)]),
    ((⟨"cn.constitution.art41.stateOfficial"⟩ : ObjectId),(⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId),[(⟨"cn.constitution.art41.stateOrgan"⟩ : ObjectId)])]
end VerifiedRight44
CNLAW-END-TESTS -/
