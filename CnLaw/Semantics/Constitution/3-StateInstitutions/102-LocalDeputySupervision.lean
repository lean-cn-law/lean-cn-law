import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方代表的监督主体及罢免对象 -/
namespace CnLaw.Semantics.Constitution.LocalDeputySupervision
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article102
  retained_from .enacted1982
  source 102
  where

  | S localSupervision source "1"
    -- AI 层级原文：句子｜省、直辖市、设区的市的人民代表大会代表受原选举单位的监督；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督。
    | S as supervisionFrames
      -- AI 层级原文：从句｜省、直辖市、设区的市的人民代表大会代表受原选举单位的监督；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督
      | S  -- AI 层级原文：从句｜省、直辖市、设区的市的人民代表大会代表受原选举单位的监督
        | NOUN .nsubj  -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会代表
          | NOUN .nmod
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、直辖市、设区的市的
              | NOUN  -- AI 层级原文：名词短语｜省、直辖市、设区的市
                | NOUN "省" => model province := localElection.province => { explanation := "沿用第九十七条的省范围。" }
                | PUNCT "、"
                | NOUN "直辖市" .conj =>
                    use_term divisionOutline.municipalityTerm =>
                      model municipality := localElection.municipality =>
                        { explanation := "沿用第九十七条的直辖市范围。" }
                | PUNCT "、"
                | NOUN .conj
                  | VERB .adjunction .acl
                    | VERB "设" => model partition := cityDivision.divide => { explanation := "同一实际设区事实。" }
                    | NOUN "区" .obj => model districts := cityDivision.district => { explanation := "市所设的区。" }
                    | PART "的"
                  | NOUN "市" =>
                      model city := localElection.city => { explanation := "沿用第九十七条的市类别；限制由本句从句给出。" }
              | PART "的", { explanation := "区域限定本组代表所属的人大。" }
            | NOUN "人民代表大会" => model unitBody := ordinaryLocal.congress => { explanation := "地方人大。" }
          | NOUN "代表" => use_term localElection.localDeputyTerm as unitDeputy => { explanation := "受监督的代表。" }
        | VERB  -- AI 层级原文：动词短语｜受原选举单位的监督
          | VERB "受" => model unitPassive : ObjectId := ⟨"relation.passive"⟩ => { explanation := "代表为受监督者。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜原选举单位的监督
            | NOUN .adjunction .nmod
              | NOUN "原选举单位" =>
                  use_term publicContact.electingUnitTerm as unitActor =>
                    { explanation := "须是选出本代表的单位。" }
              | PART "的", { explanation := "标明监督主体。", value := .term localSupervision.unitActor }
            | NOUN "监督" => model unitInspect := supervision.inspect => { explanation := "不等同已经罢免。" }
      | PUNCT "；"
      | S .conj  -- AI 层级原文：从句｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督
        | NOUN .nsubj  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表
          | NOUN .nmod
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县、不设区的市、市辖区、乡、民族乡、镇的
              | NOUN  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇
                | NOUN "县" => model county := localElection.county => { explanation := "沿用第九十七条的县范围。" }
                | PUNCT "、"
                | NOUN .conj
                  | VERB .adjunction .acl .not .all
                    | ADV "不", { explanation := "只否定设区，不否定监督。" }
                    | VERB "设" => model partitionDirect := cityDivision.divide => { explanation := "同一实际设区事实。" }
                    | NOUN "区" .obj => model districtsDirect := cityDivision.district => { explanation := "市所设的区。" }
                    | PART "的"
                  | NOUN "市" =>
                      model unpartitionedCity := localElection.unpartitionedCity =>
                        { explanation := "沿用第九十七条的市类别；本句从句否定设区。" }
                | PUNCT "、"
                | NOUN "市辖区" .conj =>
                    model district := localElection.district =>
                      { explanation := "沿用第九十七条的市辖区范围。" }
                | PUNCT "、"
                | NOUN "乡" .conj =>
                    model township := localElection.township =>
                      { explanation := "沿用第九十七条的乡范围。" }
                | PUNCT "、"
                | NOUN "民族乡" .conj =>
                    use_term divisionOutline.ethnicTownshipTerm =>
                      model ethnicTownship := localElection.ethnicTownship =>
                        { explanation := "沿用第九十七条的民族乡范围。" }
                | PUNCT "、"
                | NOUN "镇" .conj => model town := localElection.town => { explanation := "沿用第九十七条的镇范围。" }
              | PART "的", { explanation := "区域限定本组代表所属的人大。" }
            | NOUN "人民代表大会" => model voterBody := ordinaryLocal.congress => { explanation := "地方人大。" }
          | NOUN "代表" => use_term localElection.localDeputyTerm as voterDeputy => { explanation := "受监督的代表。" }
        | VERB  -- AI 层级原文：动词短语｜受选民的监督
          | VERB "受" => model voterPassive : ObjectId := ⟨"relation.passive"⟩ => { explanation := "代表为受监督者。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜选民的监督
            | NOUN .adjunction .nmod
              | NOUN "选民" => use_term localElection.votersTerm as voterActor => { explanation := "本组由选民监督。" }
              | PART "的", { explanation := "标明监督主体。", value := .term localSupervision.voterActor }
            | NOUN "监督" => model voterInspect := supervision.inspect => { explanation := "不等同已经罢免。" }
    | PUNCT "。"

  | S localRecall source "2"
    -- AI 层级原文：句子｜地方各级人民代表大会代表的选举单位和选民有权依照法律规定的程序罢免由他们选出的代表。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜地方各级人民代表大会代表的选举单位和选民
      , { description := "后文他们的实际先行词。", syntaxRef := some `electoralSubjects }
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜地方各级人民代表大会代表的
        , { description := "两类主体均由选出的地方人大代表限定。", adjunctDistribution := .distributive }
        | NOUN "地方各级人民代表大会" .nmod =>
            use_term powerOrgans.localCongressTerm as body =>
              { explanation := "限定代表所属机关。" }
        | NOUN "代表" => use_term localElection.localDeputyTerm as seat => { explanation := "与后文代表同一身份。" }
        | PART "的", { explanation := "限定两类选举主体。", value := .term localRecall.seat }
      | NOUN  -- AI 层级原文：名词短语｜选举单位和选民
        | NOUN "选举单位" => model unit := localSupervision.unitActor => { explanation := "须另核选举关联。" }
        | CCONJ "和"
        | NOUN "选民" .conj =>
            use_term localElection.votersTerm as voters =>
              { explanation := "不因具有选民资格即可罢免任意代表。" }
    | VERB as recallFrame  -- AI 层级原文：动词短语｜有权依照法律规定的程序罢免由他们选出的代表
      | AUX "有权" .aux => model powerKind := (.power : NKind) => { explanation := "职权不等于已行使。" }
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
        | ADP "依照", { explanation := "修饰罢免。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律规定的程序
          | NOUN "法律" .nmod =>
              use_term constitutionalSupremacy.nationalLawTerm as statute =>
                { explanation := "程序依据。" }
          | VERB "规定的" .acl => model prescribe := recallPower.prescribe => { explanation := "限定程序。" }
          | NOUN "程序" => model procedure := recallPower.procedure => { explanation := "须核本次罢免的程序。" }
      | VERB "罢免" => model remove := recallPower.remove => { explanation := "与监督分开。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜由他们选出的代表
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜由他们选出的
          | ADP "由", { explanation := "引出选举主体。", value := .term localRecall.elect }
          | PRON "他们" =>
              model who : ReferentConstraint := (.sameFromSource `electoralSubjects) =>
                { explanation := "回指本句实际选举单位与选民主体组，不合并其独立身份。" }
          | VERB "选出" => model elect := localElection.elect => { explanation := "核对第九十七条选举事实。" }
          | PART "的", { explanation := "限定罢免对象。", value := .term localRecall.elect }
        | NOUN "代表" => use_term localElection.localDeputyTerm as target => { explanation := "不能跨人替代。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalDeputySupervision

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«077-DeputySupervisionAndRecall»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«102-LocalDeputySupervision»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.ConstituencyEvidence
import CnLaw.Kernel.Syntax.Tree.Predication

namespace DelegationTest102
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalDeputySupervision
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  DeputyDuties.article76,
  DeputySupervisionAndRecall.article77,
  LocalInstitutions.article95,
  LocalDeputyElections.article97,
  LocalDeputySupervision.article102,
  StateInstitution.article112]
private def registry := (History.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001

open CnLaw.Semantics.Constitution.LocalDeputyElections
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article102] article102 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_220.rules.map (·.kind) == [.duty,.duty] && i_221.rules.map (·.kind) == [.power] &&
    rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_220.rules else i_221.rules
      String.join (rules.map (·.quote)) == r.source.quotation

private def supervisor102? {db : Registry Edition} {k : ProvisionId} (source : Selected db k)
    (area : ObjectId) (districts : Option Bool) : Option (ObjectId × ObjectId × ObjectRef × ObjectId) := do
  let clauses ← loc source `localSupervision.supervisionFrames
  let (verb,owner,seat) ← ConstituencyEvidence.branch clauses area districts
  let target ← verb.role .obj
  return (← idAt (← target.role .nmod), ← idAt target, owner, seat)

private def electors {db : Registry Edition} {k : ProvisionId} (source : Selected db k) :
    Option (List (Cursor source)) := do
  let pronoun ← loc source `localRecall.who
  let some (.referentConstraint (.sameFromSource name)) := (← pronoun.binding).meaning | none
  let group ← (source.syntaxEndpoint name).toOption
  let subject ← (← loc source `localRecall).role .nsubj
  let relative ← (← (← loc source `localRecall.recallFrame).role .obj).role .acl
  guard ((← subject.role .nmod).node.row.grammar.distribution == .distributive &&
    subject.id == group.id && group.id < pronoun.id &&
    relative.node.start <= pronoun.id && pronoun.id < relative.id)
  return (← group.projectedGroup).members

private def recall102 (edition : CnLaw.Semantics.Constitution.Edition)
    (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (area : ObjectId) (districts : Option Bool) (actorKind actor body deputy election recallEvent : ObjectId) :
    Option (NKind × Option Bool × Option Bool) := do
  let db ← registry
  let supervision ← (db.atEdition (article102.key `localSupervision) edition).toOption
  let electionSource ← (db.atEdition (article97.key `localElection) edition).toOption
  let recallSource ← (db.atEdition (article102.key `localRecall) edition).toOption
  let (expected,inspect,organ,position) ← supervisor102? supervision area districts
  let actors ← (← electors recallSource).mapM idAt
  let pred ← (← loc recallSource `localRecall.remove).predication.toOption
  let mode ← pred.modality
  let action ← idAt pred.predicate
  let frame ← loc recallSource `localRecall.recallFrame
  let program ← (← frame.role .advmod).role .obl
  let proc ← idAt program
  let statute ← idAt (← program.role .nmod)
  let selected ← loc electionSource `localElection.electionFrames
  let (_,_,bodyKind,seat,act) ← ConstituencyEvidence.electionScope selected area districts
  guard (expected == actorKind && actors.contains actorKind &&
    actors == (← (pieces pred.subject).mapM idAt) && idAt pred.object == some position &&
    refAt (← loc recallSource `localRecall.body) == some organ && organ == bodyKind && seat == position &&
    idAt (← loc recallSource `localRecall.elect) == some act && inspect == ⟨"cn.constitution.art77.inspect"⟩)
  return (mode,ConstituencyEvidence.election facts selected area districts election actor body deputy,
    facts.answer proc [(⟨"role.event"⟩,recallEvent),(⟨"role.action"⟩,action),
      (⟨"role.actor"⟩,actor),(⟨"role.body"⟩,body),(⟨"role.target"⟩,deputy),
      (⟨"role.statute"⟩,statute)])

#guard History.supportedEditions.all fun edition => (show Option Bool from do
  let s ← ((← registry).atEdition (article102.key `localSupervision) edition).toOption
  let query := fun area flag => (supervisor102? s area flag).map (·.1)
  let unit := some (⟨"cn.constitution.art76.electingUnit"⟩ : ObjectId)
  let voters := some (⟨"cn.role.elector"⟩ : ObjectId)
  return query (⟨"cn.category.administrative-division.province"⟩ : ObjectId) none == unit && query (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId) none == unit &&
    query (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (some true) == unit && query (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (some false) == voters &&
    query (⟨"cn.category.administrative-division.city"⟩ : ObjectId) none == none &&
    [(⟨"cn.category.administrative-division.county"⟩ : ObjectId), (⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId), (⟨"cn.category.administrative-division.township"⟩ : ObjectId),
      (⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId), (⟨"cn.category.administrative-division.town"⟩ : ObjectId)].all (fun k => query k none == voters)) == some true
#guard Id.run do
  let event : ObjectId := ⟨"test.election"⟩
  let actor : ObjectId := ⟨"test.elector"⟩
  let body : ObjectId := ⟨"test.body"⟩
  let person : ObjectId := ⟨"test.candidate"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩, event), (⟨"role.actor"⟩, actor),
    (⟨"role.actorKind"⟩, ⟨"cn.role.elector"⟩), (⟨"role.mode"⟩, ⟨"cn.election.direct"⟩),
    (⟨"role.body"⟩, body), (⟨"role.bodySystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.bodyKind"⟩, ⟨"prc.local_people_congress"⟩),
    (⟨"role.areaKind"⟩, (⟨"cn.category.administrative-division.city"⟩ : ObjectId)), (⟨"role.candidate"⟩, person),
    (⟨"role.position"⟩, ⟨"cn.role.localCongress.deputy"⟩)]
  let some db := registry | return false
  let .ok electionSource := db.atEdition (article97.key `localElection) .amended2018 | return false
  let reading := stated electionSource
  let act : ObjectId := ⟨"cn.action.electLocalDeputy"⟩
  let row : CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, act, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let removal : ObjectId := ⟨"test.removal"⟩
  let proc : ObjectId := ⟨"cn.constitution.art77.procedure"⟩
  let removalRoles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩, removal),
    (⟨"role.action"⟩, ⟨"cn.constitution.art77.remove"⟩), (⟨"role.actor"⟩, actor),
    (⟨"role.body"⟩, body), (⟨"role.target"⟩, person),
    (⟨"role.statute"⟩, ⟨"cn.constitution.art5.nationalLaw"⟩)]
  let .ok recallSource := db.atEdition (article102.key `localRecall) .amended2018 | return false
  let basis := stated recallSource
  let record : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => removalRoles.lookup role,
      ⟨removal, [], [⟨removal, proc, true, ⟨fun d => d == 20201201⟩, .recorded basis.source⟩]⟩⟩
  let query := fun flag a p => recall102 .amended2018
    ⟨20201201, [⟨act, [reading], []⟩, ⟨proc, [basis], []⟩], [row, record], fun _ _ => true⟩
    (⟨"cn.category.administrative-division.city"⟩ : ObjectId) flag ⟨"cn.role.elector"⟩ a body p
  return query (some false) actor person event removal == some (.power, some true, some true) &&
    query (some false) actor person event event == some (.power, some true, none) &&
    query (some false) actor person removal removal == some (.power, none, some true) &&
    query (some false) actor actor event removal == some (.power, none, none) &&
    query (some false) person person event removal == some (.power, none, none) &&
    query (some true) actor person event removal == none

-- Read the actual selected supervising clause and citing recall source in
-- each edition. No function-valued model fields are synthesized.
#guard History.supportedEditions.all fun edition => (show Option Bool from do
  let s ← ((← registry).atEdition (article102.key `localRecall) edition).toOption
  let group ← electors s
  let ids ← group.mapM idAt
  let original : ObjectId := ⟨"cn.constitution.art76.electingUnit"⟩
  return ids == [original,⟨"cn.role.elector"⟩] && (group.map (·.id)).eraseDups.length == 2 &&
    ids.map (fun member => if member == original then FactStatus.established else .undetermined) ==
      [.established,.undetermined]) == some true

#guard History.supportedEditions.all fun edition => Id.run do
  let some db := registry | return false
  let .ok source := db.atEdition (article102.key `localSupervision) edition | return false
  let .ok citing := db.atEdition (article102.key `localRecall) edition | return false
  return source.record.site.source.provision.edition == citing.record.site.source.provision.edition &&
    (supervisor102? source (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (some false)).map (·.1) == some ⟨"cn.role.elector"⟩ &&
    (supervisor102? source (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (some true)).map (·.1) ==
      some ⟨"cn.constitution.art76.electingUnit"⟩ &&
    (supervisor102? source (⟨"cn.category.administrative-division.city"⟩ : ObjectId) none).isNone

#guard [Edition.enacted1982,.amended2018].all fun e => (show Option Bool from do
  let source ← ((← registry).atEdition (article102.key `localSupervision) e).toOption
  let area : ObjectId := (⟨"cn.category.administrative-division.province"⟩ : ObjectId)
  let rows := source.record.tree.rows.map fun row =>
    if row.grammar.dependency == some .nsubj then {row with grammar := {row.grammar with dependency := some .obl}}
    else row
  let wrong ← certify rows
  guard ((supervisor102? source area none).isSome && !validate source source.record.site rows &&
    source.record.tree.index.text == wrong.index.text)
  let (vp,_,_) ← ConstituencyEvidence.branch (← loc source `localSupervision.supervisionFrames) area none
  let subject ← (← vp.parent?).role .nsubj
  changedLabel subject (fun g => {g with dependency := some .obl}) (fun alt =>
    some (supervisor102? alt area none).isSome)) == some true

end DelegationTest102
CNLAW-END-TESTS -/
