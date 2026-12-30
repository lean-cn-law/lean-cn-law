import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-! # 地方人大代表的两种选举路径 -/
namespace CnLaw.Semantics.Constitution.LocalDeputyElections
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article97
  retained_from .enacted1982
  source 97
  where
  | S localElection source "1"
    | S as electionFrames
      | S
        | NOUN .nsubj
          | NOUN .nmod
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "省" =>
                    model province := ordinaryLocal.province =>
                      { explanation := "本项按省类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "直辖市" .conj =>
                    use_term divisionOutline.municipalityTerm =>
                      model municipality := ordinaryLocal.municipality =>
                        { explanation := "本项按直辖市类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN .conj
                  | VERB .adjunction .acl
                    | VERB "设" => model partition := cityDivision.divide => { explanation := "市是否设区，需按当时实际情况核证。" }
                    | NOUN "区" .obj => model districts := cityDivision.district => { explanation := "市所设的区，不是自治区域。" }
                    | PART "的", { explanation := "只修饰本项的市。" }
                  | NOUN "市" =>
                      model city := divisionOutline.kindCity =>
                        { explanation := "保留设区条件，不从市名推断级别。" }
              | PART "的", { explanation := "本组限定代表所属的人大。" }
            | NOUN "人民代表大会" => model upper := ordinaryLocal.congress => { explanation := "被选代表所属机关。" }
          | NOUN "代表" export_term localDeputyTerm =>
              model deputy : ObjectId := ⟨"cn.role.localCongress.deputy"⟩ =>
                { explanation := "本条为地方人大代表，不能沿用第五十九条限定全国人大的代表身份。" }
        | VERB
          | ADP .adjunction .obl
            | ADP "由", { explanation := "指明选举机关。", value := .term localElection.electorCongress }
            | NOUN .obl
              | NOUN .adjunction .nmod
                | NOUN "下一级" =>
                    model immediatelyBelow : ObjectId := ⟨"relation.administration.immediateLower"⟩ =>
                      { explanation := "只取相对被选机关的下一级，不包括任意下级。" }
                | PART "的", { explanation := "下一级限定选举机关。", value := .term localElection.immediatelyBelow }
              | NOUN "人民代表大会" =>
                  model electorCongress := ordinaryLocal.congress =>
                    { explanation := "执行选举的人大，需另证层级关系。" }
          | VERB "选举" export_term localElectionTerm =>
              model elect : ObjectId := ⟨"cn.action.electLocalDeputy"⟩ =>
                { explanation := "地方代表选举，区别于第五十九条全国人大代表的选举。" }
      | PUNCT "；"
      | S .conj
        | NOUN .nsubj
          | NOUN .nmod
            | NOUN .adjunction .nmod
              | NOUN
                | NOUN "县" =>
                    model county := ordinaryLocal.county =>
                      { explanation := "本项按县类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN .conj
                  | VERB .adjunction .acl .not .all
                    | ADV "不", { explanation := "只否定设区，不否定选举。" }
                    | VERB "设" => model partitionDirect := cityDivision.divide => { explanation := "市是否设区，需按当时实际情况核证。" }
                    | NOUN "区" .obj => model districtsDirect := cityDivision.district => { explanation := "市所设的区，不是自治区域。" }
                    | PART "的", { explanation := "只修饰本项的市。" }
                  | NOUN "市" =>
                      model unpartitionedCity := divisionOutline.kindCity =>
                        { explanation := "保留设区条件，不从市名推断级别。" }
                | PUNCT "、"
                | NOUN "市辖区" .conj =>
                    model district := ordinaryLocal.district =>
                      { explanation := "本项按市辖区类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "乡" .conj =>
                    model township := ordinaryLocal.township =>
                      { explanation := "本项按乡类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "民族乡" .conj =>
                    use_term divisionOutline.ethnicTownshipTerm =>
                      model ethnicTownship := ordinaryLocal.ethnicTownship =>
                        { explanation := "本项按民族乡类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "镇" .conj =>
                    model town := ordinaryLocal.town =>
                      { explanation := "本项按镇类别适用，未另加设区条件。" }
              | PART "的", { explanation := "仅本组由选民直接选举。" }
            | NOUN "人民代表大会" =>
                model lower := ordinaryLocal.congress =>
                  { explanation := "直接选举的代表所属的人大。" }
          | NOUN "代表" =>
              use_term localElection.localDeputyTerm as directDeputy =>
                { explanation := "同一地方代表角色，产生路径不同。" }
        | VERB
          | ADP .adjunction .obl
            | ADP "由", { explanation := "引出选民。", value := .term localElection.voters }
            | NOUN "选民" .obl export_term votersTerm =>
                model voters : ObjectId := ⟨"cn.role.elector"⟩ =>
                  { explanation := "需要选民资格，不把所有公民自动当作选民。" }
          | ADV "直接" .advmod => model direct : ObjectId := ⟨"cn.election.direct"⟩ => { explanation := "只修饰选民选举分支。" }
          | VERB "选举" =>
              use_term localElection.localElectionTerm as directElection =>
                { explanation := "选举行为，未据此认定已经当选。" }
    | PUNCT "。"

  | S localQuota source "2"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        , {  adjunctDistribution := .distributive }
        | NOUN "地方各级人民代表大会" =>
            use_term powerOrgans.localCongressTerm as owner =>
              { explanation := "两个事项都限定在地方人大。" }
      | NOUN
        | NOUN "代表名额" =>
            model quota := reservation.numbers =>
              { explanation := "沿用名额这一事项，主体由本句限定。" }
        | CCONJ "和"
        | NOUN "代表产生办法" .conj =>
            model method := reservation.method =>
              { explanation := "另须核对产生办法的法源。" }
    | VERB as regulate
      | ADP .adjunction .obl
        | ADP "由", { explanation := "法律保留。" }
        | NOUN "法律" .obl =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "须有法律规定。" }
      | VERB "规定" => model prescribe := CnLaw.Semantics.Constitution.CongressComposition.reservation.prescribe => { explanation := "不从产生办法推出具体名额。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalDeputyElections

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.ConstituencyEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace DelegationTest97
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalDeputyElections
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  LocalInstitutions.article95,
  LocalDeputyElections.article97,
  StateInstitution.article112]
private def registry := (HistoricalCorpus.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001

#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article97] article97 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_210.rules.map (·.kind) == [.procedure,.procedure] && rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_210.rules else i_211.rules
      String.join (rules.map (·.quote)) == r.source.quotation

private def route97? (e : Edition) (area : ObjectId) (districts : Option Bool) :
    Option ((ObjectRef ⊕ ObjectId) × ObjectId) := do
  let source ← ((← registry).atEdition (article97.key `localElection) e).toOption
  let (actor,mode,_,_,_) ← ConstituencyEvidence.electionScope (← loc source `localElection.electionFrames) area districts
  match actor with
  | .category .. => return (Sum.inl actor,mode)
  | .object person => return (Sum.inr person,mode)
  | .unidentified => none

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
    .amended1999,.amended2004,.amended2018].all fun edition =>
  let path := fun area flag => route97? edition area flag
  let via := some ((Sum.inl (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩) : ObjectRef ⊕ ObjectId), (⟨"relation.administration.immediateLower"⟩ : ObjectId))
  let direct := some ((Sum.inr ⟨"cn.role.elector"⟩ : ObjectRef ⊕ ObjectId), (⟨"cn.election.direct"⟩ : ObjectId))
  [(⟨"cn.category.administrative-division.province"⟩ : ObjectId), (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId)].all (fun k => path k none == via) &&
    [(⟨"cn.category.administrative-division.county"⟩ : ObjectId), (⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId), (⟨"cn.category.administrative-division.township"⟩ : ObjectId),
      (⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId), (⟨"cn.category.administrative-division.town"⟩ : ObjectId)].all (fun k => path k none == direct) &&
    path (⟨"cn.category.administrative-division.city"⟩ : ObjectId) none == none && path (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (some true) == via &&
    path (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (some false) == direct && path (⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId) none == none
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
  let .ok source := db.atEdition (article97.key `localElection) .amended2018 | return false
  let some frames := loc source `localElection.electionFrames | return false
  let reading := stated source
  let act : ObjectId := ⟨"cn.action.electLocalDeputy"⟩
  let row : CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, act, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := ConstituencyEvidence.election ⟨20201201, [⟨act, [reading], []⟩], [row], fun _ _ => true⟩ frames
    (⟨"cn.category.administrative-division.city"⟩ : ObjectId)
  return query (some false) event actor body person == some true &&
    query (some true) event actor body person == none &&
    query (some false) event body actor person == none &&
    query (some false) ⟨"other.event"⟩ actor body person == none &&
    query (some false) event actor body actor == none

private def subjects {db : Registry Edition} {k : ProvisionId} (s : Selected db k) :
    Option (ObjectRef × List ObjectId × ObjectId × ObjectId) := do
  let subject ← (← loc s `localQuota).role .nsubj
  let frame ← loc s `localQuota.regulate
  let (_,law) ← (← frame.role .obl).adposition .obl
  guard ((← subject.role .nmod).node.row.grammar.distribution == .distributive)
  return (← refAt (← subject.role .nmod), ← (pieces subject).mapM idAt,
    ← idAt law, ← idAt (← frame.head))

#guard HistoricalCorpus.supportedEditions.all fun edition => (show Option Bool from do
  let s ← ((← registry).atEdition (article97.key `localQuota) edition).toOption
  return subjects s == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩,
    [⟨"cn.election.deputyQuota"⟩,⟨"cn.election.selectionMethod"⟩],
    ⟨"cn.constitution.art5.nationalLaw"⟩,⟨"cn.constitution.art59.prescribe"⟩)) == some true

#guard HistoricalCorpus.supportedEditions.all fun edition => (show Option Bool from do
  let s ← ((← registry).atEdition (article97.key `localQuota) edition).toOption
  let (.category sys kind,matters,form,action) ← subjects s | none
  let [quota,method] := matters | none
  let reading := stated s
  let provision : ObjectId := ⟨"fixture.provision"⟩
  let observe (matter : ObjectId) (value : Bool) : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    let roles : List (ObjectId × ObjectId) := [(⟨"role.provision"⟩,provision),
      (⟨"role.organSystem"⟩,⟨"cn.classification.state-organ"⟩),
      (⟨"role.organKind"⟩,⟨"prc.local_people_congress"⟩),
      (⟨"role.form"⟩,form),(⟨"role.subject"⟩,matter)]
    ⟨fun role => roles.lookup role,
      ⟨provision,[],[⟨provision,action,value,⟨fun d => d == 20201201⟩,.recorded reading.source⟩]⟩⟩
  let query (day : Nat) (matter source : ObjectId) (records : List (RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText)) : Option Bool := do
    guard (matters.contains matter)
    let facts : RelationClaims.EvidenceAt Nat := ⟨day,[⟨action,[reading],[]⟩],records,fun _ _ => true⟩
    facts.answer action [(⟨"role.provision"⟩,source),(⟨"role.organSystem"⟩,sys),
      (⟨"role.organKind"⟩,kind),(⟨"role.form"⟩,form),(⟨"role.subject"⟩,matter)]
  let first := observe quota true
  let second := observe method false
  return query 20201201 quota provision [first,second] == some true &&
    query 20201201 method provision [first,second] == some false &&
    query 20201201 method provision [first] == none &&
    query 20201201 ⟨"not.listed"⟩ provision [first,second] == none &&
    query 20201202 quota provision [first] == none &&
    query 20201201 quota ⟨"another.provision"⟩ [first] == none) == some true

end DelegationTest97
CNLAW-END-TESTS -/
