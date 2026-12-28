import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»

/-! # 地方人大代表的两种选举路径 -/
namespace CnLaw.Semantics.Constitution.LocalDeputyElections
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.CongressComposition

formalized_article article97
  retained_from .enacted1982
  source 97
  where
  | S localElection source "1"
    -- AI 层级原文：句子｜省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。
    | S as electionFrames
      -- AI 层级原文：从句｜省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举
      | S  -- AI 层级原文：从句｜省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举
        | NOUN .nsubj  -- AI 层级原文：名词短语｜省、直辖市、设区的市的人民代表大会代表
          | NOUN .nmod
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、直辖市、设区的市的
              | NOUN  -- AI 层级原文：名词短语｜省、直辖市、设区的市
                | NOUN "省" =>
                    model province : ObjectId := ordinaryLocal.province =>
                      { explanation := "本项按省类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "直辖市" .conj =>
                    use_term divisionOutline.municipalityTerm =>
                      model municipality : ObjectId := ordinaryLocal.municipality =>
                        { explanation := "本项按直辖市类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN .conj  -- AI 层级原文：名词短语｜设区的市
                  | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜设区的
                    | VERB "设" => model partition := cityDivision.divide => { explanation := "市是否设区，需按当时实际情况核证。" }
                    | NOUN "区" .obj => model districts := cityDivision.district => { explanation := "市所设的区，不是自治区域。" }
                    | PART "的", { explanation := "只修饰本项的市。" }
                  | NOUN "市" =>
                      model city : ObjectId := divisionOutline.kindCity =>
                        { explanation := "保留设区条件，不从市名推断级别。" }
              | PART "的", { explanation := "本组限定代表所属的人大。" }
            | NOUN "人民代表大会" => model upper := ordinaryLocal.congress => { explanation := "被选代表所属机关。" }
          | NOUN "代表" export_term localDeputyTerm =>
              model deputy : ObjectId := ⟨"cn.role.localCongress.deputy"⟩ =>
                { explanation := "本条为地方人大代表，不能沿用第五十九条限定全国人大的代表身份。" }
        | VERB  -- AI 层级原文：动词短语｜由下一级的人民代表大会选举
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由下一级的人民代表大会
            | ADP "由", { explanation := "指明选举机关。", value := .term localElection.electorCongress }
            | NOUN .obl  -- AI 层级原文：名词短语｜下一级的人民代表大会
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜下一级的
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
      | S .conj  -- AI 层级原文：从句｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举
        | NOUN .nsubj  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表
          | NOUN .nmod
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县、不设区的市、市辖区、乡、民族乡、镇的
              | NOUN  -- AI 层级原文：名词短语｜县、不设区的市、市辖区、乡、民族乡、镇
                | NOUN "县" =>
                    model county : ObjectId := ordinaryLocal.county =>
                      { explanation := "本项按县类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN .conj  -- AI 层级原文：名词短语｜不设区的市
                  | VERB .adjunction .acl .not .all  -- AI 层级原文：动词短语·修饰｜不设区的
                    | ADV "不", { explanation := "只否定设区，不否定选举。" }
                    | VERB "设" => model partitionDirect := cityDivision.divide => { explanation := "市是否设区，需按当时实际情况核证。" }
                    | NOUN "区" .obj => model districtsDirect := cityDivision.district => { explanation := "市所设的区，不是自治区域。" }
                    | PART "的", { explanation := "只修饰本项的市。" }
                  | NOUN "市" =>
                      model unpartitionedCity : ObjectId := divisionOutline.kindCity =>
                        { explanation := "保留设区条件，不从市名推断级别。" }
                | PUNCT "、"
                | NOUN "市辖区" .conj =>
                    model district : ObjectId := ordinaryLocal.district =>
                      { explanation := "本项按市辖区类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "乡" .conj =>
                    model township : ObjectId := ordinaryLocal.township =>
                      { explanation := "本项按乡类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "民族乡" .conj =>
                    use_term divisionOutline.ethnicTownshipTerm =>
                      model ethnicTownship : ObjectId := ordinaryLocal.ethnicTownship =>
                        { explanation := "本项按民族乡类别适用，未另加设区条件。" }
                | PUNCT "、"
                | NOUN "镇" .conj =>
                    model town : ObjectId := ordinaryLocal.town =>
                      { explanation := "本项按镇类别适用，未另加设区条件。" }
              | PART "的", { explanation := "仅本组由选民直接选举。" }
            | NOUN "人民代表大会" =>
                model lower := ordinaryLocal.congress =>
                  { explanation := "直接选举的代表所属的人大。" }
          | NOUN "代表" =>
              use_term localElection.localDeputyTerm as directDeputy =>
                { explanation := "同一地方代表角色，产生路径不同。" }
        | VERB  -- AI 层级原文：动词短语｜由选民直接选举
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由选民
            | ADP "由", { explanation := "引出选民。", value := .term localElection.voters }
            | NOUN "选民" .obl export_term votersTerm =>
                model voters : ObjectId := ⟨"cn.role.elector"⟩ =>
                  { explanation := "需要选民资格，不把所有公民自动当作选民。" }
          | ADV "直接" .advmod => model direct : ObjectId := ⟨"cn.election.direct"⟩ => { explanation := "只修饰选民选举分支。" }
          | VERB "选举" =>
              use_term localElection.localElectionTerm as directElection =>
                { explanation := "选举行为，未据此认定已经当选。" }
    | PUNCT "。"

  | S localQuota source "2"  -- AI 层级原文：句子｜地方各级人民代表大会代表名额和代表产生办法由法律规定。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜地方各级人民代表大会代表名额和代表产生办法
      | NOUN .adjunction .nmod
        , { description := "", adjunctDistribution := .distributive }
        | NOUN "地方各级人民代表大会" =>
            use_term powerOrgans.localCongressTerm as owner =>
              { explanation := "两个事项都限定在地方人大。" }
      | NOUN  -- AI 层级原文：名词短语｜代表名额和代表产生办法
        | NOUN "代表名额" =>
            model quota := reservation.numbers =>
              { explanation := "沿用名额这一事项，主体由本句限定。" }
        | CCONJ "和"
        | NOUN "代表产生办法" .conj =>
            model method := reservation.method =>
              { explanation := "另须核对产生办法的法源。" }
    | VERB as regulate  -- AI 层级原文：动词短语｜由法律规定
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由法律
        | ADP "由", { explanation := "法律保留。" }
        | NOUN "法律" .obl =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "须有法律规定。" }
      | VERB "规定" => model prescribe := reservation.prescribe => { explanation := "不从产生办法推出具体名额。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalDeputyElections

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalDeputyElections
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article97.reviewProjection.get.sentences
  rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_210.rules.map (·.kind) == [.procedure,.procedure] && rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_210.rules else i_211.rules
      String.join (rules.map (·.quote)) == String.join r.tree.tokens
private def source97? (edition : CnLaw.Semantics.Constitution.Edition) : Option NativeSentenceSource := do
  let [source] := (article97.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "1") | none
  return source
private def selection97 (area : ObjectId) (districts : Option Bool) : QualifiedPredicateBranchCase :=
  { argumentRole := .nsubj, ownerRoles := [.nmod], qualificationRole := .nmod,
    qualification := {
      candidate := area
      member := fun b k => CnLaw.Organization.FactStatus.ofBool (b.value == some k)
      modifier := fun _ _ _ => .undetermined
      predicate := fun _ frame _ =>
        if frame.predicate == some cityDivision.divide && frame.membersAt? .obj == some [cityDivision.district] then
          districts.elim .undetermined CnLaw.Organization.FactStatus.ofBool else .undetermined } }
private def route97? (edition : CnLaw.Semantics.Constitution.Edition) (area : ObjectId)
    (districts : Option Bool) : Option ((ObjectRef ⊕ ObjectId) × ObjectId) := do
  let some source := source97? edition | none
  let actual ← (selection97 area districts).selectNative source
  let [actor] ← actual.frame.memberBindingsAt? .obl | none
  let reference ← actor.reference?
  let argument ← actual.frame.argumentAt? .obl
  let [member] := argument.nominalStructure | none
  match reference with
  | .category _ _ =>
    let qualifier ← member.ownerAlong? [.nmod]
    return (Sum.inl reference, ← qualifier.value)
  | .object id =>
    let modifier ← actual.frame.argumentAt? .advmod
    let [mode] := modifier.bindings | none
    return (Sum.inr id, ← mode.value)
  | _ => none

private def election97 (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (source : NativeSentenceSource) (area : ObjectId) (districts : Option Bool)
    (event actor body candidate : ObjectId) : Option Bool :=
  (QualifiedBranchEventCase.evaluateNative {
    selection := selection97 area districts
    evidence := facts
    sourceRoles := [
      ⟨⟨"role.actorSystem"⟩,[.argument .obl []],.systemWhenCategory⟩,
      ⟨⟨"role.actorKind"⟩,[.argument .obl []],.kind⟩,
      ⟨⟨"role.mode"⟩,[.argument .obl [.nmod],.argument .advmod []],.identity⟩,
      ⟨⟨"role.bodySystem"⟩,[.owner],.system⟩,
      ⟨⟨"role.bodyKind"⟩,[.owner],.kind⟩,
      ⟨⟨"role.areaKind"⟩,[.qualifiedMember],.identity⟩,
      ⟨⟨"role.position"⟩,[.subject],.identity⟩]
    observedRoles := [(⟨"role.event"⟩,event),(⟨"role.actor"⟩,actor),
      (⟨"role.body"⟩,body),(⟨"role.candidate"⟩,candidate)]
  } source)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
    .amended1999,.amended2004,.amended2018].all fun edition =>
  let path := fun area flag => route97? edition area flag
  let via := some ((Sum.inl (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩) : ObjectRef ⊕ ObjectId), (⟨"relation.administration.immediateLower"⟩ : ObjectId))
  let direct := some ((Sum.inr ⟨"cn.role.elector"⟩ : ObjectRef ⊕ ObjectId), (⟨"cn.election.direct"⟩ : ObjectId))
  [divisionOutline.kindProvince, divisionOutline.kindMunicipality].all (fun k => path k none == via) &&
    [divisionOutline.kindCounty, cityDivision.district, divisionOutline.kindTownship,
      divisionOutline.kindEthnicTownship, divisionOutline.kindTown].all (fun k => path k none == direct) &&
    path divisionOutline.kindCity none == none && path divisionOutline.kindCity (some true) == via &&
    path divisionOutline.kindCity (some false) == direct && path divisionOutline.kindAutonomousCounty none == none
#guard Id.run do
  let event : ObjectId := ⟨"test.election"⟩
  let actor : ObjectId := ⟨"test.elector"⟩
  let body : ObjectId := ⟨"test.body"⟩
  let person : ObjectId := ⟨"test.candidate"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.event"⟩, event), (⟨"role.actor"⟩, actor),
    (⟨"role.actorKind"⟩, ⟨"cn.role.elector"⟩), (⟨"role.mode"⟩, ⟨"cn.election.direct"⟩),
    (⟨"role.body"⟩, body), (⟨"role.bodySystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.bodyKind"⟩, ⟨"prc.local_people_congress"⟩),
    (⟨"role.areaKind"⟩, divisionOutline.kindCity), (⟨"role.candidate"⟩, person),
    (⟨"role.position"⟩, ⟨"cn.role.localCongress.deputy"⟩)]
  let some source := source97? .amended2018 | return false
  let reading := source.reading
  let act : ObjectId := ⟨"cn.action.electLocalDeputy"⟩
  let row : CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨event, [], [⟨event, act, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := election97 ⟨20201201, [⟨act, [reading], []⟩], [row], fun _ _ => true⟩ source
    divisionOutline.kindCity
  return query (some false) event actor body person == some true &&
    query (some true) event actor body person == none &&
    query (some false) event body actor person == none &&
    query (some false) ⟨"other.event"⟩ actor body person == none &&
    query (some false) event actor body actor == none
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition => Id.run do
  let [source] := (article97.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "2") | return false
  let some [frame] := source.predicateFrames? | return false
  let some subjects := frame.argumentAt? .nsubj | return false
  return frame.predicate == some localQuota.prescribe &&
    frame.membersAt? .nsubj == some [⟨"cn.election.deputyQuota"⟩,⟨"cn.election.selectionMethod"⟩] &&
    frame.membersAt? .obl == some [localQuota.statute] &&
    subjects.nominalStructure.all (fun member =>
      (member.ownerAlong? [.nmod]).bind SourceBinding.reference? == some powerOrgans.localCongress)

-- The actual collective owner is shared, while each selected reserved
-- matter has independent legal evidence; no author case-routing list.
#guard
  let provision : ObjectId := ⟨"fixture.provision"⟩
  let reading := localQuota.model.reading
  let observe (matter : ObjectId) (value : Bool) : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    let roles : List (ObjectId × ObjectId) := [(⟨"role.provision"⟩,provision),
      (⟨"role.organSystem"⟩,⟨"cn.classification.state-organ"⟩),
      (⟨"role.organKind"⟩,⟨"prc.local_people_congress"⟩),
      (⟨"role.form"⟩,localQuota.statute),(⟨"role.subject"⟩,matter)]
    ⟨fun role => roles.lookup role,
      ⟨provision,[],[⟨provision,localQuota.prescribe,value,⟨fun d => d == 20201201⟩,.recorded reading.source⟩]⟩⟩
  let query (day : Nat) (matter source : ObjectId) rows :=
    localQuota.regulate.query.evaluate ({
      evidence := ⟨day,[⟨localQuota.prescribe,[reading],[]⟩],rows,fun _ _ => true⟩
      sourceRoles := [
        ⟨⟨"role.organSystem"⟩,[.argumentMember .nsubj (.object matter) [.nmod]],.system⟩,
        ⟨⟨"role.organKind"⟩,[.argumentMember .nsubj (.object matter) [.nmod]],.kind⟩,
        ⟨⟨"role.form"⟩,[.argument .obl []],.identity⟩,
        ⟨⟨"role.subject"⟩,[.argumentMember .nsubj (.object matter) []],.identity⟩]
      observedRoles := [(⟨"role.provision"⟩,source)] } : PredicateEventCase Nat)
  let first := observe localQuota.quota true
  let second := observe localQuota.method false
  query 20201201 localQuota.quota provision [first,second] == some true &&
    query 20201201 localQuota.method provision [first,second] == some false &&
    query 20201201 localQuota.method provision [first] == none &&
    query 20201201 ⟨"not.listed"⟩ provision [first,second] == none &&
    query 20201202 localQuota.quota provision [first] == none &&
    query 20201201 localQuota.quota ⟨"another.provision"⟩ [first] == none
CNLAW-END-TESTS -/
