import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

/-! # 地方政府的机关地位和行政首长负责制 -/
namespace CnLaw.Semantics.Constitution.LocalExecutiveStatus
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.StateCouncilIdentity
open CnLaw.Semantics.Constitution.StateCouncilOrganization
open CnLaw.Semantics.Constitution.LocalPersonnel

formalized_article article105
  retained_from .enacted1982
  source 105
  where

  | S localExecutive source "1"
    -- AI 层级原文：句子｜地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。
    | NOUN "地方各级人民政府" =>
        use_term localOrganization.localGovernmentTerm as government =>
          { explanation := "两处判断共用地方政府主体。" }
    | VERB  -- AI 层级原文：动词短语｜是地方各级国家权力机关的执行机关
      | VERB "是" => model statusKind := (.definition : NKind) => { explanation := "第一项说明执行关系。" }
      | NOUN  -- AI 层级原文：名词短语｜地方各级国家权力机关的执行机关
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜地方各级国家权力机关的
          | NOUN "地方各级" =>
              use_term powerOrgans.localLevelsTerm =>
                model levels := powerOrgans.localLevels =>
                  { explanation := "不含中央机关。" }
          | NOUN "国家权力" =>
              use_term powerOrgans.statePowerTerm =>
                model power := powerOrgans.statePower =>
                  { explanation := "权力机关的职能限定。" }
          | NOUN "机关" => model principal := localStatus.kind => { explanation := "对应第九十六条地方人大地位。" }
          | PART "的", { explanation := "引出执行机关所属的权力机关。", value := .term localExecutive.principal }
        | NOUN "执行机关" =>
            model executive := identity.executive =>
              { explanation := "复用执行关系，不移入最高层级。" }
      , { formalization := fun node =>
          model executesFor :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) government organ area => do
              guard (localExecutive.statusKind == NKind.definition)
              let .category sys cat := localExecutive.government | none
              facts.answer localExecutive.executive [(⟨"role.actor"⟩, government), (⟨"role.principal"⟩, organ),
                (⟨"role.place"⟩, area), (⟨"role.actorSystem"⟩, sys), (⟨"role.actorKind"⟩, cat),
                (⟨"role.principalKind"⟩, localExecutive.principal), (⟨"role.power"⟩, localExecutive.power),
                (⟨"role.level"⟩, localExecutive.levels.1)]) => node }
    | PUNCT "，"
    | VERB .conj  -- AI 层级原文：动词短语｜是地方各级国家行政机关
      | VERB "是" => model classification := localExecutive.statusKind => { explanation := "第二项说明行政机关类别。" }
      | NOUN  -- AI 层级原文：名词短语｜地方各级国家行政机关
        | NOUN "地方各级" .nmod =>
            use_term powerOrgans.localLevelsTerm =>
              model scope := powerOrgans.localLevels =>
                { explanation := "地方层级，不表示最高地位。" }
        | NOUN "国家行政机关" =>
            model administration := stateOrganAccountability.administration =>
              { explanation := "沿用第三条的行政机关类别。" }
      , { formalization := fun node =>
          model administrativeStatus :=
            (localExecutive.classification, localExecutive.government, localExecutive.scope,
             localExecutive.administration) => node }
    | PUNCT "。"

  | S executiveResponsibility source "2"
    -- AI 层级原文：句子｜地方各级人民政府实行省长、市长、县长、区长、乡长、镇长负责制。
    | NOUN "地方各级人民政府" .nsubj =>
        use_term localOrganization.localGovernmentTerm =>
          model actor := localExecutive.government =>
            { explanation := "各级政府分别适用。" }
    | VERB  -- AI 层级原文：动词短语｜实行省长、市长、县长、区长、乡长、镇长负责制
      | VERB "实行" =>
          model practice := councilResponsibility.practice =>
            { explanation := "制度规定不证明个人已任职。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜省长、市长、县长、区长、乡长、镇长负责制
        | NOUN .nmod as heads  -- AI 层级原文：名词短语｜省长、市长、县长、区长、乡长、镇长
          | NOUN "省长" =>
              model provinceHead := executiveHeads.provinceHead =>
                { explanation := "复用第一百零一条的省长职务，未列副职。" }
          | PUNCT "、"
          | NOUN "市长" .conj =>
              model cityHead := executiveHeads.cityHead =>
                { explanation := "复用第一百零一条的市长职务，未列副职。" }
          | PUNCT "、"
          | NOUN "县长" .conj =>
              model countyHead := executiveHeads.countyHead =>
                { explanation := "复用第一百零一条的县长职务，未列副职。" }
          | PUNCT "、"
          | NOUN "区长" .conj =>
              model districtHead := executiveHeads.districtHead =>
                { explanation := "复用第一百零一条的区长职务，未列副职。" }
          | PUNCT "、"
          | NOUN "乡长" .conj =>
              model townshipHead := executiveHeads.townshipHead =>
                { explanation := "复用第一百零一条的乡长职务，未列副职。" }
          | PUNCT "、"
          | NOUN "镇长" .conj =>
              model townHead := executiveHeads.townHead =>
                { explanation := "复用第一百零一条的镇长职务，未列副职。" }
        | NOUN "负责制" =>
            model system := councilResponsibility.responsibility =>
              { explanation := "共用负责制关系，不引入国务院的负责主体。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalExecutiveStatus

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«105-LocalExecutiveStatus»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalExecutiveStatus
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

open CnLaw.Semantics.Constitution.LocalInstitutions
#guard
  let rows := article105.reviewProjection.get.sentences
  rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_226.rules.map (·.kind) == [.definition] && i_227.rules.map (·.kind) == [.other] &&
    rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_226.rules else i_227.rules
      String.join (rules.map (·.quote)) == String.join r.tree.tokens
#guard
  let (mode, actor, scope, category) := localExecutive.administrativeStatus
  mode == .definition && actor == .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩ &&
    scope.1 == ⟨"cn.constitution.localLevel"⟩ && category == .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩

private def responsibilityGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × List ObjectId) := do
  let [source] := (article105.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "2") | none
  let some [frame] := source.predicateFrames? | none
  let actor ← frame.subjectBinding?.bind SourceBinding.reference?
  let action ← frame.predicate
  let arg ← frame.argumentAt? .obj
  let [nominal] := arg.nominalStructure | none
  let head ← nominal.headBinding
  let system ← head.value
  let members ← (nominal.ownersAtChecked head .nmod).toOption
  let offices ← members.mapM (·.value)
  return (actor,action,system,offices)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
  (responsibilityGeometry? edition).any fun (actor,action,system,offices) =>
    actor == executiveResponsibility.actor && action == executiveResponsibility.practice &&
    system == executiveResponsibility.system &&
    offices == [⟨"cn.office.province.head"⟩, ⟨"cn.office.city.head"⟩,
      ⟨"cn.office.county.head"⟩, ⟨"cn.office.district.head"⟩, ⟨"cn.office.township.head"⟩, ⟨"cn.office.town.head"⟩] &&
    (let applies := fun organ office => organ == actor && offices.contains office
     applies actor ⟨"cn.office.county.head"⟩ &&
       !applies actor ⟨"cn.office.county.deputy"⟩ &&
       !applies ordinaryLocal.congress ⟨"cn.office.county.head"⟩)
#guard
  let government : ObjectId := ⟨"test.government"⟩
  let congress : ObjectId := ⟨"test.congress"⟩
  let area : ObjectId := ⟨"test.area"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.actor"⟩, government), (⟨"role.principal"⟩, congress),
    (⟨"role.place"⟩, area), (⟨"role.actorSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.actorKind"⟩, ⟨"prc.local_people_government"⟩),
    (⟨"role.principalKind"⟩, ⟨"cn.constitution.statePowerOrgan"⟩), (⟨"role.power"⟩, ⟨"cn.constitution.statePower"⟩),
    (⟨"role.level"⟩, ⟨"cn.constitution.localLevel"⟩)]
  let pred : ObjectId := ⟨"cn.constitution.art85.executive"⟩
  let reading := localExecutive.model.reading
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨government, [], [⟨government, pred, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := localExecutive.executesFor ⟨20201201, [⟨pred, [reading], []⟩], [row], fun _ _ => true⟩
  query government congress area == some true &&
    query congress government area == none && query government congress ⟨"test.otherArea"⟩ == none
CNLAW-END-TESTS -/
