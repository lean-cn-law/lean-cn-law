import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

/-! # 各级地方政府的管理、执行与建置权限 -/
namespace CnLaw.Semantics.Constitution.LocalAdministration
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PopulationPolicy
open CnLaw.Semantics.Constitution.LocalCongressPowers
open CnLaw.Semantics.Constitution.LocalPersonnel

formalized_article article107
  retained_from .enacted1982
  source 107
  where

  | S countyAdministration source "1" ({ conclusion := "县级以上地方政府在法律规定的权限内管理、发布和处理人事。", scopeNote := "列举未穷尽。", value := some administrationFrames })
    -- AI 层级原文：句子｜县级以上地方各级人民政府依照法律规定的权限，管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作，发布决定和命令，任免、培训、考核和奖惩行政工作人员。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上地方各级人民政府
      | NOUN "县级" .nmod => use_term localStanding.countyRankTerm as threshold => { explanation := "层级门槛。" }
      | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "含县级。" }
      | NOUN "地方各级人民政府" =>
          use_term localOrganization.localGovernmentTerm as government =>
            { explanation := "非人大常委会。" }
    | VERB as administrationFrames model administrativePower : NKind := .power
      -- AI 层级原文：动词短语｜依照法律规定的权限，管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作，发布决定和命令，任免、培训、考核和奖惩行政工作人员
      | ADP .adjunction .obl
        | ADP "依照", { explanation := "统领本款三组职权。" }
        | NOUN .obl
          | ADJ "法律规定的" .amod => model statutory := localGuarantee.statutory => { explanation := "须有法律权限依据。" }
          | NOUN "权限" => model authority := localGuarantee.authority => { explanation := "限制全部职权。" }
        , { description := "本款列举动作共用法律规定的权限。", adjunctDistribution := .distributive }
      | PUNCT "，" .punct
      | VERB
        -- AI 层级原文：动词短语｜管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作
        | VERB "管理" =>
            model manage := StateCouncilPowers.powers.manageBinding74 =>
              { explanation := "沿用管理行为，不移入国务院权限。" }
        | NOUN .obj
          -- AI 层级原文：名词短语｜本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作
          | NOUN .adjunction .nmod
            | NOUN "本行政区域内的" => model territory := localGuarantee.area => { explanation := "管理限本区域。" }
            , { description := "行政区域限制适用全部列举工作。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜经济、教育、科学、文化、卫生、体育事业、城乡建设事业
            | NOUN  -- AI 层级原文：名词短语｜经济、教育、科学、文化、卫生、体育事业
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语｜经济、教育、科学、文化、卫生、体育
                | NOUN "经济" => model economy : ObjectId := ⟨"cn.field.economy"⟩ => { explanation := "经济修饰事业。" }
                | PUNCT "、"
                | NOUN "教育" .conj =>
                    model education := StateCouncilPowers.powers.educationBinding82 =>
                      { explanation := "教育修饰事业。" }
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model science := StateCouncilPowers.powers.scienceBinding83 =>
                      { explanation := "科学修饰事业。" }
                | PUNCT "、"
                | NOUN "文化" .conj =>
                    model culture := StateCouncilPowers.powers.cultureBinding84 =>
                      { explanation := "文化修饰事业。" }
                | PUNCT "、"
                | NOUN "卫生" .conj =>
                    model health := StateCouncilPowers.powers.healthBinding85 =>
                      { explanation := "卫生修饰事业。" }
                | PUNCT "、"
                | NOUN "体育" .conj =>
                    model sports := StateCouncilPowers.powers.sportsBinding86 =>
                      { explanation := "体育修饰事业。" }
              | NOUN "事业" =>
                  model commonHead : ObjectId := ⟨"cn.subject.undertakings"⟩ =>
                    { explanation := "前六项共用事业。" }
            | PUNCT "、"
            | NOUN "城乡建设事业" .conj =>
                model construction := StateCouncilPowers.powers.urbanRuralDevelopmentBinding77 =>
                  { explanation := "另列城乡建设事业。" }
          | CCONJ "和", { explanation := "两类管理对象。", value := .term countyAdministration.manage }
          | NOUN .conj  -- AI 层级原文：名词短语｜财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语｜财政、民政、公安、民族事务、司法行政、监察、计划生育
              | NOUN "财政" =>
                  model finance : ObjectId := ⟨"cn.qualifier.publicFinance"⟩ =>
                    { explanation := "行政工作领域。" }
              | PUNCT "、"
              | NOUN "民政" .conj =>
                  model civil := StateCouncilPowers.powers.civilAffairsBinding93 =>
                    { explanation := "民政工作。" }
              | PUNCT "、"
              | NOUN "公安" .conj =>
                  model security := StateCouncilPowers.powers.publicSecurityBinding94 =>
                    { explanation := "公安工作。" }
              | PUNCT "、"
              | NOUN "民族事务" .conj =>
                  model ethnic := StateCouncilPowers.powers.ethnicAffairsBinding115 =>
                    { explanation := "民族事务工作。" }
              | PUNCT "、"
              | NOUN "司法行政" .conj =>
                  model justice := StateCouncilPowers.powers.judicialAdministrationBinding95 =>
                    { explanation := "不含审判权。" }
              | PUNCT "、"
              | NOUN "监察" .conj through .amended2004 =>
                  model oversight := StateCouncilPowers.powers.historicalAdministrativeSupervisionBinding97 =>
                    { explanation := "旧行政监察。" }
              | PUNCT "、" through .amended2004
              | NOUN "计划生育" .conj =>
                  use_term populationPolicy.familyPlanningTerm =>
                    model policy := populationPolicy.policy =>
                      { explanation := "工作领域，不直接设个人义务。" }
            | PART "等" .det =>
                model openList : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                  { explanation := "不任意补入事项。" }
            | NOUN "行政工作" =>
                model work : ObjectId := ⟨"cn.subject.administrativeWork"⟩ =>
                  { explanation := "前列各项的共同范围。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜发布决定和命令
        | VERB "发布" =>
            model issue := StateCouncilPowers.powers.issueBinding9 =>
              { explanation := "与管理和任免分开。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜决定和命令
          | NOUN "决定" =>
              model decision := StateCouncilPowers.powers.decisionBinding10 =>
                { explanation := "发布决定。" }
          | CCONJ "和"
          | NOUN "命令" .conj =>
              model order := StateCouncilPowers.powers.orderBinding12 =>
                { explanation := "发布命令。" }
      | PUNCT "，"
      | VERB .conj
        -- AI 层级原文：动词短语｜任免、培训、考核和奖惩行政工作人员
        | VERB  -- AI 层级原文：动词短语｜任免、培训、考核和奖惩
          | VERB "任免" =>
              model appoint := StateCouncilPowers.powers.appointRemoveBinding202 =>
                { explanation := "任免。" }
          | PUNCT "、"
          | VERB "培训" .conj =>
              model train := StateCouncilPowers.powers.trainBinding203 =>
                { explanation := "培训。" }
          | PUNCT "、"
          | VERB "考核" .conj =>
              model assess := StateCouncilPowers.powers.assessBinding204 =>
                { explanation := "考核。" }
          | CCONJ "和"
          | VERB "奖惩" .conj =>
              model discipline := StateCouncilPowers.powers.rewardDisciplineBinding206 =>
                { explanation := "奖惩。" }
        | NOUN "行政工作人员" .obj =>
            model employees : ObjectId := ⟨"cn.role.administrativeStaff"⟩ =>
              { explanation := "四项行为的共同对象。" }
    | PUNCT "。"

  | S townshipDuties source "2"
    -- AI 层级原文：句子｜乡、民族乡、镇的人民政府执行本级人民代表大会的决议和上级国家行政机关的决定和命令，管理本行政区域内的行政工作。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜乡、民族乡、镇的人民政府
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜乡、民族乡、镇的
        | NOUN  -- AI 层级原文：名词短语｜乡、民族乡、镇
          | NOUN "乡" => model township := divisionOutline.kindTownship => { explanation := "沿用第三十条的乡类别。" }
          | PUNCT "、"
          | NOUN "民族乡" .conj =>
              use_term divisionOutline.ethnicTownshipTerm as ethnicTownship =>
                { explanation := "列在本组，不作为自治县。" }
          | PUNCT "、"
          | NOUN "镇" .conj => model town := divisionOutline.kindTown => { explanation := "沿用第三十条的镇类别。" }
        | PART "的", { explanation := "限定三类政府。", value := .term townshipDuties.government }
      | NOUN "人民政府" =>
          use_term ordinaryLocal.governmentTerm as government =>
            { explanation := "执行主体。" }
    | VERB
      | VERB as implementationFrame  -- AI 层级原文：动词短语｜执行本级人民代表大会的决议和上级国家行政机关的决定和命令
        | VERB "执行" => model implement := localGuarantee.implement => { explanation := "两类文件应区分来源。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本级人民代表大会的决议和上级国家行政机关的决定和命令
          | NOUN  -- AI 层级原文：名词短语｜本级人民代表大会的决议
            | NOUN .adjunction .nmod
              | NOUN "本级" .nmod => model same := executiveHeads.same => { explanation := "同级人大。" }
              | NOUN "人民代表大会" => model congress := ordinaryLocal.congress => { explanation := "决议作出机关。" }
              | PART "的" .case, { explanation := "限定决议。" }
            | NOUN "决议" => model resolution := localGuarantee.resolution => { explanation := "本级人大决议。" }
          | CCONJ "和", { explanation := "两组文种都应执行。", value := .term townshipDuties.implement }
          | NOUN .conj  -- AI 层级原文：名词短语｜上级国家行政机关的决定和命令
            | NOUN .adjunction .nmod
              | NOUN "上级" .nmod =>
                  model higher : ObjectId := ⟨"cn.relation.superiorLevel"⟩ =>
                    { explanation := "上级不局限于上一级。" }
              | NOUN "国家行政机关" =>
                  model administration := stateOrganAccountability.administration =>
                    { explanation := "不能换成人大。" }
              | PART "的" .case, { explanation := "限定决定和命令。" }
              , { description := "上级行政机关分别限定决定和命令。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜决定和命令
              | NOUN "决定" =>
                  model decision := StateCouncilPowers.powers.decisionBinding10 =>
                    { explanation := "上级行政机关决定。" }
              | CCONJ "和"
              | NOUN "命令" .conj =>
                  model order := StateCouncilPowers.powers.orderBinding12 =>
                    { explanation := "上级行政机关命令。" }
      | PUNCT "，"
      | VERB .conj as managingFrame  -- AI 层级原文：动词短语｜管理本行政区域内的行政工作
        | VERB "管理" =>
            model manage := StateCouncilPowers.powers.manageBinding74 =>
              { explanation := "另一项管理职责。" }
        | NOUN .obj
          | NOUN "本行政区域内的" .nmod => model scope := localGuarantee.area => { explanation := "限本行政区域。" }
          | NOUN "行政工作" =>
              model work : ObjectId := ⟨"cn.subject.administrativeWork"⟩ =>
                { explanation := "不照搬第一款列举。" }
    | PUNCT "。"

  | S townshipDivision source "3"  -- AI 层级原文：句子｜省、直辖市的人民政府决定乡、民族乡、镇的建置和区域划分。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜省、直辖市的人民政府
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜省、直辖市的
        | NOUN  -- AI 层级原文：名词短语｜省、直辖市
          | NOUN "省" => model province := divisionOutline.kindProvince => { explanation := "沿用第三十条的省类别。" }
          | PUNCT "、"
          | NOUN "直辖市" .conj =>
              use_term divisionOutline.municipalityTerm as municipality =>
                { explanation := "沿用第三十条的直辖市类别。" }
        | PART "的", { explanation := "决定机关所属。", value := .term townshipDivision.government }
      | NOUN "人民政府" =>
          use_term ordinaryLocal.governmentTerm as government =>
            { explanation := "决定机关。" }
    | VERB as divisionFrame  -- AI 层级原文：动词短语｜决定乡、民族乡、镇的建置和区域划分
      | VERB "决定" => model determine := localGuarantee.decide => { explanation := "不是审批省级建置。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜乡、民族乡、镇的建置和区域划分
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜乡、民族乡、镇的
          , { description := "三类地域分别适用两个事项。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜乡、民族乡、镇
            | NOUN "乡" => model township := divisionOutline.kindTownship => { explanation := "沿用第三十条的乡类别。" }
            | PUNCT "、"
            | NOUN "民族乡" .conj =>
                use_term divisionOutline.ethnicTownshipTerm as ethnicTownship =>
                  { explanation := "列在本组，不作为自治县。" }
            | PUNCT "、"
            | NOUN "镇" .conj => model town := divisionOutline.kindTown => { explanation := "沿用第三十条的镇类别。" }
          | PART "的", { explanation := "三类均涉及两项事项。", value := .term townshipDivision.determine }
        | NOUN  -- AI 层级原文：名词短语｜建置和区域划分
          | NOUN "建置" =>
              model establish := StateCouncilPowers.powers.establishmentBinding178 =>
                { explanation := "乡镇建置。" }
          | CCONJ "和"
          | NOUN "区域划分" .conj =>
              model divide := StateCouncilPowers.powers.territorialDivisionBinding180 =>
                { explanation := "区域划分。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalAdministration

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«107-LocalAdministration»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalAdministration
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

open CnLaw.Semantics.Constitution.LocalInstitutions
#guard
  let rows := article107.reviewProjection.get.sentences
  rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    [i_229,i_230,i_231].all fun item => rows.any fun r =>
      String.join r.tree.tokens == String.join (item.rules.map (·.quote))
private def boundValues (member : SourceNominalMember) : List ObjectId :=
  member.attachments.filterMap fun edge => match edge.facet with
    | some (.bound binding) => binding.value
    | _ => none

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => Id.run do
    let some m := countyAdministration.modelAt e | return false
    let some tree := (countyAdministration.retainedSyntax e).join | return false
    let [management, publication, appoint, train, assess, discipline] := m.expected | return false
    let frames := m.expected
    let actor : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
    let territory : ObjectId := ⟨"cn.scope.ownAdministrativeArea"⟩
    let some objects := management.argumentAt? .obj | return false
    let [activities, construction, matters] := objects.nominalStructure | return false
    let some work := matters.frame? | return false
    let some (extent, enumerated) := tree.enumerationFor? work | return false
    let expectedActs : List ObjectId := [⟨"cn.action.manage"⟩,⟨"cn.action.issue"⟩,
      ⟨"cn.action.appointRemove"⟩,⟨"cn.action.train"⟩,⟨"cn.action.assess"⟩,⟨"cn.action.rewardDiscipline"⟩]
    let scopeOkay := frames.all fun f =>
      f.subjectBinding?.bind (·.referent) == some actor &&
        (f.argumentAt? .nsubj).any (fun a => a.nominalStructure.any (fun n =>
          (boundValues n).contains ⟨"cn.rank.local.county"⟩ &&
          (boundValues n).contains ⟨"relation.rank.atLeast"⟩)) &&
        f.membersAt? .obl == some [⟨"cn.scope.competence"⟩] &&
        (f.argumentAt? .obl).any (fun a => a.nominalStructure.any (fun n =>
          (boundValues n).contains ⟨"cn.qualifier.statutory"⟩))
    return m.reading.source.provision.article == .ordinary 107 && scopeOkay &&
      frames.map (·.predicate) == expectedActs.map some &&
      (boundValues activities).length == 7 &&
      (boundValues activities).contains territory && (boundValues construction).contains territory &&
      (boundValues matters).contains territory &&
      extent.value == .nonExhaustive &&
      enumerated.length == (if e == .amended2018 then 6 else 7) &&
      (enumerated.any (·.value == ⟨"cn.qualifier.historicalAdministrativeSupervision"⟩)) == (e != .amended2018) &&
      enumerated.any (·.value == ⟨"cn.constitution.art25.familyPlanning"⟩) &&
      publication.membersAt? .obj == some [⟨"cn.qualifier.decision"⟩,⟨"cn.qualifier.order"⟩] &&
      [appoint, train, assess, discipline].all (fun f => f.membersAt? .obj == some [⟨"cn.role.administrativeStaff"⟩])

private def directQualifierRefs (member : SourceNominalMember) (role : UD.DepRel) :
    List ObjectRef :=
  member.attachments.filterMap fun edge => do
    guard (edge.governedSource == member.headSource && edge.role == role)
    let .bound binding ← edge.facet | none
    binding.referent.orElse (fun _ => binding.value.map ObjectRef.object)

private def hasSourceOwner (member : SourceNominalMember) (owner : ObjectRef) (level : ObjectId) : Bool :=
  member.attachments.any fun edge =>
    edge.governedSource == member.headSource && edge.role == .nmod &&
      (match edge.facet with
       | some (.bound binding) =>
         binding.referent.orElse (fun _ => binding.value.map ObjectRef.object) == some owner &&
           member.attachments.any (fun relation =>
             relation.governedSource == binding.source && relation.role == .nmod &&
               (match relation.facet with | some (.bound v) => v.value == some level | _ => false))
       | _ => false)

#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => Id.run do
    let some implementation := townshipDuties.implementationFrame.queryAt e | return false
    let some managing := townshipDuties.managingFrame.queryAt e | return false
    let some division := townshipDivision.divisionFrame.queryAt e | return false
    let town := divisionOutline.kindTown
    let province := divisionOutline.kindProvince
    let superior : ObjectId := ⟨"cn.relation.superiorLevel"⟩
    let peer : ObjectId := ⟨"cn.relation.sameLevel"⟩
    let order : ObjectId := ⟨"cn.qualifier.order"⟩
    let resolution : ObjectId := ⟨"cn.subject.localResolution"⟩
    let congress := ordinaryLocal.congress
    let agency : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩
    let government : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
    let execute := fun issuer level document =>
      implementation.value.subjectBinding?.bind (·.referent) == some government &&
      (implementation.value.argumentAt? .nsubj).any (fun arg => arg.nominalStructure.any
        (fun member => (directQualifierRefs member .nmod).contains (.object town))) &&
      (implementation.value.argumentAt? .obj).any (fun arg => arg.nominalStructure.any
        (fun member => member.headBinding.bind (·.value) == some document &&
          hasSourceOwner member issuer level))
    let authorize := fun actor place subject =>
      division.value.subjectBinding?.bind (·.referent) == some government &&
      (division.value.argumentAt? .nsubj).any (fun arg => arg.nominalStructure.any
        (fun member => (directQualifierRefs member .nmod).contains (.object actor))) &&
      (division.value.argumentAt? .obj).any (fun arg => arg.nominalStructure.any
        (fun member => member.headBinding.bind (·.value) == some subject &&
          (directQualifierRefs member .nmod).contains (.object place)))
    return implementation.value.predicate == some ⟨"cn.action.implement"⟩ &&
      managing.value.predicate == some ⟨"cn.action.manage"⟩ &&
      managing.value.subjectBinding?.bind (·.referent) == some government &&
      managing.value.membersAt? .obj == some [⟨"cn.subject.administrativeWork"⟩] &&
      (managing.value.argumentAt? .obj).any (fun arg => arg.nominalStructure.any
        (fun member => (boundValues member).contains ⟨"cn.scope.ownAdministrativeArea"⟩)) &&
      execute congress peer resolution && execute agency superior order &&
      !execute congress peer order && !execute agency superior resolution &&
      !execute agency peer order &&
      authorize province town ⟨"cn.qualifier.establishment"⟩ &&
      !authorize town province ⟨"cn.qualifier.establishment"⟩
CNLAW-END-TESTS -/
