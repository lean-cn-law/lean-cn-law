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

  -- AI 层级原文：句子｜县级以上地方各级人民政府依照法律规定的权限，管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作，发布决定和命令，任免、培训、考核和奖惩行政工作人员。
  | S countyAdministration source "1"
      ({ conclusion := "县级以上地方政府在法律规定的权限内管理、发布和处理人事。",
         scopeNote := "列举未穷尽，不从未列出推出禁止。监察的历史用语不指国家监察委员会。",
         value := some (threshold, inclusive, government, statutory, management, publication, personnel) })
    -- AI 层级原文：名词短语｜县级以上地方各级人民政府
    | NOUN
      | NOUN "县级" =>
          use_term localStanding.countyRankTerm as threshold =>
            { explanation := "层级门槛。" }
      | ADP "以上" =>
          model inclusive := localStanding.inclusive =>
            { explanation := "含县级。" }
      | NOUN "地方各级人民政府" =>
          use_term localOrganization.localGovernmentTerm =>
            model government := ordinaryLocal.government =>
              { explanation := "非人大常委会。" }
    -- AI 层级原文：动词短语｜依照法律规定的权限，管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作，发布决定和命令，任免、培训、考核和奖惩行政工作人员
    | VERB
      | ADP "依照法律规定的权限" .obl =>
          model statutory := (localGuarantee.statutory, localGuarantee.authority) =>
            { explanation := "统领本款三组职权。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作
      | VERB model management := (manage, territory, activities, commonHead, construction, matters, openList, work)
        | VERB "管理" =>
            model manage := StateCouncilPowers.powers.manageBinding74.id =>
              { explanation := "沿用管理行为，不移入国务院权限。" }
        -- AI 层级原文：名词短语｜本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作
        | NOUN
          | NOUN "本行政区域内的" .nmod =>
              model territory := localGuarantee.area =>
                { explanation := "管理限本区域。" }
          -- AI 层级原文：名词短语｜经济、教育、科学、文化、卫生、体育事业、城乡建设事业
          | NOUN
            -- AI 层级原文：名词短语｜经济、教育、科学、文化、卫生、体育事业
            | NOUN
              -- AI 层级原文：名词短语｜经济、教育、科学、文化、卫生、体育
              | NOUN collect activities
                | NOUN "经济" =>
                    model economy : ObjectId := ⟨"cn.field.economy"⟩ =>
                      { explanation := "经济修饰事业。" }
                | PUNCT "、"
                | NOUN "教育" .conj =>
                    model education := StateCouncilPowers.powers.educationBinding82.id =>
                      { explanation := "教育修饰事业。" }
                | PUNCT "、"
                | NOUN "科学" .conj =>
                    model science := StateCouncilPowers.powers.scienceBinding83.id =>
                      { explanation := "科学修饰事业。" }
                | PUNCT "、"
                | NOUN "文化" .conj =>
                    model culture := StateCouncilPowers.powers.cultureBinding84.id =>
                      { explanation := "文化修饰事业。" }
                | PUNCT "、"
                | NOUN "卫生" .conj =>
                    model health := StateCouncilPowers.powers.healthBinding85.id =>
                      { explanation := "卫生修饰事业。" }
                | PUNCT "、"
                | NOUN "体育" .conj =>
                    model sports := StateCouncilPowers.powers.sportsBinding86.id =>
                      { explanation := "体育修饰事业。" }
              | NOUN "事业" =>
                  model commonHead : ObjectId := ⟨"cn.subject.undertakings"⟩ =>
                    { explanation := "前六项共用事业。" }
            | PUNCT "、"
            | NOUN "城乡建设事业" .conj =>
                model construction := StateCouncilPowers.powers.urbanRuralDevelopmentBinding77.id =>
                  { explanation := "另列城乡建设事业。" }
          | CCONJ "和", { explanation := "两类管理对象。", value := .term countyAdministration.manage }
          -- AI 层级原文：名词短语｜财政、民政、公安、民族事务、司法行政、监察、计划生育等行政工作
          | NOUN .conj
            -- AI 层级原文：名词短语｜财政、民政、公安、民族事务、司法行政、监察、计划生育
            | NOUN collect matters
              | NOUN "财政" =>
                  model finance : ObjectId := ⟨"cn.qualifier.publicFinance"⟩ =>
                    { explanation := "行政工作领域。" }
              | PUNCT "、"
              | NOUN "民政" .conj =>
                  model civil := StateCouncilPowers.powers.civilAffairsBinding93.id =>
                    { explanation := "民政工作。" }
              | PUNCT "、"
              | NOUN "公安" .conj =>
                  model security := StateCouncilPowers.powers.publicSecurityBinding94.id =>
                    { explanation := "公安工作。" }
              | PUNCT "、"
              | NOUN "民族事务" .conj =>
                  model ethnic := StateCouncilPowers.powers.ethnicAffairsBinding115.id =>
                    { explanation := "民族事务工作。" }
              | PUNCT "、"
              | NOUN "司法行政" .conj =>
                  model justice := StateCouncilPowers.powers.judicialAdministrationBinding95.id =>
                    { explanation := "不含审判权。" }
              | PUNCT "、"
              | NOUN "监察" .conj through .amended2004 =>
                  model oversight := StateCouncilPowers.powers.historicalAdministrativeSupervisionBinding97.id =>
                    { explanation := "旧行政监察。" }
              | PUNCT "、" through .amended2004
              | NOUN "计划生育" .conj =>
                  use_term populationPolicy.familyPlanningTerm =>
                    model policy := populationPolicy.policy =>
                      { explanation := "工作领域，不直接设个人义务。" }
            | PART "等" =>
                model openList : ObjectId := ⟨"cn.scope.nonExhaustive"⟩ =>
                  { explanation := "不任意补入事项。" }
            | NOUN "行政工作" =>
                model work : ObjectId := ⟨"cn.subject.administrativeWork"⟩ =>
                  { explanation := "前列各项的共同范围。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜发布决定和命令
      | VERB .conj model publication := (issue, documents)
        | VERB "发布" =>
            model issue := StateCouncilPowers.powers.issueBinding9.id =>
              { explanation := "与管理和任免分开。" }
        -- AI 层级原文：名词短语｜决定和命令
        | NOUN collect documents
          | NOUN "决定" =>
              model decision := StateCouncilPowers.powers.decisionBinding10.id =>
                { explanation := "发布决定。" }
          | CCONJ "和"
          | NOUN "命令" .conj =>
              model order := StateCouncilPowers.powers.orderBinding12.id =>
                { explanation := "发布命令。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜任免、培训、考核和奖惩行政工作人员
      | VERB .conj model personnel := (staffActions, employees)
        -- AI 层级原文：动词短语｜任免、培训、考核和奖惩
        | VERB collect staffActions
          | VERB "任免" =>
              model appoint := StateCouncilPowers.powers.appointRemoveBinding202.id =>
                { explanation := "任免。" }
          | PUNCT "、"
          | VERB "培训" .conj =>
              model train := StateCouncilPowers.powers.trainBinding203.id =>
                { explanation := "培训。" }
          | PUNCT "、"
          | VERB "考核" .conj =>
              model assess := StateCouncilPowers.powers.assessBinding204.id =>
                { explanation := "考核。" }
          | CCONJ "和"
          | VERB "奖惩" .conj =>
              model discipline := StateCouncilPowers.powers.rewardDisciplineBinding206.id =>
                { explanation := "奖惩。" }
        | NOUN "行政工作人员" =>
            model employees : ObjectId := ⟨"cn.role.administrativeStaff"⟩ =>
              { explanation := "四项行为的共同对象。" }
    | PUNCT "。"

  -- AI 层级原文：句子｜乡、民族乡、镇的人民政府执行本级人民代表大会的决议和上级国家行政机关的决定和命令，管理本行政区域内的行政工作。
  | S townshipDuties source "2"
    -- AI 层级原文：名词短语｜乡、民族乡、镇的人民政府
    | NOUN
      -- AI 层级原文：名词短语·修饰｜乡、民族乡、镇的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜乡、民族乡、镇
        | NOUN collect places
          | NOUN "乡" =>
              model township := divisionOutline.kindTownship =>
                { explanation := "沿用第三十条的乡类别。" }
          | PUNCT "、"
          | NOUN "民族乡" .conj =>
              use_term divisionOutline.ethnicTownshipTerm as ethnicTownship =>
                { explanation := "列在本组，不作为自治县。" }
          | PUNCT "、"
          | NOUN "镇" .conj =>
              model town := divisionOutline.kindTown =>
                { explanation := "沿用第三十条的镇类别。" }
        | PART "的", { explanation := "限定三类政府。", value := .term townshipDuties.government }
      | NOUN "人民政府" =>
          use_term ordinaryLocal.governmentTerm =>
            model government := ordinaryLocal.government =>
              { explanation := "执行主体。" }
    -- AI 层级原文：动词短语｜执行本级人民代表大会的决议和上级国家行政机关的决定和命令
    | VERB
      | VERB "执行" =>
          model implement := localGuarantee.implement =>
            { explanation := "两类文件应区分来源。" }
      -- AI 层级原文：名词短语｜本级人民代表大会的决议和上级国家行政机关的决定和命令
      | NOUN
        -- AI 层级原文：名词短语｜本级人民代表大会的决议
        | NOUN
          | NOUN "本级" =>
              model same := executiveHeads.same =>
                { explanation := "同级人大。" }
          | NOUN "人民代表大会" =>
              model congress := ordinaryLocal.congress =>
                { explanation := "决议作出机关。" }
          | PART "的", { explanation := "限定决议。", value := .term townshipDuties.congress }
          | NOUN "决议" =>
              model resolution := localGuarantee.resolution =>
                { explanation := "本级人大决议。" }
        | CCONJ "和", { explanation := "两组文种都应执行。", value := .term townshipDuties.implement }
        -- AI 层级原文：名词短语｜上级国家行政机关的决定和命令
        | NOUN .conj
          | NOUN "上级" =>
              model higher : ObjectId := ⟨"cn.relation.superiorLevel"⟩ =>
                { explanation := "上级不局限于上一级。" }
          | NOUN "国家行政机关" =>
              model administration := stateOrganAccountability.administration =>
                { explanation := "不能换成人大。" }
          | PART "的", { explanation := "限定决定和命令。", value := .term townshipDuties.administration }
          -- AI 层级原文：名词短语｜决定和命令
          | NOUN collect orders
            | NOUN "决定" =>
                model decision := StateCouncilPowers.powers.decisionBinding10.id =>
                  { explanation := "上级行政机关决定。" }
            | CCONJ "和"
            | NOUN "命令" .conj =>
                model order := StateCouncilPowers.powers.orderBinding12.id =>
                  { explanation := "上级行政机关命令。" }
      , { formalization := fun node =>
          model root_field implementation :=
            (fun place issuer level document =>
              if townshipDuties.places.contains place &&
                ((issuer == townshipDuties.congress && level == townshipDuties.same && document == townshipDuties.resolution) ||
                 (issuer == townshipDuties.administration && level == townshipDuties.higher &&
                   townshipDuties.orders.contains document)) then
                some (townshipDuties.government, townshipDuties.implement)
              else none) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜管理本行政区域内的行政工作
    | VERB .conj
      | VERB "管理" =>
          model manage := StateCouncilPowers.powers.manageBinding74.id =>
            { explanation := "另一项管理职责。" }
      | NOUN "本行政区域内的" =>
          model scope := localGuarantee.area =>
            { explanation := "限本行政区域。" }
      | NOUN "行政工作" =>
          model work : ObjectId := ⟨"cn.subject.administrativeWork"⟩ =>
            { explanation := "不照搬第一款列举。" }
      , { formalization := fun node =>
          model root_field administrationRule :=
            (townshipDuties.places, townshipDuties.government, townshipDuties.manage,
              townshipDuties.scope, townshipDuties.work) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜省、直辖市的人民政府决定乡、民族乡、镇的建置和区域划分。
  | S townshipDivision source "3"
    -- AI 层级原文：名词短语｜省、直辖市的人民政府
    | NOUN
      -- AI 层级原文：名词短语·修饰｜省、直辖市的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜省、直辖市
        | NOUN collect principals
          | NOUN "省" =>
              model province := divisionOutline.kindProvince =>
                { explanation := "沿用第三十条的省类别。" }
          | PUNCT "、"
          | NOUN "直辖市" .conj =>
              use_term divisionOutline.municipalityTerm as municipality =>
                { explanation := "沿用第三十条的直辖市类别。" }
        | PART "的", { explanation := "决定机关所属。", value := .term townshipDivision.government }
      | NOUN "人民政府" =>
          use_term ordinaryLocal.governmentTerm =>
            model government := ordinaryLocal.government =>
              { explanation := "决定机关。" }
    -- AI 层级原文：动词短语｜决定乡、民族乡、镇的建置和区域划分
    | VERB
      | VERB "决定" =>
          model determine := localGuarantee.decide =>
            { explanation := "不是审批省级建置。" }
      -- AI 层级原文：名词短语｜乡、民族乡、镇的建置和区域划分
      | NOUN
        -- AI 层级原文：名词短语·修饰｜乡、民族乡、镇的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜乡、民族乡、镇
          | NOUN collect territories
            | NOUN "乡" =>
                model township := divisionOutline.kindTownship =>
                  { explanation := "沿用第三十条的乡类别。" }
            | PUNCT "、"
            | NOUN "民族乡" .conj =>
                use_term divisionOutline.ethnicTownshipTerm as ethnicTownship =>
                  { explanation := "列在本组，不作为自治县。" }
            | PUNCT "、"
            | NOUN "镇" .conj =>
                model town := divisionOutline.kindTown =>
                  { explanation := "沿用第三十条的镇类别。" }
          | PART "的", { explanation := "三类均涉及两项事项。", value := .term townshipDivision.determine }
        -- AI 层级原文：名词短语｜建置和区域划分
        | NOUN collect subjects
          | NOUN "建置" =>
              model establish := StateCouncilPowers.powers.establishmentBinding178.id =>
                { explanation := "乡镇建置。" }
          | CCONJ "和"
          | NOUN "区域划分" .conj =>
              model divide := StateCouncilPowers.powers.territorialDivisionBinding180.id =>
                { explanation := "区域划分。" }
      , { formalization := fun node =>
          model root_field authority :=
            (fun region place subject =>
              if townshipDivision.principals.contains region && townshipDivision.territories.contains place &&
                 townshipDivision.subjects.contains subject then
                some (townshipDivision.government, townshipDivision.determine)
              else none) => node }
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
  let rows := article107.reviewProjection.sentences
  rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    [i_229,i_230,i_231].all fun item => rows.any fun r =>
      String.join r.tree.tokens == String.join (item.rules.map (·.quote))
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.all fun e => (countyAdministration.modelAt e).any fun m =>
    let (threshold, _, actor, authority, management, publication, personnel) := m.expected
    let (_, territory, activities, _, _, matters, scope, _) := management
    actor.key == "prc.local_people_government" && threshold == ⟨"cn.rank.local.county"⟩ &&
      authority.2 == ⟨"cn.scope.competence"⟩ && territory == ⟨"cn.scope.ownAdministrativeArea"⟩ &&
      activities.length == 6 && scope == ⟨"cn.scope.nonExhaustive"⟩ &&
      matters.length == (if e == .amended2018 then 6 else 7) &&
      (matters.contains ⟨"cn.qualifier.historicalAdministrativeSupervision"⟩) == (e != .amended2018) &&
      matters.contains ⟨"cn.constitution.art25.familyPlanning"⟩ &&
      publication.2 == [⟨"cn.qualifier.decision"⟩,⟨"cn.qualifier.order"⟩] &&
      personnel.1 == [⟨"cn.action.appointRemove"⟩,⟨"cn.action.train"⟩,⟨"cn.action.assess"⟩,⟨"cn.action.rewardDiscipline"⟩]
#guard
  let town := divisionOutline.kindTown
  let superior : ObjectId := ⟨"cn.relation.superiorLevel"⟩
  let peer : ObjectId := ⟨"cn.relation.sameLevel"⟩
  let execute := townshipDuties.implementation town
  let order : ObjectId := ⟨"cn.qualifier.order"⟩
  let resolution : ObjectId := ⟨"cn.subject.localResolution"⟩
  let congress := ordinaryLocal.congress
  let agency := stateOrganAccountability.administration
  (execute congress peer resolution).isSome && (execute agency superior order).isSome &&
    (execute congress peer order).isNone && (execute agency superior resolution).isNone &&
    (execute agency peer order).isNone &&
    (townshipDivision.authority divisionOutline.kindProvince town ⟨"cn.qualifier.establishment"⟩).isSome &&
    (townshipDivision.authority town divisionOutline.kindProvince ⟨"cn.qualifier.establishment"⟩).isNone
CNLAW-END-TESTS -/
