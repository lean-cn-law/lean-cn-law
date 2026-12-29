import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 各级地方政府的管理、执行与建置权限 -/
namespace CnLaw.Semantics.Constitution.LocalAdministration
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article107
  retained_from .enacted1982
  source 107
  where

  | S countyAdministration source "1" ({ conclusion := "县级以上地方政府在法律规定的权限内管理、发布和处理人事。", scopeNote := "列举未穷尽。" })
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
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«107-LocalAdministration»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

namespace CheckOrg107
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence LocalAdministration
open CnLawNational.N.Constitution.S001
private def registry107 := (History.registryFor [GeneralPrinciple.article2,GeneralPrinciple.article3,PopulationPolicy.article25,GeneralPrinciple.article30,StateCouncilPowers.article89,LocalInstitutions.article95,LocalCongressStatus.article96,LocalCongressPowers.article99,LocalPersonnel.article101,StateInstitution.article112,LocalAdministration.article107]).toOption
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article107] article107 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    [i_229,i_230,i_231].all fun item => rows.any fun r =>
      r.source.quotation == String.join (item.rules.map (·.quote))

private def county107 (e : Edition) : Option Bool := do
  let db ← registry107
  let s ← (db.atEdition (article107.key `countyAdministration) e).toOption
  let frames ← [`manage,`issue,`appoint,`train,`assess,`discipline].mapM fun name => do
    (← loc s (`countyAdministration ++ name)).predication.toOption
  let [management,publication,appoint,train,assess,discipline] := frames | none
  let [shared] := management.distributed | none
  let (_,authority) ← shared.adposition .obl
  guard (idAt authority == some ⟨"cn.scope.competence"⟩ &&
    idAt (← qualifier authority .amod) == some ⟨"cn.qualifier.statutory"⟩)
  let rank ← (management.subject.nominalDependents (· == .nmod)).toOption
  guard (rank.mapM idAt == some [⟨"cn.rank.local.county"⟩,⟨"relation.rank.atLeast"⟩] &&
    refAt management.subject == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩ : ObjectRef))
  for f in frames do
    guard (f.subject.id == management.subject.id && f.distributed.map (·.id) == [shared.id] &&
      f.modality == some .power)
  let group ← management.object.projectedGroup
  let [sectors,matters] := group.members | none
  let [activities,construction] := (← sectors.coordination).members | none
  guard (activities.id != construction.id && activities.id < sectors.id && construction.id < sectors.id)
  for item in group.members do
    let [area] ← group.modifiersFor item | none
    guard (idAt area == some ⟨"cn.scope.ownAdministrativeArea"⟩)
  let fields ← qualifier activities .nmod
  let listed ← qualifier matters .nmod
  let extent ← matters.role .det
  let enumerated ← (pieces listed).mapM idAt
  let actual ← frames.mapM fun f => idAt f.predicate
  guard ((← extent.binding).meaning == some (.enumerationExtent .nonExhaustive))
  return s.record.site.source.provision.article == .ordinary 107 &&
    actual == [⟨"cn.action.manage"⟩,⟨"cn.action.issue"⟩,⟨"cn.action.appointRemove"⟩,
      ⟨"cn.action.train"⟩,⟨"cn.action.assess"⟩,⟨"cn.action.rewardDiscipline"⟩] &&
    (← (pieces fields).mapM idAt).length == 6 &&
    enumerated.length == (if e == .amended2018 then 6 else 7) &&
    enumerated.contains ⟨"cn.qualifier.historicalAdministrativeSupervision"⟩ == (e != .amended2018) &&
    enumerated.contains ⟨"cn.constitution.art25.familyPlanning"⟩ &&
    (pieces publication.object).mapM idAt == some [⟨"cn.qualifier.decision"⟩,⟨"cn.qualifier.order"⟩] &&
    [appoint,train,assess,discipline].all (fun f =>
      (pieces f.object).mapM idAt == some [⟨"cn.role.administrativeStaff"⟩])
#guard History.supportedEditions.all fun e => county107 e == some true

private def areaKinds {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (c : Cursor s) : Option (List ObjectId) := do
  let q ← qualifier c .nmod
  let [group,particle] ← q.children | none
  guard (particle.node.row.grammar.category == .lex .PART)
  (pieces group).mapM idAt

private def local107 (e : Edition) : Option Bool := do
  let db ← registry107
  let duties ← (db.atEdition (article107.key `townshipDuties) e).toOption
  let area ← (db.atEdition (article107.key `townshipDivision) e).toOption
  let impl ← (← loc duties `townshipDuties.implement).predication.toOption
  let manage ← (← loc duties `townshipDuties.manage).predication.toOption
  let divide ← (← loc area `townshipDivision.determine).predication.toOption
  let town : ObjectId := ⟨"cn.category.administrative-division.town"⟩
  let province : ObjectId := ⟨"cn.category.administrative-division.province"⟩
  let superior : ObjectId := ⟨"cn.relation.superiorLevel"⟩
  let peer : ObjectId := ⟨"cn.relation.sameLevel"⟩
  let order : ObjectId := ⟨"cn.qualifier.order"⟩
  let resolution : ObjectId := ⟨"cn.subject.localResolution"⟩
  let congress := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef)
  let agency : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩
  guard (refAt impl.subject == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩ : ObjectRef) && manage.subject.id == impl.subject.id &&
    refAt divide.subject == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩ : ObjectRef))
  let towns ← areaKinds impl.subject
  let authorities ← areaKinds divide.subject
  let places ← areaKinds divide.object
  let docs ← (pieces impl.object).mapM fun c => do
    let owner ← qualifier c .nmod
    let [_,document] ← c.children | none
    return (← refAt owner,← idAt (← qualifier owner .nmod),← (pieces document).mapM idAt)
  let execute := fun issuer level document =>
    towns.contains town && docs.any fun (body,role,items) =>
      body == issuer && role == level && items.contains document
  let topics ← (pieces divide.object).mapM idAt
  let authorize := fun actor place subject =>
    authorities.contains actor && places.contains place && topics.contains subject
  return idAt impl.predicate == some ⟨"cn.action.implement"⟩ &&
    idAt manage.predicate == some ⟨"cn.action.manage"⟩ &&
    idAt manage.object == some ⟨"cn.subject.administrativeWork"⟩ &&
    idAt (← qualifier manage.object .nmod) == some ⟨"cn.scope.ownAdministrativeArea"⟩ &&
    execute congress peer resolution && execute agency superior order &&
    !execute congress peer order && !execute agency superior resolution && !execute agency peer order &&
    authorize province town ⟨"cn.qualifier.establishment"⟩ && !authorize town province ⟨"cn.qualifier.establishment"⟩
#guard History.supportedEditions.all fun e => local107 e == some true
end CheckOrg107
CNLAW-END-TESTS -/
