import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方人大的职权、层级与民族乡措施 -/
namespace CnLaw.Semantics.Constitution.LocalCongressPowers
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article99
  retained_from .enacted1982
  source 99
  where

  | S localGuarantee source "1"
    -- AI 层级原文：句子｜地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。
    | NOUN "地方各级人民代表大会" =>
        use_term powerOrgans.localCongressTerm as body =>
          { explanation := "本款不限县级以上。" }
    | VERB  -- AI 层级原文：动词短语｜在本行政区域内，保证宪法、法律、行政法规的遵守和执行
      | ADP "在本行政区域内" .obl =>
          model area : ObjectId := ⟨"cn.scope.ownAdministrativeArea"⟩ =>
            { explanation := "限定本机关的保证职责。" }
      | PUNCT "，"
      | VERB "保证" =>
          model ensure : ObjectId := ⟨"cn.action.ensure"⟩ =>
            { explanation := "保证遵守和执行，不能据此认定已经履职。" }
      | NOUN  -- AI 层级原文：名词短语｜宪法、法律、行政法规的遵守和执行
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜宪法、法律、行政法规的
          | NOUN as standards  -- AI 层级原文：名词短语｜宪法、法律、行政法规
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "保证对象之一。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "与行政法规分列。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj => use_term constitutionalSupremacy.administrativeRegulationTerm as admin =>
                { explanation := "第三种法源。" }
          | PART "的", { explanation := "三种法源均涉及遵守和执行。", value := .term localGuarantee.ensure }
        | NOUN as implementation  -- AI 层级原文：名词短语｜遵守和执行
          | NOUN "遵守" => model observe : ObjectId := ⟨"cn.action.observe"⟩ => { explanation := "与执行分别核实。" }
          | CCONJ "和"
          | NOUN "执行" .conj =>
              model implement : ObjectId := ⟨"cn.action.implement"⟩ =>
                { explanation := "遵守证据不代替执行。" }
    | PUNCT "；"
    | VERB .conj
      -- AI 层级原文：动词短语｜依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定的权限
        | ADP "依照", { explanation := "共同修饰两组职权。", value := .term localGuarantee.authority }
        | NOUN  -- AI 层级原文：名词短语｜法律规定的权限
          | VERB "法律规定的" .acl =>
              model statutory : ObjectId := ⟨"cn.qualifier.statutory"⟩ =>
                { explanation := "须有权限依据。" }
          | NOUN "权限" =>
              model authority : ObjectId := ⟨"cn.scope.competence"⟩ =>
                { explanation := "不直接赋予无限权限。" }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜通过和发布决议
        | VERB as resolutionActs  -- AI 层级原文：动词短语｜通过和发布
          | VERB "通过" => model adopt : ObjectId := ⟨"cn.action.adopt"⟩ => { explanation := "通过决议。" }
          | CCONJ "和"
          | VERB "发布" .conj =>
              model publish : ObjectId := ⟨"cn.action.publish"⟩ =>
                { explanation := "发布另行取证。" }
        | NOUN "决议" =>
            model resolution : ObjectId := ⟨"cn.subject.localResolution"⟩ =>
              { explanation := "区别于常委会的决定。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜审查和决定地方的经济建设、文化建设和公共事业建设的计划
        | VERB as planningActs  -- AI 层级原文：动词短语｜审查和决定
          | VERB "审查" => model review := powers.examinePlan => { explanation := "审查地方建设计划。" }
          | CCONJ "和"
          | VERB "决定" .conj => model decide := powers.decideRegion => { explanation := "决定的对象在此为计划。" }
        | NOUN  -- AI 层级原文：名词短语｜地方的经济建设、文化建设和公共事业建设的计划
          | NOUN "地方的" .nmod => model level := powerOrgans.localLevel => { explanation := "三项建设的地方范围。" }
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜经济建设、文化建设和公共事业建设的
            | NOUN as fields  -- AI 层级原文：名词短语｜经济建设、文化建设和公共事业建设
              | NOUN "经济建设" =>
                  model economy : ObjectId := ⟨"cn.field.economicConstruction"⟩ =>
                    { explanation := "计划领域之一。" }
              | PUNCT "、"
              | NOUN "文化建设" .conj =>
                  model culture : ObjectId := ⟨"cn.field.culturalConstruction"⟩ =>
                    { explanation := "计划领域之二。" }
              | CCONJ "和"
              | NOUN "公共事业建设" .conj =>
                  model services : ObjectId := ⟨"cn.field.publicServiceConstruction"⟩ =>
                    { explanation := "计划领域之三。" }
            | PART "的", { explanation := "三项均修饰计划。", value := .term localGuarantee.plan }
          | NOUN "计划" =>
              model plan : ObjectId := ⟨"cn.subject.localConstructionPlan"⟩ =>
                { explanation := "区别于第二款的计划。" }
    | PUNCT "。"

  | S countyOversight source "2"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。
    | NOUN  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as rank => { explanation := "本款两组职权的门槛。" }
        | ADP "以上" => model inclusive := localStanding.inclusive => { explanation := "包含县级。" }
        | PART "的", { explanation := "限定行权人大。", value := .term countyOversight.rank }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm as body =>
            { explanation := "行权主体不是常委会。" }
    | VERB  -- AI 层级原文：动词短语｜审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告
      | VERB as reviewActs  -- AI 层级原文：动词短语｜审查和批准
        | VERB "审查" => model examine := powers.examinePlan => { explanation := "与批准分别取证。" }
        | CCONJ "和"
        | VERB "批准" .conj => model approve := powers.approvePlan => { explanation := "不能用第一款的决定替代。" }
      | NOUN  -- AI 层级原文：名词短语｜本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告
        | NOUN "本行政区域内的" .nmod =>
            model area := localGuarantee.area =>
              { explanation := "范围包括相应执行情况报告。" }
        | NOUN  -- AI 层级原文：名词短语｜国民经济和社会发展计划、预算以及它们的执行情况的报告
          | NOUN as instruments  -- AI 层级原文：名词短语｜国民经济和社会发展计划、预算
            | NOUN "国民经济和社会发展计划" => model plan := powers.plan => { explanation := "此处是本区域的计划。" }
            | PUNCT "、"
            | NOUN "预算" .conj =>
                model budget : ObjectId := ⟨"cn.subject.localBudget"⟩ =>
                  { explanation := "本区域预算。" }
          | CCONJ "以及"
          | NOUN .conj  -- AI 层级原文：名词短语｜它们的执行情况的报告
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜它们的执行情况的
              | PRON "它们" as antecedents, { value := .term countyOversight.instruments, explanation := "回指计划和预算。" }
              | PART "的", { explanation := "各自的执行情况。", value := .term countyOversight.execution }
              | NOUN "执行情况" =>
                  use_term powers.implementationStatusTerm as execution =>
                    { explanation := "报告内容不等于已执行。" }
              | PART "的", { explanation := "修饰报告。", value := .term countyOversight.report }
            | NOUN "报告" =>
                model report : ObjectId := ⟨"cn.subject.executionReport"⟩ =>
                  { explanation := "核对报告所涉事项。" }
    | PUNCT "；"
    | VERB .conj  -- AI 层级原文：动词短语｜有权改变或者撤销本级人民代表大会常务委员会不适当的决定
      | VERB "有权" => model modality := (.power : NKind) => { explanation := "授权不等于已经改变或者撤销。" }
      | VERB  -- AI 层级原文：动词短语｜改变或者撤销本级人民代表大会常务委员会不适当的决定
        | VERB as remedies  -- AI 层级原文：动词短语｜改变或者撤销
          | VERB "改变" => model change := powers.changeBinding => { explanation := "针对该决定。" }
          | CCONJ "或者" => model choice : ObjectId := ⟨"logic.or"⟩ => { explanation := "两种职权可分别查询。" }
          | VERB "撤销" .conj => model revoke := powers.revokeBinding => { explanation := "无需同时改变。" }
        | NOUN  -- AI 层级原文：名词短语｜本级人民代表大会常务委员会不适当的决定
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜本级人民代表大会常务委员会
            | NOUN "本级" =>
                model same : ObjectId := ⟨"cn.relation.sameLevel"⟩ =>
                  { explanation := "限本级人大常委会。" }
            | NOUN "人民代表大会" => model owner := ordinaryLocal.congress => { explanation := "决定机关的所属人大。" }
            | NOUN "常务委员会" =>
                use_term localStanding.localCommitteeTerm as issuer =>
                  { explanation := "作出决定的机关。" }
          | ADJ "不适当的" .amod =>
              model defect : ObjectId := ⟨"cn.qualifier.inappropriate"⟩ =>
                { explanation := "须核不适当，不以一般决定替代。" }
          | NOUN "决定" =>
              model decision : ObjectId := ⟨"cn.subject.localStandingDecision"⟩ =>
                { explanation := "不能据此改变政府命令。" }
    | PUNCT "。"

  | S townshipMeasures source "3"
    -- AI 层级原文：句子｜民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。
    | NOUN  -- AI 层级原文：名词短语｜民族乡的人民代表大会
      | NOUN "民族乡" .nmod =>
          use_term divisionOutline.ethnicTownshipTerm as area =>
            { explanation := "不扩至普通乡或自治县。" }
      | PART "的", { explanation := "限定人大。", value := .term townshipMeasures.area }
      | NOUN "人民代表大会" => model body := ordinaryLocal.congress => { explanation := "行权者不是乡政府。" }
    | VERB  -- AI 层级原文：动词短语｜可以依照法律规定的权限采取适合民族特点的具体措施
      | AUX "可以" => model discretion := (.permission : NKind) => { explanation := "并非一律必须采取。" }
      | ADP "依照法律规定的权限" .obl =>
          model statutory := localGuarantee.statutory =>
            model authority := localGuarantee.authority =>
            { explanation := "仍受法定权限限制。" }
      | VERB "采取" => model adopt : ObjectId := ⟨"cn.action.takeMeasures"⟩ => { explanation := "具体措施另核。" }
      | NOUN  -- AI 层级原文：名词短语｜适合民族特点的具体措施
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜适合民族特点的
          | VERB "适合" =>
              model fit : ObjectId := ⟨"cn.relation.suitedTo"⟩ =>
                { explanation := "措施与民族特点之间的适合性。" }
          | NOUN "民族" => use_term ethnicEquality.communityTerm as community => { explanation := "特点的归属。" }
          | NOUN "特点" =>
              model features : ObjectId := ⟨"cn.subject.ethnicCharacteristics"⟩ =>
                { explanation := "不预设具体内容。" }
          | PART "的", { explanation := "修饰具体措施。", value := .term townshipMeasures.fit }
        | NOUN "具体措施" =>
            model measures : ObjectId := ⟨"cn.subject.specificMeasures"⟩ =>
              { explanation := "措施应有具体对象。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCongressPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Predication

namespace AssemblyTest99
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalCongressPowers
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  GeneralPrinciple.article3,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  LegislativePower.article58,
  StateInstitution.article62,
  StateInstitution.article63,
  StandingCommitteePowers.article67,
  CongressLegislativeReservation.article78,
  PresidentialElection.article79,
  LocalInstitutions.article95,
  LocalCongressStatus.article96,
  LocalCongressPowers.article99,
  StateInstitution.article112]
private def registry := (History.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001

#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article99] article99 | return false
  return rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_213.rules.map (·.kind) == [.duty,.power] && i_214.rules.map (·.kind) == [.power,.power] &&
    i_215.rules.map (·.kind) == [.permission] && rows.all fun r =>
      let rules := match r.source.provision.paragraph with
        | "1" => i_213.rules
        | "2" => i_214.rules
        | "3" => i_215.rules
        | _ => []
      String.join (rules.map (·.quote)) == r.source.quotation

private def namedGroup {db : Registry Edition} {k : ProvisionId} (s : Selected db k)
    (name : Lean.Name) : Option (List ObjectId) := do
  let group ← (← loc s name).coordination
  group.members.mapM idAt

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article99.key `localGuarantee) e).toOption
  let resolutions ← namedGroup s `localGuarantee.resolutionActs
  let plans ← namedGroup s `localGuarantee.planningActs
  let fields ← namedGroup s `localGuarantee.fields
  let resolution ← idAt (← loc s `localGuarantee.resolution)
  let plan ← idAt (← loc s `localGuarantee.plan)
  let .category sys kind ← refAt (← loc s `localGuarantee.body) | none
  let area ← idAt (← loc s `localGuarantee.area)
  let ensure ← idAt (← loc s `localGuarantee.ensure)
  let standards ← namedGroup s `localGuarantee.standards
  let implementation ← namedGroup s `localGuarantee.implementation
  guard (standards.length == 3 && implementation.length == 2 &&
    idAt (← loc s `localGuarantee.statutory) == some ⟨"cn.qualifier.statutory"⟩ &&
    idAt (← loc s `localGuarantee.authority) == some ⟨"cn.scope.competence"⟩)
  let reading := stated s
  let actor : ObjectId := ⟨"test.actor"⟩
  let territory : ObjectId := ⟨"test.territory"⟩
  let covered := standards.all fun standard => implementation.all fun activity =>
    let roles : List (ObjectId × ObjectId) := [(⟨"role.actor"⟩,actor),
      (⟨"role.organSystem"⟩,sys),(⟨"role.organKind"⟩,kind),(area,territory),
      (⟨"role.standard"⟩,standard),(⟨"role.activity"⟩,activity)]
    let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
      ⟨fun r => roles.lookup r,⟨actor,[],[⟨actor,ensure,true,⟨fun d => d == 20201201⟩,.recorded reading.source⟩]⟩⟩
    let facts : RelationClaims.EvidenceAt Nat := ⟨20201201,[⟨ensure,[reading],[]⟩],[row],fun _ _ => true⟩
    facts.answer ensure roles == some true &&
      facts.answer ensure (roles.map fun (r,x) => (r,if r == area then actor else x)) == none
  let accepts (a t : ObjectId) (field : Option ObjectId) :=
    (resolutions.contains a && t == resolution && field.isNone) ||
      (plans.contains a && t == plan && field.any fields.contains)
  return covered &&
  accepts ⟨"cn.action.adopt"⟩ ⟨"cn.subject.localResolution"⟩ none &&
    accepts ⟨"cn.action.publish"⟩ ⟨"cn.subject.localResolution"⟩ none &&
    !accepts ⟨"cn.action.approve"⟩ ⟨"cn.subject.localResolution"⟩ none &&
    fields.length == 3 && fields.all fun field =>
      accepts ⟨"cn.action.decide"⟩ ⟨"cn.subject.localConstructionPlan"⟩ (some field) &&
      !accepts ⟨"cn.action.publish"⟩ ⟨"cn.subject.localConstructionPlan"⟩ (some field)) == some true

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article99.key `countyOversight) e).toOption
  let a ← (db.atEdition (article99.key `townshipMeasures) e).toOption
  let acts ← namedGroup s `countyOversight.reviewActs
  let documents ← namedGroup s `countyOversight.instruments
  let report ← idAt (← loc s `countyOversight.report)
  let execution ← idAt (← loc s `countyOversight.execution)
  let pronoun ← loc s `countyOversight.antecedents
  let [authority] ← (db.model (article99.key `townshipMeasures) e `townshipMeasures.authority).toOption | none
  let [statutory] ← (db.model (article99.key `townshipMeasures) e `townshipMeasures.statutory).toOption | none
  guard (pronoun.node.row.grammar.category == .lex .PRON &&
    (← loc s `countyOversight.instruments).id < pronoun.id && pronoun.id < (← loc s `countyOversight.execution).id &&
    idAt (← loc s `countyOversight.rank) == some ⟨"cn.rank.local.county"⟩ &&
    idAt (← loc s `countyOversight.inclusive) == some ⟨"relation.rank.atLeast"⟩ &&
    idAt (← loc s `countyOversight.area) == some ⟨"cn.scope.ownAdministrativeArea"⟩ &&
    (← loc a `townshipMeasures.discretion).modality == some .permission &&
    (← loc a `townshipMeasures.area).node.row.grammar.dependency == some .nmod &&
    idAt (← loc a `townshipMeasures.fit) == some ⟨"cn.relation.suitedTo"⟩ &&
    idAt (← loc a `townshipMeasures.adopt) == some ⟨"cn.action.takeMeasures"⟩ &&
    idAt (← loc a `townshipMeasures.measures) == some ⟨"cn.subject.specificMeasures"⟩ &&
    idAt (← loc a `townshipMeasures.features) == some ⟨"cn.subject.ethnicCharacteristics"⟩ &&
    authority.identity == some ⟨"cn.scope.competence"⟩ && statutory.identity == some ⟨"cn.qualifier.statutory"⟩ &&
    (refAt (← loc a `townshipMeasures.community)).isSome)
  let area ← idAt (← loc a `townshipMeasures.area)
  let scope (act matter : ObjectId) := if acts.contains act && documents.contains matter then
      some (report,execution) else none
  return (scope ⟨"cn.action.approve"⟩ ⟨"cn.subject.localBudget"⟩).isSome &&
    (scope ⟨"cn.action.decide"⟩ ⟨"cn.subject.localBudget"⟩).isNone &&
    area == (⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId) && area != (⟨"cn.category.administrative-division.township"⟩ : ObjectId)) == some true

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article99.key `countyOversight) e).toOption
  let reading := stated s
  let actor : ObjectId := ⟨"test.local"⟩
  let issuer : ObjectId := ⟨"test.committee"⟩
  let decision : ObjectId := ⟨"test.decision"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.decision"⟩, decision),
    (⟨"role.objectKind"⟩, ⟨"cn.subject.localStandingDecision"⟩), (⟨"role.issuer"⟩, issuer),
    (⟨"role.issuerKind"⟩, ⟨"cn.organ.localCongress.standingCommittee"⟩), (⟨"cn.relation.sameLevel"⟩, actor)]
  let pred : ObjectId := ⟨"cn.qualifier.inappropriate"⟩
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨decision, [], [⟨decision, pred, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let acts ← namedGroup s `countyOversight.remedies
  let .category sys kind ← refAt (← loc s `countyOversight.body) | none
  let rank ← idAt (← loc s `countyOversight.rank)
  let inclusive ← idAt (← loc s `countyOversight.inclusive)
  let defect ← idAt (← loc s `countyOversight.defect)
  let target ← idAt (← loc s `countyOversight.decision)
  let committee ← idAt (← loc s `countyOversight.issuer)
  let same ← idAt (← loc s `countyOversight.same)
  guard ((← loc s `countyOversight.modality).modality == some .power &&
    idAt (← loc s `countyOversight.choice) == some ⟨"logic.or"⟩)
  let test (d : Nat) (a b c : ObjectId) : Option (Option Bool × Option Bool) := do
    guard (acts.contains ⟨"cn.action.revoke"⟩)
    let facts : RelationClaims.EvidenceAt Nat := ⟨d,[⟨pred,[reading],[]⟩],[row],fun _ _ => true⟩
    return (facts.answer inclusive [(⟨"role.body"⟩,a),(⟨"role.organSystem"⟩,sys),
      (⟨"role.organKind"⟩,kind),(⟨"role.rank"⟩,rank)],
      facts.answer defect [(⟨"role.decision"⟩,c),(⟨"role.objectKind"⟩,target),
        (⟨"role.issuer"⟩,b),(⟨"role.issuerKind"⟩,committee),(same,a)])
  return test 20201201 actor issuer decision == some (none, some true) &&
    test 20201202 actor issuer decision == some (none, none) &&
    test 20201201 issuer actor decision == some (none, none) &&
    test 20201201 actor issuer actor == some (none, none)) == some true

private def sameOccurrence (sentence field : Lean.Name) (path : List Nat) : Option Bool := do
  let db ← (History.registryFor [article99]).toOption
  let s ← (db.atEdition (article99.key sentence) .amended2018).toOption
  let named ← loc s (sentence ++ field)
  let mut current ← loc s sentence
  for i in path do
    current ← (← current.children)[i]?
  return current.id == named.id

example : sameOccurrence `localGuarantee `ensure [1,2] = some true := by decide +kernel
example : sameOccurrence `localGuarantee `resolutionActs [3,2,0] = some true ∧
    sameOccurrence `localGuarantee `planningActs [3,4,0] = some true := by decide +kernel
example : sameOccurrence `countyOversight `reviewActs [1,0] = some true := by decide +kernel
example : sameOccurrence `countyOversight `remedies [3,1,0] = some true := by decide +kernel

end AssemblyTest99
CNLAW-END-TESTS -/
