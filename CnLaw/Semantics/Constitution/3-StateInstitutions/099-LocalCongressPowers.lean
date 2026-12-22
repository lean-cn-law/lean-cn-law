import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»

/-! # 地方人大的职权、层级与民族乡措施 -/
namespace CnLaw.Semantics.Constitution.LocalCongressPowers
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

formalized_article article99
  retained_from .enacted1982
  source 99
  where

  -- AI 层级原文：句子｜地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。
  | S localGuarantee source "1"
    | NOUN "地方各级人民代表大会" =>
        use_term powerOrgans.localCongressTerm =>
          model body := ordinaryLocal.congress =>
            { explanation := "本款不限县级以上。" }
    -- AI 层级原文：动词短语｜在本行政区域内，保证宪法、法律、行政法规的遵守和执行
    | VERB
      | ADP "在本行政区域内" .obl =>
          model area : ObjectId := ⟨"cn.scope.ownAdministrativeArea"⟩ =>
            { explanation := "限定本机关的保证职责。" }
      | PUNCT "，"
      | VERB "保证" =>
          model ensure : ObjectId := ⟨"cn.action.ensure"⟩ =>
            { explanation := "保证遵守和执行，不能据此认定已经履职。" }
      -- AI 层级原文：名词短语｜宪法、法律、行政法规的遵守和执行
      | NOUN
        -- AI 层级原文：名词短语·修饰｜宪法、法律、行政法规的
        | NOUN .adjunction
          -- AI 层级原文：名词短语｜宪法、法律、行政法规
          | NOUN collect standards
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "保证对象之一。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "与行政法规分列。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj =>
                use_term constitutionalSupremacy.administrativeRegulationTerm =>
                  model admin := constitutionalSupremacy.administrativeRegulation =>
                    { explanation := "第三种法源。" }
          | PART "的", { explanation := "三种法源均涉及遵守和执行。", value := .term localGuarantee.ensure }
        -- AI 层级原文：名词短语｜遵守和执行
        | NOUN collect implementation
          | NOUN "遵守" =>
              model observe : ObjectId := ⟨"cn.action.observe"⟩ =>
                { explanation := "与执行分别核实。" }
          | CCONJ "和"
          | NOUN "执行" .conj =>
              model implement : ObjectId := ⟨"cn.action.implement"⟩ =>
                { explanation := "遵守证据不代替执行。" }
      , { formalization := fun node =>
          model root_field ensureAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) institution territory standard activity =>
              if localGuarantee.standards.contains standard && localGuarantee.implementation.contains activity then
                facts.answer localGuarantee.ensure [(⟨"role.actor"⟩, institution),
                  (⟨"role.organKind"⟩, ObjectId.ofString localGuarantee.body.key),
                  (localGuarantee.area, territory), (⟨"role.standard"⟩, standard), (⟨"role.activity"⟩, activity)]
              else none) => node }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划
    | VERB .conj
      -- AI 层级原文：介词短语·修饰｜依照法律规定的权限
      | ADP .adjunction
        | ADP "依照", { explanation := "共同修饰两组职权。", value := .term localGuarantee.authority }
        -- AI 层级原文：名词短语｜法律规定的权限
        | NOUN
          | VERB "法律规定的" .acl =>
              model statutory : ObjectId := ⟨"cn.qualifier.statutory"⟩ =>
                { explanation := "须有权限依据。" }
          | NOUN "权限" =>
              model authority : ObjectId := ⟨"cn.scope.competence"⟩ =>
                { explanation := "不直接赋予无限权限。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜通过和发布决议
      | VERB
        -- AI 层级原文：动词短语｜通过和发布
        | VERB collect resolutionActs
          | VERB "通过" =>
              model adopt : ObjectId := ⟨"cn.action.adopt"⟩ =>
                { explanation := "通过决议。" }
          | CCONJ "和"
          | VERB "发布" .conj =>
              model publish : ObjectId := ⟨"cn.action.publish"⟩ =>
                { explanation := "发布另行取证。" }
        | NOUN "决议" =>
            model resolution : ObjectId := ⟨"cn.subject.localResolution"⟩ =>
              { explanation := "区别于常委会的决定。" }
      | PUNCT "，"
      -- AI 层级原文：动词短语｜审查和决定地方的经济建设、文化建设和公共事业建设的计划
      | VERB .conj
        -- AI 层级原文：动词短语｜审查和决定
        | VERB collect planningActs
          | VERB "审查" =>
              model review := powers.examinePlan.id =>
                { explanation := "审查地方建设计划。" }
          | CCONJ "和"
          | VERB "决定" .conj =>
              model decide := powers.decideRegion.id =>
                { explanation := "决定的对象在此为计划。" }
        -- AI 层级原文：名词短语｜地方的经济建设、文化建设和公共事业建设的计划
        | NOUN
          | NOUN "地方的" .nmod =>
              model level := powerOrgans.localLevel =>
                { explanation := "三项建设的地方范围。" }
          -- AI 层级原文：名词短语·修饰｜经济建设、文化建设和公共事业建设的
          | NOUN .adjunction
            -- AI 层级原文：名词短语｜经济建设、文化建设和公共事业建设
            | NOUN collect fields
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
      , { formalization := fun node =>
          model root_field competence :=
            (fun (act target : ObjectId) (field : Option ObjectId) =>
              if (localGuarantee.resolutionActs.contains act && target == localGuarantee.resolution && field.isNone) ||
                (localGuarantee.planningActs.contains act && target == localGuarantee.plan &&
                 field.any localGuarantee.fields.contains) then
                some (localGuarantee.body, localGuarantee.statutory, localGuarantee.authority)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。
  | S countyOversight source "2"
    -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜县级以上的
      | NOUN .adjunction
        | NOUN "县级" =>
            use_term localStanding.countyRankTerm as rank =>
              { explanation := "本款两组职权的门槛。" }
        | ADP "以上" =>
            model inclusive := localStanding.inclusive =>
              { explanation := "包含县级。" }
        | PART "的", { explanation := "限定行权人大。", value := .term countyOversight.rank }
      | NOUN "地方各级人民代表大会" =>
          use_term powerOrgans.localCongressTerm =>
            model body := ordinaryLocal.congress =>
              { explanation := "行权主体不是常委会。" }
    -- AI 层级原文：动词短语｜审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告
    | VERB
      -- AI 层级原文：动词短语｜审查和批准
      | VERB collect reviewActs
        | VERB "审查" =>
            model examine := powers.examinePlan.id =>
              { explanation := "与批准分别取证。" }
        | CCONJ "和"
        | VERB "批准" .conj =>
            model approve := powers.approvePlan.id =>
              { explanation := "不能用第一款的决定替代。" }
      -- AI 层级原文：名词短语｜本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告
      | NOUN
        | NOUN "本行政区域内的" .nmod =>
            model area := localGuarantee.area =>
              { explanation := "范围包括相应执行情况报告。" }
        -- AI 层级原文：名词短语｜国民经济和社会发展计划、预算以及它们的执行情况的报告
        | NOUN
          -- AI 层级原文：名词短语｜国民经济和社会发展计划、预算
          | NOUN collect instruments
            | NOUN "国民经济和社会发展计划" =>
                model plan := powers.plan.id =>
                  { explanation := "此处是本区域的计划。" }
            | PUNCT "、"
            | NOUN "预算" .conj =>
                model budget : ObjectId := ⟨"cn.subject.localBudget"⟩ =>
                  { explanation := "本区域预算。" }
          | CCONJ "以及"
          -- AI 层级原文：名词短语｜它们的执行情况的报告
          | NOUN .conj
            -- AI 层级原文：名词短语·修饰｜它们的执行情况的
            | NOUN .adjunction
              | PRON "它们" =>
                  model antecedents := countyOversight.instruments =>
                    { explanation := "回指计划和预算。" }
              | PART "的", { explanation := "各自的执行情况。", value := .term countyOversight.execution }
              | NOUN "执行情况" =>
                  use_term powers.implementationStatusTerm as execution =>
                    { explanation := "报告内容不等于已执行。" }
              | PART "的", { explanation := "修饰报告。", value := .term countyOversight.report }
            | NOUN "报告" =>
                model report : ObjectId := ⟨"cn.subject.executionReport"⟩ =>
                  { explanation := "核对报告所涉事项。" }
      , { formalization := fun node =>
          model root_field reviewScope :=
            (fun (act matter : ObjectId) (asReport : Bool) =>
              if countyOversight.reviewActs.contains act && countyOversight.instruments.contains matter then
                some (countyOversight.body, countyOversight.inclusive, countyOversight.rank, countyOversight.area,
                  matter, if asReport then some (countyOversight.report, countyOversight.execution) else none)
              else none) => node }
    | PUNCT "；"
    -- AI 层级原文：动词短语｜有权改变或者撤销本级人民代表大会常务委员会不适当的决定
    | VERB .conj
      | VERB "有权" =>
          model modality := (.power : NKind) =>
            { explanation := "授权不等于已经改变或者撤销。" }
      -- AI 层级原文：动词短语｜改变或者撤销本级人民代表大会常务委员会不适当的决定
      | VERB
        -- AI 层级原文：动词短语｜改变或者撤销
        | VERB collect remedies
          | VERB "改变" =>
              model change := powers.changeBinding.id =>
                { explanation := "针对该决定。" }
          | CCONJ "或者" =>
              model choice : ObjectId := ⟨"logic.or"⟩ =>
                { explanation := "两种职权可分别查询。" }
          | VERB "撤销" .conj =>
              model revoke := powers.revokeBinding.id =>
                { explanation := "无需同时改变。" }
        -- AI 层级原文：名词短语｜本级人民代表大会常务委员会不适当的决定
        | NOUN
          -- AI 层级原文：名词短语·修饰｜本级人民代表大会常务委员会
          | NOUN .adjunction
            | NOUN "本级" =>
                model same : ObjectId := ⟨"cn.relation.sameLevel"⟩ =>
                  { explanation := "限本级人大常委会。" }
            | NOUN "人民代表大会" =>
                model owner := ordinaryLocal.congress =>
                  { explanation := "决定机关的所属人大。" }
            | NOUN "常务委员会" =>
                use_term localStanding.localCommitteeTerm as issuer =>
                  { explanation := "作出决定的机关。" }
          | ADJ "不适当的" .amod =>
              model defect : ObjectId := ⟨"cn.qualifier.inappropriate"⟩ =>
                { explanation := "须核不适当，不以一般决定替代。" }
          | NOUN "决定" =>
              model decision : ObjectId := ⟨"cn.subject.localStandingDecision"⟩ =>
                { explanation := "不能据此改变政府命令。" }
      , { formalization := fun node =>
          model root_field remedyAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) actor issuer decision act =>
              if countyOversight.remedies.contains act then
                some (countyOversight.modality, countyOversight.choice,
                  facts.answer countyOversight.inclusive [(⟨"role.body"⟩, actor),
                    (⟨"role.organKind"⟩, ObjectId.ofString countyOversight.body.key), (⟨"role.rank"⟩, countyOversight.rank)],
                  facts.answer countyOversight.defect [(⟨"role.decision"⟩, decision),
                    (⟨"role.objectKind"⟩, countyOversight.decision), (⟨"role.issuer"⟩, issuer),
                    (⟨"role.issuerKind"⟩, countyOversight.issuer), (countyOversight.same, actor)])
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。
  | S townshipMeasures source "3"
    -- AI 层级原文：名词短语｜民族乡的人民代表大会
    | NOUN
      | NOUN "民族乡" .nmod =>
          use_term divisionOutline.ethnicTownshipTerm as area =>
            { explanation := "不扩至普通乡或自治县。" }
      | PART "的", { explanation := "限定人大。", value := .term townshipMeasures.area }
      | NOUN "人民代表大会" =>
          model body := ordinaryLocal.congress =>
            { explanation := "行权者不是乡政府。" }
    -- AI 层级原文：动词短语｜可以依照法律规定的权限采取适合民族特点的具体措施
    | VERB
      | AUX "可以" =>
          model discretion := (.permission : NKind) =>
            { explanation := "并非一律必须采取。" }
      | ADP "依照法律规定的权限" .obl =>
          model authority := (localGuarantee.statutory, localGuarantee.authority) =>
            { explanation := "仍受法定权限限制。" }
      | VERB "采取" =>
          model adopt : ObjectId := ⟨"cn.action.takeMeasures"⟩ =>
            { explanation := "具体措施另核。" }
      -- AI 层级原文：名词短语｜适合民族特点的具体措施
      | NOUN
        -- AI 层级原文：动词短语·修饰｜适合民族特点的
        | VERB .adjunction
          | VERB "适合" =>
              model fit : ObjectId := ⟨"cn.relation.suitedTo"⟩ =>
                { explanation := "措施与民族特点之间的适合性。" }
          | NOUN "民族" =>
              use_term ethnicEquality.communityTerm as community =>
                { explanation := "特点的归属。" }
          | NOUN "特点" =>
              model features : ObjectId := ⟨"cn.subject.ethnicCharacteristics"⟩ =>
                { explanation := "不预设具体内容。" }
          | PART "的", { explanation := "修饰具体措施。", value := .term townshipMeasures.fit }
        | NOUN "具体措施" =>
            model measures : ObjectId := ⟨"cn.subject.specificMeasures"⟩ =>
              { explanation := "措施应有具体对象。" }
      , { formalization := fun node =>
          model root_field allowed :=
            (fun (kind : ObjectId) =>
              if kind == townshipMeasures.area then
                some (townshipMeasures.body, townshipMeasures.discretion, townshipMeasures.authority,
                  townshipMeasures.adopt, townshipMeasures.measures, townshipMeasures.fit,
                  townshipMeasures.community, townshipMeasures.features)
              else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCongressPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalCongressPowers
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article99.reviewProjection.sentences
  rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_213.rules.map (·.kind) == [.duty,.power] && i_214.rules.map (·.kind) == [.power,.power] &&
    i_215.rules.map (·.kind) == [.permission] && rows.all fun r =>
      let rules := match r.source.provision.paragraph with
        | "1" => i_213.rules
        | "2" => i_214.rules
        | "3" => i_215.rules
        | _ => []
      String.join (rules.map (·.quote)) == String.join r.tree.tokens
#guard
  let accepts := fun a t f => (localGuarantee.competence a t f).isSome
  accepts ⟨"cn.action.adopt"⟩ ⟨"cn.subject.localResolution"⟩ none &&
    accepts ⟨"cn.action.publish"⟩ ⟨"cn.subject.localResolution"⟩ none &&
    !accepts ⟨"cn.action.approve"⟩ ⟨"cn.subject.localResolution"⟩ none &&
    localGuarantee.fields.length == 3 && localGuarantee.fields.all fun field =>
      accepts ⟨"cn.action.decide"⟩ ⟨"cn.subject.localConstructionPlan"⟩ (some field) &&
      !accepts ⟨"cn.action.publish"⟩ ⟨"cn.subject.localConstructionPlan"⟩ (some field)
#guard
  let report := countyOversight.reviewScope ⟨"cn.action.approve"⟩ ⟨"cn.subject.localBudget"⟩ true
  (report.map fun r => r.2.2.2.2.2.isSome) == some true &&
    (countyOversight.reviewScope ⟨"cn.action.decide"⟩ ⟨"cn.subject.localBudget"⟩ true).isNone &&
    (townshipMeasures.allowed divisionOutline.kindEthnicTownship).isSome &&
    (townshipMeasures.allowed divisionOutline.kindTownship).isNone
#guard
  let actor : ObjectId := ⟨"test.local"⟩
  let issuer : ObjectId := ⟨"test.committee"⟩
  let decision : ObjectId := ⟨"test.decision"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.decision"⟩, decision),
    (⟨"role.objectKind"⟩, ⟨"cn.subject.localStandingDecision"⟩), (⟨"role.issuer"⟩, issuer),
    (⟨"role.issuerKind"⟩, ⟨"cn.organ.localCongress.standingCommittee"⟩), (⟨"cn.relation.sameLevel"⟩, actor)]
  let pred : ObjectId := ⟨"cn.qualifier.inappropriate"⟩
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨decision, [], [⟨decision, pred, true, ⟨fun d => d == 20201201⟩, .recorded countyOversight.model.reading.source⟩]⟩⟩
  let test := fun d a b c =>
    (countyOversight.remedyAt ⟨d, [⟨pred, [countyOversight.model.reading], []⟩], [row], fun _ _ => true⟩
      a b c ⟨"cn.action.revoke"⟩).map fun r => r.2.2
  test 20201201 actor issuer decision == some (none, some true) &&
    test 20201202 actor issuer decision == some (none, none) &&
    test 20201201 issuer actor decision == some (none, none) &&
    test 20201201 actor issuer actor == some (none, none)
CNLAW-END-TESTS -/
