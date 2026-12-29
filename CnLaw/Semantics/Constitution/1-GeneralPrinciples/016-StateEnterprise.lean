import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry

/-!
# 宪法总纲：国有企业经营自主与民主管理

1993 年两款均由「国营企业」改为「国有企业」，首款不再列原有的两项前提。
不据这处改文断言跨法等义，也不把第二款保障民主管理的方式清单读成封闭列举。
-/
namespace CnLaw.Semantics.Constitution.StateEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects

formalized_article article16
  retained_from .enacted1982
  where
  | S operateAutonomously source 16 "1"
    -- AI 层级原文：句子｜国营企业在服从国家的统一领导和全面完成国家计划的前提下，在法律规定的范围内，有经营管理的自主权。
    | NOUN .nsubj through .amended1988 condition stateRun export_term stateRunTerm  -- AI 层级原文：名词短语｜国营企业
      | ADJ "国营" .amod =>
          model stateRun : ObjectId := ⟨"cn.constitution.art16.stateRunEnterprise"⟩ =>
              { explanation := "「国营」在「国营企业」中限定企业性质，可读作「国家经营」。本条规定适用范围，具体企业的经营关系另需证据。" }
      | NOUN "企业" =>
          model runEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ =>
            { explanation := "旧版的主体仍是企业，须按国营性质核对。" }
    | NOUN .nsubj retained_from .amended1993 condition stateOwned export_term stateOwnedTerm  -- AI 层级原文：名词短语｜国有企业
      | ADJ "国有" .amod =>
          model stateOwned : ObjectId := ⟨"cn.constitution.art16.stateOwnedEnterprise"⟩ =>
              { explanation := "「国有」在「国有企业」中限定企业性质，可读作「国家所有」。本条规定适用范围，具体企业的所有关系另需证据。" }
      | NOUN "企业" =>
          model ownedEnterprise := operateAutonomously.runEnterprise =>
            { explanation := "新版的主体仍是企业，不能以国有资产代替。" }
    | ADP .adjunction .advmod through .amended1988
      | ADP "在",
          { explanation := "引出同句旧版列明的两项共同前提。", value := .term operateAutonomously.precondition }
      | NOUN .obl  -- AI 层级原文：名词短语｜服从国家的统一领导和全面完成国家计划的前提
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜服从国家的统一领导和全面完成国家计划的
          | VERB .all  -- 旧版两项并列前提；外层「的」限定整个词组。
            | VERB  -- AI 层级原文：动词短语｜服从国家的统一领导
              | VERB "服从" =>
                  model follow : ObjectId := ⟨"cn.constitution.art16.followUnifiedStateLeadership"⟩ =>
                      { explanation := "服从国家统一领导是旧版独立条件。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜国家的统一领导
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的
                  | NOUN "国家" =>
                      model leader := stateNature.subject =>
                        { explanation := "旧版服从的是国家的统一领导。" }
                  | PART "的" .case , { explanation := "标明国家对领导的所属限定。" }
                | ADJ "统一" .amod =>
                    model unity : ObjectId := ⟨"cn.constitution.art16.unifiedLeadership"⟩ =>
                      { explanation := "限定被服从的领导的统一性。" }
                | NOUN "领导" =>
                    model leadership : ObjectId := ⟨"cn.constitution.art16.stateLeadership"⟩ =>
                      { explanation := "旧版第一项前提的客体。" }
            | CCONJ "和", { explanation := "旧版的两个前提共同成立。" }
            | VERB .conj  -- AI 层级原文：动词短语｜全面完成国家计划
              | ADV "全面" .advmod =>
                  model completePlan : ObjectId := ⟨"cn.constitution.art16.fulfillStatePlanCompletely"⟩ =>
                    { explanation := "限定所需完成国家计划的程度，不能以部分完成替代。" }
              | VERB "完成" =>
                  model fulfill := operateAutonomously.completePlan =>
                      { explanation := "全面完成国家计划是另一项旧版条件。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜国家计划
                | NOUN "国家" .nmod =>
                    model planIssuer := stateNature.subject =>
                      { explanation := "限定计划所属的主体，而非完成计划的企业。" }
                | NOUN "计划" =>
                    model plan : ObjectId := ⟨"cn.constitution.art16.statePlan"⟩ =>
                      { explanation := "另一旧版前提要求全面完成国家计划。" }
          | PART "的"
        | NOUN "前提" =>
            model precondition : ObjectId := ⟨"cn.constitution.art16.historicalPreconditions"⟩ =>
              { explanation := "旧版并列的两个前提，不能只查其一。" }
      | ADP "下" .«case», { explanation := "旧版前提范围止于此。" }
      | PUNCT "，"
    | VERB
      | ADP .adjunction .obl
        , { adjunctDistribution := .distributive }
        | ADP "在", { explanation := "在与内合读，适用范围须由该法律规定支持。" }
        | NOUN .obl condition legalScope model withinScope : SourceOperation := .inProvision  -- AI 层级原文：名词短语｜法律规定的范围
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜法律规定的
            | NOUN  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" .nmod =>
                  model statute : ObjectId := ⟨"cn.constitution.art16.managementStatute"⟩ =>
                    { explanation := "法定范围来自适用的法律。" }
              | NOUN "规定" =>
                  model prescription : ObjectId := ⟨"cn.constitution.art16.managementPrescription"⟩ =>
                    { explanation := "须有适用于经营的规定。" }
            | PART "的" .case, { explanation := "范围限定在该法所作规定之内。" }
          | NOUN "范围" =>
              model legalScope : ObjectId := ⟨"cn.constitution.art16.statutoryManagementScope"⟩ =>
                  { explanation := "新版仍须在法律规定的范围内。" }
        | ADP "内" .«case», { explanation := "各版都保留法律范围。" }
      | VERB through .amended1988
        | PUNCT "，"
        | VERB "有" =>
            model holding : NormativeAscription := .ascribes =>
              { explanation := "动词指向旧版的自主权。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜经营管理的自主权
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜经营管理的
            | VERB
              | VERB "经营" =>
                  model oldOperation : ObjectId := ⟨"cn.constitution.art16.enterpriseOperation"⟩ =>
                    { explanation := "旧版自主权的经营方面。" }
              | VERB "管理" .conj =>
                  model oldManagement : ObjectId := ⟨"cn.constitution.art16.enterpriseManagement"⟩ =>
                    { explanation := "旧版自主权的管理方面。" }
            | PART "的"
          | NOUN "自主权" =>
              model oldRight : NKind := .right =>
                { explanation := "旧版以名词「自主权」明示权利；条件仍由原文限定。" }
      | VERB retained_from .amended1993
        -- AI 层级原文：动词短语｜有权自主经营
        | AUX "有权" .aux => model newRight : NKind := .right => { explanation := "新版在法定范围内有自主经营的权利。" }
        | ADV "自主" .advmod =>
            model autonomous : ObjectId := ⟨"cn.constitution.art16.independentOperation"⟩ =>
                { explanation := "自主限定经营，权利不因此扩张到所有管理事项。" }
        | VERB "经营" =>
            model operation := operateAutonomously.oldOperation =>
              { explanation := "新版明确的是在法定范围内自主经营。" }
    | PUNCT "。"

  | S democraticManagement source 16 "2"
    -- AI 层级原文：句子｜国营企业依照法律规定，通过职工代表大会和其他形式，实行民主管理。
      ({ conclusion := "当版所指企业通过职工代表大会和其他形式依法实行民主管理。",
         scopeNote := "方式开放。这里只核某项方式是否适用，不由一项成立推得企业已全面履行职责。" })
    | NOUN .nsubj through .amended1988 use_term operateAutonomously.stateRunTerm
      | NOUN "国营企业"
    | NOUN .nsubj retained_from .amended1993 use_term operateAutonomously.stateOwnedTerm
      | NOUN "国有企业"
    | VERB model democracy : NKind := .duty  -- AI 层级原文：动词短语｜依照法律规定，通过职工代表大会和其他形式，实行民主管理
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定
        , { adjunctDistribution := .distributive }
        | ADP "依照" => model basisMarker : NormativeBasis := .sourceRequired =>
            { explanation := "所选方式须符合法律规定。" }
        | NOUN .obl condition law  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" .nmod =>
              model statute : ObjectId := ⟨"cn.constitution.art16.democraticManagementStatute"⟩ =>
                { explanation := "此法源约束实际管理方式。" }
          | NOUN "规定" =>
              model law : ObjectId := ⟨"cn.constitution.art16.democraticManagementLegalBasis"⟩ =>
                  { explanation := "具体方式合法所依据的规定，区别于实行民主管理的职责。" }
      | PUNCT "，"
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜通过职工代表大会和其他形式
        , { description := "职工代表大会是明列方式；其他方式开放但仍须合法。" }
        | ADP "通过" => model methodRole : ArgumentStructure.ThetaRole := .instrument =>
            { explanation := "实际方式必须具有民主管理性质。" }
        | NOUN .obl .any  -- AI 层级原文：名词短语｜职工代表大会和其他形式
          | NOUN condition congress export_term workersCongressTerm  -- AI 层级原文：名词短语｜职工代表大会
            | NOUN "职工" =>
                model workers : ObjectId := ⟨"cn.constitution.art16.congressWorkers"⟩ =>
                  { explanation := "大会所代表的职工群体。" }
            | NOUN "代表" =>
                model representation : ObjectId := ⟨"cn.constitution.art16.congressRepresentation"⟩ =>
                  { explanation := "大会须具有职工代表关系，而非任意会议。" }
            | NOUN "大会" =>
                model congress : ObjectId := ⟨"cn.constitution.art16.workersCongress"⟩ =>
                    { explanation := "职工代表大会是明列方式，不是唯一方式。" }
          | CCONJ "和",
              { explanation := "保留两支各自证据，核某种方式时不要求两者同时采用。",
                value := .term democraticManagement.congress }
          | NOUN .conj condition others  -- AI 层级原文：名词短语｜其他形式
            | ADJ "其他" =>
                model openForm : ObjectId := ⟨"cn.constitution.art16.openManagementMethod"⟩ =>
                  { explanation := "方式开放，但具体其他方式仍须核证。" }
            | NOUN "形式" =>
                model others : ObjectId := ⟨"cn.constitution.art16.otherDemocraticManagementMethod"⟩ =>
                    { explanation := "是否存在并依法适用其他方式须取证，不列封闭清单。" }
      | PUNCT "，"
      | VERB "实行" =>
          model implement : ObjectId := ⟨"cn.constitution.art16.implementDemocraticManagement"⟩ =>
              { explanation := "实行民主管理是一项职责，不以某次选择何种方式作为职责是否存在的前提。" }
      | NOUN .obj export_term democraticManagementTerm  -- AI 层级原文：名词短语｜民主管理
        | ADJ "民主" .amod =>
            model democraticCharacter : ObjectId := ⟨"cn.constitution.art16.democraticManagementCharacter"⟩ =>
              { explanation := "限定管理方式；不是企业权属。" }
        | NOUN "管理" => model management : ObjectId := ⟨"cn.constitution.art16.democraticManagement"⟩ =>
            { explanation := "区分职责本身与具体方式的合法适用；未知的其他方式不能视为被否定。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateEnterprise


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

namespace CnLaw.Semantics.Constitution.Tests.StateEnterpriseChecks
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution GeneralPrinciple StateEnterprise
private def input := [article1,article16]
private def verify16 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor input).toOption
  let s ← (db.atEdition (article16.key `operateAutonomously) e).toOption
  let t ← (db.atEdition (article16.key `democraticManagement) e).toOption
  let old := [Edition.enacted1982,.amended1988].contains e
  let r ← (query s `operateAutonomously).toOption
  let m ← (query t `democraticManagement).toOption
  let plan ← (interpret r).toOption
  let method ← (interpret m).toOption
  let oldTerm := `operateAutonomously.stateRunTerm
  let newTerm := `operateAutonomously.stateOwnedTerm
  let typeKey := if old then `operateAutonomously.stateRun else `operateAutonomously.stateOwned
  let branch := if old then `operateAutonomously.oldRight else `operateAutonomously.newRight
  let grant ← (query s branch).toOption
  let subject ← m.cursor.role .nsubj
  let cite ← (subject.resolve (if old then oldTerm else newTerm)).toOption
  let wrong := subject.resolve (if old then newTerm else oldTerm)
  let doIt ← (query t `democraticManagement.implement).toOption
  let p ← doIt.cursor.predication.toOption
  let [law] := p.distributed | none
  let (marker,_) ← law.adposition .obl
  guard (cite.targetKey == s.record.site.identity && cite.target.ref == s.ref && wrong.toOption.isNone &&
    subject.spelling == (if old then "国营企业" else "国有企业") && grant.cursor.modality == some .right &&
    p.modality == some .duty && p.subject.id == subject.id &&
    (← p.object.nominalHead.toOption).identity == some ⟨"cn.constitution.art16.democraticManagement"⟩ &&
    (← marker.binding).meaning == some (.legalBasis .sourceRequired) &&
    plan.inputs == (if old then [typeKey,`operateAutonomously.follow,`operateAutonomously.fulfill,`operateAutonomously.legalScope] else [typeKey,`operateAutonomously.legalScope]) &&
    method.inputs == [`democraticManagement.law,`democraticManagement.congress,`democraticManagement.others])
  let vals := [FactStatus.established,.negated,.undetermined]
  guard (vals.all fun c => vals.all fun lead => vals.all fun task => vals.all fun legal =>
    plan.evaluate (fun f => if f == typeKey then c else if f == `operateAutonomously.follow then lead else if f == `operateAutonomously.fulfill then task else if f == `operateAutonomously.legalScope then legal else .undetermined) ==
      c.and (legal.and (if old then lead.and task else .established)))
  return vals.all fun legal => vals.all fun c => vals.all fun o =>
    method.evaluate (fun f => if f == `democraticManagement.law then legal else if f == `democraticManagement.congress then c else if f == `democraticManagement.others then o else .undetermined) == legal.and (c.or o)
  ).getD false
#guard History.supportedEditions.all verify16
private def member16 (e : Edition) : Except Failure Bool := do
  let db ← History.registryFor input
  let m ← db.atEdition (article16.key `democraticManagement) e
  let p ← (← query m `democraticManagement.implement).cursor.predication
  let company : ObjectId := ⟨"company"⟩
  let old := e == .enacted1982 || e == .amended1988
  let fact ← p.subject.membershipKey 2 company
  let kind : ObjectId := if old then ⟨"cn.constitution.art16.stateRunEnterprise"⟩ else ⟨"cn.constitution.art16.stateOwnedEnterprise"⟩
  unless fact.role == .membership company ⟨"cn.constitution.art16.enterpriseCategory"⟩ kind do return false
  let [t] ← p.targets | throw .conflict
  let item : ObjectId := ⟨"concreteMethod"⟩
  let d ← t.statutoryDemand 2 company item (some company)
  unless d.principal == company && d.restrictions == [fact] &&
      (t.statutoryDemand 2 company item).toOption.isNone &&
      (t.statutoryDemand 2 kind item (some kind)).toOption.isNone do return false
  let fs := [(d.authority,FactStatus.established),(d.subjectMatter,.established)]
  unless d.evaluate company fs == .undetermined && d.evaluate kind fs == .negated &&
      d.evaluate company ((fact,.established)::fs) == .established &&
      d.evaluate company ((fact,.negated)::fs) == .negated do return false
  if old then return true
  let o ← db.atEdition (article16.key `operateAutonomously) e
  let act ← (← query o `operateAutonomously.operation).cursor.activity
  let d ← act.scopedDemand 2 company
  let wrong ← act.scopedDemand 2 kind
  let fs := [(d.prescription,FactStatus.established),(d.application,.established)]
  return d.participation.role == fact.role && d.participation.site != fact.site &&
    d.evaluate ((d.participation,.established)::fs) == .established &&
    d.evaluate ((wrong.participation,.established)::fs) == .undetermined &&
    d.evaluate ((fact,.established)::fs) == .undetermined
#guard History.supportedEditions.all fun e => (member16 e).toOption == some true
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites input article16).any (·.length == 12)
end CnLaw.Semantics.Constitution.Tests.StateEnterpriseChecks
CNLAW-END-TESTS -/
