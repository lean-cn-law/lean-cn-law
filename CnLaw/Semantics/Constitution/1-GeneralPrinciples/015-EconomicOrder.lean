import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：经济体制、宏观调控与经济秩序

1993 年由计划经济改为社会主义市场经济，重写调控方式，并将禁令改写为国家依法禁止扰乱经济秩序。
保留禁令共用的行为与主体结构；旧版单列破坏国家经济计划，新版不再单列。
-/
namespace CnLaw.Semantics.Constitution.EconomicOrder
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article15
  retained_from .enacted1982
  where
  | S establishSystem source 15 "1"  -- AI 层级原文：句子｜国家在社会主义公有制基础上实行计划经济。
      ({ conclusion := "国家实行当版规定的经济体制。",
         scopeNote := "旧版计划经济的制度基础不能自动套用于后版。" })
    | S as implementation
      | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "历版共用的规范主体。" }
      | ADP .adjunction .advmod through .amended1988
        -- AI 层级原文：介词短语·修饰｜在社会主义公有制基础上
        | ADP "在", { explanation := "与「上」共同引出下述制度基础。" }
        | NOUN .obl as foundation  -- AI 层级原文：名词短语｜社会主义公有制基础
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义公有制
            | NOUN "社会主义" .nmod => model oldIdeology := stateNature.ideology => { explanation := "修饰旧句的公有制基础。" }
            | NOUN "公有制" =>
                model basis := publicOwnershipFoundation.publicOwnership =>
                    { explanation := "旧版明确的制度基础，复用第六条所指的社会主义公有制。" }
          | NOUN "基础" =>
              model institutionalBasis : ObjectId := ⟨"cn.constitution.art15.institutionalBasis"⟩ =>
                { explanation := "旧句说明实行体制的制度基础。" }
        | ADP "上" .case, { explanation := "与「在」共同限定制度实行的基础，不延伸到新版。" }
      | VERB  -- AI 层级原文：动词短语｜实行计划经济
        | VERB "实行" =>
            model implement : ObjectId := ⟨"cn.constitution.art15.implementEconomicSystem"⟩ =>
              { explanation := "是国家实行制度，而非允许某一主体自行选择制度。" }
        | NOUN .obj through .amended1988 as oldSystem export_term plannedEconomyTerm
          -- AI 层级原文：名词短语｜计划经济
          | NOUN "计划" .compound =>
              model planned : ObjectId := ⟨"cn.constitution.art15.plannedEconomy"⟩ =>
                  { explanation := "整个计划经济是旧版实行的体制。" }
          | NOUN "经济" =>
              model plannedDomain := publicOwnershipFoundation.economicDomain =>
                { explanation := "计划经济属于经济体制。" }
        | NOUN .obj retained_from .amended1993 as newSystem export_term _root_.CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm
          -- AI 层级原文：名词短语｜社会主义市场经济
          | NOUN "社会主义" .nmod =>
              model marketIdeology := stateNature.ideology =>
                { explanation := "只修饰本分支所实行的市场经济，不恢复旧版公有制基础状语。" }
          | NOUN "市场" .compound =>
              model market : ObjectId := ⟨"cn.constitution.art11.socialistMarketEconomy"⟩ =>
                  { explanation := "1993 年首次在宪法正文使用这一术语；保留已有术语标识，使用处各取本条法源。" }
          | NOUN "经济" =>
              model marketDomain := publicOwnershipFoundation.economicDomain =>
                { explanation := "是实行的经济体制。" }
    | PUNCT "。"

  | S coordinateWithPlanning source 15 "1" retained_from .enacted1982 through .amended1988
    -- AI 层级原文：句子｜国家通过经济计划的综合平衡和市场调节的辅助作用，保证国民经济按比例地协调发展。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家为两项途径与保证目的的共同主体。" }
    | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜通过经济计划的综合平衡和市场调节的辅助作用
      | ADP "通过" =>
          model through : ArgumentStructure.ThetaRole := .instrument =>
            { explanation := "相关途径须有各自的事实依据，不以目标已经达到作为途径成立的证据。" }
      | NOUN .obl  -- AI 层级原文：名词短语｜经济计划的综合平衡和市场调节的辅助作用
        | NOUN  -- AI 层级原文：名词短语｜经济计划的综合平衡
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜经济计划的
            | NOUN  -- AI 层级原文：名词短语｜经济计划
              | NOUN "经济" .nmod =>
                  model planningDomain := publicOwnershipFoundation.economicDomain =>
                    { explanation := "说明计划为经济领域的计划。" }
              | NOUN "计划" =>
                  model planning : ObjectId := ⟨"cn.constitution.art15.planningAsMeans"⟩ =>
                    { explanation := "计划提供综合平衡的依据，不等于实行一种体制的同一行为。" }
            | PART "的", { explanation := "综合平衡须用经济计划分支自己的证据。" }
          | NOUN  -- AI 层级原文：名词短语｜综合平衡
            | ADJ "综合" .amod =>
                model integrated : ObjectId := ⟨"cn.constitution.art15.integratedBalance"⟩ =>
                  { explanation := "衡量平衡是否综合，不预设数值标准。" }
            | NOUN "平衡" =>
                model planningBalance : ObjectId := ⟨"cn.constitution.art15.planningBalance"⟩ =>
                  { explanation := "经济计划的综合平衡是旧版所列的调控途径。" }
        | CCONJ "和", { explanation := "计划平衡和市场辅助并列，各自保留证据状态，不以一方替代另一方。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜市场调节的辅助作用
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜市场调节的
            | NOUN  -- AI 层级原文：名词短语｜市场调节
              | NOUN "市场" .nmod =>
                  model market : ObjectId := ⟨"cn.constitution.art15.marketAsMeans"⟩ =>
                    { explanation := "在旧版的辅助途径中，不是实行的市场经济制度。" }
              | VERB "调节" =>
                  model adjust : ObjectId := ⟨"cn.constitution.art15.marketAdjust"⟩ =>
                    { explanation := "旧版市场机制做调节，和计划综合平衡各自发挥作用。" }
            | PART "的", { explanation := "此处辅助作用须用市场调节分支的证据。" }
          | NOUN  -- AI 层级原文：名词短语｜辅助作用
            | ADJ "辅助" .amod =>
                model assistance : ObjectId := ⟨"cn.constitution.art15.auxiliaryRole"⟩ =>
                  { explanation := "规定此处市场调节为辅助，不替代另一途径。" }
            | NOUN "作用" =>
                model marketAid : ObjectId := ⟨"cn.constitution.art15.marketAdjustmentAid"⟩ =>
                  { explanation := "市场调节在旧版表述中有辅助作用，不能等同为新款的市场经济体制。" }
    | PUNCT "，"
    | VERB as planningFrame model modality : NKind := .purpose  -- AI 层级原文：动词短语｜保证国民经济按比例地协调发展
      | VERB "保证" =>
          model ensure : ObjectId := ⟨"cn.constitution.art15.ensureEconomicGrowth"⟩ =>
            { explanation := "目的限定国民经济的协调发展，不能从保证推出目标已经达到。" }
      | S .ccomp  -- AI 层级原文：从句｜国民经济按比例地协调发展
        | NOUN .nsubj use_term economicRole.nationalEconomyTerm  -- AI 层级原文：名词短语｜国民经济
          | NOUN "国民" .nmod =>
              model nationalScope : ObjectId := ⟨"cn.constitution.art15.nationalEconomyScope"⟩ =>
                { explanation := "修饰整个经济，不是公民资格判定。" }
          | NOUN "经济" => model economy := economicRole.context => { explanation := "沿用第七条国民经济概念。" }
        | VERB  -- AI 层级原文：动词短语｜按比例地协调发展
          | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜按比例地
            | ADP "按", { explanation := "比例只限定国民经济协调发展的方式，不限定前述两种调控途径。" }
            | NOUN "比例" .obl =>
                model proportion : ObjectId := ⟨"cn.constitution.art15.proportionality"⟩ =>
                  { explanation := "比例限定协调发展的方式，未制定比例数值。" }
            | PART "地"
          | ADV "协调" .advmod =>
              model coordinatedDevelopment : ObjectId := ⟨"cn.constitution.art15.coordinatedDevelopment"⟩ =>
                { explanation := "所保证的发展受协调限定；不能以一般增长替代。" }
          | VERB "发展" =>
              model development := coordinateWithPlanning.coordinatedDevelopment =>
                { explanation := "目的从句指此处受协调限定的国民经济发展。" }
      , { description := "「按比例」限定协调发展，不从本句推出具体比例或各行业配额。" }
    | PUNCT "。"

  | S regulateEconomy source 15 "2" retained_from .amended1993
    -- AI 层级原文：句子｜国家加强经济立法，完善宏观调控。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "两项职责的国家主体，不是个案授权机关。" }
    | VERB as duties model duty : NKind := .duty  -- AI 层级原文：动词短语｜加强经济立法，完善宏观调控
      | VERB  -- AI 层级原文：动词短语｜加强经济立法
        | VERB "加强" =>
            model strengthen : ObjectId := ⟨"cn.constitution.art15.strengthenLegislation"⟩ =>
              { explanation := "支配经济立法这一项，不支配下一并列项。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜经济立法
          | NOUN "经济" .compound =>
              model legislationDomain := publicOwnershipFoundation.economicDomain =>
                { explanation := "限定立法的领域。" }
          | NOUN "立法" =>
              model legislation : ObjectId := ⟨"cn.constitution.art15.economicLegislation"⟩ =>
                { explanation := "加强经济立法是国家职责，未授权某一主体采取具体措施。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜完善宏观调控
        | VERB "完善" =>
            model improve : ObjectId := ⟨"cn.constitution.art15.improveMacroRegulation"⟩ =>
              { explanation := "支配宏观调控，是与前项不同的动作。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜宏观调控
          | ADJ "宏观" .amod =>
              model macroScope : ObjectId := ⟨"cn.constitution.art15.macroScope"⟩ =>
                { explanation := "限定调控的层级，不把微观经营活动当本条的整体调控。" }
          | NOUN "调控" =>
              model coordination : ObjectId := ⟨"cn.constitution.art15.macroRegulation"⟩ =>
                { explanation := "完善宏观调控与加强经济立法并列，不替代后者的法源依据。" }
    | PUNCT "。"

  | S prohibitDisorder source 15 "2" retained_from .enacted1982 through .amended1988
    -- AI 层级原文：句子｜禁止任何组织或者个人扰乱社会经济秩序，破坏国家经济计划。
      source 15 "3" retained_from .amended1993
      ({ conclusion := "禁止任一类主体扰乱社会经济秩序，旧版另列破坏国家经济计划。",
         scopeNote := "新版「依法」约束国家的禁止，不把法条写成针对行为人另加的动作条件。" })
    | NOUN .nsubj retained_from .amended1993  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as prohibitingState =>
          { explanation := "新版「国家依法禁止」的主体；不是下层的行为人。" }
    | VERB as assessedProhibition  -- AI 层级原文：动词短语｜禁止任何组织或者个人扰乱社会经济秩序，破坏国家经济计划
      | ADP .adjunction .obl retained_from .amended1993 as legal  -- AI 层级原文：介词短语·修饰｜依法
        | ADP "依" => model legalRequirement : NormativeBasis := .sourceRequired =>
            { explanation := "依国家及其法律依据取证，不要求行为人证明自身获得授权。" }
        | NOUN "法" .obl =>
            model legalBasis : ObjectId := ⟨"cn.constitution.art15.prohibitionLegalBasis"⟩ =>
              { explanation := "「依法」修饰国家禁止这一规范层的行为。" }
      | VERB "禁止" =>
          model modality : NKind := .prohibition =>
              { explanation := "一项经证成的列明行为足以进入本款禁止判断；不据此认定刑罚或执法机关。" }
      | S .ccomp model actionAlternatives : SourceOperation := .disjunction  -- AI 层级原文：从句｜任何组织或者个人扰乱社会经济秩序，破坏国家经济计划
        | NOUN .nsubj  -- AI 层级原文：名词短语｜任何组织或者个人
          | DET "任何" .det =>
              model quantifier := prohibitUndermine.subjectQuantifier =>
                { explanation := "对每一行为人分别核对其类别和行为，不能借用他人的行为事实。" }
          | NOUN .any  -- AI 层级原文：名词短语｜组织或者个人
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model organization : ObjectId := ⟨"cn.constitution.art15.organization"⟩ =>
                      { explanation := "与个人择一的行为主体。" }
            | CCONJ "或者" .any,
                  { explanation := "组织和个人有一类成立即可。另一类未核且本类为否时仍缺证。" }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model person : ObjectId := ⟨"cn.constitution.art15.person"⟩ =>
                      { explanation := "与组织并列；不从此处判断国家机关身份。" }
        | VERB  -- AI 层级原文：动词短语｜扰乱社会经济秩序
          | VERB "扰乱" =>
              model disruption : ObjectId := ⟨"cn.constitution.art15.economicDisruption"⟩ =>
                  { explanation := "各版保留的扰乱社会经济秩序行为。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜社会经济秩序
            | NOUN "社会" .compound =>
                model orderSocialScope : ObjectId := ⟨"cn.constitution.art15.orderSocialScope"⟩ =>
                  { explanation := "对象为社会范围的经济秩序，非任意会场秩序。" }
            | NOUN "经济" .compound =>
                model orderEconomicDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "限制秩序的具体领域。" }
            | NOUN "秩序" =>
                model socialOrder : ObjectId := ⟨"cn.constitution.art15.socialEconomicOrder"⟩ =>
                    { explanation := "扰乱的客体是该经济秩序，不用经济计划代替。" }

        | VERB .conj through .amended1988 as plan  -- AI 层级原文：动词短语｜，破坏国家经济计划
          | PUNCT "，"
          | VERB "破坏" =>
              model planHarm : ObjectId := ⟨"cn.constitution.art15.planDisruption"⟩ =>
                { explanation := "旧版另一项受禁止行为；逗号不把两项写成缺一不可。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜国家经济计划
            | NOUN "国家" .nmod =>
                model planningState := stateNature.subject =>
                  { explanation := "此处修饰计划，是计划所属主体，不是破坏行为的行为人。" }
            | NOUN "经济" .compound =>
                model planEconomicDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "旧版另列的对象是经济领域的计划。" }
            | NOUN "计划" =>
                model nationalPlan : ObjectId := ⟨"cn.constitution.art15.nationalEconomicPlan"⟩ =>
                    { explanation := "旧版的独立禁止对象；不把经济秩序和经济计划混同。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EconomicOrder

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«015-EconomicOrder»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Kernel.Syntax.Tree.ClassifiedDuty
import CnLaw.Kernel.Syntax.Tree.PurposeObservation
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«011-NonPublicEconomy»
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.StateOwnershipEconomy

open CnLaw.Semantics.Constitution.EconomicOrder CnLaw.Semantics.Constitution.NonPublicEconomy
private def inputs15 := [article1,article4,article6,article7,article11,article15]
private def id15 (s : String) : ObjectId := ⟨"cn.constitution.art15." ++ s⟩
private def economy15 : ObjectId := ⟨"cn.constitution.art6.economicDomain"⟩
private def states15 : List FactStatus := [.established,.negated,.undetermined]
private def old15 : List Edition := [.enacted1982,.amended1988]
private def new15 : List Edition := [.amended1993,.amended1999,.amended2004,.amended2018]
private def sources15 := (HistoricalCorpus.checkedSites inputs15 article15).getD []
#guard sources15.length == 18
private def prohibitions15 := sources15.filter (·.identity == article15.key `prohibitDisorder)
#guard prohibitions15.length == 6
#guard prohibitions15.map (·.source.provision.paragraph) == ["2","2","3","3","3","3"]
private def fieldIdentity15 (e : Edition) (owner field : Lean.Name) : Option ObjectId := do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key owner) e).toOption
  (← (query s field).toOption).cursor.identity
private def fieldAbsent15 (e : Edition) (owner field : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key owner) e).toOption
  return (query s field).toOption.isNone).getD false
private def foundation15 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `establishSystem) e).toOption
  let c := (← (query s `establishSystem.foundation).toOption).cursor
  let head ← c.nominalHead.toOption
  let some modifier ← (c.nominalModifier .nmod).toOption | none
  let [ideology,owner] ← modifier.children | none
  return head.identity == some (id15 "institutionalBasis") &&
    owner.identity == some ⟨"cn.constitution.art6.socialistPublicOwnership"⟩ &&
    ideology.identity == some ⟨"cn.constitution.socialism"⟩).getD false
#guard old15.all foundation15
#guard new15.all fun e => fieldAbsent15 e `establishSystem `establishSystem.foundation
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `establishSystem) e).toOption
  let v := (← (query s `establishSystem.implement).toOption).cursor
  let p ← v.predication.toOption
  let h ← p.object.nominalHead.toOption
  return v.identity == some (id15 "implementEconomicSystem") &&
    (← p.subject.objectId.toOption) == ⟨"cn-prc"⟩ && h.identity == some economy15).getD false
private def system15 (e : Edition) (old : Bool) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `establishSystem) e).toOption
  let c := (← (query s (if old then `establishSystem.oldSystem else `establishSystem.newSystem)).toOption).cursor
  let h ← c.nominalHead.toOption
  let some modifier ← (c.nominalModifier .compound).toOption | none
  let nmod ← (c.nominalModifier .nmod).toOption
  return h.identity == some economy15 && (query s (if old then `establishSystem.newSystem else `establishSystem.oldSystem)).toOption.isNone &&
    if old then modifier.identity == some (id15 "plannedEconomy") && nmod.isNone
    else modifier.identity == some ⟨"cn.constitution.art11.socialistMarketEconomy"⟩ &&
      nmod.any (·.identity == some ⟨"cn.constitution.socialism"⟩)).getD false
#guard old15.all fun e => system15 e true
#guard new15.all fun e => system15 e false
#guard fieldIdentity15 .enacted1982 `establishSystem `establishSystem.planned != fieldIdentity15 .amended2018 `establishSystem `establishSystem.market
#guard fieldIdentity15 .enacted1982 `coordinateWithPlanning `coordinateWithPlanning.planningBalance != fieldIdentity15 .enacted1982 `coordinateWithPlanning `coordinateWithPlanning.marketAid
#guard (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `regulateEconomy) .amended2018).toOption
  return (← (query s `regulateEconomy.duty).toOption).cursor.modality == some .duty).getD false
private def subordinateQuotes15 (e : Edition) : List String := (do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `prohibitDisorder) e).toOption
  return (List.range s.record.tree.index.nodes.size).filterMap fun i => do
    let n ← Cursor.at? s i
    if n.node.row.grammar.category == PhraseStructure.Cat.S then some n.spelling else none).getD []
#guard (subordinateQuotes15 .enacted1982).contains "任何组织或者个人扰乱社会经济秩序，破坏国家经济计划"
#guard (subordinateQuotes15 .amended2018).contains "任何组织或者个人扰乱社会经济秩序"
#guard !(subordinateQuotes15 .amended2018).contains "任何组织或者个人扰乱社会经济秩序，破坏国家经济计划"
#guard fieldIdentity15 .amended1993 `establishSystem `establishSystem.market == some ⟨"cn.constitution.art11.socialistMarketEconomy"⟩
private def term15 (e : Edition) (name : Lean.Name) : Option (String × String × ProvisionId) := do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `establishSystem) e).toOption
  let t ← (s.term name).toOption
  return (t.spelling,s.record.site.source.provision.edition,s.record.site.identity)
#guard term15 .enacted1982 `establishSystem.plannedEconomyTerm == some ("计划经济","1982-12-04",article15.key `establishSystem)
#guard (term15 .amended1993 `establishSystem.plannedEconomyTerm).isNone
#guard term15 .amended1993 `CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm == some ("社会主义市场经济","1993-03-29",article15.key `establishSystem)
#guard (term15 .amended1988 `CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm).isNone
#guard (term15 .amended2018 `CnLaw.Semantics.Constitution.NonPublicEconomy.marketComponent.marketEconomyTerm).any (fun (_,_,owner) => owner == article15.key `establishSystem)
#guard (sources15.filter (·.identity == article15.key `coordinateWithPlanning)).map (·.source.provision.edition) == ["1982-12-04","1988-04-12"]
private def damaged15 (e : Edition) (owner field : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key owner) e).toOption
  let h ← (query s field).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) => if i == h.id then
    {r with value := none, names := [], grammar.references := []} else r
  let t ← certify rows
  return t.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false
#guard damaged15 .amended1993 `prohibitDisorder `prohibitDisorder.prohibitingState
#guard damaged15 .amended1993 `prohibitDisorder `prohibitDisorder.legalBasis
#guard damaged15 .amended1988 `prohibitDisorder `prohibitDisorder.planHarm
#guard damaged15 .amended1988 `prohibitDisorder `prohibitDisorder.nationalPlan
#guard damaged15 .amended1993 `prohibitDisorder `prohibitDisorder.socialOrder
#guard damaged15 .enacted1982 `establishSystem `establishSystem.basis
#guard damaged15 .amended2018 `prohibitDisorder `prohibitDisorder.legalBasis
#guard damaged15 .amended1988 `prohibitDisorder `prohibitDisorder.quantifier
private def crossEdition15 (owner : Lean.Name) (a b : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let current ← (db.atEdition (article15.key owner) a).toOption
  let prior ← (db.atEdition (article15.key owner) b).toOption
  return !validate current prior.record.site prior.record.tree.rows).getD false
#guard crossEdition15 `prohibitDisorder .amended1993 .amended1988
#guard crossEdition15 `establishSystem .amended1988 .amended1993
#guard (HistoricalCorpus.checkedSites inputs15 article15).isSome

-- Source-bound issuer, separately evidenced actor classes and each actual
-- listed conduct. Neither a removed action nor a different target can enter.
private def disorder15 (e : Edition) (scope : FactStatus)
    (checkBasis : ObjectId → ObjectId → FactStatus) (actor : ObjectId → FactStatus)
    (actions : ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `prohibitDisorder) e).toOption
  let root := (← (query s `prohibitDisorder).toOption).cursor
  let p ← root.classifiedProhibition.toOption
  guard (p.operator.modality == some .prohibition && p.classes.map (·.category) == [id15 "organization",id15 "person"])
  let person : ObjectId := ⟨"case.actor"⟩
  let mut facts : Observations Nat := p.classes.map fun c => (c.demand (0 : Nat) person,actor c.category)
  let basis ← (p.basisDemand (0 : Nat)).toOption
  guard (basis.isNone == old15.contains e)
  if let some key := basis then
    let .normativeBasis authority legal operator := key.role | none
    guard (operator.occurrence == p.operator.id && authority.identity == ⟨"cn-prc"⟩ && legal.identity == id15 "prohibitionLegalBasis")
    facts := facts ++ [(key,checkBasis authority.identity legal.identity)]
  let keys ← (p.actionDemands (0 : Nat) person).toOption
  guard (keys.length == if old15.contains e then 2 else 1)
  for key in keys do
    let .qualifiedCondition who op target qualifications := key.role | none
    let action ← op.identity
    guard (who == person && qualifications.all (·.governor == target.occurrence))
    if action == id15 "economicDisruption" then
      guard (target.identity == id15 "socialEconomicOrder" && qualifications.map (·.member.identity) == [id15 "orderSocialScope",economy15])
    else
      guard (old15.contains e && action == id15 "planDisruption" && target.identity == id15 "nationalEconomicPlan" &&
        qualifications.map (·.member.identity) == [⟨"cn-prc"⟩,economy15])
    facts := facts ++ [(key,actions action target.identity)]
  (p.status (0 : Nat) person scope facts).toOption
private def tupleDisorder15 (e : Edition) (scope basis organization person disrupt plan : FactStatus) :=
  disorder15 e scope (fun _ _ => basis)
    (fun who => if who == id15 "organization" then organization else if who == id15 "person" then person else .negated)
    (fun act target => if act == id15 "economicDisruption" && target == id15 "socialEconomicOrder" then disrupt
      else if act == id15 "planDisruption" && target == id15 "nationalEconomicPlan" then plan else .negated)
#guard tupleDisorder15 .amended1988 .established .undetermined .established .negated .negated .established == some .established
#guard tupleDisorder15 .amended1988 .established .undetermined .negated .established .established .negated == some .established
#guard tupleDisorder15 .amended1993 .established .established .established .negated .negated .established == some .negated
#guard tupleDisorder15 .amended2018 .established .undetermined .negated .established .established .negated == some .undetermined
#guard tupleDisorder15 .amended2018 .established .established .negated .established .established .negated == some .established
private def queriedDisorder15 (e : Edition) (basis : FactStatus) (action : ObjectId)
    (target : ObjectId := if action == id15 "planDisruption" then id15 "nationalEconomicPlan" else id15 "socialEconomicOrder") :=
  disorder15 e .established (fun who law => if who == ⟨"cn-prc"⟩ && law == id15 "prohibitionLegalBasis" then basis else .negated)
    (fun who => .ofBool (who == id15 "person")) (fun a t => .ofBool (a == action && t == target))
#guard queriedDisorder15 .amended1988 .negated (id15 "planDisruption") == some .established
#guard queriedDisorder15 .amended1993 .established (id15 "planDisruption") == some .negated
#guard queriedDisorder15 .amended2018 .undetermined (id15 "economicDisruption") == some .undetermined
#guard queriedDisorder15 .amended2018 .established (id15 "economicDisruption") == some .established
#guard queriedDisorder15 .amended1988 .established (id15 "planDisruption") (id15 "socialEconomicOrder") == some .negated
#guard queriedDisorder15 .amended2018 .established (id15 "economicDisruption") (id15 "nationalEconomicPlan") == some .negated
#guard disorder15 .amended1993 .established (fun _ _ => .established)
  (fun who => if who == id15 "organization" then .undetermined else .negated) (fun _ _ => .established) == some .undetermined
#guard disorder15 .amended2018 .established (fun _ _ => .established)
  (fun who => if who == id15 "organization" then .established else .undetermined) (fun _ _ => .established) == some .established
#guard
  let run := fun organization person => tupleDisorder15 .amended2018 .established .established organization person .established .negated
  run .established .negated == some .established && run .negated .established == some .established &&
    run .negated .negated == some .negated && run .undetermined .negated == some .undetermined
#guard History.supportedEditions.all fun e => states15.all fun org => states15.all fun person => states15.all fun disrupt => states15.all fun plan =>
  tupleDisorder15 e .established .established org person disrupt plan ==
    some ((org.or person).and (disrupt.or (if old15.contains e then plan else .negated)))
-- Same-text damage to a real group, dependence or source occurrence cannot
-- authenticate a different reading of the originally selected clause.
private def wrongDisorderGeometry15 (e : Edition) (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let key := article15.key `prohibitDisorder
  let s ← (db.atEdition key e).toOption
  let root := (← (query s `prohibitDisorder).toOption).cursor
  let p ← root.classifiedProhibition.toOption
  let personal := (← (query s `prohibitDisorder.person).toOption).cursor
  let group ← personal.parent?
  let legal := (← (query s `prohibitDisorder.legal).toOption).cursor
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if mode == 0 && i == group.id then {r with group := none}
    else if mode == 1 && i == personal.id then {r with grammar.dependency := some .obj}
    else if mode == 2 && i == legal.id then {r with grammar.dependency := some .nsubj}
    else r
  let changed ← certify rows
  guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && edition == e then .ok ⟨s.record.site,changed⟩ else db.record id edition
  let modified : Registry Edition := {db with record := alternate}
  let choice ← (modified.atEdition key e).toOption
  let changedRoot := (← (query choice `prohibitDisorder).toOption).cursor
  return (changedRoot.classifiedProhibition).toOption.isNone).getD false
#guard wrongDisorderGeometry15 .amended2018 0
#guard wrongDisorderGeometry15 .amended2018 1
#guard wrongDisorderGeometry15 .amended2018 2

private def economicDuties15 (e : Edition) (scope : FactStatus) (actor : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (NKind × ObjectId × FactStatus)) := do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `regulateEconomy) e).toOption
  let mut out := []
  for name in [`regulateEconomy.strengthen,`regulateEconomy.improve] do
    let verb := (← (query s name).toOption).cursor
    let frame ← (verb.predicateContentFor none).toOption
    let [t] ← frame.targets.toOption | none
    let (key,contexts) ← (t.observationDemands (0 : Nat)).toOption
    let .predicateObservation evidence := key.role | none
    let subject ← evidence.subject
    let op ← evidence.predicate.identity
    let [qualifier] := evidence.qualifications | none
    let role := if name == `regulateEconomy.strengthen then UD.DepRel.compound else UD.DepRel.amod
    guard (contexts.isEmpty && qualifier.governor == evidence.target.occurrence && qualifier.relation == role &&
      subject.identity == ⟨"cn-prc"⟩ && frame.modal.any (·.modality == some .duty))
    let result ← (t.observationStatus (0 : Nat) (scope.and (.ofBool (actor == subject.identity)))
      [(key,observe op evidence.target.identity qualifier.member.identity)]).toOption
    out := out ++ [(.duty,evidence.target.identity,result)]
  return out
#guard new15.all fun e => economicDuties15 e .established ⟨"cn-prc"⟩ (fun _ _ _ => .established) ==
  some [(.duty,id15 "economicLegislation",.established),(.duty,id15 "macroRegulation",.established)]
#guard (economicDuties15 .amended1988 .established ⟨"cn-prc"⟩ (fun _ _ _ => .established)).isNone
#guard economicDuties15 .amended2018 .established ⟨"cn-prc"⟩ (fun act obj aspect =>
  if act == id15 "strengthenLegislation" && obj == id15 "economicLegislation" && aspect == economy15 then .established
  else if act == id15 "improveMacroRegulation" && obj == id15 "macroRegulation" && aspect == id15 "macroScope" then .undetermined else .negated)
  == some [(.duty,id15 "economicLegislation",.established),(.duty,id15 "macroRegulation",.undetermined)]
#guard economicDuties15 .amended2018 .established ⟨"other"⟩ (fun _ _ _ => .established) ==
  some [(.duty,id15 "economicLegislation",.negated),(.duty,id15 "macroRegulation",.negated)]
#guard economicDuties15 .amended2018 .undetermined ⟨"cn-prc"⟩ (fun _ _ _ => .established) ==
  some [(.duty,id15 "economicLegislation",.undetermined),(.duty,id15 "macroRegulation",.undetermined)]

-- Exact canonical source ownership, not a generated declaration alias.
#guard (show Option Bool from do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article11.key `marketComponent) .amended1999).toOption
  let h := (← (query s `marketComponent.marketEconomyHead).toOption).cursor
  let parent ← h.parent?
  let [name] := parent.node.row.grammar.references.filterMap (fun link => match link with | .exported name => some name | _ => none) | none
  let citation ← (parent.resolve name).toOption
  return citation.targetKey == article15.key `establishSystem && citation.origin.spelling == "社会主义市场经济").getD false

-- These observations answer only their real instrument or purpose occurrence.
private def planning15 (e : Edition) (scope : FactStatus) (actor : ObjectId)
    (measures : ObjectId → ObjectId → ObjectId → FactStatus)
    (purpose : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (ObjectId × FactStatus) × FactStatus) := do
  let db ← (History.registryFor inputs15).toOption
  let s ← (db.atEdition (article15.key `coordinateWithPlanning) e).toOption
  let ensure := (← (query s `coordinateWithPlanning.ensure).toOption).cursor
  let matrix ← ensure.parent?
  let clause ← matrix.role .ccomp
  let p ← clause.purposeFrame.toOption
  let d ← (p.observationDemands (0 : Nat)).toOption
  let mut facts : Observations Nat := []
  guard (p.governingModality.any (·.modality == some .purpose) && d.issuer == ⟨"cn-prc"⟩ &&
    d.instruments.map Prod.fst == [id15 "planningBalance",id15 "marketAdjustmentAid"])
  for (member,key) in d.instruments do
    let .purposeInstrument instrument := key.role | none
    let [basis] := instrument.qualifications.filter (fun q => q.governor == instrument.instrument.occurrence && q.relation == .nmod) | none
    let [aspect] := instrument.qualifications.filter (fun q => q.governor == instrument.instrument.occurrence && q.relation == .amod) | none
    guard (member == instrument.instrument.identity && instrument.issuer.identity == d.issuer)
    facts := facts ++ [(key,measures member basis.member.identity aspect.member.identity)]
  let .purposeGoal goal := d.goal.role | none
  let [operation] := goal.governors | none
  let op ← operation.identity
  let subject ← goal.goal.subject
  let development ← goal.goal.predicate.identity
  let [ratio,manner] := goal.modifiers | none
  guard (goal.goal.object.isNone && ratio.relation == .advmod && ratio.governor == goal.goal.predicate.occurrence &&
    op == id15 "ensureEconomicGrowth" && development == id15 "coordinatedDevelopment" && ratio.member.identity == id15 "proportionality" &&
    manner.relation == .advmod && manner.governor == goal.goal.predicate.occurrence && manner.member.identity == development)
  facts := facts ++ [(d.goal,purpose op subject.identity development ratio.member.identity)]
  return d.evaluate actor scope facts
#guard planning15 .enacted1982 .established ⟨"cn-prc"⟩
  (fun means action aspect => if means == id15 "planningBalance" && action == id15 "planningAsMeans" && aspect == id15 "integratedBalance" then .established
    else if means == id15 "marketAdjustmentAid" && action == id15 "marketAdjust" && aspect == id15 "auxiliaryRole" then .undetermined else .negated)
  (fun act economy development proportion => if act == id15 "ensureEconomicGrowth" && economy == ⟨"cn.constitution.art7.nationalEconomy"⟩ &&
      development == id15 "coordinatedDevelopment" && proportion == id15 "proportionality" then .established else .negated)
  == some ([(id15 "planningBalance",.established),(id15 "marketAdjustmentAid",.undetermined)],.established)
#guard planning15 .enacted1982 .established ⟨"cn-prc"⟩ (fun means _ _ => .ofBool (means == id15 "marketAdjustmentAid"))
  (fun _ _ _ _ => .undetermined) == some ([(id15 "planningBalance",.negated),(id15 "marketAdjustmentAid",.established)],.undetermined)
#guard old15.all fun e => (planning15 e .established ⟨"cn-prc"⟩ (fun _ _ _ => .established) (fun _ _ _ _ => .established)) ==
  some ([(id15 "planningBalance",.established),(id15 "marketAdjustmentAid",.established)],.established)
CNLAW-END-TESTS -/
