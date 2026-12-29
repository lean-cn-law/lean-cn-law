import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：自然资源的归属、保护和禁令

区别自然资源的开放列举、依法集体所有的例外、国家的两项义务和对侵占或破坏的禁令。
不以资源名称代替权属证据，也不由禁令推定执法权限或处罚。
-/
namespace CnLaw.Semantics.Constitution.NaturalResources
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article9
  retained_from .enacted1982
  where
  | S resourceOwnership source 9 "1"
    -- AI 层级原文：句子｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源，都属于国家所有，即全民所有；由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外。
    | S  -- AI 层级原文：从句｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源，都属于国家所有，即全民所有
      | NOUN  -- AI 层级原文：名词短语｜矿藏、水流、森林、山岭、草原、荒地、滩涂等自然资源
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜矿藏、水流、森林、山岭、草原、荒地、滩涂等
          , { description := "具体资源是否属于本条范围，仍须有分类证据。" }
          | NOUN as listedResources  -- AI 层级原文：名词短语｜矿藏、水流、森林、山岭、草原、荒地、滩涂
            | NOUN "矿藏" =>
                model mineralDeposit : ObjectId := ⟨"cn.constitution.art9.mineralDeposit"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
            | PUNCT "、"
            | NOUN "水流" .conj =>
                model waters : ObjectId := ⟨"cn.constitution.art9.waters"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
            | PUNCT "、"
            | NOUN "森林" .conj =>
                model forest : ObjectId := ⟨"cn.constitution.art9.forest"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
            | PUNCT "、"
            | NOUN "山岭" .conj =>
                model mountain : ObjectId := ⟨"cn.constitution.art9.mountain"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
            | PUNCT "、"
            | NOUN "草原" .conj =>
                model grassland : ObjectId := ⟨"cn.constitution.art9.grassland"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
            | PUNCT "、"
            | NOUN "荒地" .conj =>
                model wasteland : ObjectId := ⟨"cn.constitution.art9.wasteland"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
            | PUNCT "、"
            | NOUN "滩涂" .conj =>
                model tidalFlat : ObjectId := ⟨"cn.constitution.art9.tidalFlat"⟩ =>
                  { explanation := "本句列出的自然资源例子；个案仍须核对类别。" }
          | PART "等" =>
              model openExamples := true =>
                { explanation := "开放列举，未列名不等于不属自然资源。" }
        | NOUN condition resources export_term naturalResourcesTerm as resourceCharacter  -- AI 层级原文：名词短语｜自然资源
          | ADJ "自然" .amod =>
              model naturalCharacter : ObjectId := ⟨"cn.constitution.art9.naturalCharacter"⟩ =>
                { explanation := "限定这里所指的资源类别，不把所有财产都并入。" }
          | NOUN "资源" =>
              model resources : ObjectId := ⟨"cn.constitution.art9.naturalResources"⟩ =>
                { explanation := "中心词统摄原文开放列举，不直接认定资产权属。" }
          , { description := "归属、利用和禁令所指的类别；不由此确认某项资产的权属。" }
      | PUNCT "，"
      | VERB model classification : NKind := .definition  -- AI 层级原文：动词短语｜都属于国家所有，即全民所有
        | ADV "都" =>
            model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句范围中的资源；同时保留后面的集体例外。" }
        | VERB "属于" =>
            model defaultRelation : ObjectId := ⟨"cn.constitution.art9.belongsByDefault"⟩ =>
              { explanation := "表达一般归属，仍受后面的法定例外限定。" }
        | NOUN as defaultOwnership  -- AI 层级原文：名词短语｜国家所有，即全民所有
          | NOUN  -- AI 层级原文：名词短语｜国家所有
            | NOUN "国家" .nmod =>
                model state := stateNature.subject =>
                  { explanation := "国家所有在本句由「即全民所有」说明。" }
            | NOUN "所有" =>
                model stateOwnerMode : ObjectId := ⟨"cn.constitution.art9.stateOwnership"⟩ =>
                  { explanation := "国家所有是本句的默认归属，由后面的全民所有说明。" }
          | PUNCT "，"
          | NOUN .appos  -- AI 层级原文：名词短语｜即全民所有
            | ADV "即" .advmod => model ownershipReading : CnLaw.Interpretation.AppositionReading := .specifies =>
                { explanation := "解释国家所有的性质，不增加第二个所有人。" }
            | NOUN use_term publicOwnershipFoundation.ownershipByAllTerm  -- AI 层级原文：名词短语｜全民所有
              | NOUN "全民" .nmod =>
                  model allPeople := publicOwnershipFoundation.allPeopleOwner =>
                    { explanation := "归属在本句由国家所有说明，不等于另一个并列所有人。" }
              | NOUN "所有" =>
                  model ownershipByAll : ObjectId := publicOwnershipFoundation.ownershipByAll =>
                    { explanation := "沿用第六条所有制概念，句中用来说明国家所有。" }
        , { description := "「全民所有」同位说明本句中的国家所有，不增加并列所有人。" }
    | PUNCT "；"
    | S .exception  -- AI 层级原文：从句｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外
      | NOUN  -- AI 层级原文：名词短语｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂
        , { description := "依法认定集体所有的限定覆盖所列五类；不是只有森林带这个限定。" }
        | S .acl condition collectiveModeHead  -- AI 层级原文：从句｜由法律规定属于集体所有的
          | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由法律
            | ADP "由",
                { explanation := "法定例外须核对适用法律及其规定，不仅核对资源类别或所有权。", value := .term resourceOwnership.collectivePrescription }
            | NOUN "法律" =>
                model collectiveLaw : ObjectId := ⟨"cn.constitution.art9.collectiveExceptionLaw"⟩ =>
                  { explanation := "本键核对规定该项资源集体所有的适用法源，不借第五条与行政法规并列的分类键推定适用性。" }
          | VERB "规定" =>
              model collectivePrescription : ObjectId := ⟨"cn.constitution.art9.prescribesCollectiveException"⟩ =>
                { explanation := "需要法律确实规定集体所有，非仅出现集体管理。" }
          | VERB  -- AI 层级原文：动词短语｜属于集体所有
            | VERB "属于" =>
                model exceptionRelation : ObjectId := ⟨"cn.constitution.art9.belongsCollectively"⟩ =>
                  { explanation := "例外仍是权属判断，不同于经营或使用。" }
            | NOUN  -- AI 层级原文：名词短语｜集体所有
              | NOUN "集体" =>
                  model collectiveHolder := publicOwnershipFoundation.collectiveOwner =>
                    { explanation := "限定集体这一归属端，不由类别推定个案所有主体。" }
              | NOUN "所有" =>
                  model collectiveModeHead : ObjectId := ⟨"cn.constitution.art9.legallyCollectiveOwnership"⟩ =>
                    { explanation := "这里只表达法定集体所有，不能以承包或管理代替。" }
              , { description := "是依法认定的集体所有，不由资源名称或经营方式推定。" }
          | PART "的" =>
              model byLaw : SourceOperation := .conjunction =>
                  { explanation := "法律依据与集体所有证据共同限定例外。" }
        | NOUN .any as exceptionResources condition  -- AI 层级原文：名词短语｜森林和山岭、草原、荒地、滩涂
          | NOUN "森林" =>
              model exceptionForest := resourceOwnership.forest =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。" }
          | CCONJ "和" =>
              model exceptionKinds : SourceOperation := .disjunction =>
                  { explanation := "就一项资源核查，五类中任一类均可进入例外审查。" }
          | NOUN "山岭" .conj =>
              model exceptionMountain := resourceOwnership.mountain =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。" }
          | PUNCT "、"
          | NOUN "草原" .conj =>
              model exceptionGrassland := resourceOwnership.grassland =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。" }
          | PUNCT "、"
          | NOUN "荒地" .conj =>
              model exceptionWasteland := resourceOwnership.wasteland =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。" }
          | PUNCT "、"
          | NOUN "滩涂" .conj =>
              model exceptionTidalFlat := resourceOwnership.tidalFlat =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。" }
      | VERB "除外",
            { explanation := "输入是属本句范围的资源、属例外五类、依法确认集体所有；输出依次为默认归属与集体例外。" }
      , { description := "只用例外组实际绑定的五类；类别和依法确认权属是两个证据。" }
    | PUNCT "。"

  | S protectResources source 9 "2"  -- AI 层级原文：句子｜国家保障自然资源的合理利用，保护珍贵的动物和植物。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "两项职责共用主体；本句不分派给特定机关。" }
    | VERB  -- AI 层级原文：动词短语｜保障自然资源的合理利用，保护珍贵的动物和植物
      | VERB  -- AI 层级原文：动词短语｜保障自然资源的合理利用
        | VERB "保障" =>
            model guarantee : NKind := .duty =>
              { explanation := "保障合理利用是国家职责，不等于发给某次利用的许可。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜自然资源的合理利用
          | VERB as reasonableUseTarget
            | NOUN .obj  -- AI 层级原文：名词短语·修饰｜自然资源的
              | NOUN condition protectedResourceHead as protectedResourceCharacter use_term resourceOwnership.naturalResourcesTerm  -- AI 层级原文：名词短语｜自然资源
                | ADJ "自然" .amod =>
                    model protectedNatural := resourceOwnership.naturalCharacter =>
                      { explanation := "复用本条限定自然资源的性质，不将其他对象纳入。" }
                | NOUN "资源" =>
                    model protectedResourceHead := resourceOwnership.resources =>
                      { explanation := "复用本条的自然资源类别。" }
              | PART "的", { explanation := "名词性行为的对象是自然资源。" }
            | ADJ "合理" .advmod =>
                model reasonableness : ObjectId := ⟨"cn.constitution.art9.reasonableUseQuality"⟩ =>
                  { explanation := "限定利用的方式是否合理，不由此发放利用许可。" }
            | VERB "利用" =>
                model useAction : ObjectId := ⟨"cn.constitution.art9.useNaturalResources"⟩ =>
                  { explanation := "与合理性共同构成职责对象，个案行为仍须判断。" }
            , { description := "把合理利用作为职责对象；本句不授权具体利用。" }
        , { description := "用同一自然资源类别的证据判断保障义务。" }
      | PUNCT "，"
      | VERB .conj as preservationFrame  -- AI 层级原文：动词短语｜保护珍贵的动物和植物
        | VERB "保护" =>
            model protection : NKind := .duty =>
              { explanation := "对珍贵动植物的保护职责，不从中推断被指定的执法机关。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜珍贵的动物和植物
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜珍贵的
            , { description := "", adjunctDistribution := .distributive }
            | ADJ "珍贵" =>
                model precious : ObjectId := ⟨"cn.constitution.art9.preciousSpeciesQualifier"⟩ =>
                  { explanation := "共同限定动物和植物；类别证据不代替珍贵性证据。" }
            | PART "的", { explanation := "珍贵性须就所查对象证明。" }
          | NOUN  -- AI 层级原文：名词短语｜动物和植物
            | NOUN "动物" =>
                model animal : ObjectId := ⟨"cn.constitution.art9.animal"⟩ =>
                  { explanation := "所列保护对象类别之一；还须核对珍贵性。" }
            | CCONJ "和" .any, { explanation := "两类均受保护，不要求同一对象兼属两类。" }
            | NOUN "植物" .conj =>
                model plant : ObjectId := ⟨"cn.constitution.art9.plant"⟩ =>
                  { explanation := "所列保护对象类别之一；同样核对珍贵性。" }
          , { description := "「珍贵」共同限定动物和植物。" }
    | PUNCT "。"

  | S prohibitEncroachment source 9 "2"  -- AI 层级原文：句子｜禁止任何组织或者个人用任何手段侵占或者破坏自然资源。
    | VERB  -- AI 层级原文：动词短语｜禁止任何组织或者个人用任何手段侵占或者破坏自然资源
      | VERB "禁止" =>
          model modality : NKind := .prohibition =>
            { explanation := "禁止所列的两类行为；不由禁令自动推出处罚或授权。" }
      | S .ccomp  -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏自然资源
        | NOUN .nsubj  -- AI 层级原文：名词短语｜任何组织或者个人
          | DET "任何" .det =>
              model anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "不预先排除任何组织或个人；实际主体须核实。" }
          | NOUN .any  -- AI 层级原文：名词短语｜组织或者个人
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model organization : ObjectId := ⟨"cn.constitution.art9.organizations"⟩ =>
                    { explanation := "组织分支；不把前条某一限缩解释自动搬来。" }
            | CCONJ "或者", { explanation := "组织与个人任一分支均可满足主体条件。" }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model person : ObjectId := ⟨"cn.constitution.art9.persons"⟩ =>
                    { explanation := "个人分支；不以组织条件代替。" }
        | VERB as actions  -- AI 层级原文：动词短语｜用任何手段侵占或者破坏自然资源
          | ADP .adjunction .obl as prohibitedMeans
            -- AI 层级原文：介词短语·修饰｜用任何手段
            , { description := "「任何手段」共辖侵占和破坏；不增加限于某种手段的条件。",
                adjunctDistribution := .distributive }
            | ADP "用",
                  { explanation := "把不限种类的手段同时挂接到侵占、破坏，不另添特定手段要件。" }
            | NOUN .obl  -- AI 层级原文：名词短语｜任何手段
              | DET "任何" =>
                  model anyMeans : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "不限定特定手段，同时覆盖侵占与破坏。" }
              | NOUN "手段" =>
                  model meansScope : ObjectId := ⟨"cn.constitution.art9.anyMeansScope"⟩ =>
                    { explanation := "与「任何」合用，不把侵占或破坏限缩为某类手段。" }
          | VERB .any  -- AI 层级原文：动词短语｜侵占或者破坏
            | VERB "侵占" =>
                model encroach : ObjectId := ⟨"cn.constitution.art9.encroachResources"⟩ =>
                  { explanation := "侵占是一个独立分支；不从该词推出个案定性。" }
            | CCONJ "或者", { explanation := "侵占或破坏任一行为均落入禁止范围。" }
            | VERB "破坏" .conj =>
                model damage : ObjectId := ⟨"cn.constitution.art9.damageResources"⟩ =>
                  { explanation := "破坏是另一分支；不要求侵占同时发生。" }
          | NOUN .obj condition prohibitedResourceHead as prohibitedResourceCharacter use_term resourceOwnership.naturalResourcesTerm  -- AI 层级原文：名词短语｜自然资源
            | ADJ "自然" .amod =>
                model prohibitedNatural := resourceOwnership.naturalCharacter =>
                  { explanation := "复用本条限定自然资源的性质，不将其他对象纳入。" }
            | NOUN "资源" =>
                model prohibitedResourceHead := resourceOwnership.resources =>
                  { explanation := "复用本条的自然资源类别。" }
      , { description := "主体与行为各为析取，资源和法源适用性仍须证据；不推出处罚或执行的授权。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NaturalResources

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Semantics.ConductSourceScope
namespace SelectedScope9
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open NaturalResources

private def check9 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article9]).toOption
  let s ← (db.atEdition (article9.key `resourceOwnership) epoch).toOption
  let region ← (query s `resourceOwnership).toOption
  let endpoint ← (query s `resourceOwnership.collectiveModeHead).toOption
  guard endpoint.cursor.identity.isSome
  guard (region.node.start ≤ endpoint.id && endpoint.id < region.id)
  return true
#guard History.supportedEditions.all fun e => check9 e == some true
end SelectedScope9

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Semantics.ConductSourceScope
open CnLaw.Semantics.Constitution.NaturalResources CnLaw.Semantics.Constitution.Tests.Sources
#guard History.supportedEditions.all fun e => sameBan e true
#guard History.supportedEditions.all resourceDuties9
#guard (HistoricalCorpus.checkedSites sources9and12 article9).any (·.length == 18)
#guard History.supportedEditions.all fun e => badBan9and12 e true
#guard History.supportedEditions.all fun e => concreteCase9and12 e true
CNLAW-END-TESTS -/
