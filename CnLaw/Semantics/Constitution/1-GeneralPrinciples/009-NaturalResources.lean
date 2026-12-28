import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：自然资源的归属、保护和禁令

区别自然资源的开放列举、依法集体所有的例外、国家的两项义务和对侵占或破坏的禁令。
不以资源名称代替权属证据，也不由禁令推定执法权限或处罚。
-/
namespace CnLaw.Semantics.Constitution.NaturalResources

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature prohibitUndermine)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)
open CnLaw.Semantics.Constitution.EthnicRelations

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
    | S  -- AI 层级原文：从句｜由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂除外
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
              , { description := "是依法认定的集体所有，不由资源名称或经营方式推定。"
                  formalization := fun node =>
                    model collectiveOwnerMode := resourceOwnership.collectiveModeHead =>
                    model collectiveOwnershipCharacter :
                      (PropertyAttribution ObjectId (ObjectId × ObjectId)) :=
                      ⟨collectiveOwnerMode, (resourceOwnership.exceptionRelation, resourceOwnership.collectiveHolder)⟩ =>
                      node }
          | PART "的" =>
              model byLaw := FactStatus.and =>
                  { explanation := "法律依据与集体所有证据共同限定例外。" }
        | NOUN .any as exceptionResources condition  -- AI 层级原文：名词短语｜森林和山岭、草原、荒地、滩涂
          | NOUN "森林" =>
              model exceptionForest := resourceOwnership.forest =>
                { explanation := "复用前句的资源类别；这一类只有依法集体所有才除外。" }
          | CCONJ "和" =>
              model exceptionKinds := FactStatus.or =>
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
      | VERB "除外" =>
          model ownership :
            ((FactStatus × FactStatus × FactStatus) → FactStatus × FactStatus) :=
            (fun (inScopeResource, listedType, collectiveByLaw) =>
              let exception := listedType.and collectiveByLaw
              (inScopeResource.and exception.not, inScopeResource.and exception)) =>
            { explanation := "输入是属本句范围的资源、属例外五类、依法确认集体所有；输出依次为默认归属与集体例外。" }
      , { description := "只用例外组实际绑定的五类；类别和依法确认权属是两个证据。"
          formalization := fun node =>
            model ownershipFor :
              ((ObjectId → FactStatus) → (ObjectId → FactStatus) → FactStatus × FactStatus) :=
              (let tree := resourceOwnership.syntax
               let domain := (tree.compileBoundConditions
                 (evidence := (inferInstance : ConditionEvidence (ObjectId → FactStatus)))
                 (withinClauseOf := some ``resourceOwnership.resources)).toOption
               let exceptionScope :=
                 (tree.compileBoundConditions
                   (evidence := (inferInstance : ConditionEvidence (ObjectId → FactStatus)))
                   (withinClauseOf := some ``resourceOwnership.ownership)).toOption
               fun classify rights =>
                 match domain, exceptionScope with
                 | some governing, some exception =>
                   let common := governing.evaluate classify
                   let listed := (resourceOwnership.listedResources.map classify).foldl FactStatus.or .negated
                   let scope := if resourceOwnership.openExamples then common else common.and listed
                   if resourceOwnership.quantified == .universal then
                     let status := exception.evaluate fun key =>
                       if key == resourceOwnership.collectiveModeHead then
                         rights resourceOwnership.collectiveOwnerMode
                       else classify key
                     resourceOwnership.ownership (scope, status, .established)
                   else (.undetermined, .undetermined)
                 | _, _ => (.undetermined, .undetermined)) =>
            model ownershipForLegalBasis :=
              (Observation.withRequiredBasis ownershipFor resourceOwnership.byLaw
                resourceOwnership.collectiveLaw resourceOwnership.collectivePrescription) => node }
    | PUNCT "。"

  | S protectResources source 9 "2"  -- AI 层级原文：句子｜国家保障自然资源的合理利用，保护珍贵的动物和植物。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "两项职责共用主体；本句不分派给特定机关。" }
    | VERB  -- AI 层级原文：动词短语｜保障自然资源的合理利用，保护珍贵的动物和植物
      | VERB model reasonableUse := protectResources.guarantee  -- AI 层级原文：动词短语｜保障自然资源的合理利用
        | VERB "保障" =>
            model guarantee : NKind := .duty =>
              { explanation := "保障合理利用是国家职责，不等于发给某次利用的许可。" }
        | NOUN  -- AI 层级原文：名词短语｜自然资源的合理利用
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
        , { description := "用同一自然资源类别的证据判断保障义务。"
            formalization := fun node =>
              model reasonableUseFor : Observation.ScopeEvidence FactStatus :=
                (fun force check =>
                  (((protectResources.syntax.queryRule protectResources.model
                    (clause_field protectResources.model.Shape.reasonableUse) force check).toOption.filter
                      (fun answer => answer.candidate.expected == .duty)).map (·.status)).getD .undetermined) => node }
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
      | S model rule := prohibitEncroachment.modality  -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏自然资源
        | NOUN  -- AI 层级原文：名词短语｜任何组织或者个人
          | DET "任何" .det =>
              model anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "不预先排除任何组织或个人；实际主体须核实。" }
          | NOUN .any model eitherActor  -- AI 层级原文：名词短语｜组织或者个人
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model organization : ObjectId := ⟨"cn.constitution.art9.organizations"⟩ =>
                    { explanation := "组织分支；不把前条某一限缩解释自动搬来。" }
            | CCONJ "或者", { explanation := "组织与个人任一分支均可满足主体条件。", value := .term prohibitEncroachment.eitherActor.combinePair }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model person : ObjectId := ⟨"cn.constitution.art9.persons"⟩ =>
                    { explanation := "个人分支；不以组织条件代替。" }
        | VERB as actions  -- AI 层级原文：动词短语｜用任何手段侵占或者破坏自然资源
          | ADP .adjunction (prohibitedMeans := prohibitEncroachment.byMeans prohibitEncroachment.meansScope prohibitEncroachment.actions)
            -- AI 层级原文：介词短语·修饰｜用任何手段
            , { description := "「任何手段」共辖侵占和破坏；不增加限于某种手段的条件。",
                adjunctDistribution := .distributive }
            | ADP "用" =>
                model byMeans :
                  (ObjectId → List ObjectId → PropertyAttribution ObjectId (List ObjectId)) :=
                  (fun manner actions => ⟨manner, actions⟩) =>
                  { explanation := "把不限种类的手段同时挂接到侵占、破坏，不另添特定手段要件。" }
            | NOUN  -- AI 层级原文：名词短语｜任何手段
              | DET "任何" =>
                  model anyMeans : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                    { explanation := "不限定特定手段，同时覆盖侵占与破坏。" }
              | NOUN "手段" =>
                  model meansScope : ObjectId := ⟨"cn.constitution.art9.anyMeansScope"⟩ =>
                    { explanation := "与「任何」合用，不把侵占或破坏限缩为某类手段。" }
          | VERB .any model eitherAction  -- AI 层级原文：动词短语｜侵占或者破坏
            | VERB "侵占" =>
                model encroach : ObjectId := ⟨"cn.constitution.art9.encroachResources"⟩ =>
                  { explanation := "侵占是一个独立分支；不从该词推出个案定性。" }
            | CCONJ "或者", { explanation := "侵占或破坏任一行为均落入禁止范围。", value := .term prohibitEncroachment.eitherAction.combinePair }
            | VERB "破坏" .conj =>
                model damage : ObjectId := ⟨"cn.constitution.art9.damageResources"⟩ =>
                  { explanation := "破坏是另一分支；不要求侵占同时发生。" }
          | NOUN condition prohibitedResourceHead as prohibitedResourceCharacter use_term resourceOwnership.naturalResourcesTerm  -- AI 层级原文：名词短语｜自然资源
            | ADJ "自然" .amod =>
                model prohibitedNatural := resourceOwnership.naturalCharacter =>
                  { explanation := "复用本条限定自然资源的性质，不将其他对象纳入。" }
            | NOUN "资源" =>
                model prohibitedResourceHead := resourceOwnership.resources =>
                  { explanation := "复用本条的自然资源类别。" }
      , { description := "主体与行为各为析取，资源和法源适用性仍须证据；不推出处罚或执行的授权。",
          formalization := fun node =>
            model prohibitionFor :=
              (fun (force : FactStatus) (subject resource : ObjectId → FactStatus)
                  (action : ObjectId → ObjectId → FactStatus) =>
                Observation.withOrderedPair prohibitEncroachment.prohibitedMeans.property (fun first second =>
                  Observation.onUniversal prohibitEncroachment.anyone
                    (Observation.onUniversal prohibitEncroachment.anyMeans
                      (Observation.onReading
                        (prohibitEncroachment.modality == .prohibition &&
                          prohibitEncroachment.prohibitedMeans.subject == prohibitEncroachment.meansScope)
                        (prohibitEncroachment.rule.activeStatus
                          (force, subject prohibitEncroachment.organization, subject prohibitEncroachment.person,
                            Observation.read (first, prohibitEncroachment.prohibitedResourceHead) action,
                            Observation.read (second, prohibitEncroachment.prohibitedResourceHead) action,
                            resource prohibitEncroachment.prohibitedResourceHead)))))) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NaturalResources

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«009-NaturalResources»
import CnLaw.Kernel.Syntax.Tree.SharedAdjunct

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.NaturalResources

open resourceOwnership in
#guard listedResources == [mineralDeposit, waters, forest, mountain, grassland, wasteland, tidalFlat] &&
  exceptionResources == [forest, mountain, grassland, wasteland, tidalFlat] && openExamples

private def rows := article9.reviewProjection.get.sentences
#guard rows.length == 18
#guard (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.filter (·.source.provision.paragraph == "1")).length == 6
#guard (rows.filter (·.source.provision.paragraph == "2")).length == 12

#guard rows.all fun row =>
  (resourceOwnership.naturalCharacterRef.resolve? row.source).any fun use =>
    use.value == resourceOwnership.naturalCharacter &&
    use.target.provision.edition == row.source.provision.edition &&
    use.target.provision.paragraph == "1"
#guard (resourceOwnership.naturalCharacterRef.resolve?
    { protectResources.model.reading.source with provision.edition := "unregistered" }).isNone

private def ownership := resourceOwnership.ownership
#guard ownership (.established, .established, .established) == (.negated, .established)
#guard ownership (.established, .established, .negated) == (.established, .negated)
#guard ownership (.established, .established, .undetermined) == (.undetermined, .undetermined)
#guard ownership (.established, .negated, .undetermined) == (.established, .negated)
#guard ownership (.negated, .established, .established) == (.negated, .negated)

private def reasonableUse := protectResources.model.expected.reasonableUse
private def preserveFor9 (force : FactStatus) (classify qualifier : ObjectId → FactStatus) : FactStatus :=
  ((do
    let frame := protectResources.preservationFrame
    guard (frame.modality? == some .duty)
    let arg ← frame.argumentAt? .obj
    let status ← SourceNominalMember.evaluateChoice? arg.nominalStructure fun member => do
      let target ← member.frame?
      let [facet] := target.directQualifications | none
      guard (facet.role == .amod && facet.modifier.value == protectResources.precious)
      return (classify target.head).and (qualifier facet.modifier.value)
    return force.and status) : Option FactStatus).getD .undetermined

#guard reasonableUse.effect == .duty
#guard reasonableUse.activeStatus (.established, .undetermined) == .undetermined
#guard protectResources.preservationFrame.modality? == some .duty
#guard preserveFor9 .established (fun key => if key == protectResources.animal then .established else .negated) (fun _ => .established) == .established
#guard preserveFor9 .established (fun key => if key == protectResources.animal then .negated else .established) (fun _ => .established) == .established
#guard preserveFor9 .established (fun key => if key == protectResources.animal then .negated else .established) (fun _ => .negated) == .negated

private def rule := prohibitEncroachment.model.expected.rule
#guard rule.effect == .prohibition
#guard rule.activeStatus (.established, .established, .negated, .established, .negated, .established)
  == .established
#guard rule.activeStatus (.established, .negated, .established, .negated, .established, .established)
  == .established
#guard rule.activeStatus (.undetermined, .established, .negated, .established, .negated, .established)
  == .undetermined
#guard rule.activeStatus (.established, .established, .negated, .negated, .negated, .established)
  == .negated

#guard protectResources.protectedResourceHead == resourceOwnership.resources
#guard prohibitEncroachment.prohibitedResourceHead == resourceOwnership.resources

#guard resourceOwnership.defaultOwnership.head == resourceOwnership.stateOwnerMode
#guard (resourceOwnership.defaultOwnership.modifierAt? .nmod).map (·.value) == some resourceOwnership.state
#guard (resourceOwnership.defaultOwnership.query.evaluate AppositionCase.selected).toOption.any fun results =>
  results.map (fun result => (result.reading, result.apposition.governor.value, result.apposition.supplement.head)) ==
    [(some .specifies, resourceOwnership.stateOwnerMode,
      CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.ownershipByAll)]
#guard (resourceOwnership.termEntries.get.filter (·.declaresTerm)).any (·.spelling == "自然资源")

#guard [resourceOwnership.forest, resourceOwnership.mountain, resourceOwnership.grassland,
  resourceOwnership.wasteland, resourceOwnership.tidalFlat].all fun kind =>
    resourceOwnership.ownershipFor
      (fun key => if key == resourceOwnership.resources || key == kind then .established else .negated)
      (fun key => if key == resourceOwnership.collectiveOwnerMode then .established else .undetermined)
      == (.negated, .established)
#guard [resourceOwnership.mineralDeposit, resourceOwnership.waters].all fun kind =>
    resourceOwnership.ownershipFor
      (fun key => if key == resourceOwnership.resources || key == kind then .established else .negated)
      (fun _ => .established) == (.established, .negated)
#guard resourceOwnership.ownershipFor
  (fun key => if key == resourceOwnership.resources || key == resourceOwnership.forest
    then .established else .negated)
  (fun _ => .undetermined) == (.undetermined, .undetermined)
#guard resourceOwnership.ownershipFor
  (fun key => if key == resourceOwnership.resources then .established else .negated)
  (fun _ => .negated) == (.established, .negated)

#guard protectResources.reasonableUseFor .established (fun key =>
  if key == resourceOwnership.resources then .established else .undetermined) == .established
-- A missing source binding is not a missing fact. Even a provider
-- answering yes to every question cannot supply a lost operand.
#guard
  let stripped : ClauseTree LegalModel.ReviewTypeBinding :=
    protectResources.syntax.fold fun label children =>
      match label with
      | .terminal c token => RoseTree.node (.terminal { c with payloads := c.payloads.map fun binding =>
        if (Option.any (fun declaration => c.ownsConditionDeclaration declaration) binding.declaration) then { binding with identity := none } else binding } token) children
      | .phrase c kind => RoseTree.node (.phrase { c with payloads := c.payloads.map fun binding =>
        if (Option.any (fun declaration => c.ownsConditionDeclaration declaration) binding.declaration) then { binding with identity := none } else binding } kind) children
      | .trace n c => RoseTree.node (.trace n c) children
      | .bind n c => RoseTree.node (.bind n c) children
  match stripped.queryRule protectResources.model
      (clause_field protectResources.model.Shape.reasonableUse)
      .established (fun (_ : CnLaw.Objects.ObjectId) => FactStatus.established) with
  | .error (.unresolvedInput key) => key == `protectedResourceHead
  | _ => false
-- Looking up the sole operand by object and passing its status to the
-- rule is certified too. An external rule still needs its own agreement.
private def resourceQuery (scope : FactStatus) (facts : CnLaw.Objects.ObjectId → FactStatus) :=
  protectResources.syntax.queryRule protectResources.model
    (clause_field protectResources.model.Shape.reasonableUse) scope facts
open Lean in
run_cmd do
  let mut body := (← getConstInfo ``resourceQuery).value?.get!
  while body.isLambda do body := body.bindingBody!
  unless body.getAppArgs.back!.getAppFn.constName? == some ``Option.some do
    throwError "resource lookup should reuse its source assessment"
private def changedResourceQuery (scope : FactStatus) (facts : CnLaw.Objects.ObjectId → FactStatus) :=
  let source := protectResources.model
  let wrong := { source.expected.reasonableUse with applies := fun (s, value) => s.and value.not }
  let actual := { source with expected := { source.expected with reasonableUse := wrong } }
  protectResources.syntax.queryRule actual
    (clause_field protectResources.model.Shape.reasonableUse) scope facts
#guard match changedResourceQuery .established (fun _ => .established) with
  | .error .incompatibleEffects => true
  | _ => false
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] : List CnLaw.Semantics.Constitution.Edition).all fun edition =>
  (protectResources.retainedBinding edition).any fun binding =>
    let facts := fun (_ : CnLaw.Objects.ObjectId) => FactStatus.undetermined
    (protectResources.syntax.queryRule binding.model
      (clause_field protectResources.model.Shape.reasonableUse) .established facts).toOption.any fun answer =>
      answer.candidate.reading.source == binding.model.reading.source &&
      answer.pending == [`protectedResourceHead] && answer.status == .undetermined &&
      (answer.conditions? binding.model protectResources.syntax).isSome

-- Status-only callers and structured queries must agree on all inputs.
-- A natural characteristic cannot stand in for the resource category.
#guard
  let states := [FactStatus.established, .negated, .undetermined]
  let lookup := protectResources.syntax.queryRule protectResources.model
    (clause_field protectResources.model.Shape.reasonableUse)
  let ask := fun key scope (input : FactStatus) =>
    protectResources.syntax.queryRule (evidence := .tuple key []) protectResources.model
      (clause_field protectResources.model.Shape.reasonableUse) scope input
  states.all fun scope => states.all fun input =>
    let read := fun key => if key == resourceOwnership.resources then input else input.not
    (ask `protectedNatural scope input).toOption.isNone &&
    (ask `protectedResourceHead scope input).toOption.any fun answer =>
      answer.status == scope.and input && answer.candidate.expected == .duty &&
      answer.observations == [(`protectedResourceHead, input)] &&
      protectResources.reasonableUseFor scope read == answer.status &&
      (lookup scope read).toOption.any fun keyed =>
        keyed.field == ``protectResources.reasonableUse &&
        keyed.status == answer.status && keyed.observations == answer.observations &&
        keyed.candidate.expected == answer.candidate.expected
#guard [protectResources.animal, protectResources.plant].all (fun kind =>
  preserveFor9 .established
    (fun key => if key == kind then .established else .negated)
    (fun key => if key == protectResources.precious then .established else .undetermined)
    == .established)
#guard preserveFor9 .established
  (fun key => if key == protectResources.plant then .established else .negated)
  (fun _ => .undetermined) == .undetermined
#guard preserveFor9 .established
  (fun _ => .negated) (fun _ => .established) == .negated

#guard [prohibitEncroachment.organization, prohibitEncroachment.person].all fun actor =>
  [prohibitEncroachment.encroach, prohibitEncroachment.damage].all fun mode =>
    prohibitEncroachment.prohibitionFor .established
      (fun key => if key == actor then .established else .negated)
      (fun key => if key == resourceOwnership.resources then .established else .undetermined)
      (fun act target =>
        if act == mode && target == resourceOwnership.resources then .established else .negated)
      == .established
#guard prohibitEncroachment.prohibitionFor .established
  (fun key => if key == prohibitEncroachment.person then .established else .negated)
  (fun _ => .undetermined) (fun _ _ => .established) == .undetermined
#guard prohibitEncroachment.prohibitionFor .established (fun _ => .negated)
  (fun _ => .established) (fun _ _ => .established) == .negated

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  let spell := fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2))
  row.tree.subtrees.any (fun node => spell node == whole &&
    parts.all (fun part => node.children.any (fun child => spell child == part)))
#guard (rows.filter (·.source.provision.paragraph == "1")).all fun row =>
  childrenHave row "由法律规定属于集体所有的森林和山岭、草原、荒地、滩涂"
    ["由法律规定属于集体所有的", "森林和山岭、草原、荒地、滩涂"]
#guard (rows.filter (·.source.quotation.startsWith "国家保障")).all fun row =>
  childrenHave row "珍贵的动物和植物" ["珍贵的", "动物和植物"]
#guard (rows.filter (·.source.quotation.startsWith "禁止")).all fun row =>
  childrenHave row "用任何手段侵占或者破坏自然资源" ["用任何手段", "侵占或者破坏", "自然资源"]

private def forestEvidence (key : CnLaw.Objects.ObjectId) :=
  if key == resourceOwnership.resources || key == resourceOwnership.forest
  then FactStatus.established else .negated

#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ _ => .undetermined) (fun _ => .established) == (.undetermined, .undetermined)
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun law relation =>
    if law == resourceOwnership.collectiveLaw && relation == resourceOwnership.collectivePrescription
    then .established else .negated)
  (fun key => if key == resourceOwnership.collectiveOwnerMode then .established else .negated) ==
  (.negated, .established)

#guard resourceOwnership.resourceCharacter.head == resourceOwnership.resources &&
  resourceOwnership.resourceCharacter.qualifiers == [resourceOwnership.naturalCharacter]
#guard protectResources.protectedResourceCharacter.head == resourceOwnership.resources &&
  protectResources.protectedResourceCharacter.qualifiers == resourceOwnership.resourceCharacter.qualifiers
#guard prohibitEncroachment.prohibitedResourceCharacter.head == resourceOwnership.resources &&
  prohibitEncroachment.prohibitedResourceCharacter.qualifiers == resourceOwnership.resourceCharacter.qualifiers
#guard (protectResources.reasonableUseTarget.queryAt .amended2018).any fun query =>
  (query.evaluate SourceNodeCase.selected).toOption.any fun selected =>
    selected.model.expected.predicate == some protectResources.useAction &&
    selected.model.expected.membersAt? .obj == some [resourceOwnership.resources] &&
    (selected.model.expected.singleBindingAt? .advmod).any (fun binding => binding.value == some protectResources.reasonableness)
#guard prohibitEncroachment.prohibitedMeans.property ==
  [prohibitEncroachment.encroach, prohibitEncroachment.damage]

-- 法定依据和集体所有证据不得相互替代。
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ relation =>
    if relation == resourceOwnership.defaultRelation then .established else .negated)
  (fun _ => .established) == (.established, .negated)
#guard resourceOwnership.ownershipForLegalBasis forestEvidence
  (fun _ _ => .established) (fun _ => .undetermined) == (.undetermined, .undetermined)

#guard prohibitEncroachment.prohibitedMeans.subject == prohibitEncroachment.meansScope
#guard ([(prohibitEncroachment.encroach, prohibitEncroachment.damage),
          (prohibitEncroachment.damage, prohibitEncroachment.encroach)].all fun (active, other) =>
  prohibitEncroachment.prohibitionFor .established
    (fun key => if key == prohibitEncroachment.organization then .established else .negated)
    (fun key => if key == prohibitEncroachment.prohibitedResourceHead then .established else .negated)
    (fun act place =>
      if place == prohibitEncroachment.prohibitedResourceHead && act == active then .established
      else if act == other then .negated else .undetermined) == .established)

#guard (resourceOwnership.defaultOwnership.query.evaluate AppositionCase.selected).toOption.any fun results =>
  results.length == 1 && results.all fun result =>
    result.apposition.supplement.head == resourceOwnership.ownershipByAll &&
    (result.apposition.supplement.modifierAt? .nmod).map (·.value) == some resourceOwnership.allPeople &&
    result.apposition.governor.value == resourceOwnership.stateOwnerMode
#guard !(resourceOwnership.defaultOwnership.qualifiers.contains resourceOwnership.allPeople)
#guard
  let query := resourceOwnership.defaultOwnership.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .appos then node.withDependency .conj else node
  query.tree.components.map (·.text) == changed.components.map (·.text) &&
    ({query with originCertificate := none, tree := changed}.evaluate AppositionCase.selected).toOption.isNone &&
    (match changed.nominalFramesFor? ``resourceOwnership.defaultOwnership with
     | some [fresh] => ({query with originCertificate := none, tree := changed, value := fresh}.evaluate AppositionCase.selected).toOption.all
        (fun (results : List InterpretedApposition) => results.isEmpty)
     | _ => true)
#guard resourceOwnership.termEntries.get.any (fun entry => entry.spelling == "全民所有" && !entry.declaresTerm)
-- 不能用同一个证据键同时测试两个分支。
#guard prohibitEncroachment.organization != prohibitEncroachment.person
#guard prohibitEncroachment.encroach != prohibitEncroachment.damage
#guard protectResources.animal != protectResources.plant
#guard resourceOwnership.collectiveLaw != resourceOwnership.collectivePrescription
#guard resourceOwnership.classification == .definition
private def statuses9 : List FactStatus := [.established, .negated, .undetermined]
#guard statuses9.all fun statute => statuses9.all fun title =>
  let exception := statute.and title
  resourceOwnership.ownershipForLegalBasis forestEvidence (fun _ _ => statute) (fun _ => title) ==
    (exception.not, exception)
#guard statuses9.all fun left => statuses9.all fun right =>
  rule.activeStatus (.established, left, right, .negated, .established, .established) == left.or right &&
  rule.activeStatus (.established, .negated, .established, left, right, .established) == left.or right &&
  statuses9.all fun quality =>
    preserveFor9 .established (fun key => if key == protectResources.animal then left else right) (fun _ => quality) == (left.or right).and quality

-- 公开入口须把各证据按原键传给已独立核验的规则，未定不得折为否定。
#guard [resourceOwnership.exceptionForest, resourceOwnership.exceptionMountain,
        resourceOwnership.exceptionGrassland, resourceOwnership.exceptionWasteland,
        resourceOwnership.exceptionTidalFlat].all fun kind =>
  statuses9.all fun category => statuses9.all fun statute => statuses9.all fun title =>
    resourceOwnership.ownershipForLegalBasis
      (fun key => if key == resourceOwnership.resources then .established
        else if key == kind then category else .negated)
      (fun law relation =>
        if law == resourceOwnership.collectiveLaw && relation == resourceOwnership.collectivePrescription
        then statute else .undetermined)
      (fun mode => if mode == resourceOwnership.collectiveOwnerMode then title else .undetermined) ==
    ownership (.established, category, statute.and title)

#guard statuses9.all fun force => statuses9.all fun organization => statuses9.all fun person =>
  statuses9.all fun encroach => statuses9.all fun damage => statuses9.all fun resource =>
    prohibitEncroachment.prohibitionFor force
      (fun key => if key == prohibitEncroachment.organization then organization
        else if key == prohibitEncroachment.person then person else .undetermined)
      (fun key => if key == prohibitEncroachment.prohibitedResourceHead then resource else .undetermined)
      (fun act target =>
        if target != prohibitEncroachment.prohibitedResourceHead then .undetermined
        else if act == prohibitEncroachment.encroach then encroach
        else if act == prohibitEncroachment.damage then damage else .undetermined) ==
    rule.activeStatus (force, organization, person, encroach, damage, resource)

private def hasModifier (t : Tree) (path : List Nat) :=
  (t.atPath? path).any fun part =>
    match part.value with | .phrase _ .adjunction => true | _ => false

#guard rows.all fun row =>
  let t := row.tree
  match row.legacyDeclarationKey with
  | `resourceOwnership =>
    (t.subtrees.filter (·.value.cat.dependency == some .appos)).map (String.join ∘ Tree.tokens) ==
      ["即全民所有"] && (t.atPath? [2,0,0]).any (fun clause =>
        clause.value.cat.linguistic == some .S && clause.value.cat.dependency == some .acl &&
        clause.value.cat.kind == some .modifier) &&
    (t.atPath? [2,0,1]).any fun group =>
      (group.children.filter (·.value.cat.dependency == some .conj)).map (String.join ∘ Tree.tokens) ==
        ["山岭", "草原", "荒地", "滩涂"]
  | `protectResources =>
    (t.atPath? [1,0,1,0,0]).any (fun target =>
      target.value.cat.dependency == some .obj && String.join (Tree.tokens target) == "自然资源的") &&
    (t.atPath? [1,0,1,0,1]).any (fun manner =>
      manner.value.cat.dependency == some .advmod && String.join (Tree.tokens manner) == "合理") &&
    hasModifier t [1,2,1,0] &&
    (t.atPath? [1,2,1,1]).any fun pair =>
      match pair.value with | .phrase _ .projection => true | _ => false
  | `prohibitEncroachment =>
    let edges := row.sharedAdjunctAttachments
    edges.map (·.target) == [[0,1,1,1,0], [0,1,1,1,2]] &&
      edges.all (fun e => e.source == [0,1,1,0] && e.distribution == .distributive)
  | _ => false

open CnLaw.Syntax in
#guard (prohibitEncroachment.syntax.fieldOccurrence? ``prohibitEncroachment.rule).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `organization [`person, `encroach, `damage, `prohibitedResourceHead]).toOption.any fun plan =>
    statuses9.all fun a => statuses9.all fun b => statuses9.all fun c =>
    statuses9.all fun d => statuses9.all fun e =>
      let expected := (a.or b).and ((c.or d).and e)
      plan.evaluate (a, b, c, d, e) == expected &&
        rule.activeStatus (.established, a, b, c, d, e) == expected

#guard (resourceOwnership.syntax.fieldOccurrence? ``resourceOwnership.collectiveLaw).any fun (address, _) =>
  (resourceOwnership.syntax.enclosingClauseAt? address).any fun path =>
    (resourceOwnership.syntax.subtreeAt path).any fun clause =>
      String.join ((ClauseTree.components clause).map (·.text)) == "由法律规定属于集体所有的"
-- The same source names and case distinguish an optional listed class
-- from a cumulative requirement. Only the exception group's operator changes.
#guard
  let source := resourceOwnership.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := source.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.conditionGrouping == some .any then node.withConditionGrouping .all else node
  let facts := fun key =>
    if key == resourceOwnership.forest || key == resourceOwnership.collectiveModeHead then
      FactStatus.established else .negated
  let read := fun (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding) =>
    (tree.compileBoundConditions (withinClauseOf := some ``resourceOwnership.ownership) :
      Except ConditionError (CompiledCondition (CnLaw.Objects.ObjectId → FactStatus))).toOption.map
      (fun plan => plan.evaluate facts)
  source.components.map (·.text) == changed.components.map (·.text) &&
    read source == some .established && read changed == some .negated


#guard article9.retainedEditions.all fun edition =>
  (protectResources.preservationFrame.queryAt edition).any fun query =>
    query.value.subjectBinding?.bind (·.value) == some protectResources.state &&
    query.value.modality? == some .duty &&
    (query.value.argumentAt? .obj).any fun argument =>
      argument.nominalFrames.map (·.head) == [protectResources.animal,protectResources.plant] &&
      argument.nominalFrames.all (fun member =>
        member.directQualifications.any (fun edge => edge.role == .amod &&
          edge.modifier.value == protectResources.precious)) &&
      argument.nominalStructure.all (fun member => member.choiceScopes.head?.any (·.operation == .any))
-- The duty to safeguard reasonable use and the species-protection
-- duty occupy independent source scopes. Species choice is not a premise
-- of the reasonable-use rule, and its qualifier cannot fill that rule.
#guard (protectResources.syntax.fieldOccurrence? ``protectResources.reasonableUse).any fun (a, first) =>
  (protectResources.syntax.fieldOccurrence? ``protectResources.preservationFrame).any fun (b, second) =>
    a != b && String.join (first.components.map (·.text)) == "保障自然资源的合理利用" &&
      String.join (second.components.map (·.text)) == "保护珍贵的动物和植物" &&
      (resourceQuery .established (fun key =>
        if key == protectResources.protectedResourceHead then .established else .negated)).toOption.any
        (fun result => result.status == .established && result.observations ==
          [(`protectedResourceHead,.established)]) &&
      preserveFor9 .established (fun key => if key == protectResources.animal then .established else .negated)
        (fun key => if key == protectResources.precious then .undetermined else .established) == .undetermined

CNLAW-END-TESTS -/
