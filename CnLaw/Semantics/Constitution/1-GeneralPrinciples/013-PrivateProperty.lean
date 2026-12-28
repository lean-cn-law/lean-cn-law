import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«010-Land»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«012-PublicProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：私有财产与继承

2004 年分别规定私有财产不可侵犯、依法保护财产权与继承权，以及依法征收征用并给予补偿。
旧版所有权保护和继承权的范围由各自原文确定；本条不代替具体权属、继承资格或征收程序的判断。
-/
namespace CnLaw.Semantics.Constitution.PrivateProperty

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.Land
open CnLaw.Semantics.Constitution.PublicProperty (inviolability)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article13
  retained_from .enacted1982
  where
  | S protectListedOwnership source 13 "1" retained_from .enacted1982 through .amended1999
    -- AI 层级原文：句子｜国家保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权。
    | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state => { explanation := "此句只规定国家保护职责。" }
    | VERB model protection := protectListedOwnership.protectionKind  -- AI 层级原文：动词短语｜保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权
      | VERB "保护" =>
          model protectionKind : NKind := .duty =>
            { explanation := "保护的是所有权，不由此直接移转财产。" }
      | NOUN  -- AI 层级原文：名词短语｜公民的合法的收入、储蓄、房屋和其他合法财产的所有权
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜公民的合法的收入、储蓄、房屋和其他合法财产的
          | NOUN .adjunction condition  -- AI 层级原文：名词短语·修饰｜公民的
            | NOUN "公民" export_term citizenTerm =>
                model citizen : ObjectId := ⟨"cn.constitution.citizen"⟩ =>
                  { explanation := "本款使用公民身份作为适用条件，不在此另定国籍条件。" }
            | PART "的", { explanation := "把公民条件接到所有权人，不能用财产身份替代。", value := .term protectListedOwnership.citizen }
          | ADJ .adjunction condition  -- AI 层级原文：形容词短语·修饰｜合法的
            | ADJ "合法" =>
                model lawfulAsset : ObjectId := ⟨"cn.constitution.art13.historicalLawfulAsset"⟩ =>
                  { explanation := "收入、储蓄、房屋和其他财产均须核对合法性。" }
            | PART "的", { explanation := "将合法性应用于受保护的财产，各类别均适用。", value := .term protectListedOwnership.lawfulAsset }
          | NOUN .any  -- AI 层级原文：名词短语｜收入、储蓄、房屋和其他合法财产
            | NOUN "收入" =>
                model income : ObjectId := ⟨"cn.constitution.art13.historicalIncome"⟩ =>
                  { explanation := "收入是列举的一项，不须同时是房屋。" }
            | PUNCT "、"
            | NOUN "储蓄" .conj =>
                model savings : ObjectId := ⟨"cn.constitution.art13.historicalSavings"⟩ =>
                  { explanation := "储蓄有自己的分类证据。" }
            | PUNCT "、"
            | NOUN "房屋" .conj =>
                model house : ObjectId := ⟨"cn.constitution.art13.historicalHouse"⟩ =>
                  { explanation := "房屋是并列分支，不与收入或储蓄累加。" }
            | CCONJ "和", { explanation := "同一财产可凭任一列举类别或其他合法财产分支取证。", value := .term protectListedOwnership.protection }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他合法财产
              | ADJ "其他" =>
                  model openCategory : ObjectId := ⟨"cn.constitution.art13.historicalOtherAsset"⟩ =>
                    { explanation := "原文保留列举外的财产分支，不以前三类穷尽。" }
              | ADJ "合法" =>
                  model otherLawfulAsset := protectListedOwnership.lawfulAsset =>
                    { explanation := "对其他财产再次明示合法，指的是同一对象，不另外证明另一笔财产。" }
              | NOUN "财产" =>
                  model assetDomain := inviolability.propertyDomain =>
                    { explanation := "复用第十二条的财产中心概念，不把公共权属带入。" }
          | PART "的", { explanation := "把前列财产作为所有权客体，同时保留具体权利人。", value := .term protectListedOwnership.ownership }
        | NOUN "所有权" =>
            model ownership : ObjectId := ⟨"cn.constitution.art13.historicalOwnership"⟩ =>
              { explanation := "所有权是本句保护的权利，需要单独查明财产与权利人的关系。" }
      , { description := "旧版保护列举财产及其他合法财产的所有权；四类不必同时成立，归属与合法性仍须查明。",
          formalization := fun node =>
            model protectionForAsset :=
              (fun (inScope : FactStatus) (actor holder asset : ObjectId)
                  (personClass assetClass : ObjectId → ObjectId → FactStatus)
                  (claim : ObjectId → ObjectId → ObjectId → FactStatus) =>
                ((protection.activeStatus
                    (Observation.partyScope inScope protectListedOwnership.state actor,
                      Observation.read (holder, protectListedOwnership.citizen) personClass,
                      assetClass asset protectListedOwnership.lawfulAsset,
                      assetClass asset protectListedOwnership.income, assetClass asset protectListedOwnership.savings,
                      assetClass asset protectListedOwnership.house,
                      Observation.allClasses
                        [protectListedOwnership.assetDomain, protectListedOwnership.openCategory,
                          protectListedOwnership.otherLawfulAsset] assetClass asset)).and
                    (Observation.read (holder, asset, protectListedOwnership.ownership) claim),
                  protection.effect, protectListedOwnership.ownership)) => node }
    | PUNCT "。"

  | S privatePropertyRight source 13 "1" retained_from .amended2004
    -- AI 层级原文：句子｜公民的合法的私有财产不受侵犯。
    | NOUN .nsubj model protection := NKind.right  -- AI 层级原文：名词短语｜公民的合法的私有财产
      | NOUN .adjunction .nmod condition citizenScope  -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizenScope := protectListedOwnership.citizen =>
                { explanation := "此处复用公民身份，和财产权属要分别查。" }
        | PART "的", { explanation := "公民与同一财产之间须有权属依据。" }
      | ADJ .adjunction .amod condition lawfulness  -- AI 层级原文：形容词短语·修饰｜合法的
        | ADJ "合法" =>
            model lawfulness : ObjectId := ⟨"cn.constitution.art13.lawfulPrivateProperty"⟩ =>
              { explanation := "只保护合法私有财产，不用公民身份代替财产合法性。" }
        | PART "的", { explanation := "合法性限定该项财产，不以公民身份替代。" }
      | NOUN condition privateCharacter  -- AI 层级原文：名词短语｜私有财产
        | ADJ "私有" .amod =>
            model privateCharacter : ObjectId := ⟨"cn.constitution.art13.privateCharacter"⟩ =>
              { explanation := "限定权属性质；不把公共财产带入本款。" }
        | NOUN "财产" =>
            model property : ObjectId :=
              ⟨"cn.constitution.art13.privatePropertyOfCitizens"⟩ =>
                { explanation := "本款保障的是公民的合法私有财产；具体财产和权利人须查证。" }
    | VERB  -- AI 层级原文：动词短语｜不受侵犯
      | ADV "不" =>
          model negate := Bool.not =>
            { explanation := "否定受侵犯的可容许性，不证明现实中没有侵犯。" }
      | VERB  -- AI 层级原文：动词短语｜受侵犯
        | AUX "受" =>
            model patientOf : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
                { explanation := "财产为受事，未指定侵害人。" }
        | VERB "侵犯" =>
            model infringement : ObjectId := ⟨"cn.constitution.art13.privatePropertyInfringement"⟩ =>
              { explanation := "原则不等于认定一次行为已经侵犯财产，也不自动推出处罚。" }
      , { description := "确认保护范围，不先认定某次妨害已构成侵犯或可以处罚。",
          formalization := fun node =>
            model inviolabilityRelation : (PropertyAttribution ObjectId ObjectId) :=
              (privatePropertyRight.patientOf privatePropertyRight.property privatePropertyRight.infringement) =>
            model permitsInfringement : (ObjectId → ObjectId → Option Bool) :=
              (fun asset act =>
                if asset == (inviolabilityRelation).subject && act == (inviolabilityRelation).property
                then some (privatePropertyRight.negate true) else none) => node }
    | PUNCT "。"

  | S protectInheritance source 13 "2"  -- AI 层级原文：句子｜国家依照法律规定保护公民的私有财产的继承权。
      ({ conclusion := "国家依法保护公民财产相关的权利。旧版此句专指继承权，新版并列私有财产权与继承权。",
         scopeNote := "旧版私有财产限定继承权，新版它只在财产权一支内。不据本款决定具体继承人或份额。",
         value := protectedRights.map (fun evaluate => evaluate state) })
    | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "保护义务的主体，不指定受理个案的机关。" }
    | VERB model protectedRights :=  -- AI 层级原文：动词短语｜依照法律规定保护公民的私有财产的继承权
        (match earlier, later with
         | some ((asset, nature), propertyClaim, (inherited, action)), none
         | none, some ((asset, nature), propertyClaim, (inherited, action)) =>
           if nature == privatePropertyRight.privateCharacter && action == protectInheritance.inheritanceAction then
             some (protection asset propertyClaim inherited citizenScope ruleSource.property belongsTo)
           else none
         | _, _ => none)
      | ADP .adjunction model ruleSource := (accordingTo statute law)  -- AI 层级原文：介词短语·修饰｜依照法律规定
        | ADP "依照" =>
            model accordingTo : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
              PropertyAttribution.mk =>
                { explanation := "法律规定约束整个保护行为。" }
        | NOUN  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" =>
              model statute : ObjectId := ⟨"cn.constitution.art13.statuteForProtectedClaims"⟩ =>
                  { explanation := "法律是依据的来源，须有适用规定，不只是提到某部法律。" }
          | NOUN "规定" =>
              model law : ObjectId := ⟨"cn.constitution.art13.protectionLegalBasis"⟩ =>
                  { explanation := "两项保护共用法律依据，不能从存在一项权利推出另一项。" }
      | VERB "保护" =>
          model protection :
            (ObjectId → Option ObjectId → ObjectId → ObjectId → ObjectId →
              ((ObjectId → FactStatus) → ObjectId → FactStatus) → ObjectId →
              ((FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus →
                FactStatus × FactStatus) ×
                (FactStatus → ObjectId → (ObjectId → FactStatus) → (ObjectId → FactStatus) →
                  (ObjectId → FactStatus) → FactStatus × FactStatus))) :=
            (fun asset propertyClaim inherited citizenCategory basis belongsTo state =>
              let assess := fun (inScope, citizen, privateAsset, legalBasis, propertyAtIssue, inheritanceAtIssue) =>
                let applies := inScope.and ((citizen.and privateAsset).and legalBasis)
                (if propertyClaim.isSome then applies.and propertyAtIssue else .negated,
                  applies.and inheritanceAtIssue)
              (assess, fun force who classify legal claim =>
                let privateAsset := classify asset
                -- In the revised printing only the separate property-right branch
                -- depends on evidence concerning this private asset.
                let commonAsset := if propertyClaim.isSome then .established else privateAsset
                assess (if who == state then force else .negated, belongsTo classify citizenCategory,
                  commonAsset, legal basis, (propertyClaim.elim .negated claim).and privateAsset, claim inherited))) =>
              { explanation := "财产权与继承权各自需要证据。新版的私有财产限定财产权，旧版则限定继承权。",
                value := .term protection }
      | NOUN  -- AI 层级原文：名词短语｜公民的私有财产的继承权
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizenScope := protectListedOwnership.citizen =>
                    { explanation := "历版共有的公民身份范围。" }
          | PART "的" =>
              model belongsTo : ((ObjectId → FactStatus) → ObjectId → FactStatus) :=
                (fun classify holder => classify holder) =>
                  { explanation := "权利主体为公民，新版两项共用。" }
        | NOUN through .amended1999 model earlier :=  -- AI 层级原文：名词短语｜私有财产的继承权
            (inheritanceOf (historicalAsset, historicalPrivateCharacter) (historicalInheritance, inheritanceAction))
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜私有财产的
            | NOUN  -- AI 层级原文：名词短语｜私有财产
              | ADJ "私有" =>
                  model historicalPrivateCharacter := privatePropertyRight.privateCharacter =>
                    { explanation := "修饰财产，继承权以此类财产为对象。" }
              | NOUN "财产" =>
                  model historicalAsset := privatePropertyRight.property =>
                      { explanation := "这是旧句继承权所关涉的私有财产。" }
            | PART "的" =>
                model inheritanceOf :
                  (ObjectId × ObjectId → ObjectId × ObjectId →
                    (ObjectId × ObjectId) × Option ObjectId × (ObjectId × ObjectId)) :=
                  (fun asset right => (asset, none, right)) =>
                    { explanation := "私有财产是本句继承权的对象。" }
          | NOUN  -- AI 层级原文：名词短语｜继承权
            | VERB "继承" =>
                model inheritanceAction : ObjectId := ⟨"cn.constitution.art13.inheritanceAction"⟩ =>
                  { explanation := "描述权利所关涉的承继行为，不决定继承人或份额。" }
            | NOUN "权" =>
                model historicalInheritance : ObjectId := ⟨"cn.constitution.art13.inheritanceRight"⟩ =>
                    { explanation := "旧版只单列此项；它的对象是私有财产。" }
        | NOUN retained_from .amended2004 model later :=  -- AI 层级原文：名词短语｜私有财产权和继承权
            (pairedClaims (currentAsset, currentPrivateCharacter) propertyRights
              (currentInheritance, currentInheritanceAction))
          | NOUN  -- AI 层级原文：名词短语｜私有财产权
            | ADJ "私有" =>
                model currentPrivateCharacter := privatePropertyRight.privateCharacter =>
                  { explanation := "新版首支的私有性质不修饰并列的继承权一词。" }
            | NOUN "财产" =>
                model currentAsset := privatePropertyRight.property =>
                    { explanation := "挂在新版首项财产权，不补写原文未作的修饰。" }
            | NOUN "权" =>
                model propertyRights : ObjectId := ⟨"cn.constitution.art13.privatePropertyRight"⟩ =>
                    { explanation := "新版独立列为受保护的权利，不充当「继承权」的修饰语。" }
          | CCONJ "和" =>
              model pairedClaims :
                (ObjectId × ObjectId → ObjectId → ObjectId × ObjectId →
                  (ObjectId × ObjectId) × Option ObjectId × (ObjectId × ObjectId)) :=
                (fun asset right inherited => (asset, some right, inherited)) =>
                  { explanation := "私有财产权与继承权并列，前项不充当后项的条件。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜继承权
            | VERB "继承" =>
                model currentInheritanceAction := protectInheritance.inheritanceAction =>
                  { explanation := "沿用旧版继承的行为含义，句法上已与财产权并列。" }
            | NOUN "权" =>
                model currentInheritance := protectInheritance.historicalInheritance =>
                    { explanation := "继承权仍受保护；不把并列的财产权读成其前置条件。" }
    | PUNCT "。"

  | S acquirePrivateProperty source 13 "3" retained_from .amended2004
    -- AI 层级原文：句子｜国家为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "本款授予国家有条件的权力，不由此指定具体执行机关。" }
    | VERB as conduct  -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿
      | VERB as exercise
        -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
          | ADP "为了" => model purposeRole : ArgumentStructure.ThetaRole := .goal => { explanation := "本次措施必须对应这一财产的公共利益需要，不能用另一财产的需要替代。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜公共利益的需要
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公共利益的
              | NOUN use_term acquireLand.publicInterestTerm  -- AI 层级原文：名词短语｜公共利益
                | ADJ "公共" .amod =>
                    model publicPurpose := acquireLand.publicQualifier =>
                      { explanation := "此处的目的也必须是公共的，不以执行者自己的利益代替。" }
                | NOUN "利益" =>
                    model interest := acquireLand.interestHead =>
                      { explanation := "复用第十条公共利益，但仍须核对本次措施的具体需要。" }
              | PART "的" .case, { explanation := "需要指向公共利益，不能借用其他目的。" }
            | NOUN "需要" =>
                model need : ObjectId := ⟨"cn.constitution.art13.publicInterestNeed"⟩ =>
                  { explanation := "公共利益的实际需要；并不由某个行动名称证成。" }
        | PUNCT "，"
        | AUX "可以" .aux =>
            model acquisitionModality : NKind := .power =>
              { explanation := "条件成立才有权力；有权本身不是已行使。" }
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP "依照" => model authorityBasis : NormativeBasis := .sourceRequired => { explanation := "须核对同一财产、同一措施及具体适用规定；不能借用另一措施的依据。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
            | NOUN "法律" .nmod =>
                model statute : ObjectId := ⟨"cn.constitution.art13.statuteForAcquisition"⟩ =>
                  { explanation := "须为本次征收或征用适用的法律，不得从土地规则自动转用。" }
            | NOUN "规定" =>
                model basis : ObjectId := ⟨"cn.constitution.art13.acquisitionLegalBasis"⟩ =>
                  { explanation := "两种取得方式都须另有法律依据。" }
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对公民的私有财产
          | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme =>
              { explanation := "指向该权利人与财产，而非另一财产。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜公民的私有财产
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公民的
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model citizenScope := protectListedOwnership.citizen =>
                      { explanation := "核对同一财产的权利人是否为公民。" }
              | PART "的", { explanation := "公民与财产之间的私有权属。" }
            | NOUN  -- AI 层级原文：名词短语｜私有财产
              | ADJ "私有" .amod =>
                  model privateCharacter := privatePropertyRight.privateCharacter =>
                    { explanation := "连接本条的私有权属条件，不从公民身份推定所有权。" }
              | NOUN "财产" =>
                  model property := privatePropertyRight.property =>
                    { explanation := "复用所指财产概念；本款的适用条件以本款法源证据为准。" }
        | VERB  -- AI 层级原文：动词短语｜实行征收或者征用
          | VERB "实行" =>
              model implementation : ObjectId := ⟨"cn.constitution.art13.implementation"⟩ =>
                { explanation := "补偿依附于已实行的行为，而不是仅有权实行。" }
          | VERB .xcomp  -- AI 层级原文：动词短语｜征收或者征用
            | VERB "征收" =>
                model taking : ObjectId := ⟨"cn.constitution.art13.expropriation"⟩ =>
                  { explanation := "私有财产征收；不从土地征收的个案事实推断。" }
            | CCONJ "或者" .any, { explanation := "征收、征用各自成立即可，不要求同时具备。" }
            | VERB "征用" .conj =>
                model requisition : ObjectId := ⟨"cn.constitution.art13.requisition"⟩ =>
                  { explanation := "私有财产征用；与征收分别核证。" }
      | CCONJ "并" => model consequenceTrigger : NormativeTrigger := (.authorizedExercise .duty) =>
          { explanation := "实际依法实行时才产生补偿职责，不以单纯并列或授权推定已经实施。" }
      | VERB .conj as compensationAction  -- AI 层级原文：动词短语｜给予补偿
        | VERB "给予" =>
            model grant : ObjectId := ⟨"cn.constitution.art13.grantCompensation"⟩ =>
              { explanation := "在已实行的一支上产生给予补偿的职责，不表示已支付。" }
        | NOUN "补偿" .obj =>
            model compensation : ObjectId := ⟨"cn.constitution.art13.compensation"⟩ =>
              { explanation := "补偿附随于实际依法实行的那一支，不限于征用。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.PrivateProperty

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.PrivateProperty

private def sentences := article13.reviewProjection.get.sentences
#guard
  [("2004-03-14", "1"), ("2018-03-11", "1")].all fun (edition, paragraph) =>
    let citing := { privatePropertyRight.model.reading.source with provision.edition := edition }
    (privatePropertyRight.propertyRef.resolve? citing).any fun use =>
      use.value == privatePropertyRight.property && use.target.provision.edition == edition &&
        use.target.provision.paragraph == paragraph
#guard (privatePropertyRight.propertyRef.resolve?
    { privatePropertyRight.model.reading.source with provision.edition := "1999-03-15" }).isNone

#guard sentences.length == 14
#guard (sentences.filter (·.source.provision.paragraph == "3")).map (·.source.provision.edition)
  == ["2004-03-14", "2018-03-11"]
#guard (sentences.filter (·.legacyDeclarationKey == `protectInheritance)).length == 6

private def old := protectListedOwnership.model.expected.protection
#guard old.effect == .duty
#guard old.activeStatus (.established, .established, .established, .negated, .negated, .established, .negated)
  == .established
#guard old.activeStatus (.established, .established, .undetermined, .established, .negated, .negated, .negated)
  == .undetermined

private def inviolable := privatePropertyRight.model.expected.protection
#guard inviolable.effect == .right
#guard inviolable.activeStatus (.established, .established, .established, .negated) == .negated

#guard (protectInheritance.modelAt .amended1999).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .established, .established)
    == (.negated, .established))
#guard (protectInheritance.modelAt .amended2004).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .established, .negated)
    == (.established, .negated))
#guard (protectInheritance.modelAt .amended2018).any (fun m =>
  m.expected.1 (.established, .established, .established, .established, .undetermined, .established)
    == (.undetermined, .established))

-- 固定同一组已核的适用事实，底层判断保持继承保护。各版实际采用的客体范围由查询另核。
set_option maxRecDepth 8192 in
private theorem inherited1999 (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (protectInheritance.modelAt .amended1999).map (fun m => (m.expected.1 facts).2) =
      some (facts.1.and ((facts.2.1.and facts.2.2.1).and facts.2.2.2.1) |>.and facts.2.2.2.2.2) := by
  obtain ⟨scope, citizen, asset, law, property, inheritance⟩ := facts
  rfl

set_option maxRecDepth 8192 in
private theorem inherited2004 (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (protectInheritance.modelAt .amended2004).map (fun m => (m.expected.1 facts).2) =
      some (facts.1.and ((facts.2.1.and facts.2.2.1).and facts.2.2.2.1) |>.and facts.2.2.2.2.2) := by
  obtain ⟨scope, citizen, asset, law, property, inheritance⟩ := facts
  rfl

set_option maxRecDepth 8192 in
example (facts : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (protectInheritance.modelAt .amended1999).map (fun m => (m.expected.1 facts).2) =
      (protectInheritance.modelAt .amended2004).map (fun m => (m.expected.1 facts).2) :=
  (inherited1999 facts).trans (inherited2004 facts).symm

#guard acquirePrivateProperty.property == privatePropertyRight.property

private def prerequisiteFacts (scope : FactStatus) (facts : FactStatus × FactStatus) : AuthorizedExerciseCase :=
  ⟨scope, acquirePrivateProperty.state,
    (fun role frame => if role == .goal && frame.head == acquirePrivateProperty.need then facts.1
      else if role == .theme && frame.head == acquirePrivateProperty.property then .established else .undetermined),
    (fun law provision _ => if law == acquirePrivateProperty.statute && provision == acquirePrivateProperty.basis then facts.2 else .undetermined),
    fun _ => .established, fun _ _ => .established⟩

private def prerequisiteQuery (scope : FactStatus) (facts : FactStatus × FactStatus) : Option AuthorizedExerciseConclusion :=
  (acquirePrivateProperty.exercise.queryAt .amended2018).bind fun query =>
    (query.evaluate (prerequisiteFacts scope facts)).toOption

#guard (prerequisiteQuery .established (.established, .established)).any (·.authorized == .established)
#guard (prerequisiteQuery .established (.negated, .established)).any (·.authorized == .negated)
#guard (prerequisiteQuery .established (.established, .undetermined)).any (·.authorized == .undetermined)

-- An unchanged quotation cannot substitute an untyped source for its actual
-- independently interpreted public-purpose qualification.
#guard (acquirePrivateProperty.exercise.queryAt .amended2018).any fun query =>
  let changed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``acquirePrivateProperty.purposeRole then
      node.annotate (fun cat => {cat with payloads := cat.payloads.map (fun binding => {binding with meaning := none})})
    else node
  let facts := prerequisiteFacts .established (.established, .established)
  changed.components.map (·.text) == query.tree.components.map (·.text) &&
    ({query with originCertificate := none, tree := changed}.evaluate facts).toOption.isNone &&
    (changed.predicateFrameFor? ``acquirePrivateProperty.exercise).any (fun frame =>
      ({query with originCertificate := none, tree := changed, value := frame}.evaluate facts).toOption.isNone)

#guard protectListedOwnership.termEntries.get.any (fun e =>
  e.declaresTerm && e.spelling == "公民" && e.source.provision.edition == "1982-12-04")

#guard protectInheritance.historicalInheritance == protectInheritance.currentInheritance

private def protectionClaims (e : Edition) (property inherited : FactStatus) :=
  (protectInheritance.modelAt e).map fun m =>
    m.expected.2 .established protectInheritance.state
      (fun id => if id == protectListedOwnership.citizen || id == privatePropertyRight.property
        then .established else .negated)
      (fun key => if key == protectInheritance.law then .established else .negated)
      (fun key => if key == protectInheritance.propertyRights then property
        else if key == protectInheritance.historicalInheritance then inherited else .negated)

#guard protectionClaims .amended1999 .established .established == some (.negated, .established)
#guard protectionClaims .amended2004 .established .negated == some (.established, .negated)
#guard protectionClaims .amended2018 .undetermined .established == some (.undetermined, .established)

private def removeRightsMarker (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun tag children =>
    let updated := match tag with
      | .terminal category token =>
        if token.text == "权" then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else tag
      | _ => tag
    RoseTree.node updated children

#guard ([.amended1999, .amended2004] : List Edition).all fun e =>
  ((protectInheritance.retainedSyntax e).join).any fun tree =>
    let bad := removeRightsMarker tree
    (bad.components.map (·.text)) == (tree.components.map (·.text)) &&
    (protectInheritance.retainedSource.evaluate e bad).isNone

#guard acquirePrivateProperty.compensationAction.predicate == some acquirePrivateProperty.grant &&
  acquirePrivateProperty.compensationAction.membersAt? .obj == some [acquirePrivateProperty.compensation]
#guard
  let tree := acquirePrivateProperty.syntax
  let altered : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``acquirePrivateProperty.compensation then node.withDependency .iobj else node
  tree.components.map (·.text) == altered.components.map (·.text) &&
    !(altered.predicateFrameFor? ``acquirePrivateProperty.compensationAction).any
      (fun frame => frame.membersAt? .obj == some [acquirePrivateProperty.compensation])

private def conclusion13 (facts : AuthorizedExerciseCase) :
    Option ((NKind × FactStatus) × (NKind × ObjectId × FactStatus)) := do
  let some query := acquirePrivateProperty.conduct.queryAt .amended2018 | none
  let some (result : TriggeredConsequenceConclusion) := (query.evaluate facts).toOption | none
  guard (result.predicate == acquirePrivateProperty.grant)
  return ((result.exercise.kind, result.exercise.authorized), (result.kind, result.target, result.due))

/-- Only case data is supplied to the native query, never a source operand.
The original observations independently check the actual roles. -/
private def acquisitionForCase (scope : FactStatus) (actor : ObjectId)
    (classify condition allows exercised : ObjectId → FactStatus) :=
  conclusion13 ⟨scope, actor,
    (fun role frame => match role with
      | .goal => condition frame.head
      | .theme => (match frame.modifierAt? .nmod with
        | some owner => (classify owner.value).and (classify frame.head)
        | none => .undetermined)
      | _ => .undetermined),
    (fun _ basis _ => condition basis), allows,
    (fun _ mode => exercised mode)⟩

private def acquisitionForAssetCase (scope : FactStatus) (actor owner asset : ObjectId)
    (identity : ObjectId → ObjectId → FactStatus)
    (hasTitle : ObjectId → ObjectId → ObjectId → FactStatus)
    (purpose legal : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (authorizes exercises : ObjectId → ObjectId → ObjectId → FactStatus) :=
  conclusion13 ⟨scope, actor,
    (fun role frame => match role with
      | .goal => match frame.modifierAt? .nmod with
        | none => .undetermined
        | some reason =>
          match frame.qualifications.filter (fun edge => edge.governed.source == reason.source && edge.role == .amod) with
          | [qualifier] => purpose asset reason.value qualifier.modifier.value frame.head
          | _ => .undetermined
      | .theme => match frame.modifierAt? .nmod, frame.modifierAt? .amod with
        | some citizen, some kind => (identity owner citizen.value).and (hasTitle owner asset kind.value)
        | _, _ => .undetermined
      | _ => .undetermined),
    (fun law provision action => legal asset action law provision),
    (fun action => authorizes owner asset action),
    (fun implementation action => exercises asset implementation action)⟩

private def acquisitions (authorized exercised : ObjectId → FactStatus) :=
  acquisitionForCase .established acquirePrivateProperty.state
    (fun key => if key == protectListedOwnership.citizen || key == privatePropertyRight.property
      then .established else .negated)
    (fun key => if key == acquirePrivateProperty.need || key == acquirePrivateProperty.basis
      then .established else .negated)
    authorized exercised

private def only (target : ObjectId) (key : ObjectId) : FactStatus :=
  if key == target then .established else .negated

#guard acquisitions (only acquirePrivateProperty.taking) (only acquirePrivateProperty.taking)
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
#guard acquisitions (only acquirePrivateProperty.requisition) (only acquirePrivateProperty.requisition)
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
-- An established exercise of the other, unproven action is not evidence that
-- this action was ever exercised. It cannot trigger its compensation duty.
#guard acquisitions (only acquirePrivateProperty.taking) (only acquirePrivateProperty.requisition)
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
#guard acquisitions (only acquirePrivateProperty.requisition) (fun _ => .undetermined)
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .undetermined))

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any (fun node => String.join (Tree.tokens node) == whole &&
    parts.all (fun part => node.children.any (fun child => String.join (Tree.tokens child) == part)))

#guard (sentences.filter (·.legacyDeclarationKey == `protectInheritance)).all fun row =>
  if row.source.quotation.endsWith "私有财产权和继承权。" then
    childrenHave row "私有财产权和继承权" ["私有财产权", "和", "继承权"]
  else
    childrenHave row "私有财产的继承权" ["私有财产的", "继承权"]

#guard (sentences.filter (·.legacyDeclarationKey == `acquirePrivateProperty)).all fun row =>
  childrenHave row "为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用并给予补偿"
    ["为了公共利益的需要，可以依照法律规定对公民的私有财产实行征收或者征用", "并", "给予补偿"] &&
  childrenHave row "实行征收或者征用" ["实行", "征收或者征用"]

#guard privatePropertyRight.termEntries.get.any (fun e =>
  !e.declaresTerm && e.spelling == "公民" &&
  e.recordedWindows.any (fun w => w.1 == "2018-03-11"))

private def olderOwner : ObjectId := ⟨"facts.citizen"⟩
private def olderHome : ObjectId := ⟨"facts.home"⟩
private def otherHome : ObjectId := ⟨"facts.otherHome"⟩

private def listedProtection (owned : ObjectId) (evidence : FactStatus) :=
  protectListedOwnership.protectionForAsset .established protectListedOwnership.state olderOwner olderHome
    (fun id cls => if id == olderOwner && cls == protectListedOwnership.citizen then .established else .negated)
    (fun obj cls => if obj == olderHome &&
      (cls == protectListedOwnership.house || cls == protectListedOwnership.lawfulAsset)
      then .established else .negated)
    (fun id asset right => if id == olderOwner && asset == owned &&
      right == protectListedOwnership.ownership then evidence else .negated)

#guard listedProtection olderHome .established == (.established, .duty, protectListedOwnership.ownership)
#guard listedProtection olderHome .undetermined == (.undetermined, .duty, protectListedOwnership.ownership)
#guard listedProtection otherHome .established == (.negated, .duty, protectListedOwnership.ownership)

private def nativeModernProtection13 (scope : FactStatus) (holder asset : ObjectId)
    (person : ObjectId → ObjectId → FactStatus)
    (ownership : ObjectId → ObjectId → ObjectId → FactStatus)
    (lawful : ObjectId → ObjectId → FactStatus) : FactStatus × NKind :=
  let query := privatePropertyRight.protection.query
  let evidence : SourceConditionEvidence := ⟨fun condition =>
    if condition.binding.value == privatePropertyRight.citizenScope then
      person holder condition.binding.value
    else if condition.binding.value == privatePropertyRight.lawfulness then
      lawful asset condition.binding.value
    else if condition.binding.value == privatePropertyRight.privateCharacter then
      ownership holder asset condition.binding.value
    else .undetermined⟩
  match (query.evaluate (RuleCase.mk scope evidence)).toOption with
  | some answer => (answer.status,answer.candidate.expected)
  | none => (.undetermined,.other)

private def modernProtection (owned : ObjectId) (valid : FactStatus) :=
  nativeModernProtection13 .established olderOwner olderHome
    (fun who cls => if who == olderOwner && cls == protectListedOwnership.citizen
      then .established else .negated)
    (fun who asset cls => if who == olderOwner && asset == owned && cls == privatePropertyRight.privateCharacter
      then .established else .negated)
    (fun asset law => if asset == olderHome && law == privatePropertyRight.lawfulness then valid else .negated)

#guard modernProtection olderHome .established == (.established, .right)
#guard modernProtection olderHome .undetermined == (.undetermined, .right)
#guard modernProtection otherHome .established == (.negated, .right)

open acquirePrivateProperty in
private def modernAcquisition (lawfulAction exercisedAction exercisedAsset : ObjectId) :=
  acquisitionForAssetCase .established state olderOwner olderHome
    (fun owner id => if owner == olderOwner && id == citizenScope then .established else .negated)
    (fun owner asset cls => if owner == olderOwner && asset == olderHome && cls == privateCharacter
      then .established else .negated)
    (fun asset reason qual needId => if asset == olderHome && reason == interest && qual == publicPurpose &&
      needId == need then .established else .negated)
    (fun asset act law rule => if asset == olderHome && act == lawfulAction && law == statute && rule == basis
      then .established else .negated)
    (fun _ _ _ => .established)
    (fun asset scope act => if asset == exercisedAsset && scope == implementation && act == exercisedAction
      then .established else .negated)

#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.taking olderHome
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .established))
#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.requisition olderHome
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
#guard modernAcquisition acquirePrivateProperty.taking acquirePrivateProperty.taking otherHome
  == some ((.power, .established), (.duty, acquirePrivateProperty.compensation, .negated))
open acquirePrivateProperty in
private def assetSourceCheck (titleAsset purposeAsset basisAsset : ObjectId) :=
  acquisitionForAssetCase .established state olderOwner olderHome
    (fun owner kind => if owner == olderOwner && kind == citizenScope then .established else .negated)
    (fun owner asset kind => if owner == olderOwner && asset == titleAsset && kind == privateCharacter
      then .established else .negated)
    (fun asset obj qual needId =>
      if asset == purposeAsset && obj == interest && qual == publicPurpose && needId == need
        then .established else .negated)
    (fun asset act law rule => if asset == basisAsset && act == taking && law == statute && rule == basis
      then .established else .negated)
    (fun _ _ _ => .established)
    (fun _ _ _ => .established)

#guard (assetSourceCheck olderHome olderHome olderHome).map Prod.fst == some (.power, .established)
#guard (assetSourceCheck otherHome olderHome olderHome).map Prod.fst == some (.power, .negated)
#guard (assetSourceCheck olderHome otherHome olderHome).map Prod.fst == some (.power, .negated)
#guard (assetSourceCheck olderHome olderHome otherHome).map Prod.fst == some (.power, .negated)

private def editions13 := [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
private def revised13 (e : Edition) := [Edition.amended2004, .amended2018].contains e
private def states13 := [FactStatus.established, .negated, .undetermined]

-- Independently compare every observation of the two requirements and the
-- two action branches. An exercise in one branch cannot affect the other.
#guard states13.all fun need => states13.all fun basis =>
  states13.all fun take => states13.all fun request =>
  states13.all fun executeTake => states13.all fun executeRequest =>
    let q := acquisitionForCase .established acquirePrivateProperty.state
      (fun _ => .established)
      (fun key => if key == acquirePrivateProperty.need then need
        else if key == acquirePrivateProperty.basis then basis else .undetermined)
      (fun action => if action == acquirePrivateProperty.taking then take
        else if action == acquirePrivateProperty.requisition then request else .undetermined)
      (fun action => if action == acquirePrivateProperty.taking then executeTake
        else if action == acquirePrivateProperty.requisition then executeRequest else .undetermined)
    let takeAllowed := (need.and basis).and take
    let requestAllowed := (need.and basis).and request
    q == some ((.power, takeAllowed.or requestAllowed), (.duty, acquirePrivateProperty.compensation,
      (takeAllowed.and executeTake).or (requestAllowed.and executeRequest)))


#guard editions13.all fun e =>
  ((protectInheritance.retainedSyntax e).join).any fun tree =>
    let rights := (PhraseStructure.Tree.terminals tree).filterMap fun (cat, word) =>
      if word.text == "权" then cat.anchor.map (·.slot) else none
    rights == (if revised13 e then [`propertyRights, `currentInheritance] else [`historicalInheritance]) &&
    (protectInheritance.retainedSource.evaluate e (removeRightsMarker tree)).isNone &&
    editions13.all fun v =>
      (protectInheritance.retainedSource.evaluate v tree).isSome == (revised13 e == revised13 v)

#guard editions13.all fun e =>
  (protectInheritance.modelAt e).any fun m =>
    let assess := fun actor citizen asset basis property inherited =>
      m.expected.2 .established actor
        (fun key => if key == protectListedOwnership.citizen then citizen
          else if key == privatePropertyRight.property then asset else .negated)
        (fun key => if key == protectInheritance.law then basis else .negated)
        (fun key => if key.key == "cn.constitution.art13.privatePropertyRight" then property
          else if key.key == "cn.constitution.art13.inheritanceRight" then inherited else .negated)
    assess ⟨"other"⟩ .established .established .established .established .established == (.negated, .negated) &&
    states13.all fun citizen => states13.all fun asset => states13.all fun basis =>
      states13.all fun property => states13.all fun inherited =>
        let common := citizen.and basis
        assess CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject citizen asset basis property inherited ==
          (if revised13 e then common.and (asset.and property) else .negated,
           if revised13 e then common.and inherited else common.and (asset.and inherited))

-- The same evidence gives different inheritance results on either side of the 2004 revision.
#guard [Edition.amended1999, .amended2004].all fun edition =>
  (protectInheritance.modelAt edition).any fun model =>
    model.expected.2 .established
      CnLaw.Semantics.Constitution.GeneralPrinciple.stateNature.subject
      (fun category => if category == protectListedOwnership.citizen then .established else .negated)
      (fun provision => if provision == protectInheritance.law then .established else .negated)
      (fun right => if right.key == "cn.constitution.art13.inheritanceRight" then .established else .negated) ==
    (.negated, if edition == .amended2004 then .established else .negated)

-- Editing the attached role must invalidate evaluation even with identical source text.
#guard [Edition.amended1999, .amended2004].all fun edition =>
  ((protectInheritance.retainedSyntax edition).join).any fun tree =>
    let slot := if edition == .amended1999 then `historicalInheritance else `currentInheritance
    let wrong := RoseTree.map (fun label => match label with
      | .terminal category token =>
        let anchor := category.anchor.map fun anchor =>
          if anchor.slot == slot then { anchor with role := .sentence } else anchor
        .terminal { category with anchor := anchor } token
      | _ => label) tree
    (PhraseStructure.Tree.terminals wrong).map (·.2.text) ==
      (PhraseStructure.Tree.terminals tree).map (·.2.text) &&
      (protectInheritance.retainedSource.evaluate edition tree).isSome &&
      (protectInheritance.retainedSource.evaluate edition wrong).isNone

#guard privatePropertyRight.permitsInfringement privatePropertyRight.property privatePropertyRight.infringement == some false
#guard privatePropertyRight.permitsInfringement otherHome privatePropertyRight.infringement == none

open acquirePrivateProperty in
#guard [taking, requisition].all fun act =>
  [taking, requisition].all fun done =>
    states13.all fun evidence =>
      let result := acquisitions (only act) (fun key => if key == done then evidence else .negated)
      result == some ((.power, .established), (.duty, compensation, if act == done then evidence else .negated))

open acquirePrivateProperty in
#guard [olderOwner, otherHome].all fun authorizedOwner =>
  [olderHome, otherHome].all fun authorizedAsset =>
    [taking, requisition].all fun authorizedAct =>
      [taking, requisition].all fun actualAct =>
        states13.all fun proof =>
          let result := acquisitionForAssetCase .established state olderOwner olderHome
            (fun _ _ => .established) (fun _ _ _ => .established) (fun _ _ _ _ => .established)
            (fun _ _ _ _ => .established)
            (fun owner asset act => if owner == authorizedOwner && asset == authorizedAsset && act == authorizedAct
              then proof else .negated)
            (fun asset scope act => if asset == olderHome && scope == implementation && act == actualAct
              then .established else .negated)
          let power := if authorizedOwner == olderOwner && authorizedAsset == olderHome then proof else .negated
          result == some ((.power, power), (.duty, compensation, if authorizedAct == actualAct then power else .negated))

-- 分别固定权利词、连词、修饰及同一主体下的位置，保留字面而移除并列也必须失败。
private def attached13 (row : SentenceProjection) (whole : String) (parts : List String)
    (modifiers conjuncts : List Nat) : Bool :=
  row.tree.subtrees.any fun t =>
    String.join (Tree.tokens t) == whole && t.children.map (String.join ∘ Tree.tokens) == parts &&
    t.children.zipIdx.all fun (child, i) =>
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i) &&
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i)

#guard sentences.all fun row =>
  match row.legacyDeclarationKey with
  | `protectInheritance =>
    if row.source.quotation.endsWith "私有财产权和继承权。" then
      attached13 row "公民的私有财产权和继承权" ["公民的", "私有财产权和继承权"] [0] [] &&
      attached13 row "私有财产权和继承权" ["私有财产权", "和", "继承权"] [] [2]
    else attached13 row "私有财产的继承权" ["私有财产的", "继承权"] [0] []
  | `privatePropertyRight =>
    attached13 row "公民的合法的私有财产" ["公民的", "合法的", "私有财产"] [0, 1] [] &&
    attached13 row "不受侵犯" ["不", "受侵犯"] [] []
  | `acquirePrivateProperty =>
    attached13 row "征收或者征用" ["征收", "或者", "征用"] [] [2] &&
    childrenHave row "为了公共利益的需要" ["为了", "公共利益的需要"] &&
    childrenHave row "依照法律规定" ["依照", "法律规定"] &&
    childrenHave row "对公民的私有财产" ["对", "公民的私有财产"]
  | `protectListedOwnership =>
    childrenHave row "收入、储蓄、房屋和其他合法财产" ["收入", "、", "储蓄", "房屋", "和", "其他合法财产"]
  | _ => false

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (privatePropertyRight.syntax.fieldOccurrence? ``privatePropertyRight.protection).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `citizenScope [`lawfulness, `privateCharacter]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c =>
      privatePropertyRight.protection.activeStatus (.established, a, b, c) ==
        plan.evaluate (a, b, c)
-- All seven observations vary independently. A qualifying asset never
-- substitutes for the owner or the legality requirement.
#guard (protectListedOwnership.syntax.fieldOccurrence? ``protectListedOwnership.protection).any fun (_, part) =>
  let keys := [`lawfulAsset, `income, `savings, `house, `assetDomain]
  (part.compileTuple `lawfulAsset (`citizen :: keys.tail)).toOption.isNone &&
  (part.compileTuple `citizen keys).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun scope => states.all fun citizen => states.all fun legal =>
      states.all fun income => states.all fun savings => states.all fun house => states.all fun other =>
        let facts := (citizen, legal, income, savings, house, other)
        let expected := (citizen.and legal).and (income.or (savings.or (house.or other)))
        plan.evaluate facts == expected && old.activeStatus (scope, facts) == scope.and expected

-- Equal statuses cannot hide a transposition in a caller's slot contract.
#guard
  let ask := fun (a b : Lean.Name) (income : FactStatus) =>
    protectListedOwnership.syntax.queryRule
      (evidence := .tuple a [b, `income, `savings, `house, `assetDomain])
      protectListedOwnership.model (clause_field protectListedOwnership.model.Shape.protection)
      .established (.established, .established, income, .negated, .undetermined, .negated)
  (ask `lawfulAsset `citizen .established).toOption.isNone &&
    (ask `citizen `citizen .established).toOption.isNone &&
    ((ask `citizen `lawfulAsset .established).toOption.any fun answer =>
      answer.established?.any (·.expected == .duty) && answer.pending.isEmpty) &&
    ((ask `citizen `lawfulAsset .negated).toOption.any fun answer =>
      answer.status == .undetermined && answer.established?.isNone &&
      answer.pending == [`house] && answer.candidate.expected == .duty &&
      (answer.conditions? protectListedOwnership.model protectListedOwnership.syntax).isSome)


private def establishedExercise13 : AuthorizedExerciseCase :=
  ⟨.established, acquirePrivateProperty.state, fun _ _ => .established,
    fun _ _ _ => .established, fun _ => .established, fun _ _ => .established⟩

#guard [Edition.amended2004, .amended2018].all fun edition =>
  (acquirePrivateProperty.conduct.queryAt edition).any fun query =>
    (query.evaluate establishedExercise13).toOption.any fun result =>
      result.exercise.kind == .power && result.exercise.authorized == .established &&
      result.kind == .duty && result.predicate == acquirePrivateProperty.grant &&
      result.target == acquirePrivateProperty.compensation && result.due == .established
#guard (acquirePrivateProperty.conduct.queryAt .amended1999).isNone

-- Identical source words are insufficient: a malformed consequence must not
-- invalidate independently established authorization or supply a duty.
#guard (acquirePrivateProperty.conduct.queryAt .amended2018).any fun query =>
  (acquirePrivateProperty.exercise.queryAt .amended2018).any fun power =>
    let malformed : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.fields.contains ``acquirePrivateProperty.compensation then node.withDependency .iobj else node
    let missingTrigger : ClauseTree ReviewTypeBinding := query.tree.fold fun label children =>
      let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
      if label.cat.fields.contains ``acquirePrivateProperty.consequenceTrigger then
        node.annotate (fun cat => {cat with payloads := cat.payloads.map (fun binding => {binding with meaning := none})})
      else node
    [malformed, missingTrigger].all fun tree =>
      query.tree.components.map (·.text) == tree.components.map (·.text) &&
      ({query with originCertificate := none, tree := tree}.evaluate establishedExercise13).toOption.isNone &&
      (match tree.predicateFramesFor? ``acquirePrivateProperty.conduct with
       | none => true
       | some frames => ({query with originCertificate := none, tree := tree, value := frames}.evaluate establishedExercise13).toOption.isNone) &&
      ({power with originCertificate := none, tree := tree}.evaluate establishedExercise13).toOption.any
        (fun (result : AuthorizedExerciseConclusion) => result.authorized == FactStatus.established)

#guard [Edition.amended2004,.amended2018].all fun edition =>
  (privatePropertyRight.protection.queryAt edition).any fun q =>
    (q.tree.conditionSource? `citizenScope).any (fun condition =>
      condition.role == .nmod && condition.binding.value == privatePropertyRight.citizenScope) &&
    (q.tree.conditionSource? `lawfulness).any (fun condition =>
      condition.role == .amod && condition.binding.value == privatePropertyRight.lawfulness) &&
    (q.tree.conditionSource? `privateCharacter).any (fun condition =>
      condition.binding.value == privatePropertyRight.privateCharacter)
CNLAW-END-TESTS -/
