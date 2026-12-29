import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：私有财产与继承

2004 年分别规定私有财产不可侵犯、依法保护财产权与继承权，以及依法征收征用并给予补偿。
旧版所有权保护和继承权的范围由各自原文确定；本条不代替具体权属、继承资格或征收程序的判断。
-/
namespace CnLaw.Semantics.Constitution.PrivateProperty
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article13
  retained_from .enacted1982
  where
  | S protectListedOwnership source 13 "1" retained_from .enacted1982 through .amended1999
    -- AI 层级原文：句子｜国家保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "此句只规定国家保护职责。" }
    | VERB  -- AI 层级原文：动词短语｜保护公民的合法的收入、储蓄、房屋和其他合法财产的所有权
      | VERB "保护" =>
          model protectionKind : NKind := .duty =>
            { explanation := "保护的是所有权，不由此直接移转财产。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜公民的合法的收入、储蓄、房屋和其他合法财产的所有权
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公民的合法的收入、储蓄、房屋和其他合法财产的
          | NOUN .adjunction .nmod condition  -- AI 层级原文：名词短语·修饰｜公民的
            , { adjunctDistribution := .distributive, description := "主体资格各类财产共用。" }
            | NOUN "公民" export_term citizenTerm =>
                model citizen : ObjectId := ⟨"cn.constitution.citizen"⟩ =>
                  { explanation := "本款使用公民身份作为适用条件，不在此另定国籍条件。" }
            | PART "的", { explanation := "把公民条件接到所有权人，不能用财产身份替代。", value := .term protectListedOwnership.citizen }
          | ADJ .adjunction .amod condition  -- AI 层级原文：形容词短语·修饰｜合法的
            , { adjunctDistribution := .distributive, description := "同一财产须核合法性。" }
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
            | CCONJ "和", { explanation := "同一财产可凭任一列举类别或其他合法财产分支取证。" }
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
      , { description := "旧版保护列举财产及其他合法财产的所有权；四类不必同时成立，归属与合法性仍须查明。" }
    | PUNCT "。"

  | S privatePropertyRight source 13 "1" retained_from .amended2004
    -- AI 层级原文：句子｜公民的合法的私有财产不受侵犯。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜公民的合法的私有财产
      | NOUN .adjunction .nmod condition citizenScope  -- AI 层级原文：名词短语·修饰｜公民的
        | NOUN "公民" export_term _root_.protectListedOwnership.citizenTerm =>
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
    | VERB model protection := NKind.right  -- AI 层级原文：动词短语｜不受侵犯
      | ADV "不" =>
          model negate : SourceOperation := .booleanComplement =>
            { explanation := "否定受侵犯的可容许性，不证明现实中没有侵犯。" }
      | VERB  -- AI 层级原文：动词短语｜受侵犯
        | AUX "受" =>
            model patientOf : SourceOperation := .attribution =>
                { explanation := "财产为受事，未指定侵害人。" }
        | VERB "侵犯" =>
            model infringement : ObjectId := ⟨"cn.constitution.art13.privatePropertyInfringement"⟩ =>
              { explanation := "原则不等于认定一次行为已经侵犯财产，也不自动推出处罚。" }
      , { description := "确认保护范围，不先认定某次妨害已构成侵犯或可以处罚。" }
    | PUNCT "。"

  | S protectInheritance source 13 "2"  -- AI 层级原文：句子｜国家依照法律规定保护公民的私有财产的继承权。
      ({ conclusion := "国家依法保护公民财产相关的权利。旧版此句专指继承权，新版并列私有财产权与继承权。",
         scopeNote := "旧版私有财产限定继承权，新版它只在财产权一支内。不据本款决定具体继承人或份额。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "保护义务的主体，不指定受理个案的机关。" }
    | VERB as protectionFrame model protectionKind := NKind.duty
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定
        , { adjunctDistribution := .distributive, description := "法律依据适用于每项受保护权利。" }
        | ADP "依照" => model accordingTo : NormativeBasis := .sourceRequired =>
            { explanation := "法律规定约束整个保护行为。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" .nmod =>
              model statute : ObjectId := ⟨"cn.constitution.art13.statuteForProtectedClaims"⟩ =>
                  { explanation := "法律是依据的来源，须有适用规定，不只是提到某部法律。" }
          | NOUN "规定" =>
              model law : ObjectId := ⟨"cn.constitution.art13.protectionLegalBasis"⟩ =>
                  { explanation := "两项保护共用法律依据，不能从存在一项权利推出另一项。" }
      | VERB "保护" =>
          model protectAction : ObjectId := ⟨"cn.constitution.art13.protectCitizensClaims"⟩ =>
              { explanation := "财产权与继承权各自需要证据。新版的私有财产限定财产权，旧版则限定继承权。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜公民的私有财产的继承权
        | NOUN .adjunction .nmod condition citizenScope  -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizenScope := protectListedOwnership.citizen =>
                    { explanation := "历版共有的公民身份范围。" }
          | PART "的" .case, { explanation := "权利主体为公民，新版两项共用。" }
          , { description := "公民限定当版各项权利。", adjunctDistribution := .distributive }
        | NOUN through .amended1999  -- AI 层级原文：名词短语｜私有财产的继承权
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜私有财产的
            | NOUN  -- AI 层级原文：名词短语｜私有财产
              | ADJ "私有" .amod =>
                  model historicalPrivateCharacter := privatePropertyRight.privateCharacter =>
                    { explanation := "修饰财产，继承权以此类财产为对象。" }
              | NOUN "财产" =>
                  model historicalAsset := privatePropertyRight.property =>
                      { explanation := "这是旧句继承权所关涉的私有财产。" }
            | PART "的" .case, { explanation := "私有财产是本句继承权的对象。" }
          | NOUN  -- AI 层级原文：名词短语｜继承权
            | VERB "继承" .compound =>
                model inheritanceAction : ObjectId := ⟨"cn.constitution.art13.inheritanceAction"⟩ =>
                  { explanation := "描述权利所关涉的承继行为，不决定继承人或份额。" }
            | NOUN "权" =>
                model historicalInheritance : ObjectId := ⟨"cn.constitution.art13.inheritanceRight"⟩ =>
                    { explanation := "旧版只单列此项；它的对象是私有财产。" }
        | NOUN retained_from .amended2004  -- AI 层级原文：名词短语｜私有财产权和继承权
          | NOUN  -- AI 层级原文：名词短语｜私有财产权
            | ADJ "私有" .amod =>
                model currentPrivateCharacter := privatePropertyRight.privateCharacter =>
                  { explanation := "新版首支的私有性质不修饰并列的继承权一词。" }
            | NOUN "财产" .compound =>
                model currentAsset := privatePropertyRight.property =>
                    { explanation := "挂在新版首项财产权，不补写原文未作的修饰。" }
            | NOUN "权" =>
                model propertyRights : ObjectId := ⟨"cn.constitution.art13.privatePropertyRight"⟩ =>
                    { explanation := "新版独立列为受保护的权利，不充当「继承权」的修饰语。" }
          | CCONJ "和", { explanation := "私有财产权与继承权并列，前项不充当后项的条件。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜继承权
            | VERB "继承" .compound =>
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
import CnLaw.Semantics.Constitution.Tests.Semantics.PropertyAndExerciseScope
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.PropertyAndExerciseScope
open CnLaw.Semantics.Constitution.PrivateProperty CnLaw.Semantics.Constitution.Tests.Sources
#guard History.supportedEditions.all propertyRights13
#guard History.supportedEditions.all fun e => protected13 e == some true
#guard History.supportedEditions.all fun e => exercise10and13 e false
#guard (HistoricalCorpus.checkedSites sources10and13 article13).any (·.length == 14)
CNLAW-END-TESTS -/
