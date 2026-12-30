import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：土地归属、征收征用与利用

1988 年变更第四款并增设使用权转让句；2004 年变更第三款并明定补偿。
区分所有权、使用权和行使征收征用权；不凭条文名称或法源版别确认个案权属、批准或处罚。
-/
namespace CnLaw.Semantics.Constitution.Land
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article10
  retained_from .enacted1982
  where
  | S urbanLand source 10 "1"  -- AI 层级原文：句子｜城市的土地属于国家所有。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜城市的土地
      | NOUN .adjunction .nmod condition  -- AI 层级原文：名词短语·修饰｜城市的
        | NOUN "城市" =>
            model city : ObjectId := ⟨"cn.constitution.art10.urbanArea"⟩ =>
              { explanation := "限制本款所指土地的地域类别，实际区位另核。" }
        | PART "的", { explanation := "限定土地的城市区位。", value := .term urbanLand.city }
      | NOUN condition  -- AI 层级原文：名词短语｜土地
        | NOUN "土地" export_term landTerm =>
            model land : ObjectId := ⟨"cn.constitution.art10.land"⟩ =>
              { explanation := "土地为所有权的客体；不是所有权本身，也不是使用权。" }
    | VERB as ownership model normEffect : NKind := .definition  -- AI 层级原文：动词短语｜属于国家所有
      | VERB "属于" =>
          model holdingRelation : ObjectId := ⟨"cn.constitution.art10.urbanLandHolding"⟩ =>
            { explanation := "表达城市土地的一般归属，不把土地使用权当作所有权。" }
      | NOUN  -- AI 层级原文：名词短语｜国家所有
        | NOUN "国家" .nmod =>
            model state := stateNature.subject =>
              { explanation := "该类土地的所有者；城市类别的个案事实另核。" }
        | NOUN "所有" =>
            model holdingMode : ObjectId := ⟨"cn.constitution.art10.stateLandOwnership"⟩ =>
              { explanation := "中心词是所有权，而非管理或利用。" }
    | PUNCT "。"

  | S collectiveLand source 10 "2"
    -- AI 层级原文：句子｜农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有；宅基地和自留地、自留山，也属于集体所有。
    | S .independent as rural  -- AI 层级原文：从句｜农村和城市郊区的土地，除由法律规定属于国家所有的以外，属于集体所有
      | NOUN .nsubj condition  -- AI 层级原文：名词短语｜农村和城市郊区的土地
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜农村和城市郊区的
          | NOUN  -- AI 层级原文：名词短语｜农村和城市郊区
            | NOUN "农村" =>
                model ruralArea : ObjectId := ⟨"cn.constitution.art10.ruralArea"⟩ =>
                  { explanation := "与城市郊区并列；两类同受依法国家所有的例外限制。" }
            | CCONJ "和" .any, { explanation := "就具体土地，农村或城市郊区任一区位即可。" }
            | NOUN .conj export_term suburbTerm as suburbIdentity  -- AI 层级原文：名词短语｜城市郊区
              | NOUN "城市" .compound =>
                  model cityForSuburb := urbanLand.city =>
                    { explanation := "说明与城市的地理联系；不是把郊区当作城市本身。" }
              | NOUN "郊区" =>
                  model suburbanArea : ObjectId := ⟨"cn.constitution.art10.suburbanArea"⟩ =>
                    { explanation := "中心词与农村并列，仍须另外证实具体区位。" }
              , { description := "城市郊区是与农村并列的地域类别，不等同于城市全部土地。" }
          | PART "的" =>
              model inArea : SourceOperation := .conjunction =>
                { explanation := "两类区位共同修饰土地，另需确认客体属于土地。" }
        | NOUN "土地" =>
            use_term urbanLand.landTerm as ruralLand =>
              { explanation := "复用前款的土地客体；此处另有相应的地域和权属条件。" }
      | PUNCT "，"
      | ADP .adjunction .exception condition  -- AI 层级原文：介词短语·修饰｜除由法律规定属于国家所有的以外
        | ADP "除" =>
            model exceptState : SourceOperation := .negation =>
              { explanation := "与「以外」共同排除依法国家所有的土地，未定仍未定。" }
        | S .all  -- AI 层级原文：从句｜由法律规定属于国家所有的
          | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由法律
            | ADP "由",
                { explanation := "核对规定国家所有的法律和具体规定。", value := .term collectiveLand.exceptionProvision }
            | NOUN "法律" =>
                model exceptionLaw : ObjectId := ⟨"cn.constitution.art10.stateLandExceptionLaw"⟩ =>
                  { explanation := "该宗地的例外须有对其适用的法律依据。" }
          | VERB "规定" =>
              model exceptionProvision : ObjectId := ⟨"cn.constitution.art10.stateLandExceptionPrescription"⟩ =>
                { explanation := "须有明确的法律规定，不以管理行为推定国家所有。" }
          | VERB  -- AI 层级原文：动词短语｜属于国家所有
            | VERB "属于" =>
                model exceptionOwnership := urbanLand.holdingRelation =>
                  { explanation := "明确例外指所有权，不是土地用途改变。" }
            | NOUN  -- AI 层级原文：名词短语｜国家所有
              | NOUN "国家" .nmod =>
                  model exceptionOwner := urbanLand.state =>
                    { explanation := "同一国家是法定例外可能的权属主体，不从区位推断。" }
              | NOUN "所有" =>
                  model stateOwnershipHead : ObjectId := ⟨"cn.constitution.art10.stateOwnershipByLaw"⟩ =>
                    { explanation := "该国家所有须在本例外明确有法律规定。" }
              , { description := "依法国家所有是例外，不从土地名称直接认定权属。" }
          | PART "的" =>
              model establishException : SourceOperation := .conjunction =>
                { explanation := "例外需法律依据和相应国家所有权证据。" }
        | ADP "以外"
          , { explanation := "闭合前面的除外范围，不再次取反。", value := .term collectiveLand.exceptState }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜属于集体所有
        | VERB "属于" =>
            model ruralCollectiveRelation : ObjectId := ⟨"cn.constitution.art10.collectiveLandHolding"⟩ =>
              { explanation := "表示集体所有的默认归属，不覆盖已证的国家例外。" }
        | NOUN  -- AI 层级原文：名词短语｜集体所有
          | NOUN "集体" .nmod =>
              model ruralCollectiveHolder : ObjectId := ⟨"cn.constitution.art10.collectiveHolder"⟩ =>
                { explanation := "表示所有者类别，个案是哪一集体另行核实。" }
          | NOUN "所有" =>
              model collectiveOwnerHead : ObjectId := ⟨"cn.constitution.art10.collectiveLandOwner"⟩ =>
                { explanation := "权利类型为所有权，不同于使用权。" }
          , { description := "集体是所有者类别，不据此认定一个具体集体。" }
        , { description := "依法国家所有是农村与城市郊区两类的例外；不知道是否有此例外时，不推定集体所有。" }
    | PUNCT "；"
    | S .independent as listed  -- AI 层级原文：从句｜宅基地和自留地、自留山，也属于集体所有
      | NOUN .nsubj condition  -- AI 层级原文：名词短语｜宅基地和自留地、自留山
        | NOUN "宅基地" export_term homesteadTerm =>
            model homestead : ObjectId := ⟨"cn.constitution.art10.homestead"⟩ =>
              { explanation := "独立列示的土地类别，不从本句确认个案资格或使用范围。" }
        | CCONJ "和" .any, { explanation := "宅基地、自留地、自留山各自可成立，不要求同一宗地兼具三种身份。" }
        | NOUN .conj .any  -- AI 层级原文：名词短语｜自留地、自留山
          | NOUN "自留地" =>
              use_term boundedRuralRights.retainedPlotTerm as reservedPlot =>
                { explanation := "复用第八条的资源术语；这里说明归属而非经营权。" }
          | PUNCT "、"
          | NOUN "自留山" .conj =>
              use_term boundedRuralRights.retainedHillTerm as reservedHill =>
                { explanation := "复用第八条的资源术语；这里说明归属而非经营权。" }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜也属于集体所有
        | ADV "也"
          , { explanation := "承接前分句集体所有的关系，不承接国家所有的除外条件。" }
        | VERB "属于" =>
            model reservedCollectiveRelation := collectiveLand.ruralCollectiveRelation =>
              { explanation := "依据后分句，另列土地也属于集体所有。" }
        | NOUN  -- AI 层级原文：名词短语｜集体所有
          | NOUN "集体" .nmod =>
              model reservedCollectiveHolder := collectiveLand.ruralCollectiveHolder =>
                { explanation := "沿用前句所有者类别，不指定一个实际集体。" }
          | NOUN "所有" =>
              model reservedOwnershipMode := collectiveLand.collectiveOwnerHead =>
                { explanation := "沿用集体土地所有权，不把使用、承包视作所有。" }
          , { description := "沿用前一分句的所有者类别，不搬来前一分句的除外条件。" }
        , { description := "分号后明确列出的三类；不把前一分句的除外状语自动带到这三个词上。" }
    | PUNCT "。"

  | S acquireLand source 10 "3"  -- AI 层级原文：句子｜国家为了公共利益的需要，可以依照法律规定对土地实行征用。
      ({ conclusion := "国家为公共利益需要，可以依法对土地实行当版列明的取得方式。",
         scopeNote := "2004 年版起须给予补偿；不从本款推断具体主管机关、程序完成或补偿数额。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "本款的权力主体，不等同于已确定具体执行机关。" }
    | VERB  -- AI 层级原文：动词短语｜为了公共利益的需要，可以依照法律规定对土地实行征用
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜为了公共利益的需要
        | ADP "为了" =>
            model acquisitionPurpose : ArgumentStructure.ThetaRole := .goal =>
                { explanation := "公共利益需要是两种取得方式共同的目的要件，不能由法律依据或补偿事实替代。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜公共利益的需要
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公共利益的
            | NOUN export_term publicInterestTerm as publicInterestFrame  -- AI 层级原文：名词短语｜公共利益
              | ADJ "公共" .amod =>
                  model publicQualifier : ObjectId := ⟨"cn.constitution.art10.publicCharacter"⟩ =>
                    { explanation := "限定利益为公共利益，不能以单方利益代替。" }
              | NOUN "利益" =>
                  model interestHead : ObjectId := ⟨"cn.constitution.art10.publicInterest"⟩ =>
                    { explanation := "利益与对该利益的实际需要分开核对。" }
            | PART "的" .case, { explanation := "需要所指的利益具有公共属性。" }
          | NOUN "需要" =>
              model publicInterestNeed : ObjectId := ⟨"cn.constitution.art10.publicInterestNeed"⟩ =>
                  { explanation := "共同限定征收或征用的目的，不以公共利益抽象表述代替实际需要。" }
      | PUNCT "，"
      | AUX "可以" .aux =>
          model power : NKind := .power =>
            { explanation := "在条件成立时的权力，不是个案批准或已行使事实。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定
        | ADP "依照" =>
            model governedBy : NormativeBasis := .sourceRequired =>
                { explanation := "征收或征用都必须有相应的法律依据；仅有目的或列举名称均不够。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" .nmod =>
              model acquisitionLaw : ObjectId := ⟨"cn.constitution.art10.applicableAcquisitionLaw"⟩ =>
                { explanation := "法律须适用于具体征收或征用，不等同于政策目的。" }
          | NOUN "规定" =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art10.acquisitionLegalBasis"⟩ =>
                  { explanation := "对两种取得方式都要求有实际法律依据。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对土地
        | ADP "对" => model acquisitionTargetRole : ArgumentStructure.ThetaRole := .theme =>
              { explanation := "把本款所列取得方式限定于土地，排除下一款的使用权。" }
        | NOUN "土地" .obl =>
            use_term urbanLand.landTerm as land =>
              { explanation := "征收或征用的客体是土地，不把客体身份本身当成权力依据。" }
      | VERB as selectedExercise  -- AI 层级原文：动词短语｜实行征用
        | VERB "实行",
                { explanation := "依范围、公共利益和法律依据判断权力；依法行使后另判断本版列明的补偿义务。" }
        | VERB .xcomp through .amended1999 as singleMode  -- AI 层级原文：动词短语｜征用
          | VERB "征用" =>
              model earlierRequisition : ObjectId := ⟨"cn.constitution.art10.requisition"⟩ =>
                  { explanation := "2004 年以前本款只列征用；不把另一版新增的征收或补偿倒填。" }
        | VERB retained_from .amended2004 as compensatedModes  -- AI 层级原文：动词短语｜征收或者征用并给予补偿
          | VERB .xcomp  -- AI 层级原文：动词短语｜征收或者征用
            | VERB "征收" =>
                model taking : ObjectId := ⟨"cn.constitution.art10.expropriation"⟩ =>
                    { explanation := "2004 年进入本款的独立方式，不与「征用」同一建模。" }
            | CCONJ "或者" .any, { explanation := "权力可依征收或征用任一方式判断。" }
            | VERB "征用" .conj =>
                model requisition := acquireLand.earlierRequisition =>
                    { explanation := "沿用此前的征用；2004 年起与征收为两个独立选项。" }
          | ADV "并" .cc =>
              model compensationWhenExercised : NormativeTrigger := (.authorizedExercise .duty) =>
                { explanation := "任一方式依法实施后才触发本款补偿判断。" }
          | VERB .conj  -- AI 层级原文：动词短语｜给予补偿
            | VERB "给予" =>
                model provideCompensation : ObjectId := ⟨"cn.constitution.art10.provideCompensation"⟩ =>
                  { explanation := "是取得后并列附随的动作，不把给付事实视为征收或征用权力本身。" }
            | NOUN "补偿" .obj =>
                model compensation : ObjectId := ⟨"cn.constitution.art10.compensation"⟩ =>
                    { explanation := "补偿附随于前面的整个析取，不只配最近的「征用」。" }
    | PUNCT "。"

  | S prohibitLandTransfer source 10 "4"
    -- AI 层级原文：句子｜任何组织或者个人不得侵占、买卖、出租或者以其他形式非法转让土地。
      ({ conclusion := "禁止侵占、买卖及其他形式的非法土地转让；1982 年版另列出租。",
         scopeNote := "删去单列出租不等于授权所有出租；使用权转让与土地出售有别。" })
    | NOUN .nsubj  -- AI 层级原文：名词短语｜任何组织或者个人
      | DET "任何" .det =>
          model anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "两类主体均不预先排除。" }
      | NOUN .any  -- AI 层级原文：名词短语｜组织或者个人
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model organization : ObjectId := ⟨"cn.constitution.art10.organizationTransferActor"⟩ =>
                  { explanation := "组织是一个独立主体分支，不以个人条件代替。" }
        | CCONJ "或者" .any, { explanation := "组织和个人独立适用禁令。" }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model person : ObjectId := ⟨"cn.constitution.art10.personTransferActor"⟩ =>
                  { explanation := "个人是另一个独立分支，不复制第一条的个案判断。" }
    | VERB  -- AI 层级原文：动词短语｜不得侵占、买卖、出租或者以其他形式非法转让土地
      | AUX "不得" .aux =>
          model modality : NKind := .prohibition =>
              { explanation := "非法限定末项转让；主体、行为、土地对象和法源范围分别用已核证据。" }
      | VERB  -- AI 层级原文：动词短语｜侵占、买卖、出租或者以其他形式非法转让
        | VERB "侵占" =>
            model encroach : ObjectId := ⟨"cn.constitution.art10.encroachLand"⟩ =>
                { explanation := "这是一条独立的行为分支，不用其它违法行为代替。" }
        | PUNCT "、"
          , { explanation := "分隔同一并列中的侵占与买卖。" }
        | VERB "买卖" .conj =>
            model sell : ObjectId := ⟨"cn.constitution.art10.tradeLand"⟩ =>
                { explanation := "对象是土地，不把下一句有条件的使用权转让并入此项。" }
        | VERB .conj through .enacted1982  -- AI 层级原文：动词短语｜、出租
          | PUNCT "、"
          | VERB "出租" =>
              model rental : ObjectId := ⟨"cn.constitution.art10.rental"⟩ =>
                  { explanation := "旧版在禁止动作中另列出租；新版不在此单列。" }
        | CCONJ "或者" .any, { explanation := "任一被禁止行为均可满足行为条件，末项另须非法。" }
        | VERB .conj condition  -- AI 层级原文：动词短语｜以其他形式非法转让
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜以其他形式
            | ADP "以",
                  { explanation := "其他形式只限定转让。" }
            | NOUN  -- AI 层级原文：名词短语｜其他形式
              | ADJ "其他" =>
                  model alternativeManner : ObjectId := ⟨"cn.constitution.art10.otherTransferManner"⟩ =>
                    { explanation := "表示其他方式的开放限定，不另加出租禁令。" }
              | NOUN "形式" =>
                  model mannerHead : ObjectId := ⟨"cn.constitution.art10.transferManner"⟩ =>
                    { explanation := "中心词只限定「非法转让」分支，不约束前面的侵占和买卖。" }
          | ADV "非法" .advmod =>
              model unlawful : ObjectId := ⟨"cn.constitution.art10.unlawfulTransfer"⟩ =>
                  { explanation := "只限定末项转让；不从转让本身推定违法。" }
          | VERB "转让" =>
              model transfer : ObjectId := ⟨"cn.constitution.art10.transferLand"⟩ =>
                  { explanation := "须与同层违法限定一起核对。" }
      | NOUN "土地" .obj =>
          use_term urbanLand.landTerm as objectLand =>
            { explanation := "上述行为共同指向土地；不把所有权、使用权和土地本体混为一谈。" }
    | PUNCT "。"

  | S transferLandUse source 10 "4" retained_from .amended1988
    -- AI 层级原文：句子｜土地的使用权可以依照法律的规定转让。
    | NOUN .nsubj export_term landUseRightTerm model landUseCharacter : ArgumentStructure.ThetaRole := .theme  -- AI 层级原文：名词短语｜土地的使用权
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜土地的
        | NOUN "土地" =>
            use_term urbanLand.landTerm as landObject =>
              { explanation := "复用土地术语，但在这里限定使用权的客体。" }
        | PART "的" .case, { explanation := "使用权指向土地，转让对象仍是权利。" }
      | NOUN  -- AI 层级原文：名词短语｜使用权
        | VERB "使用" .compound =>
            model landUseAction : ObjectId := ⟨"cn.constitution.art10.landUse"⟩ =>
              { explanation := "是被赋权的使用行为，并非获得土地所有权。" }
        | NOUN "权" =>
            model landUseHead : ObjectId := ⟨"cn.constitution.art10.landUseRight"⟩ =>
              { explanation := "权利客体是使用权本身，不能替换成土地。" }
      , { description := "依法可转让的是土地使用权，不是土地本体或所有权。" }
    | VERB  -- AI 层级原文：动词短语｜可以依照法律的规定转让
      | AUX "可以" .aux =>
          model modality : NKind := .permission =>
            { explanation := "有法律依据时的允许，并非所有转让都已获批准。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律的规定
        | ADP "依照" => model requiredSource : NormativeBasis := .sourceRequired =>
            { explanation := "查明适用的法律及该项规定对所问使用权转让的约束，不以土地权属事实替代。" }
        | NOUN .obl as transferBasisCharacter  -- AI 层级原文：名词短语｜法律的规定
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜法律的
            | NOUN "法律" =>
                model transferLaw : ObjectId := ⟨"cn.constitution.art10.applicableLandUseTransferLaw"⟩ =>
                  { explanation := "指对使用权转让适用的法源，不以已有使用权代替。" }
            | PART "的" .case, { explanation := "规定须出自该项适用法律。" }
          | NOUN "规定" =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art10.landUseTransferLegalBasis"⟩ =>
                { explanation := "对使用权转让适用的法律依据，不能用存在使用权代替。" }
      | VERB "转让" =>
          model action : ObjectId := ⟨"cn.constitution.art10.transferLandUseRight"⟩ =>
            { explanation := "区别于前句对土地本身的非法转让。" }
    | PUNCT "。"

  | S useLandReasonably source 10 "5"  -- AI 层级原文：句子｜一切使用土地的组织和个人必须合理地利用土地。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜一切使用土地的组织和个人
      | DET "一切" .det =>
          model anyone : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "对所有经核实的土地使用者适用。" }
      | VERB .adjunction .acl condition uses  -- AI 层级原文：动词短语·修饰｜使用土地的
        | VERB "使用" =>
            model uses : ObjectId := ⟨"cn.constitution.art10.usesLand"⟩ =>
              { explanation := "先核实际使用关系，不以土地所有权代替。" }
        | NOUN "土地" .obj =>
            use_term urbanLand.landTerm as parcel =>
              { explanation := "使用活动所指客体沿用本条土地对象。" }
        | PART "的" .case, { explanation := "实际使用土地这一条件同时限制组织和个人。" }
        , { description := "实际使用土地共同限定两类主体。", adjunctDistribution := .distributive }
      | NOUN .any as users condition  -- AI 层级原文：名词短语｜组织和个人
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model organization : ObjectId := ⟨"cn.constitution.art10.organizationLandUser"⟩ =>
                { explanation := "属于组织的使用者照样受义务约束。" }
        | CCONJ "和", { explanation := "组织和个人各自承担义务，不要求共同用地。" }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model person : ObjectId := ⟨"cn.constitution.art10.personLandUser"⟩ =>
                { explanation := "个人使用者独立适用，不要求组织共同使用。" }
    | VERB  -- AI 层级原文：动词短语｜必须合理地利用土地
      | AUX "必须" .aux =>
          model modality : NKind := .duty =>
            { explanation := "依法定条件触发现行义务，不预断用地已合理。" }
      | ADV .adjunction .advmod  -- AI 层级原文：ADV·修饰｜合理地
        | ADV "合理" =>
            model reasonable : ObjectId := ⟨"cn.constitution.art10.reasonableLandUse"⟩ =>
              { explanation := "限定利用方式，是义务内容而不是对实际行为合规的判断。" }
        | PART "地" .mark, { explanation := "明确构成状语；没有独立法律对象。" }
      | VERB "利用" =>
          model useAction : ObjectId := ⟨"cn.constitution.art10.utilizeLand"⟩ =>
            { explanation := "义务所约束的是实际利用行为，不改变土地归属。" }
      | NOUN "土地" .obj =>
          use_term urbanLand.landTerm as dutyParcel =>
            { explanation := "合理利用的对象是前面的同一类土地。" }
      , { description := "土地使用者负有合理利用义务；并非要求组织和个人共同使用才受约束。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Land

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.PropertyAndExerciseScope
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.PropertyAndExerciseScope
open CnLaw.Semantics.Constitution.Land CnLaw.Semantics.Constitution.Tests.Sources
#guard History.supportedEditions.all landOwnership10
#guard History.supportedEditions.all landUse10
#guard History.supportedEditions.all fun e => qualifiedTransfer10 e == some true
#guard History.supportedEditions.all permits
#guard History.supportedEditions.all fun e => exercise10and13 e true
#guard (HistoricalCorpus.checkedSites sources10and13 article10).any (·.length == 35)
CNLAW-END-TESTS -/
