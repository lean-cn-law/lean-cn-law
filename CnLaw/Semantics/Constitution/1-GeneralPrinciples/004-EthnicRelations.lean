import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：民族平等、自治与民族自由

按原句区分平等原则、国家保障和维护职责、禁止行为、区域自治与语言风俗自由。
不从本条补出民族身份认定、个案职权、处罚或执行程序。2018 年只有第一款
第二句的关系列举变化，其他词和作用范围沿用。
-/

namespace CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article4
  retained_from .enacted1982
  where
  | S ethnicEquality source 4 "1"  -- AI 层级原文：句子｜中华人民共和国各民族一律平等。
    | NOUN  -- AI 层级原文：名词短语｜中华人民共和国各民族
      | PROPN "中华人民共和国" =>
          use_term stateNature.prcTerm as state =>
            { explanation := "复用第一条同一国家的标识；此处限定平等原则涉及的各民族。" }
      | NOUN  -- AI 层级原文：名词短语｜各民族
        | DET "各" =>
            model quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "覆盖本句范围内的各民族，不按民族大小作例外。" }
        | NOUN "民族" export_term communityTerm =>
            model community : ObjectId := ⟨"cn.constitution.art4.ethnicCommunities"⟩ =>
              { explanation := "以民族为平等关系的对象，不在本句定义民族身份、成员或识别规则。" }
    | ADJ model principle : NKind := .purpose  -- AI 层级原文：形容词短语｜一律平等
      | ADV "一律" =>
          model uniformScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "各民族适用同一平等判断，不因具体民族不同而变更。" }
      | ADJ "平等" =>
          model relation : ObjectId := ⟨"cn.constitution.art4.equalStanding"⟩ =>
            { explanation := "确立不区分民族的平等原则，不据此列举所有具体权利或认定某个人的民族归属。" }
      , { description := "只表达各民族普遍适用同一平等关系；不推断具体民族身份。" }
    | PUNCT "。"

  | S protectionAndRelations source 4 "1"
    -- AI 层级原文：句子｜国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。
      ({ conclusion := "国家保障合法权利和利益；同一国家维护并发展逐版列明的民族关系。",
         scopeNote := "合法性同时限定权利和利益；关系性质只列入该版原文所列各项。" })
    | NOUN "国家" .nsubj export_term stateActorTerm =>
        model state := stateNature.subject =>
          { explanation := "本句以国家为保障、维护和发展的主体，默认指本宪法所称的中华人民共和国。第一条的国家类别不能代替这里的主体，也不据此指定履行机关。" }
    | VERB as frames model responsibility : NKind := .duty  -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系
      | VERB  -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益
        | VERB "保障" =>
            model protect : ObjectId := ⟨"cn.constitution.art4.protectRightsInterests"⟩ =>
              { explanation := "保障的对象是后接的合法权利和合法利益。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜各少数民族的合法的权利和利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜各少数民族的
            | DET "各" .det =>
                model minorityScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "逐一涉及各少数民族，不能只保护某一民族。" }
            | NOUN "少数民族" export_term minorityTerm =>
                model minority : ObjectId := ⟨"cn.constitution.art4.ethnicMinorities"⟩ =>
                  { explanation := "限定受保障权利及利益的归属，不列举或推定民族分类或人口比例。" }
            | PART "的" .case, { explanation := "受保障的两类对象都归于各少数民族。" }
            , { description := "归属依次适用每个成员。", adjunctDistribution := .distributive }
          | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜合法的
            | ADJ "合法" =>
                model lawful : ObjectId := ⟨"cn.constitution.art4.lawful"⟩ =>
                  { explanation := "同时限定权利和利益，具体合法性须由相应法源和事实判断。" }
            | PART "的" .mark, { explanation := "合法性同时限定两个并列对象。" }
            , { description := "限定分别适用每个成员。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜权利和利益
            | NOUN "权利" =>
                model rights : ObjectId := ⟨"cn.constitution.art4.protectedRights"⟩ =>
                  { explanation := "权利是受保障对象之一；本句不另列其具体内容。" }
            | CCONJ "和", { explanation := "权利、利益同受保障。" }
            | NOUN "利益" .conj =>
                model interests : ObjectId := ⟨"cn.constitution.art4.protectedInterests"⟩ =>
                  { explanation := "利益与权利并列，不把二者视为完全相同。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜维护和发展各民族的平等、团结、互助关系
        | VERB  -- AI 层级原文：动词短语｜维护和发展
          | VERB "维护" =>
              model maintain : ObjectId := ⟨"cn.constitution.art4.maintainRelations"⟩ =>
                { explanation := "与「发展」共享后接的各民族关系，而非前一分句的权利和利益。" }
          | CCONJ "和", { explanation := "维护、发展并列，二者共享关系对象。" }
          | VERB "发展" .conj =>
              model develop : ObjectId := ⟨"cn.constitution.art4.developRelations"⟩ =>
                { explanation := "与「维护」并行；两项职责均取该版所列的民族关系。" }
        | NOUN .obj
          -- AI 层级原文：名词短语｜各民族的平等、团结、互助关系
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜各民族的
            | DET "各" .det =>
                model communityScope : CnLaw.LegalModel.ScopeQuantifier :=
                  .universal =>
                  { explanation := "关系涉及各民族，不限于少数民族。" }
            | NOUN "民族" =>
                model community := ethnicEquality.community =>
                  { explanation := "复用本款首句民族对象；这里指各民族之间的关系，并不限于少数民族。" }
            | PART "的" .case, { explanation := "限定民族关系的群体范围，不修饰维护行为。" }
          | NOUN .adjunction .amod  -- AI 层级原文：名词短语·修饰｜平等、团结、互助
            | ADJ "平等" =>
                model equal := ethnicEquality.relation =>
                  { explanation := "复用首句平等概念；在这里是国家维护和发展关系的性质之一。" }
            | PUNCT "、" through .amended2004
            | NOUN "团结" .conj =>
                model unity : ObjectId := ⟨"cn.constitution.art4.ethnicUnity"⟩ =>
                  { explanation := "团结是各版均保留的关系性质。" }
            | PUNCT "、" through .amended2004
            | NOUN "互助" .conj =>
                model aid : ObjectId := ⟨"cn.constitution.art4.mutualAssistance"⟩ =>
                  { explanation := "互助与平等、团结并列，不推定某项具体给付义务。" }
            | ADJ "和谐" .conj retained_from .amended2018 =>
                model harmony : ObjectId := ⟨"cn.constitution.art4.harmony"⟩ =>
                  { explanation := spelling ++ "自 2018 年改文起新增为关系性质，不回填早期版原文。" }
          | NOUN "关系" =>
              model relation : ObjectId := ⟨"cn.constitution.art4.interethnicRelations"⟩ =>
                { explanation := "平等、团结、互助及当版所列和谐都限定这个中心词。" }
      , { description := "国家承担保障、维护和发展三项职责，范围随当版并列对象确定，不指定个案救济。" }
    | PUNCT "。"

  | S ethnicConductBans source 4 "1"
    -- AI 层级原文：句子｜禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。
    | VERB  -- AI 层级原文：动词短语｜禁止对任何民族的歧视和压迫
      | VERB "禁止" =>
          model targetedModality : NKind := .prohibition =>
            { explanation := "本分句禁止对任一民族的歧视或压迫，不要求两者同时发生。" }
      | NOUN .obj as targetedRule  -- AI 层级原文：名词短语｜对任何民族的歧视和压迫
        | ADP .adjunction .nmod condition protectedCommunity  -- AI 层级原文：介词短语·修饰｜对任何民族的
          | ADP "对", { explanation := "民族是受行为指向的一端，不作行为人。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜任何民族
            | DET "任何" .det =>
                model targetScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                  { explanation := "不预先排除任何民族；具体个案受对象仍须查证。" }
            | NOUN "民族" =>
                use_term ethnicEquality.communityTerm as protectedCommunity =>
                  { explanation := "适用对象不因少数民族身份而限缩；具体受对象是否落入范围仍须查证。" }
          | PART "的" .case, { explanation := "两个行为都指向各自适用的民族。" }
          , { description := "共同指向分别适用两个行为。", adjunctDistribution := .distributive }
        | NOUN .any as targetedActions condition  -- AI 层级原文：名词短语｜歧视和压迫
          | NOUN "歧视" =>
              model discrimination : ObjectId := ⟨"cn.constitution.art4.discrimination"⟩ =>
                { explanation := "歧视是本句单列的一种行为，不用另一个行为的发生补证。" }
          | CCONJ "和",
              { explanation := "两类行为分别禁止，核对一项时无需另项也已发生。" }
          | NOUN "压迫" .conj =>
              model oppression : ObjectId := ⟨"cn.constitution.art4.oppression"⟩ =>
                { explanation := "压迫与歧视并列；该词不自行认定具体事实构成压迫。" }
      , { description := "同一待核行为落入任一分支即可；对象和法源效力另核。不从禁止推出处罚。" }
    | PUNCT "，"
    | VERB .conj  -- AI 层级原文：动词短语｜禁止破坏民族团结和制造民族分裂的行为
      | VERB "禁止" =>
          model divisionModality : NKind := .prohibition =>
            { explanation := "此处的禁止作用于后一组行为，不重复前一分句的行为和对象。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜破坏民族团结和制造民族分裂的行为
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜破坏民族团结和制造民族分裂的
          | VERB .any as divisionRule
            -- AI 层级原文：动词短语｜破坏民族团结和制造民族分裂
            | VERB condition undermining  -- AI 层级原文：动词短语｜破坏民族团结
              | VERB "破坏" =>
                  model undermining : ObjectId := ⟨"cn.constitution.art4.undermineEthnicUnity"⟩ =>
                    { explanation := "破坏的宾语在此是民族团结，不因同字复用第一条的行为解释。" }
              | NOUN .obj export_term ethnicUnityTerm  -- AI 层级原文：名词短语｜民族团结
                | NOUN "民族" .nmod =>
                    use_term ethnicEquality.communityTerm as unityGroup =>
                      { explanation := "限定本短语所涉及的民族群体。" }
                | NOUN "团结" =>
                    model unityHead := protectionAndRelations.unity =>
                      { explanation := "复用同条前句的团结关系。" }
                , { description := "破坏的对象是该民族关系的团结性质。" }
            | CCONJ "和",
                { explanation := "两个动宾短语并列，任一分支可单独满足行为要件。" }
            | VERB .conj condition causing  -- AI 层级原文：动词短语｜制造民族分裂
              | VERB "制造" =>
                  model causing : ObjectId := ⟨"cn.constitution.art4.causeEthnicDivision"⟩ =>
                    { explanation := "另一分支的动作，不要求先发生前一分支。" }
              | NOUN .obj export_term ethnicDivisionTerm  -- AI 层级原文：名词短语｜民族分裂
                | NOUN "民族" .nmod =>
                    use_term ethnicEquality.communityTerm as divisionGroup =>
                      { explanation := "限定本短语所涉及的民族群体。" }
                | NOUN "分裂" =>
                    model divisionHead : ObjectId := ⟨"cn.constitution.art4.ethnicDivision"⟩ =>
                      { explanation := "指民族之间的分裂，不能从团结证据不足反推。" }
                , { description := "这里是制造的对象「民族分裂」，不从团结缺证推出。" }
          | PART "的" .mark,
            { explanation := "两个动宾短语共同限定行为，保留各自对象。" }
        | NOUN "行为" =>
            model conduct : ObjectId := ⟨"cn.constitution.art4.conduct"⟩ =>
              { explanation := "本分句所述行为的实际中心语，涵盖前列两个择一分支；不把词语本身判为违法。" }
      , { description := "同一待核行为构成破坏民族团结或制造民族分裂即落入此项；不认定制裁。" }
    | PUNCT "。"

  | S minorityDevelopment source 4 "2"
    -- AI 层级原文：句子｜国家根据各少数民族的特点和需要，帮助各少数民族地区加速经济和文化的发展。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家是提供帮助的主体；本款不指定某一机关或具体财政工具。" }
    | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据各少数民族的特点和需要
      | ADP "根据", { explanation := "依据限定帮助行为，保留特点与需要的归属。" }
      | NOUN .obl  -- AI 层级原文：名词短语｜各少数民族的特点和需要
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜各少数民族的
          | DET "各" .det =>
              model groupScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "以各少数民族为参照，特点和需要都依相应民族判断。" }
          | NOUN "少数民族" =>
              use_term protectionAndRelations.minorityTerm as groups =>
                { explanation := "复用第一款少数民族概念；特点和需要归属于这些群体。" }
          | PART "的" .case, { explanation := "特点与需要归于各少数民族。" }
          , { description := "两个依据共同属于各少数民族。", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜特点和需要
          | NOUN "特点" =>
              model features : ObjectId := ⟨"cn.constitution.art4.minorityFeatures"⟩ =>
                { explanation := "采取帮助措施时应当参照的群体特点，不作为民族身份标准。" }
          | CCONJ "和", { explanation := "特点和需要并列，均应考虑。" }
          | NOUN "需要" .conj =>
              model needs : ObjectId := ⟨"cn.constitution.art4.minorityNeeds"⟩ =>
                { explanation := "与特点并列的另一类依据；缺实证不能代填具体需要。" }
    | PUNCT "，"
    | VERB model responsibility : NKind := .duty  -- AI 层级原文：动词短语｜帮助各少数民族地区加速经济和文化的发展
      | VERB "帮助" =>
          model assist : ObjectId := ⟨"cn.constitution.art4.assistDevelopment"⟩ =>
            { explanation := "「根据……」修饰国家帮助如何进行，不是定义发展或自治地区。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜各少数民族地区
        | DET "各" .det =>
            model areaScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "受帮助的是各少数民族地区，并非仅自治地方。" }
        | NOUN "少数民族" .nmod =>
            use_term protectionAndRelations.minorityTerm as beneficiaryGroups =>
              { explanation := "少数民族限定受帮助地区；群体本身不等于地域。" }
        | NOUN "地区" =>
            model beneficiaries : ObjectId := ⟨"cn.constitution.art4.ethnicMinorityAreas"⟩ =>
              { explanation := "帮助面向少数民族地区，不等同于第三款或第三十条列明的民族自治地方。" }
      | VERB .xcomp  -- AI 层级原文：动词短语｜加速经济和文化的发展
        | VERB "加速" =>
            model speedUp : ObjectId := ⟨"cn.constitution.art4.accelerateDevelopment"⟩ =>
              { explanation := "帮助促使两个领域的发展加速；本款未规定速度或硬性期限。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜经济和文化的发展
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜经济和文化的
            | NOUN  -- AI 层级原文：名词短语｜经济和文化
              | NOUN "经济" =>
                  model economic : ObjectId := ⟨"cn.constitution.art4.economicDevelopment"⟩ =>
                    { explanation := "发展的领域之一；不把「经济的发展」偷换成第二条的「经济事业」。" }
              | CCONJ "和", { explanation := "经济和文化同为加速发展的领域。" }
              | NOUN "文化" .conj =>
                  model cultural : ObjectId := ⟨"cn.constitution.art4.culturalDevelopment"⟩ =>
                    { explanation := "与经济共享「发展」作为中心，不另指定具体文化活动。" }
            | PART "的" .case, { explanation := "两个领域共同限定发展。" }
          | NOUN "发展" =>
              model development : ObjectId := ⟨"cn.constitution.art4.minorityAreaDevelopment"⟩ =>
                { explanation := "共同中心语，同时受经济和文化限定。" }
        , { description := "共同的加速发展目的覆盖经济与文化，但不把地区当成提供帮助的一方。" }
      , { description := "国家有按特点和需要提供帮助的职责，不保证某一速度或结果；地区是受帮助对象。" }
    | PUNCT "。"

  | S regionalAutonomy source 4 "3"  -- AI 层级原文：句子｜各少数民族聚居的地方实行区域自治，设立自治机关，行使自治权。
    | NOUN  -- AI 层级原文：名词短语｜各少数民族聚居的地方
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜各少数民族聚居的
        | NOUN  -- AI 层级原文：名词短语｜各少数民族
          | DET "各" =>
              model settlementScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "遍及各少数民族，未规定聚居的人口门槛。" }
          | NOUN "少数民族" =>
              use_term protectionAndRelations.minorityTerm as groups =>
                { explanation := "复用第一款的少数民族；在这里是聚居关系的群体端。" }
        | VERB "聚居" =>
            model concentration : ObjectId := ⟨"cn.constitution.art4.livesInConcentration"⟩ =>
              { explanation := "把群体与地方连起来；本款未给出认定聚居的人口阈值。" }
        | PART "的",
              { explanation := "聚居的主体是少数民族，地方是聚居所在。" }
      | NOUN "地方" =>
          model place : ObjectId := ⟨"cn.constitution.art4.placeOfEthnicConcentration"⟩ =>
            { explanation := "原句的适用地域；不直接推定任何现实地方已依法成为民族自治地方。" }
    | VERB as exerciseByRole  -- AI 层级原文：动词短语｜实行区域自治，设立自治机关，行使自治权
      | VERB  -- AI 层级原文：动词短语｜实行区域自治
        | VERB "实行" =>
            model implement : ObjectId := ⟨"cn.constitution.art4.implementRegionalAutonomy"⟩ =>
              { explanation := "表示实行区域自治制度，不指认地区本身是某一行为主体。" }
        | NOUN export_term regionalAutonomyTerm  -- AI 层级原文：名词短语｜区域自治
          | NOUN "区域" .compound =>
              model autonomyTerritory := regionalAutonomy.place =>
                { explanation := "限定前文少数民族聚居的地域，而非自治行使主体。" }
          | NOUN "自治" =>
              model autonomy : ObjectId := ⟨"cn.constitution.art4.regionalAutonomy"⟩ =>
                { explanation := "这里的自治是实行的制度，不等于设立的机关或行使的权力。" }
          , { description := "在符合本款所述条件的地域实行的区域自治制度。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜设立自治机关
        | VERB "设立" =>
            model establish : ObjectId := ⟨"cn.constitution.art4.establishAutonomousOrgans"⟩ =>
              { explanation := "表示组织设置，不由本款推定设立程序或任命权限。" }
        | NOUN export_term autonomousOrganTerm  -- AI 层级原文：名词短语｜自治机关
          | NOUN "自治" .compound =>
              model organPurpose := regionalAutonomy.autonomy =>
                { explanation := "限定该类机关在区域自治中的性质，不等于授予全部自治权。" }
          | NOUN "机关" =>
              model organRole :=
                autonomousComposition.autonomyOrganRole =>
                { explanation := "机关类别按第一百一十二条识别，不增设其他机关。" }
          , { description := "复用第一百一十二条的组织角色，不假设另有第三个独立机关。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜行使自治权
        | VERB "行使" =>
            model exercise : ObjectId := ⟨"cn.constitution.art4.exercisePowerOfAutonomy"⟩ =>
              { explanation := "表示行使自治权；具体行使者及权限仍须核对有关规范。" }
        | NOUN export_term autonomyPowerTerm  -- AI 层级原文：名词短语｜自治权
          | NOUN "自治" .compound =>
              model competenceScope := regionalAutonomy.autonomy =>
                { explanation := "将权限限定在自治制度语境，不把其他地方职权纳入。" }
          | NOUN "权" =>
              model autonomyPower : ObjectId := ⟨"cn.constitution.art4.autonomyPower"⟩ =>
                { explanation := "中心词指行使的权限，不从此款推定每项具体权限。" }
          , { description := "自治权是行使的对象；行使主体、方式和具体权限须分别依据有关条文。" }
      , { description := "三个谓语共用聚居地域这个话题。地域是适用范围。承前把自治机关读作行使者是一种体系读法，具体机关须另核同版第一百一十二条和属地事实。" }
    | PUNCT "。"

  | S autonomousAreasInState source 4 "3"  -- AI 层级原文：句子｜各民族自治地方都是中华人民共和国不可分离的部分。
    | NOUN  -- AI 层级原文：名词短语｜各民族自治地方
      | DET "各" =>
          model allAreas : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "就每个法定民族自治地方而言。" }
      | NOUN export_term autonomousAreasTerm as classifiedAreas  -- AI 层级原文：名词短语｜民族自治地方
        | NOUN "民族" =>
            use_term ethnicEquality.communityTerm as areaCommunity =>
              { explanation := "民族限定本短语的自治类别，不直接认定某群体或其成员。" }
        | NOUN "自治" =>
            use_term regionalAutonomy.regionalAutonomyTerm =>
              model areaSystem := regionalAutonomy.autonomy =>
                { explanation := "在地域上适用的自治制度，不以聚居事实代替法定设立。" }
        | NOUN "地方" =>
            use_term autonomousAreas.unitsTerm as lawfulAreas =>
                { explanation := "中心词指法定民族自治地方类别，不指自治机关或任何聚居地。" }
        , { description := "复用第三十条第三款的法定类别；不以聚居事实代替设立认定。" }
    | VERB  -- AI 层级原文：动词短语｜都是中华人民共和国不可分离的部分
      | ADV "都" =>
          model quantifier : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "对每一个法定民族自治地方，而不是只对三种类别各取一个地方。" }
      | AUX "是" =>
          model classification : NKind := .definition =>
            { explanation := "说明整体与部分的关系，不是对分离行为的授权。" }
      | NOUN  -- AI 层级原文：名词短语｜中华人民共和国不可分离的部分
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm as state =>
              { explanation := "整体是中华人民共和国，不是具体自治机关或上一级行政区。" }
        | ADJ .adjunction  -- AI 层级原文：形容词短语·修饰｜不可分离的
          | ADJ  -- AI 层级原文：形容词短语｜不可分离
            | ADV "不" =>
                model negationOfSeparability := true =>
                  { explanation := "否定「可分离」整个性质，不是否定「部分」。" }
            | VERB  -- AI 层级原文：动词短语｜可分离
              | AUX "可" =>
                  model separability : ObjectId := ⟨"cn.constitution.art4.possibilityOfSeparation"⟩ =>
                    { explanation := "「可」指分离可能性，外层「不」否定该可能性。" }


              | VERB "分离" =>
                  model separation : ObjectId := ⟨"cn.constitution.art4.territorialSeparation"⟩ =>
                    { explanation := "涉及民族自治地方与国家整体分离，不涉及内部区划依法调整。" }
          | PART "的",
                { explanation := "不可分离限定部分与整体的关系。" }
        | NOUN "部分" =>
            model relation : ObjectId := ⟨"cn.constitution.art4.inseparablePartOfState"⟩ =>
              { explanation := "限定民族自治地方与国家的整体部分关系，不抵消前句的法定自治。" }
      , { description := "把法定民族自治地方与国家整体相连，保留「不可」的否定，不自动生成处罚规范。" }
    | PUNCT "。"

  | S culturalFreedoms source 4 "4"
    -- AI 层级原文：句子｜各民族都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由。
    | NOUN  -- AI 层级原文：名词短语｜各民族
      | DET "各" =>
          model holderScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "两项自由的共同主体范围均为各民族。" }
      | NOUN "民族" =>
          use_term ethnicEquality.communityTerm as holders =>
            { explanation := "两项自由共用各民族作为主体，不限于第一、二款所称少数民族。" }
    | VERB  -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由，都有保持或者改革自己的风俗习惯的自由
      | VERB  -- AI 层级原文：动词短语｜都有使用和发展自己的语言文字的自由
        | ADV "都" =>
            model languageEach : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句的各民族；本标记限定使用和发展本民族语言文字的自由。" }
        | VERB "有" =>
            model languageModality : NKind := .right =>
              { explanation := "宣示使用和发展语言文字的自由，不是强制行使。" }
        | NOUN  -- AI 层级原文：名词短语｜使用和发展自己的语言文字的自由
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜使用和发展自己的语言文字的
            | VERB as languageActions  -- AI 层级原文：动词短语｜使用和发展
              | VERB "使用" =>
                  model useLanguage : ObjectId := ⟨"cn.constitution.art4.useLanguageScript"⟩ =>
                    { explanation := "语言文字自由的行动之一；不把场景限缩为第一百三十九条的诉讼。" }
              | CCONJ "和" =>
                  model languageCoordination : Clause.Linking := .unorderedAddition =>
                    { explanation := "列举范围包括使用和发展，不要求同时实施。" }
              | VERB "发展" =>
                  model developLanguage : ObjectId := ⟨"cn.constitution.art4.developLanguageScript"⟩ =>
                    { explanation := "与使用共用本民族自己的语言文字作为对象；不要求两个行为同一时间发生。" }
            | NOUN  -- AI 层级原文：名词短语｜自己的语言文字
              | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜自己的
                | PRON "自己" =>
                    model languageOwner := culturalFreedoms.holders =>
                      { explanation := "逐一回指本句的各民族，不指国家或任一外部群体。" }
                | PART "的",
                      { explanation := "所属民族随当前自由主体确定。" }
              | NOUN model languageScript : ObjectId := ⟨"cn.constitution.art4.languageScript"⟩  -- AI 层级原文：名词短语｜语言文字
                | NOUN "语言" =>
                    model languageFacet : ObjectId := ⟨"cn.constitution.art4.language"⟩ =>
                      { explanation := "语言是「语言文字」整体的一个对象，不由字形或方言名称判定归属。" }
                | NOUN "文字" =>
                    model writingFacet : ObjectId := ⟨"cn.constitution.art4.writing"⟩ =>
                      { explanation := "文字是同一自由的另一对象，不以同时存在对应口语为行使条件。" }
                , { description := "「语言文字」是使用和发展的共同对象；这里不判断属于哪一个群体。" }
            | PART "的",
                  { explanation := "明确自由的内容，不能把两个行为当作义务。" }
          | NOUN "自由" =>
              model languageFreedom : ObjectId := ⟨"cn.constitution.art4.languageScriptFreedom"⟩ =>
                { explanation := "自由的内容是使用与发展自己的语言文字，不因此推出个案执行程序。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜都有保持或者改革自己的风俗习惯的自由
        | ADV "都" =>
            model customsEach : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐一覆盖本句的各民族；本标记限定保持或者改革本民族风俗习惯的自由。" }
        | VERB "有" =>
            model customsModality : NKind := .right =>
              { explanation := "宣示保持或者改革风俗习惯的自由，不是强制行使。" }
        | NOUN  -- AI 层级原文：名词短语｜保持或者改革自己的风俗习惯的自由
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜保持或者改革自己的风俗习惯的
            | VERB as customsActions  -- AI 层级原文：动词短语｜保持或者改革
              | VERB "保持" =>
                  model retainCustoms : ObjectId := ⟨"cn.constitution.art4.retainCustoms"⟩ =>
                    { explanation := "保持风俗习惯是自由的一种行使方式，不是一项必须保持的义务。" }
              | CCONJ "或者" =>
                  model customsCoordination : Clause.Linking := .disjunction =>
                    { explanation := "可选择保持或改革，不排除两种方式并用。" }
              | VERB "改革" =>
                  model reformCustoms : ObjectId := ⟨"cn.constitution.art4.reformCustoms"⟩ =>
                    { explanation := "改革同样受本款保障，不据「或者」推定互斥或须选定单一方式。" }
            | NOUN  -- AI 层级原文：名词短语｜自己的风俗习惯
              | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜自己的
                | PRON "自己" =>
                    model customsOwner := culturalFreedoms.holders =>
                      { explanation := "指逐一的本民族；与前一分句的回指一致。" }
                | PART "的",
                      { explanation := "所属民族随当前自由主体确定。" }
              | NOUN model customaryPractice : ObjectId := ⟨"cn.constitution.art4.customaryPractice"⟩  -- AI 层级原文：名词短语｜风俗习惯
                | NOUN "风俗" =>
                    model customFacet : ObjectId := ⟨"cn.constitution.art4.custom"⟩ =>
                      { explanation := "风俗是共同对象中的一类，保留或改革均不强制。" }
                | NOUN "习惯" =>
                    model practiceFacet : ObjectId := ⟨"cn.constitution.art4.practice"⟩ =>
                      { explanation := "习惯也是共同对象的一类，不从其存在推定法律效力。" }
                , { description := "「风俗习惯」是保持与改革的共同对象；这里不判定某一习惯的具体内容。" }
            | PART "的",
                  { explanation := "明确自由的内容，不能把两个行为当作义务。" }
          | NOUN "自由" =>
              model customsFreedom : ObjectId := ⟨"cn.constitution.art4.customsFreedom"⟩ =>
                { explanation := "第二项自由以保持或改革风俗习惯为内容，与语言文字自由分别建模。" }
      , { description := "两次「都」分别约束自己的自由；两个「自己」均回指当前核实的同一民族。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EthnicRelations

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLawNational.N.Constitution.S001
import CnLaw.Kernel.Syntax.Tree.ReflexiveRight
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousReading
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

namespace CnLaw.ConstitutionArticle4Checks
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.Tests.Adapters CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations
open CnLaw.Semantics.Constitution.Tests.Sources
open CnLawNormVerify CnLawNormVerify.ArticleAlignment

private def id4case (s : String) : ObjectId := ⟨"cn.constitution.art4." ++ s⟩
private def states4case : List FactStatus := [.established,.negated,.undetermined]
private def sites4case := (HistoricalCorpus.checkedSites inputs article4).getD []
#guard sites4case.length == 42
#guard History.supportedEditions.all fun e =>
  (HistoricalCorpus.checkedSitesAt inputs article4 e).any fun sites =>
    sites.map (·.source.provision.paragraph) == ["1","1","1","2","3","3","4"]

private def selected4case (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  for (name,kind) in [(`ethnicEquality,NKind.purpose),(`protectionAndRelations,.duty),(`minorityDevelopment,.duty),(`autonomousAreasInState,.definition),(`culturalFreedoms,.right)] do
    let s ← (db.atEdition (article4.key name) e).toOption
    let root := (← (query s name).toOption).cursor
    let record ← match name with
      | `ethnicEquality => principle root kind
      | `protectionAndRelations => rights root kind
      | `minorityDevelopment => development root kind
      | `autonomousAreasInState => territorial root kind
      | _ => cultural root kind
    guard (record.quote == s.record.site.source.quotation && record.kind == kind)
  return true).getD false
#guard History.supportedEditions.all selected4case

private def actualProtection4 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article4.key `protectionAndRelations) e).toOption
  let protect := (← (query s `protectionAndRelations.protect).toOption).cursor
  let p ← protect.predication.toOption
  let ts ← p.targets.toOption
  let [a,b] := ts | none
  let [holder,legal] := a.modifiers | none
  guard (a.member.identity == some (id4case "protectedRights") && b.member.identity == some (id4case "protectedInterests") &&
    b.modifiers.map (·.id) == [holder.id,legal.id] && a.member.id != b.member.id)
  guard (states4case.all fun scope => states4case.all fun eligible => states4case.all fun lawful =>
    [a,b].all fun t => t.evaluate scope (fun m action member =>
      if action.id != protect.id || member.id != t.member.id then .undetermined
      else if m.id == holder.id then eligible else if m.id == legal.id then lawful else .undetermined) ==
        scope.and (eligible.and lawful))
  let h := (query s `protectionAndRelations.harmony).toOption
  guard (h.isSome == (e == .amended2018))
  let expected := ["equalStanding","ethnicUnity","mutualAssistance"] ++ if e == .amended2018 then ["harmony"] else []
  for (name,expectedAct) in [(`protectionAndRelations.maintain,"maintainRelations"),(`protectionAndRelations.develop,"developRelations")] do
    let action := (← (query s name).toOption).cursor
    let f ← action.predication.toOption
    let [_,qualities,relation] ← f.object.children | none
    guard (f.subject.id == p.subject.id && f.modality == some .duty && action.identity == some (id4case expectedAct) &&
      relation.identity == some (id4case "interethnicRelations") && (← qualities.children).filterMap Cursor.identity == expected.map id4case)
  return true).getD false
#guard History.supportedEditions.all actualProtection4

private def bans4case (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article4.key `ethnicConductBans) e).toOption
  let target ← (query s `ethnicConductBans.targetedRule).toOption
  let division ← (query s `ethnicConductBans.divisionRule).toOption
  let group ← target.cursor.projectedGroup
  let [scope] := group.modifiers | none
  let [a,b] := group.members | none
  let protectedGroup :=  (← (query s `ethnicConductBans.protectedCommunity).toOption).cursor
  let universal := (← (query s `ethnicConductBans.targetScope).toOption).cursor
  let link ← (protectedGroup.resolve `ethnicEquality.communityTerm).toOption
  guard (link.target.edition == e && link.targetKey == article4.key `ethnicEquality &&
    link.origin.identity == some (id4case "ethnicCommunities") && scope.node.row.grammar.dependency == some .nmod &&
    universal.node.start >= scope.node.start && universal.id < protectedGroup.id && protectedGroup.id < scope.id &&
    (← universal.binding).meaning == some (.quantifier .universal) && a.identity == some (id4case "discrimination") && b.identity == some (id4case "oppression") &&
    ((← group.modifiersFor a).map (·.id)) == [scope.id] && ((← group.modifiersFor b).map (·.id)) == [scope.id])
  let tPlan ← (interpret target).toOption
  let dPlan ← (interpret division).toOption
  guard (tPlan.inputs == [`ethnicConductBans.protectedCommunity,`ethnicConductBans.discrimination,`ethnicConductBans.oppression] &&
    dPlan.inputs == [`ethnicConductBans.undermining,`ethnicConductBans.causing])
  let divisionGroup ← division.cursor.coordination
  let [first,second] := divisionGroup.members | none
  let [firstAction,firstObject] ← first.children | none
  let [secondAction,secondObject] ← second.children | none
  guard (firstAction.identity == some (id4case "undermineEthnicUnity") && secondAction.identity == some (id4case "causeEthnicDivision") &&
    firstObject.node.row.grammar.dependency == some .obj && secondObject.node.row.grammar.dependency == some .obj &&
    firstObject.identity == some (id4case "ethnicUnity") && secondObject.identity == some (id4case "ethnicDivision"))
  return states4case.all fun force => states4case.all fun eligible => states4case.all fun first => states4case.all fun second =>
    let tFacts : Facts := fun field => if field == `ethnicConductBans.protectedCommunity then eligible
      else if field == `ethnicConductBans.discrimination then first
      else if field == `ethnicConductBans.oppression then second else .undetermined
    let dFacts : Facts := fun field => if field == `ethnicConductBans.undermining then first
      else if field == `ethnicConductBans.causing then second else .undetermined
    force.and (tPlan.evaluate tFacts) == force.and (eligible.and (first.or second)) &&
    force.and (dPlan.evaluate dFacts) == force.and (first.or second)
  ).getD false
#guard History.supportedEditions.all bans4case

private def groupAt4 (index : Index Label Bindings) (g : Geometry.View) (path : List Nat) (parts : List String)
    (conjuncts modifiers : List Nat) : Bool := (show Option Bool from do
  let root ← index.nodes.back?
  let node ← path.foldlM (fun current child => (current.children[child]?).bind (index.nodes[·]?)) root
  let actual ← node.children.mapM fun id => do return g.text (← g.positions[id]?)
  return actual == parts && node.children.zipIdx.all fun (id,i) => (index.nodes[id]?).any fun c =>
    (parts[i]? != some "、" || c.children.isEmpty) &&
    (c.row.grammar.dependency == some .conj) == conjuncts.contains i &&
    (!c.children.isEmpty && c.row.grammar.attachment == .adjunction) == modifiers.contains i
  ).getD false
private def layered4case (site : Site) (index : Index Label Bindings) : Bool := (Geometry.ofIndex index).any fun g =>
  let groupAt := groupAt4 index g
  let q := site.source.quotation
  if q.startsWith "中华人民共和国各民族" then
    groupAt [0] ["中华人民共和国","各民族"] [] [] && groupAt [0,1] ["各","民族"] [] [] && groupAt [1] ["一律","平等"] [] []
  else if q.startsWith "国家保障" then
    let current := site.source.provision.edition == "2018-03-11"
    let qualities := if current then "平等团结互助和谐" else "平等、团结、互助"
    groupAt [1] ["保障各少数民族的合法的权利和利益","，","维护和发展各民族的" ++ qualities ++ "关系"] [2] [] &&
    groupAt [1,0,1] ["各少数民族的","合法的","权利和利益"] [] [0,1] &&
    groupAt [1,0,1,2] ["权利","和","利益"] [2] [] && groupAt [1,2,0] ["维护","和","发展"] [2] [] &&
    groupAt [1,2,1] ["各民族的",qualities,"关系"] [] [0,1] &&
    (if current then groupAt [1,2,1,1] ["平等","团结","互助","和谐"] [1,2,3] []
     else groupAt [1,2,1,1] ["平等","、","团结","、","互助"] [2,4] [])
  else if q.startsWith "禁止" then
    groupAt [] ["禁止对任何民族的歧视和压迫","，","禁止破坏民族团结和制造民族分裂的行为","。"] [2] [] &&
    groupAt [0,1] ["对任何民族的","歧视和压迫"] [] [0] &&
    groupAt [0,1,1] ["歧视","和","压迫"] [2] [] &&
    groupAt [2,1] ["破坏民族团结和制造民族分裂的","行为"] [] [0] &&
    groupAt [2,1,0,0] ["破坏民族团结","和","制造民族分裂"] [2] []
  else if q.startsWith "国家根据" then
    groupAt [] ["国家","根据各少数民族的特点和需要","，","帮助各少数民族地区加速经济和文化的发展","。"] [] [1] &&
    groupAt [1,1] ["各少数民族的","特点和需要"] [] [0] && groupAt [1,1,1] ["特点","和","需要"] [2] [] &&
    groupAt [3,2,1,0,0] ["经济","和","文化"] [2] []
  else if q.startsWith "各少数民族聚居" then
    groupAt [0] ["各少数民族聚居的","地方"] [] [0] &&
    groupAt [1] ["实行区域自治","，","设立自治机关","，","行使自治权"] [2,4] []
  else if q.startsWith "各民族自治地方" then
    groupAt [0] ["各","民族自治地方"] [] [] && groupAt [1] ["都","是","中华人民共和国不可分离的部分"] [] [] &&
    groupAt [1,2] ["中华人民共和国","不可分离的","部分"] [] [1] && groupAt [1,2,1,0] ["不","可分离"] [] [] &&
    groupAt [1,2,1,0,1] ["可","分离"] [] []
  else if q.startsWith "各民族都有" then
    groupAt [1] ["都有使用和发展自己的语言文字的自由","，","都有保持或者改革自己的风俗习惯的自由"] [2] [] &&
    groupAt [1,0,2,0,0] ["使用","和","发展"] [2] [] && groupAt [1,2,2,0,0] ["保持","或者","改革"] [2] [] &&
    groupAt [1,0,2,0,1] ["自己的","语言文字"] [] [0] && groupAt [1,2,2,0,1] ["自己的","风俗习惯"] [] [0] &&
    groupAt [1,0,2,0,1,1] ["语言","文字"] [] [] && groupAt [1,2,2,0,1,1] ["风俗","习惯"] [] []
  else false
#guard (HistoricalCorpus.checkedSites inputs article4 layered4case).isSome

private def terms4case (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  for (owner,required,excluded) in [(`ethnicEquality,["民族"],[]),(`protectionAndRelations,["少数民族","国家"],[]),
      (`ethnicConductBans,["民族团结","民族分裂"],["分裂"]),(`regionalAutonomy,["区域自治","自治机关","自治权"],["自治"]),
      (`autonomousAreasInState,["民族自治地方"],[])] do
    let s ← (db.atEdition (article4.key owner) e).toOption
    let idx := s.record.tree.index
    let g ← Geometry.ofIndex idx
    let terms := idx.nodes.toList.zipIdx.filterMap fun (node,i) =>
      if node.row.exports.isEmpty then none else (g.positions[i]?).map g.text
    guard (required.all terms.contains && excluded.all fun word => !terms.contains word)
  let t ← (db.atEdition (article4.key `minorityDevelopment) e).toOption
  let state := (← (query t `minorityDevelopment.state).toOption).cursor
  let reference ← (state.resolve `protectionAndRelations.stateActorTerm).toOption
  guard (reference.targetKey == article4.key `protectionAndRelations && reference.target.edition == e &&
    reference.origin.spelling == "国家" && reference.origin.identity == some ⟨"cn-prc"⟩ && reference.term.getString! == "stateActorTerm")
  let grounds := (← (query t `minorityDevelopment.groups).toOption).cursor
  let beneficiaries := (← (query t `minorityDevelopment.beneficiaryGroups).toOption).cursor
  guard (grounds.id < beneficiaries.id && grounds.spelling == "少数民族" && beneficiaries.spelling == "少数民族")
  for field in [grounds,beneficiaries] do
    let source ← (field.resolve `protectionAndRelations.minorityTerm).toOption
    guard (source.targetKey == article4.key `protectionAndRelations && source.target.edition == e && source.origin.identity == some (id4case "ethnicMinorities"))
  return true).getD false
#guard History.supportedEditions.all terms4case

-- The unrelated branch cannot donate an input or observation to the
-- selected prohibition; the legal action and its actual object are separate.
private def keyedBans4case (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article4.key `ethnicConductBans) e).toOption
  let a ← (query s `ethnicConductBans.targetedRule).toOption
  let b ← (query s `ethnicConductBans.divisionRule).toOption
  let planA ← (interpret a).toOption
  let planB ← (interpret b).toOption
  let group ← b.cursor.coordination
  let [first,last] := group.members | none
  let [_,firstObject] ← first.children | none
  let [_,lastObject] ← last.children | none
  let firstId ← firstObject.identity
  let lastId ← lastObject.identity
  let event : ObjectId := ⟨"case.incident"⟩
  let actor : ObjectId := ⟨"case.actor"⟩
  let causing := (← (query s `ethnicConductBans.causing).toOption).cursor
  let discrimination := (← (query s `ethnicConductBans.discrimination).toOption).cursor
  let causingId ← causing.identity
  let discriminationId ← discrimination.identity
  let cause : FactKey Nat := ⟨s.record.site,causing.id,1,.incident event actor none causingId (some lastId)⟩
  let wrongObject : FactKey Nat := {cause with role := .incident event actor none causingId (some firstId)}
  let wrongAction : FactKey Nat := {cause with occurrence := discrimination.id,role := .incident event actor none discriminationId (some lastId)}
  let readB (evidence : Observations Nat) := planB.evaluate fun name =>
    if name == `ethnicConductBans.causing then cause.read evidence else .negated
  guard (readB [(cause,.established)] == .established &&
    readB [(wrongObject,.established)] == .undetermined && readB [(wrongAction,.established)] == .undetermined &&
    readB [(cause,.negated)] == .negated && readB [(cause,.established),(cause,.established)] == .undetermined)
  let fromOtherPlan := planA.evaluate fun name =>
    if name == `ethnicConductBans.protectedCommunity || name == `ethnicConductBans.causing then .established else .negated
  return fromOtherPlan == .negated).getD false
#guard History.supportedEditions.all keyedBans4case

private def sourceEdit4case (e : Edition) (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let name := if mode == 0 then `protectionAndRelations else if mode == 1 then `minorityDevelopment else `ethnicConductBans
  let s ← (db.atEdition (article4.key name) e).toOption
  let _root := (← (query s name).toOption).cursor
  let field : Cursor s ← if mode == 0 then do
      let protect := (← (query s `protectionAndRelations.protect).toOption).cursor
      let pred ← protect.predication.toOption
      let targets ← pred.targets.toOption
      let first ← targets.head?
      let [_,legal] := first.modifiers | none
      pure legal
    else if mode == 1 then do
      let act := (← (query s `minorityDevelopment.assist).toOption).cursor
      let f ← act.predication.toOption
      pure f.object
    else if mode == 2 then do
      let h := (← (query s `ethnicConductBans.divisionRule).toOption).cursor
      let group ← h.coordination
      let [_,second] := group.members | none
      let arg ← second.role .obj
      pure arg
    else do
      let h := (← (query s `ethnicConductBans.targetedRule).toOption).cursor
      let group ← h.projectedGroup
      let [scope] := group.modifiers | none
      pure scope
  let wrongRole := if mode == 0 then UD.DepRel.obj else if mode == 1 then .obl else if mode == 2 then .iobj else .amod
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == field.id then { row with grammar.dependency := some wrongRole } else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
  let changedDb : Registry Edition := {db with record := alternate}
  let chosen ← (changedDb.atEdition s.record.site.identity e).toOption
  let after := (← (query chosen name).toOption).cursor
  if mode == 0 then return (rights after .duty).isNone
  if mode == 1 then return (development after .duty).isNone
  if mode == 2 then
    let h := (← (query chosen `ethnicConductBans.divisionRule).toOption).cursor
    let group ← h.coordination
    let [_,second] := group.members | none
    return (second.role .obj).isNone
  let h := (← (query chosen `ethnicConductBans.targetedRule).toOption).cursor
  return !(h.projectedGroup.any fun group => group.modifiers.any (fun m => m.node.row.grammar.dependency == some .nmod))
  ).getD false
#guard History.supportedEditions.all fun e => (List.range 4).all (sourceEdit4case e)

private def archive4case : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let key := article4.key `protectionAndRelations
  let current ← (db.atEdition key .amended2018).toOption
  let old ← (db.atEdition key .amended2004).toOption
  let other ← (db.atEdition (article4.key `ethnicEquality) .amended2018).toOption
  let noCorpus : Registry Edition := {db with corpus := fun _ _ => none}
  let misplaced : Registry Edition := {db with corpus := fun _ _ => some other.record.site}
  let wrongEra : Registry Edition := {db with record := fun id e =>
    if id == key && e == .amended2018 then .ok old.record else db.record id e}
  let swapped : CnLaw.Syntax.Static.Record Label Bindings := ⟨current.record.site,old.record.tree⟩
  let alternate (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && e == .amended2018 then .ok swapped else db.record id e
  let wrongTree : Registry Edition := {db with record := alternate}
  guard ((noCorpus.atEdition key .amended2018).toOption.isNone &&
    (misplaced.atEdition key .amended2018).toOption.isNone &&
    (wrongEra.atEdition key .amended2018).toOption.isNone &&
    (wrongTree.atEdition key .amended2018).toOption.isNone &&
    (db.atEdition key .amended1980).toOption.isNone &&
    (History.registryFor (article4 :: inputs)).toOption.isNone)
  return !validate current old.record.site old.record.tree.rows &&
    !validate old current.record.site current.record.tree.rows &&
    !validate current current.record.site (current.record.tree.rows ++ current.record.tree.rows)).getD false
#guard archive4case

-- The equality principle concerns actual members of the indicated class;
-- a different group's or event's observation is not membership evidence.
private def equality4case (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article4.key `ethnicEquality) e).toOption
  let root := (← (query s `ethnicEquality).toOption).cursor
  let [subject,predicate,_] ← root.children | none
  let [country,body] ← subject.children | none
  let [uniform,relation] ← predicate.children | none
  let rule ← root.universalProperty
  let c := rule.subject
  let (qualifier,domain) ← c.qualifier
  let ref ← (country.resolve `stateNature.prcTerm).toOption
  guard (ref.target.edition == e && ref.origin.identity == some ⟨"cn-prc"⟩ && domain == ⟨"cn-prc"⟩ && qualifier.id == country.id &&
    c.head.id >= body.node.start && c.head.id < body.id && c.category == id4case "ethnicCommunities" && rule.relation == id4case "equalStanding" &&
    c.branches.isEmpty && relation.identity == some (id4case "equalStanding") &&
    (← uniform.binding).meaning == some (.quantifier .universal))
  let a : ObjectId := ⟨"case.groupA"⟩
  let b : ObjectId := ⟨"case.groupB"⟩
  let demand := c.demand (1 : Nat) a
  let other := c.demand (1 : Nat) b
  let wrong : FactKey Nat := {demand with role := .membership a ⟨"other-country"⟩ c.category}
  guard (c.status 1 a [] == .undetermined && states4case.all fun status =>
    c.status 1 a [(demand,status)] == status && c.status 1 b [(demand,status)] == .undetermined &&
    c.status 2 a [(demand,status)] == .undetermined && c.status 1 a [(other,status)] == .undetermined &&
    c.status 1 a [(wrong,status)] == .undetermined && c.status 1 a [(demand,status),(demand,status)] == .undetermined &&
    (if status == .established then (rule.apply 1 a [(demand,status)]).any (fun r => r.subject == a && r.property == rule.relation)
     else (rule.apply 1 a [(demand,status)]).isNone))
  return (principle root .purpose).isSome).getD false
#guard History.supportedEditions.all equality4case
#print axioms UniversalProperty.applies_iff

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations

private def caseKey4 (s : String) : ObjectId := ⟨"cn.constitution.art4." ++ s⟩
private def ownRights4case (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article4.key `culturalFreedoms) e).toOption
  let root := (← (query s `culturalFreedoms).toOption).cursor
  let [language,custom] ← root.reflexiveRights | none
  guard (language.holder.category == caseKey4 "ethnicCommunities" && custom.holder.head.id == language.holder.head.id &&
    language.owner.id != custom.owner.id && language.modal.id != custom.modal.id &&
    language.right == caseKey4 "languageScriptFreedom" && custom.right == caseKey4 "customsFreedom" &&
    language.target == caseKey4 "languageScript" && custom.target == caseKey4 "customaryPractice" &&
    language.facets == ["language","writing"].map caseKey4 &&
    custom.facets == ["custom","practice"].map caseKey4 &&
    language.actions == ["useLanguageScript","developLanguageScript"].map caseKey4 &&
    custom.actions == ["retainCustoms","reformCustoms"].map caseKey4 &&
    language.linking == .unorderedAddition && custom.linking == .disjunction)
  let event : Nat := 1
  let person : ObjectId := ⟨"test.groupA"⟩
  let other : ObjectId := ⟨"test.groupB"⟩
  let demand := language.holder.demand event person
  guard (custom.holder.demand event person == demand)
  return [FactStatus.established,.negated,.undetermined].all fun status =>
    let facts := [(demand,status)]
    [language,custom].all (fun right =>
      (right.target :: right.facets).all (fun facet =>
        right.actionsFor event person person facet facts == (match status with | .established => some right.actions | .negated => some [] | .undetermined => none) &&
        (right.actionsFor event person other facet facts).isNone &&
        (right.actionsFor event other other facet facts).isNone &&
        (right.actionsFor 2 person person facet facts).isNone) &&
      (right.actionsFor event person person ⟨"foreign-facet"⟩ facts).isNone &&
      (right.actionsFor event person person right.target [(demand,status),(demand,status)]).isNone) &&
    (language.actionsFor event person person custom.target facts).isNone &&
    (custom.actionsFor event person person language.target facts).isNone
  ).getD false
#guard History.supportedEditions.all ownRights4case
#print axioms ReflexiveRight.ownFacet

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionEthnicRelations

private def area4keys : List ObjectId := [⟨"cn.category.administrative-division.autonomous-region"⟩,
  ⟨"cn.category.administrative-division.autonomous-prefecture"⟩,⟨"cn.category.administrative-division.autonomous-county"⟩]
private def roles4refs : List ObjectRef := [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩,
  .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩]
private def group4role : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩

private def actualRegional4case (edition : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor (article2 :: inputs)).toOption
  let s ← (db.atEdition (article4.key `regionalAutonomy) edition).toOption
  let root := (← (query s `regionalAutonomy).toOption).cursor
  let [topic,predicates,_] ← root.children | none
  let [relative,place] ← topic.children | none
  let [groups,concentration,_] ← relative.children | none
  let [_,minority] ← groups.children | none
  let [implement,_,establish,_,exercise] ← predicates.children | none
  let [a,autonomy] ← implement.children | none
  let [b,organ] ← establish.children | none
  let [c,power] ← exercise.children | none
  guard ((predicates.role .nsubj).isNone && relative.node.row.grammar.attachment == .adjunction &&
    place.identity == some ⟨"cn.constitution.art4.placeOfEthnicConcentration"⟩ &&
    concentration.identity == some ⟨"cn.constitution.art4.livesInConcentration"⟩ &&
    (← minority.objectId.toOption) == ⟨"cn.constitution.art4.ethnicMinorities"⟩ &&
    (← (← organ.nominalHead.toOption).binding).referent == some group4role &&
    [a,b,c].mapM Cursor.identity == some ( ["implementRegionalAutonomy","establishAutonomousOrgans","exercisePowerOfAutonomy"].map fun k => ⟨"cn.constitution.art4." ++ k⟩) &&
    (← autonomy.nominalHead.toOption).identity == some ⟨"cn.constitution.art4.regionalAutonomy"⟩ &&
    (← power.nominalHead.toOption).identity == some ⟨"cn.constitution.art4.autonomyPower"⟩)
  let t ← (db.atEdition (article112.key `autonomousComposition) edition).toOption
  let organRole := (← (query t `autonomousComposition.autonomyOrganRole).toOption).cursor
  guard ((← organRole.binding).referent == some group4role)
  let hit ← (query t `autonomousComposition.memberGroup).toOption
  let group ← hit.cursor.projectedGroup
  let rows ← group.members.mapM fun member => do
    let ref ← (← member.binding).referent
    let [modifier] ← group.modifiersFor member | none
    let sub ← modifier.projectedGroup
    let area ← sub.members.mapM Cursor.identity
    return (member,ref,area)
  guard (rows.map (·.2.1) == roles4refs && rows.all (fun row => row.2.2 == area4keys))
  let [_,_,county] := area4keys | none
  let [congress,government] := roles4refs | none
  let authorized := t.record.site.source.provision == LocalOrgans.autonomousOrganTypesReading.source.provision
  -- The distinct interpretation pin certifies this class relation only at its
  -- real source edition; historical structure remains readable but supplies no
  -- authority to make the same inference at a different effective time.
  guard (authorized == (edition == .amended2018))
  let institution : ObjectId := ⟨"fixture.institution"⟩
  let event : ObjectId := ⟨"fixture.event"⟩
  let request (area : ObjectId) (kind : ObjectRef) : Option (List (FactKey ObjectId)) := do
    guard authorized
    rows.filterMapM fun (member,ref,areas) => do
      if ref != kind || !areas.contains area then return none
      let .category _ category := ref | none
      return some ⟨t.record.site,member.id,event,.membership institution area category⟩
  if !authorized then return (request county government).isNone
  for area in area4keys do
    for role in roles4refs do
      let [demand] ← request area role | none
      guard ((demand.read [] : FactStatus) == .undetermined && demand.read [(demand,.established)] == .established &&
        demand.read [({demand with instanceId := ⟨"other-event"⟩},.established)] == .undetermined &&
        demand.read [(demand,.established),(demand,.established)] == .undetermined)
  return request ⟨"cn.category.administrative-division.ethnic-township"⟩ congress == some [] &&
    request ⟨"cn.category.administrative-division.county"⟩ congress == some [] &&
    request county group4role == some [] &&
    request county (.category ⟨"cn.classification.administrative-division"⟩ ⟨"prc.local_people_government"⟩) == some []
  ).getD false
#guard History.supportedEditions.all actualRegional4case

end CnLaw.ConstitutionArticle4Checks
CNLAW-END-TESTS -/
