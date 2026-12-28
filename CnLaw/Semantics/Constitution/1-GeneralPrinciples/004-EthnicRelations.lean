import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Effects
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

/-!
# 宪法总纲：民族平等、自治与民族自由

按原句区分平等原则、国家保障和维护职责、禁止行为、区域自治与语言风俗自由。
不从本条补出民族身份认定、个案职权、处罚或执行程序。2018 年只有第一款
第二句的关系列举变化，其他词和作用范围沿用。
-/

namespace CnLaw.Semantics.Constitution.EthnicRelations

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.StateInstitution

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
    | ADJ  -- AI 层级原文：形容词短语｜一律平等
      | ADV "一律" =>
          model uniformScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "各民族适用同一平等判断，不因具体民族不同而变更。" }
      | ADJ "平等" =>
          model relation : ObjectId := ⟨"cn.constitution.art4.equalStanding"⟩ =>
            { explanation := "确立不区分民族的平等原则，不据此列举所有具体权利或认定某个人的民族归属。" }
      , { description := "只表达各民族普遍适用同一平等关系；不推断具体民族身份。"
          formalization := fun node =>
            -- 一律平等是各民族共同适用的宪法原则，不是个案结论。
            model principle : NKind := .purpose =>
            model equalStandingFor :
              ((ObjectId → ObjectId → FactStatus) → ObjectId →
                Option (PropertyAttribution ObjectId ObjectId)) :=
              (fun membership group =>
                if ethnicEquality.quantifier == .universal &&
                   ethnicEquality.uniformScope == .universal &&
                   membership group ethnicEquality.community == .established then
                  some ⟨group, ethnicEquality.relation⟩
                else none) => node }
    | PUNCT "。"

  | S protectionAndRelations source 4 "1"
    -- AI 层级原文：句子｜国家保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系。
      ({ conclusion := "国家保障合法权利和利益；同一国家维护并发展逐版列明的民族关系。",
         scopeNote := "合法性同时限定权利和利益；关系性质只列入该版原文所列各项。",
         value := some frames })
    | NOUN "国家" .nsubj export_term stateActorTerm =>
        model state := stateNature.subject =>
          { explanation := "本句以国家为保障、维护和发展的主体，默认指本宪法所称的中华人民共和国。第一条的国家类别不能代替这里的主体，也不据此指定履行机关。" }
    | VERB as frames  -- AI 层级原文：动词短语｜保障各少数民族的合法的权利和利益，维护和发展各民族的平等、团结、互助关系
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
      , { description := "国家承担保障、维护和发展三项职责，范围随当版并列对象确定，不指定个案救济。"
          formalization := fun node =>
            model responsibility : NKind := .duty => node }
    | PUNCT "。"

  | S ethnicConductBans source 4 "1"
    -- AI 层级原文：句子｜禁止对任何民族的歧视和压迫，禁止破坏民族团结和制造民族分裂的行为。
    | VERB  -- AI 层级原文：动词短语｜禁止对任何民族的歧视和压迫
      | VERB "禁止" =>
          model targetedModality : NKind := .prohibition =>
            { explanation := "本分句禁止对任一民族的歧视或压迫，不要求两者同时发生。" }
      | NOUN .obj model targetedRule := ethnicConductBans.targetedModality  -- AI 层级原文：名词短语｜对任何民族的歧视和压迫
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
          | VERB .any model divisionRule := ethnicConductBans.divisionModality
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
        | PART "的" =>
            model settlement : (ObjectRelation Bool ObjectId ObjectId) :=
              ⟨fun group => if group then regionalAutonomy.groups else regionalAutonomy.place, regionalAutonomy.concentration⟩ =>
              { explanation := "聚居的主体是少数民族，地方是聚居所在。" }
      | NOUN "地方" =>
          model place : ObjectId := ⟨"cn.constitution.art4.placeOfEthnicConcentration"⟩ =>
            { explanation := "原句的适用地域；不直接推定任何现实地方已依法成为民族自治地方。" }
    | VERB  -- AI 层级原文：动词短语｜实行区域自治，设立自治机关，行使自治权
      model exerciseByRole :
        (Option (ObjectRelation Bool (ObjectRef ⊕ ObjectId) ObjectId)) :=
        (if regionalAutonomy.settlementScope == .universal &&
            regionalAutonomy.settlement.participants true == protectionAndRelations.minority &&
            regionalAutonomy.settlement.participants false == regionalAutonomy.autonomyTerritory &&
            regionalAutonomy.organPurpose == regionalAutonomy.autonomy &&
            regionalAutonomy.competenceScope == regionalAutonomy.autonomy then
          some ⟨fun actor => if actor then .inl regionalAutonomy.organRole
                else .inr regionalAutonomy.autonomyPower, regionalAutonomy.exercise⟩
         else none)
      | VERB  -- AI 层级原文：动词短语｜实行区域自治
        | VERB "实行" =>
            model implement : ObjectId := ⟨"cn.constitution.art4.implementRegionalAutonomy"⟩ =>
              { explanation := "表示实行区域自治制度，不指认地区本身是某一行为主体。" }
        | NOUN export_term regionalAutonomyTerm  -- AI 层级原文：名词短语｜区域自治
          | NOUN "区域" =>
              model autonomyTerritory := regionalAutonomy.place =>
                { explanation := "限定前文少数民族聚居的地域，而非自治行使主体。" }
          | NOUN "自治" =>
              model autonomySystem : ObjectId := ⟨"cn.constitution.art4.regionalAutonomy"⟩ =>
                { explanation := "这里的自治是实行的制度，不等于设立的机关或行使的权力。" }
          , { description := "在符合本款所述条件的地域实行的区域自治制度。"
              formalization := fun node =>
                model autonomy := regionalAutonomy.autonomySystem => node }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜设立自治机关
        | VERB "设立" =>
            model establish : ObjectId := ⟨"cn.constitution.art4.establishAutonomousOrgans"⟩ =>
              { explanation := "表示组织设置，不由本款推定设立程序或任命权限。" }
        | NOUN export_term autonomousOrganTerm  -- AI 层级原文：名词短语｜自治机关
          | NOUN "自治" =>
              model organPurpose := regionalAutonomy.autonomy =>
                { explanation := "限定该类机关在区域自治中的性质，不等于授予全部自治权。" }
          | NOUN "机关" =>
              model organClass :=
                autonomousComposition.autonomyOrganRole =>
                { explanation := "机关类别按第一百一十二条识别，不增设其他机关。" }
          , { description := "复用第一百一十二条的组织角色，不假设另有第三个独立机关。"
              formalization := fun node =>
                model organRole := regionalAutonomy.organClass => node }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜行使自治权
        | VERB "行使" =>
            model exercise : ObjectId := ⟨"cn.constitution.art4.exercisePowerOfAutonomy"⟩ =>
              { explanation := "表示行使自治权；具体行使者及权限仍须核对有关规范。" }
        | NOUN export_term autonomyPowerTerm  -- AI 层级原文：名词短语｜自治权
          | NOUN "自治" =>
              model competenceScope := regionalAutonomy.autonomy =>
                { explanation := "将权限限定在自治制度语境，不把其他地方职权纳入。" }
          | NOUN "权" =>
              model competence : ObjectId := ⟨"cn.constitution.art4.autonomyPower"⟩ =>
                { explanation := "中心词指行使的权限，不从此款推定每项具体权限。" }
          , { description := "自治权是行使的对象；行使主体、方式和具体权限须分别依据有关条文。"
              formalization := fun node =>
                model autonomyPower := regionalAutonomy.competence => node }
      , { description := "三个谓语共用聚居地域这个话题。地域是适用范围。承前把自治机关读作行使者是一种体系读法，具体机关须另核同版第一百一十二条和属地事实。"
          formalization := fun node =>
            model autonomyAtPlace :
              (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId ⊕ ObjectRef)) ObjectId)) :=
              (([(regionalAutonomy.implement, .inl regionalAutonomy.autonomy,
                    regionalAutonomy.autonomyTerritory == regionalAutonomy.place),
                 (regionalAutonomy.establish, .inr regionalAutonomy.organRole,
                    regionalAutonomy.organPurpose == regionalAutonomy.autonomy),
                 (regionalAutonomy.exercise, .inl regionalAutonomy.autonomyPower,
                    regionalAutonomy.competenceScope == regionalAutonomy.autonomy)] :
                    List (ObjectId × (ObjectId ⊕ ObjectRef) × Bool)).filterMap
                fun (action, object, withinScope) =>
                  if withinScope then some
                    ⟨fun isPlace => if isPlace then .inl regionalAutonomy.place else .inr object, action⟩
                  else none) =>
            node }
    | PUNCT "。"

  | S autonomousAreasInState source 4 "3"  -- AI 层级原文：句子｜各民族自治地方都是中华人民共和国不可分离的部分。
    | NOUN  -- AI 层级原文：名词短语｜各民族自治地方
      | DET "各" =>
          model allAreas : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "就每个法定民族自治地方而言。" }
      | NOUN export_term autonomousAreasTerm  -- AI 层级原文：名词短语｜民族自治地方
        | NOUN "民族" =>
            use_term ethnicEquality.communityTerm as areaCommunity =>
              { explanation := "民族限定本短语的自治类别，不直接认定某群体或其成员。" }
        | NOUN "自治" =>
            use_term regionalAutonomy.regionalAutonomyTerm =>
              model areaSystem := regionalAutonomy.autonomy =>
                { explanation := "在地域上适用的自治制度，不以聚居事实代替法定设立。" }
        | NOUN "地方" =>
            model lawfulAreas := autonomousAreas.units =>
                { explanation := "中心词指法定民族自治地方类别，不指自治机关或任何聚居地。" }
        , { description := "复用第三十条第三款的法定类别；不以聚居事实代替设立认定。"
            formalization := fun node =>
              model classifiedAreas := autonomousAreasInState.lawfulAreas => node }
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
          | PART "的" =>
              model inseparable : (PropertyAttribution ObjectId (ObjectId × Bool)) :=
                ⟨autonomousAreasInState.separation,
                  (autonomousAreasInState.separability, !autonomousAreasInState.negationOfSeparability)⟩ =>
                { explanation := "不可分离限定部分与整体的关系。" }
        | NOUN "部分" =>
            model relation : ObjectId := ⟨"cn.constitution.art4.inseparablePartOfState"⟩ =>
              { explanation := "限定民族自治地方与国家的整体部分关系，不抵消前句的法定自治。" }
      , { description := "把法定民族自治地方与国家整体相连，保留「不可」的否定，不自动生成处罚规范。"
          formalization := fun node =>
            model partOfState :
              (Option (ObjectRelation Bool (List ObjectId ⊕ ObjectId)
                (ObjectId × ObjectId × Bool))) :=
              (if autonomousAreasInState.allAreas == .universal &&
                   autonomousAreasInState.classification == .definition &&
                   autonomousAreasInState.inseparable.property.1 == autonomousAreasInState.separability &&
                   autonomousAreasInState.quantifier == .universal &&
                   autonomousAreasInState.areaCommunity == ethnicEquality.community &&
                   autonomousAreasInState.areaSystem == regionalAutonomy.autonomy then
                some ⟨fun isPart => if isPart then .inl autonomousAreasInState.classifiedAreas
                  else .inr autonomousAreasInState.state,
                  (autonomousAreasInState.relation, autonomousAreasInState.inseparable.subject,
                    autonomousAreasInState.inseparable.property.2)⟩
               else none) => node }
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
                | PART "的" =>
                    model languagePossession : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨culturalFreedoms.languageOwner, culturalFreedoms.languageScript⟩ =>
                      { explanation := "所属民族随当前自由主体确定。" }
              | NOUN  -- AI 层级原文：名词短语｜语言文字
                | NOUN "语言" =>
                    model languageFacet : ObjectId := ⟨"cn.constitution.art4.language"⟩ =>
                      { explanation := "语言是「语言文字」整体的一个对象，不由字形或方言名称判定归属。" }
                | NOUN "文字" =>
                    model writingFacet : ObjectId := ⟨"cn.constitution.art4.writing"⟩ =>
                      { explanation := "文字是同一自由的另一对象，不以同时存在对应口语为行使条件。" }
                , { description := "「语言文字」是使用和发展的共同对象；这里不判断属于哪一个群体。"
                    formalization := fun node =>
                      model languageScript : ObjectId :=
                        ⟨"cn.constitution.art4.languageScript"⟩ => node }
            | PART "的" =>
                model languageContent : (PropertyAttribution ObjectId (List ObjectId)) :=
                  ⟨culturalFreedoms.languageFreedom, culturalFreedoms.languageActions⟩ =>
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
                | PART "的" =>
                    model customsPossession : (PropertyAttribution ObjectId ObjectId) :=
                      ⟨culturalFreedoms.customsOwner, culturalFreedoms.customaryPractice⟩ =>
                      { explanation := "所属民族随当前自由主体确定。" }
              | NOUN  -- AI 层级原文：名词短语｜风俗习惯
                | NOUN "风俗" =>
                    model customFacet : ObjectId := ⟨"cn.constitution.art4.custom"⟩ =>
                      { explanation := "风俗是共同对象中的一类，保留或改革均不强制。" }
                | NOUN "习惯" =>
                    model practiceFacet : ObjectId := ⟨"cn.constitution.art4.practice"⟩ =>
                      { explanation := "习惯也是共同对象的一类，不从其存在推定法律效力。" }
                , { description := "「风俗习惯」是保持与改革的共同对象；这里不判定某一习惯的具体内容。"
                    formalization := fun node =>
                      model customaryPractice : ObjectId :=
                        ⟨"cn.constitution.art4.customaryPractice"⟩ => node }
            | PART "的" =>
                model customsContent : (PropertyAttribution ObjectId (List ObjectId)) :=
                  ⟨culturalFreedoms.customsFreedom, culturalFreedoms.customsActions⟩ =>
                  { explanation := "明确自由的内容，不能把两个行为当作义务。" }
          | NOUN "自由" =>
              model customsFreedom : ObjectId := ⟨"cn.constitution.art4.customsFreedom"⟩ =>
                { explanation := "第二项自由以保持或改革风俗习惯为内容，与语言文字自由分别建模。" }
      , { description := "两次「都」分别约束自己的自由；两个「自己」均回指当前核实的同一民族。"
          formalization := fun node =>
            model freedomsFor :
              ((ObjectId → ObjectId → FactStatus) → ObjectId →
                Option (List (ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId))
                  (ObjectId × List ObjectId)))) :=
              (fun membership holder =>
                match membership holder culturalFreedoms.holders with
                | .undetermined => none
                | .negated => some []
                | .established =>
                  let grant := fun target property actions =>
                    (⟨fun isHolder => if isHolder then .inl holder else .inr (holder, target),
                      (property, actions)⟩ :
                      ObjectRelation Bool (ObjectId ⊕ (ObjectId × ObjectId))
                        (ObjectId × List ObjectId))
                  some (
                    (if culturalFreedoms.holderScope == .universal &&
                         culturalFreedoms.languageCoordination == .unorderedAddition &&
                         culturalFreedoms.languageEach == .universal &&
                         culturalFreedoms.languageModality == .right &&
                         culturalFreedoms.languagePossession.subject == culturalFreedoms.holders then
                      [grant culturalFreedoms.languagePossession.property culturalFreedoms.languageContent.subject
                        culturalFreedoms.languageContent.property]
                     else []) ++
                    (if culturalFreedoms.holderScope == .universal &&
                         culturalFreedoms.customsCoordination == .disjunction &&
                         culturalFreedoms.customsEach == .universal &&
                         culturalFreedoms.customsModality == .right &&
                         culturalFreedoms.customsPossession.subject == culturalFreedoms.holders then
                      [grant culturalFreedoms.customsPossession.property culturalFreedoms.customsContent.subject
                        culturalFreedoms.customsContent.property]
                     else []))) =>
            model freedomForConstituent :
              ((ObjectId → ObjectId → FactStatus) → ObjectId → ObjectId → Option (List ObjectId)) :=
              (fun membership holder constituent =>
                let language := constituent == culturalFreedoms.languageFacet ||
                  constituent == culturalFreedoms.writingFacet
                let custom := constituent == culturalFreedoms.customFacet ||
                  constituent == culturalFreedoms.practiceFacet
                if !language && !custom then none else
                  (culturalFreedoms.freedomsFor membership holder).map fun rights =>
                    (rights.filterMap fun right =>
                      let (property, actions) := right.property
                      if (language && property == culturalFreedoms.languageFreedom) ||
                          (custom && property == culturalFreedoms.customsFreedom)
                      then some actions else none).flatten) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EthnicRelations

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Contracts
import CnLaw.Kernel.Syntax.Source.SentenceAddress
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

open CnLaw.Syntax CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.GeneralPrinciple (divisionOutline)

/-! Edition, scope and semantic boundary regressions for Article 4. -/
namespace CnLaw.ConstitutionArticle4Checks

private def retained : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

-- Independent role and order oracle for the public readers across all six printings.
#guard
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"].all fun edition =>
    let citing := { ethnicEquality.model.reading.source with provision.edition := edition }
    ((ethnicEquality.communityRef.resolve? citing).any fun use =>
      use.value == ethnicEquality.community && use.target.provision.edition == edition &&
        use.target.provision.paragraph == "1")
#guard (ethnicEquality.communityRef.resolve?
    { ethnicEquality.model.reading.source with provision.edition := "unknown" }).isNone

#guard retained.all fun edition =>
  ((protectionAndRelations.retainedSyntax edition).join).any fun tree =>
    let expected : List (PhraseKind × List Lean.Name) :=
      [(.sentence, [`state]),
       (.predicate, [`protect]),
       (.modifier, [`minorityScope, `minority, `lawful]),
       (.coordination, [`rights, `interests, `maintain, `develop]),
       (.modifier, [`communityScope, `community]),
       (.coordination, [`equal, `unity, `aid] ++ if edition == .amended2018 then [`harmony] else []),
       (.nominal, [`relation])]
    tree.layout.requiredAnchors == expected.flatMap fun (role, keys) =>
      keys.map fun key => ⟨key, role⟩

private def sourceSentence (edition : Edition) (ordinal : Nat) :=
  (editionFamily.reference? edition).bind fun ref =>
    article4.reviewProjection.get.findSource? ref (.ordinary 4) s!"1[{ordinal + 1}]"

-- A local index exercises compatibility lookup; independent printings are checked externally.
private def articleSentenceIndex : CnLaw.LawSource.PrintedSentenceIndex :=
  ⟨"cn_01_001", [(.ordinary 4, retained.filterMap fun e =>
    (sourceSentence e 1).map fun source =>
      (source.quotation, [([source.provision.edition], source.provision.paragraph)]))]⟩

private def fromArchive (archive : CnLaw.LawSource.PrintedSentenceIndex) :=
  RetainedSource.fromPrintedTree CnLaw.Semantics.Constitution.articlePreparedWindows archive (.ordinary 4)
    protectionAndRelations.retainedSyntax "" "" protectionAndRelations.retainedSource.evaluate

#guard retained.all fun e =>
  ((fromArchive articleSentenceIndex).readingAt e).map (·.source) == sourceSentence e 1
#guard ((fromArchive { articleSentenceIndex with rows := [] }).readingAt .amended2018).isNone
#guard ((fromArchive { articleSentenceIndex with rows := articleSentenceIndex.rows ++
  articleSentenceIndex.rows }).readingAt .amended2018).isNone
#guard (sourceSentence .amended2018 1).any fun current =>
  let misplaced := { articleSentenceIndex with
    rows := [(.ordinary 4, [(current.quotation, [(["2004-03-14"], "1")])])] }
  [Edition.amended2004, .amended2018].all fun e => ((fromArchive misplaced).readingAt e).isNone

#guard (sourceSentence .amended2018 3).isNone
#guard (sourceSentence .amended1980 1).isNone

#guard ethnicEquality.principle == .purpose
#guard protectionAndRelations.responsibility == .duty
#guard minorityDevelopment.responsibility == .duty

private def relationQualities (e : Edition) : Option (List CnLaw.Objects.ObjectId) := do
  let model ← protectionAndRelations.modelAt e
  let [_, maintain, develop] := model.expected | none
  let read := fun frame : SourcePredicateFrame => do
    let arg ← frame.argumentAt? .obj
    let [relation] := arg.nominalFrames | none
    return (relation.directQualifications.filter (·.role == .amod)).map (·.modifier.value)
  let qualities ← read maintain
  guard (read develop == some qualities)
  return qualities

#guard retained.all fun era =>
  relationQualities era == some ([protectionAndRelations.equal, protectionAndRelations.unity,
    protectionAndRelations.aid] ++
    (if era == .amended2018 then [protectionAndRelations.harmony] else []))

#guard retained.all fun e => (protectionAndRelations.modelAt e).any fun model =>
  let frames := model.expected
  match frames with
  | [protect, maintain, develop] =>
    frames.all (fun frame => frame.membersAt? .nsubj == some [GeneralPrinciple.stateNature.subject]) &&
    GeneralPrinciple.stateNature.subject == ethnicEquality.state &&
    frames.map (·.predicate) == [some protectionAndRelations.protect, some protectionAndRelations.maintain, some protectionAndRelations.develop] &&
    (protect.argumentAt? .obj).any (fun arg =>
      arg.nominalFrames.map (·.head) == [protectionAndRelations.rights, protectionAndRelations.interests] &&
      arg.nominalFrames.all (fun nominal =>
        (nominal.modifierAt? .nmod).any (fun owner => owner.value == protectionAndRelations.minority &&
          nominal.quantifierAt? owner.source == some .universal) &&
        (nominal.modifierAt? .amod).map (·.value) == some protectionAndRelations.lawful &&
        nominal.directQualifications.all (fun edge => edge.governed.source == nominal.headBinding.source))) &&
    [maintain, develop].all (fun frame =>
      (frame.argumentAt? .obj).any (fun arg =>
        match arg.nominalFrames with
        | [relation] => relation.head == protectionAndRelations.relation &&
          (relation.modifierAt? .nmod).any (fun owner => owner.value == ethnicEquality.community &&
            relation.quantifierAt? owner.source == some .universal)
        | _ => false))
  | _ => false

-- The reader must resolve even when this edition has no harmony slot.
#guard retained.all fun edition =>
  match (protectionAndRelations.retainedSyntax edition).join.bind protectionAndRelations.harmonyAtNode with
  | some (some quality) => edition == .amended2018 && quality == protectionAndRelations.harmony
  | some none => edition != .amended2018
  | none => false

-- Keep the original word and anchor. Changing only its actual parent
-- must invalidate even the standalone reader, before sentence evaluation.
private abbrev ProtectionTree := ClauseTree CnLaw.LegalModel.ReviewTypeBinding

private def reattachLawful (tree : ProtectionTree) : ProtectionTree :=
  tree.fold fun label (children : List ProtectionTree) =>
    match label with
    | .phrase cat .adjunction =>
      if children.any (fun n => n.value.cat.anchor.any (·.slot == `lawful)) then
        RoseTree.node (.phrase cat .projection) children
      else RoseTree.node label children
    | _ => RoseTree.node label children

#guard retained.all fun e =>
  ((protectionAndRelations.retainedSyntax e).join).any fun tree =>
    let moved := reattachLawful tree
    let doubled : ProtectionTree := RoseTree.node tree.value (tree.children ++ tree.children)
    (protectionAndRelations.lawfulAtNode tree).join == some protectionAndRelations.lawful &&
    (moved.components.map (·.text)) == (tree.components.map (·.text)) &&
    (protectionAndRelations.lawfulAtNode moved).isNone &&
    (protectionAndRelations.lawfulAtNode doubled).isNone

-- A versioned collection may omit a word only in its own edition.
#guard [(.amended2004, .amended2018), (.amended2018, .amended2004)].all
  fun (requested, supplied) =>
    ((protectionAndRelations.retainedSyntax (supplied : Edition)).join).any fun tree =>
      (protectionAndRelations.retainedSource.evaluate (requested : Edition) tree).isNone

-- The corpus excerpt must be exactly the one selected by the retained tree.
#guard (ArticleSentence.atRetainedTreeWith? `wrong editionFamily
  protectionAndRelations.retainedSyntax
  (fun edition => (protectionAndRelations.readingAt edition).map fun r =>
    { r with source := (sourceSentence edition 0).getD r.source })
  protectionAndRelations.retainedSource.evaluate .amended2018).isNone

private def prohibitions := ethnicConductBans.model.expected

-- Read the realized local groups independently of the projected rule.
open CnLaw.Organization in
private def localGroups := ethnicConductBans.syntax.subtrees.filterMap fun part => do
  let op ← part.value.cat.conditionGrouping
  let c ← (ClauseTree.compileCondition (Facts := Unit) part
    (fun _ => some (fun _ => .undetermined))).toOption
  return (op, c.inputs)

#guard localGroups == [(.all, [`protectedCommunity, `discrimination, `oppression]),
  (.any, [`discrimination, `oppression]),
  (.any, [`undermining, `causing])]

open CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

open ethnicConductBans in
private def targetedNative (scope : FactStatus) (facts : ObjectId → FactStatus) : Option FactStatus :=
  (targetedRule.query.evaluate (RuleCase.mk scope
    (⟨fun actual => facts actual.binding.value⟩ : SourceConditionEvidence))).toOption.map (·.status)

-- The generated rule uses the shared source-aware input projection:
-- one separately observed target, followed by actual group members.
open ethnicConductBans in
example (scope target : FactStatus) (facts : ObjectId → FactStatus) :
    targetedRule.activeStatus (scope,target,facts) =
      scope.and (target.and ((facts discrimination).or (facts oppression))) := by
  change (scope.and (target.and ((facts discrimination).or (facts oppression)))).and FactStatus.negated.not = _
  cases (scope.and (target.and ((facts discrimination).or (facts oppression)))) <;> rfl

open ethnicConductBans in
#guard [FactStatus.established,.negated,.undetermined].all fun scope =>
  [FactStatus.established,.negated,.undetermined].all fun target =>
  [FactStatus.established,.negated,.undetermined].all fun first =>
  [FactStatus.established,.negated,.undetermined].all fun second =>
    let observation := fun key : ObjectId =>
      if key == protectedCommunity then target
      else if key == discrimination then first
      else if key == oppression then second else .undetermined
    targetedNative scope observation == some (targetedRule.activeStatus (scope,target,observation))

-- Repeated object keys cannot be conflated by an object-addressed tail;
-- a missing actual source occurrence is also rejected by the same input.
open ethnicConductBans in
#guard (ethnicConductBans.syntax.nominalFramesFor? ``targetedRule).any fun frames =>
  frames.map (·.head) == [discrimination,oppression] &&
  frames.all (fun f =>
    (f.modifierAt? .nmod).any (fun target =>
      target.value == protectedCommunity && f.quantifierAt? target.source == some .universal)) &&
  ((frames.filterMap (fun f => (f.modifierAt? .nmod).map (·.source))).eraseDups.length == 1)

open ethnicConductBans in
#guard (ethnicConductBans.syntax.conditionSource? `protectedCommunity).any fun condition =>
  condition.role == .nmod && condition.binding.value == protectedCommunity &&
  condition.governed.map (·.value) == [discrimination,oppression] &&
  (condition.governed.map (·.source)).eraseDups.length == 2

open ethnicConductBans in
#guard
  let source := targetedRule.query.tree
  let valid : List (Lean.Name × FactStatus) :=
    [(`protectedCommunity,.established),(`discrimination,.undetermined),(`oppression,.negated)]
  ((ObservedConditionInput.fromObservations source valid :
    Option (FactStatus × (ObjectId → FactStatus))).isSome) &&
  ((ObservedConditionInput.fromObservations source
    [(`protectedCommunity,.established),(`discrimination,.established),(`discrimination,.negated)] :
      Option (FactStatus × (ObjectId → FactStatus))).isNone) &&
  ((ObservedConditionInput.fromObservations source
    [(`protectedCommunity,.established),(`noSuchSource,.established)] :
      Option (FactStatus × (ObjectId → FactStatus))).isNone)
#guard prohibitions.divisionRule.activeStatus
  (.established, .established, .negated) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .established) == .established
#guard prohibitions.divisionRule.activeStatus
  (.established, .undetermined, .negated) == .undetermined
#guard prohibitions.divisionRule.activeStatus
  (.established, .negated, .negated) == .negated
#guard match prohibitions.divisionRule.conclusion (.established, .negated, .established) with
  | .ok .prohibition => true
  | _ => false

#guard minorityDevelopment.state == ethnicEquality.state
#guard minorityDevelopment.groups == protectionAndRelations.minority
-- Native source geometry checks common qualification and scoped groups,
-- rather than an author-assembled boolean-indexed relation.
private def assistanceGeometry4 : Bool := Id.run do
  let some frame := minorityDevelopment.syntax.localPredicateFrame? | return false
  let some grounds := frame.argumentAt? .advmod | return false
  let some target := frame.argumentAt? .obj | return false
  let [area] := target.nominalFrames | return false
  let basis := grounds.nominalFrames
  let sameOwner := basis.all fun nominal =>
    (nominal.modifierAt? .nmod).any fun owner =>
      owner.value == protectionAndRelations.minority &&
        (nominal.quantifierAt? owner.source).any (· == .universal)
  return frame.subjectBinding?.bind (·.value) == some minorityDevelopment.state &&
    frame.predicate == some minorityDevelopment.assist &&
    frame.scopedModalities.map (·.value) == [.duty] &&
    basis.map (·.head) == [minorityDevelopment.features,minorityDevelopment.needs] &&
    sameOwner && area.head == minorityDevelopment.beneficiaries &&
    area.qualifiers == [protectionAndRelations.minority] &&
    (area.quantifierAt? area.headBinding.source).any (· == .universal)

#guard assistanceGeometry4
#guard minorityDevelopment.economic != minorityDevelopment.cultural

private def rows := article4.reviewProjection.get.sentences
#guard rows.length == 42
#guard retained.all fun edition =>
  let actual := rows.filter fun row =>
    (editionFamily.reference? edition).any fun e => row.source.provision.edition == e.key
  actual.map (·.source.provision.paragraph) == ["1", "1", "1", "2", "3", "3", "4"] &&
  actual.all (fun row => String.join row.tree.tokens == row.source.quotation)

-- Check direct siblings and dependency edges together. Matching a span alone
-- would accept a lost conjunct or a modifier attached to just the last item.
private def groupAt (t : Tree) (path : ChildPath) (parts : List String)
    (conjuncts : List Nat := []) (modifiers : List Nat := []) : Bool :=
  (t.atPath? path).any fun group =>
    group.children.map (String.join ∘ Tree.tokens) == parts &&
    group.children.zipIdx.all fun (child, i) =>
      (parts[i]? != some "、" || child.children.isEmpty) &&
      ((child.value.cat.dependency == some .conj) == conjuncts.contains i) &&
      ((match child.value with | .phrase _ .adjunction => true | _ => false) == modifiers.contains i)

private def layered (row : SentenceProjection) : Bool :=
  let t := row.tree
  match row.legacyDeclarationKey with
  | `ethnicEquality =>
    groupAt t [0] ["中华人民共和国", "各民族"] &&
    groupAt t [0,1] ["各", "民族"] && groupAt t [1] ["一律", "平等"]
  | `protectionAndRelations =>
    let current := row.source.provision.edition == "2018-03-11"
    let qualities := if current then "平等团结互助和谐" else "平等、团结、互助"
    groupAt t [1] ["保障各少数民族的合法的权利和利益", "，", "维护和发展各民族的" ++ qualities ++ "关系"] [2] &&
    groupAt t [1,0,1] ["各少数民族的", "合法的", "权利和利益"] [] [0,1] &&
    groupAt t [1,0,1,2] ["权利", "和", "利益"] [2] &&
    groupAt t [1,2,0] ["维护", "和", "发展"] [2] &&
    groupAt t [1,2,1] ["各民族的", qualities, "关系"] [] [0,1] &&
    if current then groupAt t [1,2,1,1] ["平等", "团结", "互助", "和谐"] [1,2,3]
    else groupAt t [1,2,1,1] ["平等", "、", "团结", "、", "互助"] [2,4]
  | `ethnicConductBans =>
    groupAt t [] ["禁止对任何民族的歧视和压迫", "，", "禁止破坏民族团结和制造民族分裂的行为", "。"] [2] &&
    groupAt t [0,1] ["对任何民族的", "歧视和压迫"] [] [0] &&
    groupAt t [0,1,1] ["歧视", "和", "压迫"] [2] &&
    groupAt t [2,1] ["破坏民族团结和制造民族分裂的", "行为"] [] [0] &&
    groupAt t [2,1,0,0] ["破坏民族团结", "和", "制造民族分裂"] [2]
  | `minorityDevelopment =>
    groupAt t [] ["国家", "根据各少数民族的特点和需要", "，", "帮助各少数民族地区加速经济和文化的发展", "。"] [] [1] &&
    groupAt t [1,1] ["各少数民族的", "特点和需要"] [] [0] &&
    groupAt t [1,1,1] ["特点", "和", "需要"] [2] &&
    groupAt t [3,2,1,0,0] ["经济", "和", "文化"] [2]
  | `regionalAutonomy =>
    groupAt t [0] ["各少数民族聚居的", "地方"] [] [0] &&
    groupAt t [1] ["实行区域自治", "，", "设立自治机关", "，", "行使自治权"] [2,4]
  | `autonomousAreasInState =>
    groupAt t [0] ["各", "民族自治地方"] &&
    groupAt t [1] ["都", "是", "中华人民共和国不可分离的部分"] &&
    groupAt t [1,2] ["中华人民共和国", "不可分离的", "部分"] [] [1] &&
    groupAt t [1,2,1,0] ["不", "可分离"] && groupAt t [1,2,1,0,1] ["可", "分离"]
  | `culturalFreedoms =>
    groupAt t [1] ["都有使用和发展自己的语言文字的自由", "，", "都有保持或者改革自己的风俗习惯的自由"] [2] &&
    groupAt t [1,0,2,0,0] ["使用", "和", "发展"] [2] &&
    groupAt t [1,2,2,0,0] ["保持", "或者", "改革"] [2] &&
    groupAt t [1,0,2,0,1] ["自己的", "语言文字"] [] [0] &&
    groupAt t [1,2,2,0,1] ["自己的", "风俗习惯"] [] [0] &&
    groupAt t [1,0,2,0,1,1] ["语言", "文字"] &&
    groupAt t [1,2,2,0,1,1] ["风俗", "习惯"]
  | _ => false

#eval show IO Unit from do
  let bad := (rows.filter fun row => !(layered row)).map fun row =>
    (row.source.provision.edition, row.legacyDeclarationKey)
  unless bad.isEmpty do throw (IO.userError s!"Article 4 syntax failed {repr bad}")

private def childrenHave (row : SentenceProjection) (whole : String) (parts : List String) : Bool :=
  row.tree.subtrees.any fun node => String.join ((PhraseStructure.Tree.terminals node).map (·.2)) == whole &&
    parts.all (fun part => node.children.any fun child => String.join ((PhraseStructure.Tree.terminals child).map (·.2)) == part)

#guard (rows.filter (fun row => row.source.provision.paragraph == "2")).all fun row =>
  childrenHave row row.source.quotation ["根据各少数民族的特点和需要", "帮助各少数民族地区加速经济和文化的发展"] &&
  childrenHave row "加速经济和文化的发展" ["加速", "经济和文化的发展"] &&
  childrenHave row "经济和文化的发展" ["经济和文化的", "发展"]

#guard (rows.filter (fun row => row.source.provision.paragraph == "4")).all fun row =>
  childrenHave row "都有使用和发展自己的语言文字的自由" ["都", "有", "使用和发展自己的语言文字的自由"] &&
  childrenHave row "都有保持或者改革自己的风俗习惯的自由" ["都", "有", "保持或者改革自己的风俗习惯的自由"] &&
  childrenHave row "自己的语言文字" ["自己的", "语言文字"] &&
  childrenHave row "自己的风俗习惯" ["自己的", "风俗习惯"]

open CnLaw.Semantics.Constitution.LocalOrgans (Unit autonomousOrganRole localCongressType localGovernmentType)
open CnLaw.Organization CnLaw.Objects
private def autonomy := regionalAutonomy.model.expected

private theorem equalStandingRequiresMembership
    (membership : ObjectId → ObjectId → FactStatus) (group : ObjectId) :
    ethnicEquality.equalStandingFor membership group =
      match membership group ethnicEquality.community with
      | .established => some ⟨group, ethnicEquality.relation⟩
      | .negated | .undetermined => none := by
  unfold ethnicEquality.equalStandingFor
  cases membership group ethnicEquality.community <;> rfl

#guard (ethnicEquality.equalStandingFor
  (fun _ category => if category == ethnicEquality.community then .established else .undetermined)
  ⟨"test.groupA"⟩).any (fun relation =>
    relation.subject == ⟨"test.groupA"⟩ && relation.property == ethnicEquality.relation)
#guard (ethnicEquality.equalStandingFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (autonomousAreasInState.partOfState).any (fun relation =>
  relation.participants true == .inl autonomousAreasInState.classifiedAreas &&
  relation.participants false == .inr autonomousAreasInState.state &&
  relation.property == (autonomousAreasInState.relation, autonomousAreasInState.separation, false))
#guard autonomousAreasInState.state == ethnicEquality.state
#guard autonomousAreasInState.classifiedAreas ==
  [divisionOutline.kindAutonomousRegion, divisionOutline.kindAutonomousPrefecture, divisionOutline.kindAutonomousCounty]
#guard !(autonomousAreasInState.classifiedAreas.contains divisionOutline.kindEthnicTownship)
private def legacyClass4 (kind : OrgType) : ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨kind.key⟩
#guard regionalAutonomy.organRole == legacyClass4 autonomousOrganRole.expected
#guard regionalAutonomy.establish != regionalAutonomy.autonomyPower
#guard retained.all fun edition =>
  (editionFamily.reference? edition).any fun ref =>
    let selected := regionalAutonomy.modelAt edition
    selected.any fun model =>
      model.provision.edition == ref.key &&
      let m := model.expected
      regionalAutonomy.settlement.participants true == protectionAndRelations.minority &&
      regionalAutonomy.settlement.participants false == regionalAutonomy.place && regionalAutonomy.settlement.property == regionalAutonomy.concentration &&
      m.exerciseByRole.any fun role =>
        role.participants true == .inl (legacyClass4 autonomousOrganRole.expected) &&
        role.participants false == .inr regionalAutonomy.autonomyPower && role.property == regionalAutonomy.exercise &&
        regionalAutonomy.exercise != regionalAutonomy.establish && regionalAutonomy.autonomy != regionalAutonomy.autonomyPower

-- The selected Article 112 classification is available from the actual
-- source in every unchanged retained edition. This is not itself an
-- assertion that a specific institution possesses an autonomy power.
open CnLaw.Semantics.Constitution.StateInstitution in
-- The actual selected source's two organ categories carry all three
-- independently bound territorial modifiers. Missing source is not an empty list.
private def actualAutonomousMembers? (edition : Edition) (area : ObjectId) : Option (List ObjectRef) := do
  let [source] := article112.nativeSourcesAt edition | none
  guard (source.hasSelectedProvision && source.tree.matchesReading source.reading)
  let members ← source.tree.nominalMembersFor? ``autonomousComposition.memberGroup
  members.filterMapM fun member => do
    let head ← member.headBinding
    let ref ← head.reference?
    guard (member.resolution == .complete)
    let owners ← (member.ownersAtChecked head .nmod).toOption
    let areas ← owners.mapM (·.value)
    return if areas.contains area then some ref else none


#guard retained.all fun edition =>
  [divisionOutline.kindAutonomousRegion,divisionOutline.kindAutonomousPrefecture,
    divisionOutline.kindAutonomousCounty].all fun area =>
      actualAutonomousMembers? edition area == some [legacyClass4 localCongressType,legacyClass4 localGovernmentType]

open CnLaw.Semantics.Constitution.LocalOrgans (autonomousOrganTypesBinding) in
open CnLaw.Semantics.Constitution.StateInstitution in
private def candidateTypes4 (edition : Edition) (area : ObjectId) : Option (List ObjectRef) := do
  let role ← regionalAutonomy.exerciseByRole
  let reading ← autonomousComposition.retainedSource.readingAt edition
  -- The independently documented systematic role reading is pinned to
  -- its actual Article 112 source. Do not infer its authority from a
  -- retained quotation or hardcode an edition name in the author.
  guard (reading.source.provision == autonomousOrganTypesBinding.reading.source.provision &&
    role.participants true == .inl autonomousComposition.autonomyOrganRole)
  actualAutonomousMembers? edition area

-- Earlier native classifications exist but this particular independent
-- systematic role interpretation has not been supplied for those editions.
#guard retained.dropLast.all fun e =>
  (candidateTypes4 e divisionOutline.kindAutonomousCounty).isNone
#guard autonomousAreasInState.classifiedAreas.all fun area =>
  candidateTypes4 .amended2018 area == some [legacyClass4 localCongressType, legacyClass4 localGovernmentType]
#guard candidateTypes4 .amended2018 divisionOutline.kindEthnicTownship == some []

open CnLaw.Semantics.Constitution.StateInstitution in
private def exerciseRequest4 (edition : Edition) (area : ObjectId) (category : ObjectRef)
    (institution event : ObjectId) :
    Option (CnLaw.LegalModel.ScopeCondition
      (CnLaw.LegalModel.ConceptReading × ObjectId × ObjectRef × ObjectId ×
        ObjectRelation Bool ObjectId ObjectId)) := do
  let kinds ← candidateTypes4 edition area
  let role ← regionalAutonomy.exerciseByRole
  let reading ← autonomousComposition.retainedSource.readingAt edition
  let .inr power := role.participants false | none
  return if kinds.contains category then
    .requires (reading,area,category,event,
      ⟨fun actor => if actor then institution else power,role.property⟩)
  else .excluded

private def institution : ObjectId := ⟨"fixture.institution"⟩
-- The actual relative condition supplies one predicate and its own
-- qualified object, not the other member's action or target.
open ethnicConductBans in
private def divisionNative (scope : FactStatus) (facts : ObjectId → ObjectId → FactStatus) : Option FactStatus :=
  (divisionRule.query.evaluate (RuleCase.mk scope (⟨fun actual =>
    match actual.content with
    | .predicate frame =>
      match frame.predicate, frame.argumentAt? .obj with
      | some action, some argument =>
        match argument.nominalFrames with
        | [target] =>
          match target.modifierAt? .nmod with
          | some owner => (FactStatus.ofBool (owner.value == ethnicEquality.community)).and
              (facts action target.head)
          | none => .undetermined
        | _ => .undetermined
      | _, _ => .undetermined
    | _ => .undetermined⟩ : SourceConditionEvidence))).toOption.map (·.status)

open ethnicConductBans in
example (scope first second : FactStatus) :
    divisionRule.activeStatus (scope,first,second) = scope.and (first.or second) := by
  change (scope.and (first.or second)).and FactStatus.negated.not = _
  cases (scope.and (first.or second)) <;> rfl

open ethnicConductBans in
#guard [FactStatus.established, .negated, .undetermined].all fun scope =>
  [FactStatus.established, .negated, .undetermined].all fun first =>
  [FactStatus.established, .negated, .undetermined].all fun second =>
    divisionNative scope (fun action object =>
      if action == undermining && object == unityHead then first
      else if action == causing && object == divisionHead then second
      else .undetermined) == some (divisionRule.activeStatus (scope,first,second))

open ethnicConductBans in
#guard
  [(`undermining,undermining,unityHead),(`causing,causing,divisionHead)].all fun (key, action, object) =>
    (ethnicConductBans.syntax.conditionSource? key).any fun condition =>
      condition.binding.value == action && condition.role == .acl &&
      condition.governed.map (·.value) == [conduct] &&
      match condition.content with
      | .predicate f => f.predicate == some action && f.membersAt? .obj == some [object]
      | _ => false

-- Preserve ordinary uncertainty for a corrupted relative argument.
open ethnicConductBans in
#guard
  let q := divisionRule.query
  let altered : ClauseTree ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``divisionHead then node.withDependency .iobj else node
  let facts : SourceConditionEvidence := ⟨fun condition =>
    match condition.content with
    | .predicate f => if f.predicate == some causing && f.membersAt? .obj == some [divisionHead] then
        .established else .negated
    | _ => .undetermined⟩
  let result : Except ConditionError (ConditionalConclusion NKind) :=
    ({ q with originCertificate := none, tree := altered }).evaluate (RuleCase.mk .established facts)
  result.toOption.all (fun answer => answer.status != FactStatus.established)

open CnLaw.Semantics.Constitution.LocalOrgans (autonomousOrganTypesBinding) in
open CnLaw.Semantics.Constitution.StateInstitution in
private def classificationOfLegacyArea : LocalOrgans.Unit → ObjectId
  | .autonomousRegion => divisionOutline.kindAutonomousRegion
  | .autonomousPrefecture => divisionOutline.kindAutonomousPrefecture
  | .autonomousCounty => divisionOutline.kindAutonomousCounty
  | _ => ⟨"fixture.other-area-category"⟩

open CnLaw.Semantics.Constitution.LocalOrgans (autonomousOrganTypesBinding) in
private theorem candidateTypesLegacy4 (area : LocalOrgans.Unit) :
    candidateTypes4 .amended2018 (classificationOfLegacyArea area) =
      some ((autonomousOrganTypesBinding.expected area).map legacyClass4) := by
  cases area <;> decide +kernel

open CnLaw.Semantics.Constitution.LocalOrgans (autonomousOrganTypesBinding) in
open CnLaw.Semantics.Constitution.StateInstitution in
example (area : LocalOrgans.Unit) (category : ObjectRef) (institution : ObjectId) (event : ObjectId) :
    exerciseRequest4 .amended2018 (classificationOfLegacyArea area) category institution event =
      if ((autonomousOrganTypesBinding.expected area).map legacyClass4).contains category then
        (autonomousComposition.retainedSource.readingAt .amended2018).map (fun reading =>
          .requires (reading, classificationOfLegacyArea area, category, event,
          ⟨fun actor => if actor then institution else regionalAutonomy.autonomyPower,
            regionalAutonomy.exercise⟩))
      else some .excluded := by
  unfold exerciseRequest4
  rw [candidateTypesLegacy4 area]
  have role : regionalAutonomy.exerciseByRole =
      some ⟨fun actor => if actor then .inl regionalAutonomy.organRole
        else .inr regionalAutonomy.autonomyPower, regionalAutonomy.exercise⟩ := by rfl
  have available : (autonomousComposition.retainedSource.readingAt .amended2018).isSome = true := by
    decide +kernel
  cases reading : autonomousComposition.retainedSource.readingAt .amended2018 with
  | none => simp [reading] at available
  | some selected =>
    simp [role]
    split <;> simp_all

private def request := exerciseRequest4 .amended2018 divisionOutline.kindAutonomousCounty
private def event : ObjectId := ⟨"fixture.event"⟩
#guard (request (legacyClass4 localGovernmentType) institution event).any fun result =>
  match result with
  | .requires (reading, area, kind, occurrence, link) =>
    reading.source.provision.article == 112 && area == divisionOutline.kindAutonomousCounty &&
    kind == legacyClass4 localGovernmentType && occurrence == event &&
    link.participants true == institution && link.participants false == regionalAutonomy.autonomyPower &&
    link.property == regionalAutonomy.exercise
  | _ => false
#guard (request (legacyClass4 autonomousOrganRole.expected) institution event).any fun result =>
  match result with | .excluded => true | _ => false
#guard (request (.category divisionOutline.system ⟨localGovernmentType.key⟩) institution event).any fun result =>
  match result with | .excluded => true | _ => false
#guard CnLaw.Organization.categoryStatusAt institution ([] : List (OrganizationCategoryRecord Nat))
  (fun _ _ => true) localGovernmentType 1 == .undetermined
example (org : ObjectId) (e : ObjectId) :
    ∀ result ∈ request (legacyClass4 localGovernmentType) org e,
      ¬ result.afterEvidence (fun _ => False) := by
  intro result h
  change some (.requires _) = some result at h
  cases h
  exact id
-- The territorial argument is a locus, not the organizational authority.
#guard regionalAutonomy.autonomyAtPlace.map (fun rel =>
  (rel.participants true, rel.participants false, rel.property)) ==
  [(.inl regionalAutonomy.place, .inr (.inl regionalAutonomy.autonomy), regionalAutonomy.implement),
   (.inl regionalAutonomy.place, .inr (.inr regionalAutonomy.organRole), regionalAutonomy.establish),
   (.inl regionalAutonomy.place, .inr (.inl regionalAutonomy.autonomyPower), regionalAutonomy.exercise)]

#guard assistanceGeometry4
#guard
  let tree := minorityDevelopment.syntax
  (tree.localPredicateFrame?).any fun main =>
    (main.clauseAt? .xcomp).any fun address =>
      (tree.predicateFrameAt? address).any fun goal =>
        goal.predicate == some minorityDevelopment.speedUp &&
        goal.subjectBinding?.isNone &&
        (goal.qualifiedObject?).any fun development =>
          development.head == minorityDevelopment.development &&
          development.qualifiers == [minorityDevelopment.economic,minorityDevelopment.cultural]

#guard
  let tree := minorityDevelopment.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``minorityDevelopment.beneficiaries then node.withDependency .obl else node
  tree.components.map (·.text) == changed.components.map (·.text) &&
    (changed.localPredicateFrame?).all (fun frame =>
      frame.membersAt? .obj != some [minorityDevelopment.beneficiaries])


#guard targetedNative .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.discrimination
  then .established else .negated) == some .established
#guard targetedNative .established (fun key =>
  if key == ethnicConductBans.protectedCommunity then .established
  else if key == ethnicConductBans.discrimination then .undetermined else .negated) == some .undetermined
#guard targetedNative .established (fun key =>
  if key == ethnicConductBans.protectedCommunity || key == ethnicConductBans.causing
  then .established else .negated) == some .negated
#guard divisionNative .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.divisionHead
  then .established else .negated) == some .established
#guard divisionNative .established (fun key object =>
  if key == ethnicConductBans.causing && object == ethnicConductBans.unityHead
  then .established else .negated) == some .negated
#guard divisionNative .established (fun key _ =>
  if key == ethnicConductBans.discrimination then .established else .negated) == some .negated

#guard culturalFreedoms.languageOwner == culturalFreedoms.holders && culturalFreedoms.customsOwner == culturalFreedoms.holders
#guard culturalFreedoms.languageFreedom != culturalFreedoms.customsFreedom
#guard culturalFreedoms.useLanguage != culturalFreedoms.developLanguage
#guard culturalFreedoms.retainCustoms != culturalFreedoms.reformCustoms

private def terms (entries : List CnLaw.Syntax.Terminology.Entry) :=
  (entries.filter (·.declaresTerm)).map (·.spelling)

#guard (terms ethnicEquality.termEntries.get).contains "民族"
#guard (terms (protectionAndRelations.termOccurrencesAt .enacted1982)).contains "少数民族"
-- Same spelling, different semantic roles. The actor defaults to the
-- state itself, without registering a new organization or an executing body.
#guard protectionAndRelations.stateActorTerm != GeneralPrinciple.stateNature.stateTerm &&
  protectionAndRelations.stateActorTerm != GeneralPrinciple.stateNature.prcTerm
#guard retained.all fun era =>
  let definitions := (protectionAndRelations.termOccurrencesAt era).filter
    (·.term == protectionAndRelations.stateActorTerm)
  match definitions with
  | [one] => one.declaresTerm && one.spelling == "国家" && one.organizationKey.isNone &&
    (editionFamily.reference? era).any fun ref =>
      minorityDevelopment.termEntries.get.any fun e =>
        !e.declaresTerm && e.term == one.term && e.spelling == one.spelling &&
        (e.fixedSources.getD []).any fun src => src.provision.edition == ref.key
  | _ => false
example : minorityDevelopment.state = GeneralPrinciple.stateNature.subject := rfl

-- The first occurrence qualifies the grounds, the second qualifies the areas.
#guard retained.all fun era =>
  (editionFamily.reference? era).any fun ref =>
    (minorityDevelopment.termEntries.get.filter fun e =>
      !e.declaresTerm && e.term == protectionAndRelations.minorityTerm &&
      e.spelling == "少数民族" && (e.fixedSources.getD []).any fun src =>
        src.provision.edition == ref.key && src.provision.paragraph == "2").map (·.firstToken) == [3, 11]

#guard (terms ethnicConductBans.termEntries.get).contains "民族团结"
#guard (terms ethnicConductBans.termEntries.get).contains "民族分裂"
#guard !(terms ethnicConductBans.termEntries.get).contains "分裂"
#guard ["区域自治", "自治机关", "自治权"].all (terms regionalAutonomy.termEntries.get).contains
#guard !(terms regionalAutonomy.termEntries.get).contains "自治"
#guard (terms autonomousAreasInState.termEntries.get).contains "民族自治地方"

-- Same subject category, but separate holders and their own objects.
private def freedomEndpoints (holder : CnLaw.Objects.ObjectId) :=
  (culturalFreedoms.freedomsFor
      (fun h category => if h == holder && category == culturalFreedoms.holders then .established else .undetermined) holder).map (·.map fun r =>
    (r.participants true, r.participants false, r.property))

#guard freedomEndpoints ⟨"test.groupA"⟩ == some [
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.languageScript),
    (culturalFreedoms.languageFreedom, [culturalFreedoms.useLanguage, culturalFreedoms.developLanguage])),
  (.inl ⟨"test.groupA"⟩, .inr (⟨"test.groupA"⟩, culturalFreedoms.customaryPractice),
    (culturalFreedoms.customsFreedom, [culturalFreedoms.retainCustoms, culturalFreedoms.reformCustoms]))]
#guard (freedomEndpoints ⟨"test.groupB"⟩).any (·.all fun (_, target, _) =>
  target.getRight?.any (·.1 == ⟨"test.groupB"⟩))
#guard (culturalFreedoms.freedomsFor (fun _ _ => .undetermined) ⟨"test.groupA"⟩).isNone
#guard (culturalFreedoms.freedomsFor (fun _ _ => .negated) ⟨"test.groupA"⟩).any List.isEmpty

-- Resolve membership for the holder, never for a facet of the protected object.
open culturalFreedoms in
example (membership : ObjectId → ObjectId → FactStatus) (holder : ObjectId) :
    [languageFacet, writingFacet, customFacet, practiceFacet].map
      (freedomForConstituent membership holder) =
    match membership holder holders with
    | .established =>
      let language := some [culturalFreedoms.useLanguage, culturalFreedoms.developLanguage]
      let customs := some [culturalFreedoms.retainCustoms, culturalFreedoms.reformCustoms]
      [language, language, customs, customs]
    | .negated => List.replicate 4 (some [])
    | .undetermined => List.replicate 4 none := by
  simp only [List.map_cons, List.map_nil, freedomForConstituent, freedomsFor]
  cases membership holder holders <;> rfl

#guard culturalFreedoms.freedomForConstituent (fun _ _ => .established)
  ⟨"test.groupC"⟩ ⟨"foreign-facet"⟩ == none

end CnLaw.ConstitutionArticle4Checks

open CnLaw.Syntax CnLaw.Organization in
#guard (ethnicConductBans.syntax.fieldOccurrence? ``ethnicConductBans.targetedRule).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `protectedCommunity [`discrimination, `oppression]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun group => states.all fun a => states.all fun b =>
      let expected := group.and (a.or b)
      plan.evaluate (group, a, b) == expected &&
        ethnicConductBans.targetedRule.activeStatus (.established, group, fun key =>
          if key == ethnicConductBans.discrimination then a
          else if key == ethnicConductBans.oppression then b else .undetermined) == expected
CNLAW-END-TESTS -/
