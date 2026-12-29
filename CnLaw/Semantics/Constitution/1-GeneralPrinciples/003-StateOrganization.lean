import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel



/-! ## 第3条：民主集中制、代表机关与中央地方的职权划分

四款分别说明国家机构的组织原则、人民代表大会对人民的关系、行政监察审判检察机关
与人民代表大会的关系，以及中央和地方国家机构职权划分的原则。第一款至第三款
不直接授予个案职权；第二款不区分直接选举与间接选举，第三款不把「人民代表大会」
改写成原文没有的「本级人民代表大会」。第三款自 2018 年起增加监察机关，其他列名
机关、其余三款及其余文字在 1982 年以来的六个登记版本中未变。

第三款只在并列主语内登记 2018 年增加的「监察机关」，其余成分沿用。
-/


formalized_article article3
  retained_from .enacted1982
  where
  | S democraticCentralism source 3 "1"  -- AI 层级原文：句子｜中华人民共和国的国家机构实行民主集中制的原则。
    | NOUN  -- AI 层级原文：名词短语｜中华人民共和国的国家机构
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜中华人民共和国的
        | PROPN "中华人民共和国" =>
            use_term stateNature.prcTerm as subject =>
              { explanation := "复用第一条的中华人民共和国组织标识；本款只说明国家机构的组织原则。"
                scopeFacets := [⟨"主体", "只标识同一国家，不认定成立日期、存续或具体职权。"⟩] }
        | PART "的"
      | NOUN "国家机构" export_term stateOrganTerm =>
          model organs : ObjectId :=
            ⟨"cn.constitution.art3.stateOrgans"⟩ =>
            { explanation := "「国家机构」是本款组织原则所及的机关类别；不是具体机关名册或个案授权。"
              scopeFacets := [⟨"类别范围", "具体机关身份、层级和职权另依有拘束力的法源及事实核对。"⟩] }
    | VERB model normEffect : SimpleNormEffect := ⟨.purpose⟩  -- AI 层级原文：动词短语｜实行民主集中制的原则
      | VERB "实行" =>
          model implementation : ObjectId :=
            ⟨"cn.constitution.art3.implementDemocraticCentralism"⟩ =>
              { explanation := "「实行」把国家机构与本款原则联系起来，不在此推出某个表决或任免程序。"
                scopeFacets := [⟨"规范性质", "原则性规范；具体实施制度仍须查其他条文及法律。"⟩] }
      | NOUN  -- AI 层级原文：名词短语｜民主集中制的原则
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜民主集中制的
          | NOUN "民主集中制" export_term democraticCentralismTerm =>
              model principle : ObjectId :=
                ⟨"cn.constitution.democraticCentralism"⟩ =>
                  { explanation := "「民主集中制」是本款实行的组织原则。"
                    scopeFacets := [⟨"含义范围", "不直接推出具体表决规则，也不把它读成仅集中或仅民主。"⟩] }
          | PART "的"
        | NOUN "原则" =>
            model principleHead := democraticCentralism.principle =>
              { explanation := "中心词「原则」承接民主集中制，不另设一项组织制度。" }
      , { description := "「实行」连接国家机构与民主集中制组织原则，不是个案授权。" }
    | PUNCT "。"

  | S representativeOrigin source 3 "2"
    -- AI 层级原文：句子｜全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。
      ({ conclusion := "全国及地方各级人民代表大会皆经民主选举产生，对人民负责，受人民监督。",
         scopeNote := "不由本款推断具体选举方式、追责程序或监督渠道。" })
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会和地方各级人民代表大会
      , { description := "全国人民代表大会和地方各级人民代表大会共同作主语，后面的三项谓语均由二者承担。" }
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm =>
          model npcOrgans := powerOrgans.npc =>
          { explanation := "「全国人民代表大会」复用第二条第二款的具名机关身份。"
            scopeFacets := [⟨"机关身份", "不复核某一届的组成或现实履职记录。"⟩] }
      | CCONJ "和"
      | NOUN .conj use_term powerOrgans.localCongressTerm  -- AI 层级原文：名词短语｜地方各级人民代表大会
        | NOUN .adjunction .nmod use_term powerOrgans.localLevelsTerm  -- AI 层级原文：名词短语·修饰｜地方各级
          | NOUN "地方" =>
              use_term powerOrgans.localLevelTerm as representativeLocalLevel =>
                { explanation := "复用第二条的地方层级。" }
          | NOUN  -- AI 层级原文：名词短语｜各级
            | DET "各" .det =>
                model representativeLevelQuantifier :=
                  powerOrgans.levelQuantifier =>
                    { explanation := "复用第二条的逐级量化；不列举具体层级。" }
            | NOUN "级" =>
                model representativeLevelScope := powerOrgans.level =>
                  { explanation := "「级」承接本短语的层级范围，不另设层级名单。" }
          , { description := "复用第二条的地方各级范围，不在本款枚举人大层级。" }
        | NOUN "人民代表大会" =>
            model representativeLocalCongress := powerOrgans.localCongress =>
              { explanation := "中心词实指由本短语所限定的机关类别，不是任一具名机关。" }
        , { description := "复用第二条已限定的地方各级人民代表大会类别，不另枚举层级。" }
    | VERB as frames model relationMode : NKind := .procedure  -- AI 层级原文：动词短语｜都由民主选举产生，对人民负责，受人民监督
      | ADV .adjunction .advmod
        | ADV "都" => model quantifier : ScopeQuantifier := .universal =>
            { explanation := "「都」把后面的产生、负责和监督关系一并覆盖到两类人民代表大会。"
              scopeFacets := [⟨"量化范围", "覆盖本款列出的两类机关，不把某一类的属性误读为另一类的属性。"⟩] }
        , { description := "量化共同作用于以下三项谓词。", adjunctDistribution := .distributive }
      | VERB  -- AI 层级原文：动词短语｜由民主选举产生
        | ADP .adjunction .obl
          | ADP "由", { explanation := "民主选举是产生的方式，不是负责或监督的对象。" }
          | NOUN "民主选举" .obl export_term democraticElectionTerm =>
              model election : ObjectId :=
                ⟨"cn.constitution.art3.democraticElection"⟩ =>
                  { explanation := "「民主选举」是本款产生人民代表大会的方式；本款不区分直接选举与间接选举。"
                    scopeFacets := [⟨"方式范围", "具体选民、候选人和选举程序另依选举法律及事实核对，不由本款直接证明。"⟩] }
        | VERB "产生" =>
            model elected : ObjectId := ⟨"cn.constitution.art3.formedByDemocraticElection"⟩ =>
              { explanation := "把人大作为产生的机关、民主选举作为产生方式。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜对人民负责
        | ADP .adjunction .obl
          | ADP "对", { explanation := "人民是负责所指向的对象。" }
          | NOUN "人民" .obl =>
              use_term popularSovereignty.peopleTerm as people =>
                { explanation := "「人民」复用第二条第一款的整体政治主体身份，不缩减为单个公民或机关。"
                  scopeFacets := [⟨"主体范围", "同一人民同时是负责的对象和之后监督关系的主体。"⟩] }
        | VERB "负责" =>
            model accountability : ObjectId :=
              ⟨"cn.constitution.art3.accountableToPeople"⟩ =>
                { explanation := "「负责」表示人民代表大会对人民的宪法责任关系，不是具体追责程序。"
                  scopeFacets := [⟨"关系范围", "责任关系的具体实现方式、法律后果和救济程序另核。"⟩] }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜受人民监督
        | AUX "受" .aux, { explanation := "人民是监督方，人大这一侧是受监督方。" }
        | NOUN "人民" .obl =>
            use_term popularSovereignty.peopleTerm as supervisingPeople =>
              { explanation := "这里的「人民」仍指前一谓语所及的人民，是本分句监督的主体。" }
        | VERB "监督" =>
            model supervision : ObjectId :=
              ⟨"cn.constitution.art3.supervisedByPeople"⟩ =>
                { explanation := "「受人民监督」表示人民代表大会处于人民监督之下的宪法关系。"
                  scopeFacets := [⟨"关系范围", "「监督」不等于具体罢免或诉讼程序；本款也未限定唯一监督渠道。"⟩] }
    | PUNCT "。"

  -- 分版原文由下列同一棵树产生；2018 年版只在主语内增加一个成员。
  | S stateOrganAccountability source 3 "3"
    -- AI 层级原文：句子｜国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。
      ({ conclusion := "列名机关均与人民代表大会具有本款的三项关系。",
         scopeNote := "不由这三项关系推断同级机关或个案任免、报告及监督程序。" })
    | NOUN .nsubj as listedOrgans  -- AI 层级原文：名词短语｜国家行政机关、审判机关、检察机关
      | NOUN "国家行政机关" =>
          model administration : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩) =>
            { explanation := "国家行政机关属于本款列明的机关类别；不在此认定个案中的行政权限。" }
      | PUNCT "、"
      | NOUN "监察机关" .conj retained_from .amended2018 =>
          model supervisionCommission : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.supervision_organ"⟩) =>
            { explanation := spelling ++ "自 2018 年在本款的并列主语中出现；不把这一关系倒推到旧版。" }
      | PUNCT "、" retained_from .amended2018
      | NOUN "审判机关" .conj =>
          model court : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩) =>
            { explanation := "审判机关是本款列名的机关类别，不等于某一个具名人民法院。" }
      | PUNCT "、"
      | NOUN "检察机关" .conj =>
          model procuratorate : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩) =>
            { explanation := "检察机关是本款列名的机关类别，不表示具体案件的管辖权。" }
    | VERB as relations model relationMode : NKind := .procedure  -- AI 层级原文：动词短语｜都由人民代表大会产生，对它负责，受它监督
      | ADV .adjunction .advmod
        | ADV "都" => model allOrgans : ScopeQuantifier := .universal => { explanation := "各类机关分别承担三项关系。" }
        , { description := "「都」共同限定本句三个并列谓词。", adjunctDistribution := .distributive }
      | VERB  -- AI 层级原文：动词短语｜由人民代表大会产生
        | ADP .adjunction .obl
          | ADP "由", { explanation := "由人民代表大会产生，不增读为本级人大。" }
          | NOUN "人民代表大会" .obl =>
              model congressCategory : ObjectId := ⟨"cn.constitution.art3.peopleCongress"⟩ =>
                { explanation := "三项关系共同指向人民代表大会；本款文字未加「本级」。" }
        | VERB "产生" =>
            model formation : ObjectId := ⟨"cn.constitution.art3.formedByCongress"⟩ =>
              { explanation := "表示列名机关由人民代表大会产生，不等同具体任免程序。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜对它负责
        | ADP .adjunction .obl
          | ADP "对", { explanation := "所负责的对象是同句回指的人大。" }
          | PRON "它" .obl =>
              model pronounResponsible := stateOrganAccountability.congressCategory =>
                { explanation := "这个「它」回指前面同句的人民代表大会，是负责的对象。" }
        | VERB "负责" =>
            model accountability : ObjectId := ⟨"cn.constitution.art3.accountableToCongress"⟩ =>
              { explanation := "表示列名机关对人民代表大会负责，具体追责程序不由本款单独决定。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜受它监督
        | AUX "受" .aux, { explanation := "所列机关受监督，人大是监督方。" }
        | PRON "它" .obl =>
            model pronounSupervised := stateOrganAccountability.congressCategory =>
              { explanation := "这个「它」仍回指同一个人民代表大会，是监督的主体。" }
        | VERB "监督" =>
            model supervision : ObjectId := ⟨"cn.constitution.art3.supervisedByCongress"⟩ =>
              { explanation := "表示列名机关受人民代表大会监督，不据此认定监督的具体方式。" }
    | PUNCT "。"

  | S centralLocalDivision source 3 "4"
    -- AI 层级原文：句子｜中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中央和地方的国家机构职权的划分
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜中央和地方的国家机构职权的
        | NOUN  -- AI 层级原文：名词短语｜中央和地方的国家机构职权
          | NOUN model centralLocalOrgans : ObjectId := ⟨"cn.constitution.art3.centralAndLocalStateOrgans"⟩  -- AI 层级原文：名词短语｜中央和地方的国家机构
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜中央和地方的
              | NOUN  -- AI 层级原文：名词短语｜中央和地方
                | NOUN "中央" =>
                    model centralTier : ObjectId := ⟨"cn.constitution.art3.centralTier"⟩ =>
                      { explanation := "中央是职权划分的一端，不是某个具名中央机关。" }
                | CCONJ "和"
                | NOUN "地方" .conj =>
                    use_term powerOrgans.localLevelTerm as localTier =>
                      { explanation := "复用第二条的地方层级；这里作为职权划分与中央相对的一端。" }
              | PART "的"
            | NOUN "国家机构" =>
                use_term democraticCentralism.stateOrganTerm as organsInDivision =>
                  { explanation := "沿用第一款的国家机构类别；上层分别限定中央与地方。" }
            , { description := "「中央和地方」共同限定「国家机构」，是职权划分所涉的两端，而非两个割裂的句子。" }
          | NOUN "职权" =>
              model competence : ObjectId := ⟨"cn.constitution.art3.institutionalCompetence"⟩ =>
                { explanation := "被划分的是这些机关的职权，不是机关身份或行政区域。" }
        | PART "的"
      | NOUN "划分" =>
          model division : ObjectId :=
            ⟨"cn.constitution.art3.divisionOfFunctionsAndPowers"⟩ =>
              { explanation := "「职权划分」是本款所规范的对象，不等于已经完成或认可某一具体权限配置。"
                scopeFacets := [⟨"对象范围", "本款只提出划分原则；具体职权须从有效法源及组织形式核对。"⟩] }
      , { description := "本句被规范的对象是中央和地方国家机构的职权划分。",
          syntaxRef := some `divisionTopic }
    | PUNCT "，"
    | VERB as allocationRule model normEffect : NKind := .purpose  -- AI 层级原文：动词短语｜遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则
      | VERB "遵循" =>
          model compliance : ObjectId := ⟨"cn.constitution.art3.governedByPrinciple"⟩ =>
            { explanation := "连接职权划分及其遵循的原则，不是具体职权的授予。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜在中央的统一领导下，充分发挥地方的主动性、积极性的原则
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜在中央的统一领导下，充分发挥地方的主动性、积极性的
          | VERB as leadershipScope  -- AI 层级原文：动词短语｜在中央的统一领导下，充分发挥地方的主动性、积极性
            | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在中央的统一领导下
              , { description := "默认直接限定「充分发挥」；不是独立的授权依据。"
                  syntaxCandidates := [{
                    key := some `divisionBackground
                    fromTargets := [`localExercisePhrase]
                    target := `divisionTopic
                    reason := "逗号容许读成划分的总体背景；语序与中国政府网英译更支持限定「充分发挥」。" }] }
              | ADP "在"
                , { explanation := "与「下」成对，引出后面行为所处的领导背景。" }
              | NOUN .obl as leadership  -- AI 层级原文：名词短语｜中央的统一领导
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中央的
                  | NOUN "中央" =>
                      model leadingTier := centralLocalDivision.centralTier =>
                        { explanation := "复用本句的中央一端，是领导关系的主体。" }
                  | PART "的"
                | NOUN "统一领导" =>
                    model centralLeadership : ObjectId :=
                      ⟨"cn.constitution.art3.centralUnifiedLeadership"⟩ =>
                        { explanation := "领导关系由同层的「中央的」限定；不等于对具体行为授权。" }
                , { description := "「中央的统一领导」是「在……下」所引出的领导体制限定。" }
              | ADP "下" .fixed
                , { explanation := "与「在」成对，闭合统摄「充分发挥」的领导背景。" }
            | PUNCT "，"
            | VERB  -- AI 层级原文：动词短语｜充分发挥地方的主动性、积极性
              | ADV "充分" .advmod =>
                  model extent : ObjectId := ⟨"cn.constitution.art3.fullExercise"⟩ =>
                    { explanation := "定性限定「发挥」的程度，不规定任何数值门槛。" }
              | VERB "发挥" =>
                  model localExercise : ObjectId :=
                    ⟨"cn.constitution.art3.givePlayToLocalInitiative"⟩ =>
                      { explanation := "发挥地方主动性、积极性，不在此设立具体权力。" }
              | NOUN .obj as localQualities  -- AI 层级原文：名词短语｜地方的主动性、积极性
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜地方的
                  | NOUN "地方" =>
                      model localActor := centralLocalDivision.localTier =>
                        { explanation := "复用本句的地方一端；主动性与积极性同属地方。" }
                  | PART "的" .case, { explanation := "本次归属修饰两项性质。" }
                  , { description := "地方的归属分别限定两项地方性质。", adjunctDistribution := .distributive }
                | NOUN  -- AI 层级原文：名词短语｜主动性、积极性
                  | NOUN "主动性" =>
                      model localInitiative : ObjectId :=
                        ⟨"cn.constitution.art3.localInitiative"⟩ =>
                          { explanation := "「主动性」是要求在中央统一领导下充分发挥的地方面向。"
                            scopeFacets := [⟨"关系范围", "主动性不是脱离中央统一领导或法律的自主权。"⟩] }
                  | PUNCT "、"
                  | NOUN "积极性" .conj =>
                      model localEnthusiasm : ObjectId :=
                        ⟨"cn.constitution.art3.localEnthusiasm"⟩ =>
                          { explanation := "「积极性」与「主动性」并列，是同一原则下并列要求充分发挥的另一个面向。"
                            scopeFacets := [⟨"关系范围", "不把两个并列词读成互相替代，也不当成具体职权清单。"⟩] }
                , { description := "地方的主动性和积极性共同作为发挥的对象。" }
              , { description := "「充分」限定「发挥」；这一活动也是外层领导状语的修饰对象。"
                  syntaxRef := some `localExercisePhrase }
            , { description := "在中央统一领导下发挥地方主动性、积极性。" }
          | PART "的"
        | NOUN "原则" =>
            model divisionPrinciple : ObjectId :=
              ⟨"cn.constitution.art3.centralLocalDivisionPrinciple"⟩ =>
                { explanation := "中心词「原则」承接整个前置修饰语。"
                  scopeFacets := [⟨"规范性质", "本款规定划分原则，不自行列举任何机关的权限。"⟩] }
      , { description := "职权划分遵循原文明示的一项复合原则。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
import CnLawNational.N.Constitution.S001

namespace CnLaw.ConstitutionArticle3Checks
open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.Tests.Adapters CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization
open CnLaw.Semantics.Constitution.Tests.Sources
open CnLawNormVerify CnLawNormVerify.ArticleAlignment

private def firstQuote3 := "中华人民共和国的国家机构实行民主集中制的原则。"
private def secondQuote3 := "全国人民代表大会和地方各级人民代表大会都由民主选举产生，对人民负责，受人民监督。"
private def oldQuote3 := "国家行政机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def newQuote3 := "国家行政机关、监察机关、审判机关、检察机关都由人民代表大会产生，对它负责，受它监督。"
private def lastQuote3 := "中央和地方的国家机构职权的划分，遵循在中央的统一领导下，充分发挥地方的主动性、积极性的原则。"
private def sites3 := (HistoricalCorpus.checkedSites inputs article3).getD []
#guard sites3.length == 24
#guard sites3.map (·.source.provision.paragraph) == (List.replicate 6 ["1","2","3","4"]).flatten
#guard History.supportedEditions.all fun e =>
  (HistoricalCorpus.checkedSitesAt inputs article3 e).any fun sites =>
    sites.map (·.source.quotation) == [firstQuote3,secondQuote3,if e == .amended2018 then newQuote3 else oldQuote3,lastQuote3]

private def siblings3 (g : Geometry.View) (a b : String) : Bool :=
  g.positions.any fun left => g.text left == a && left.parent.isSome &&
    g.positions.any fun right => g.text right == b && left.parent == right.parent
private def markerCount3 (g : Geometry.View) (phrase marker : String) (count : Nat) : Bool :=
  g.positions.any fun parent => parent.phrase && g.text parent == phrase &&
    (g.positions.filter fun leaf => !leaf.phrase && leaf.parent == some parent.id && g.text leaf == marker).length == count
private def coordination3 (index : Index Label Bindings) (g : Geometry.View) (parts : List String) (conjuncts : List Nat) : Bool :=
  index.nodes.toList.any fun node =>
    (node.children.mapM fun id => do
      let p ← g.positions[id]?
      return g.text p) == some parts &&
    (node.children.zipIdx).all fun (id,i) => (index.nodes[id]?).any fun child =>
      (child.row.grammar.dependency == some .conj) == conjuncts.contains i
#guard (HistoricalCorpus.checkedSites inputs article3 (fun site index => (Geometry.ofIndex index).any fun g =>
  match site.source.provision.paragraph with
  | "1" => siblings3 g "中华人民共和国的国家机构" "实行民主集中制的原则" &&
      siblings3 g "中华人民共和国的" "国家机构" && siblings3 g "民主集中制的" "原则"
  | "2" => siblings3 g "全国人民代表大会" "地方各级人民代表大会" &&
      siblings3 g "由民主选举产生" "对人民负责" && siblings3 g "由民主选举产生" "受人民监督" &&
      siblings3 g "对人民负责" "受人民监督" && !siblings3 g "对人民负责" "产生" &&
      siblings3 g "地方各级" "人民代表大会" && siblings3 g "各" "级" &&
      markerCount3 g "都由民主选举产生，对人民负责，受人民监督" "，" 2 &&
      coordination3 index g ["全国人民代表大会","和","地方各级人民代表大会"] [2] &&
      coordination3 index g ["都","由民主选举产生","，","对人民负责","，","受人民监督"] [3,5]
  | "3" => markerCount3 g "都由人民代表大会产生，对它负责，受它监督" "，" 2 &&
      coordination3 index g ["都","由人民代表大会产生","，","对它负责","，","受它监督"] [3,5] &&
      (if site.source.provision.edition == "2018-03-11" then
        coordination3 index g ["国家行政机关","、","监察机关","、","审判机关","、","检察机关"] [2,4,6]
        else coordination3 index g ["国家行政机关","、","审判机关","、","检察机关"] [2,4])
  | "4" => markerCount3 g "在中央的统一领导下" "在" 1 && markerCount3 g "在中央的统一领导下" "下" 1 &&
      markerCount3 g "主动性、积极性" "、" 1 &&
      siblings3 g "在中央的统一领导下" "充分发挥地方的主动性、积极性" &&
      !siblings3 g "在中央的统一领导下" "原则" &&
      siblings3 g "在中央的统一领导下，充分发挥地方的主动性、积极性的" "原则" &&
      siblings3 g "地方的" "主动性、积极性" && !siblings3 g "地方的主动性、积极性" "在中央的统一领导下" &&
      siblings3 g "中央和地方的" "国家机构" &&
      coordination3 index g ["中央","和","地方"] [2] && coordination3 index g ["主动性","、","积极性"] [2]
  | _ => false)).isSome

private def checkProcedure3 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article3.key `stateOrganAccountability) e).toOption
  let root := (← (query s `stateOrganAccountability).toOption).cursor
  let _ ← procedure false .syntax root .procedure
  let [subject,predicate,_] ← root.children | none
  let group ← subject.coordination
  let [marker,_,_,_,_,_] ← predicate.children | none
  let [all] ← marker.children | none
  let commission := (query s `stateOrganAccountability.supervisionCommission).toOption
  let congress := (← (query s `stateOrganAccountability.congressCategory).toOption).cursor
  let a := (← (query s `stateOrganAccountability.pronounResponsible).toOption).cursor
  let b := (← (query s `stateOrganAccountability.pronounSupervised).toOption).cursor
  guard (a.id != b.id && a.id != congress.id && b.id != congress.id &&
    a.identity == congress.identity && b.identity == congress.identity &&
    a.node.row.grammar.references.any (fun link => match link with | .alias _ target _ => target == `stateOrganAccountability.congressCategory | _ => false) &&
    b.node.row.grammar.references.any (fun link => match link with | .alias _ target _ => target == `stateOrganAccountability.congressCategory | _ => false))
  let s' ← (db.atEdition (article3.key `representativeOrigin) e).toOption
  let root' := (← (query s' `representativeOrigin).toOption).cursor
  let _ ← procedure true .syntax root' .procedure
  return all.spelling == "都" && group.members.length == (if e == .amended2018 then 4 else 3) &&
    commission.isSome == (e == .amended2018)).getD false
#guard History.supportedEditions.all checkProcedure3

private def sameEditionPrint3 (requested supplied : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article3.key `stateOrganAccountability) requested).toOption
  let t ← (db.atEdition (article3.key `stateOrganAccountability) supplied).toOption
  return validate s s.record.site t.record.tree.rows == ((requested == .amended2018) == (supplied == .amended2018))).getD false
#guard History.supportedEditions.all fun e => History.supportedEditions.all (sameEditionPrint3 e)
#guard ((History.registryFor inputs).toOption.map fun db => (db.atEdition (article3.key `stateOrganAccountability) .amended1980).toOption.isNone).getD false

private def termExports3 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  for (key,words) in [(`democraticCentralism,["国家机构","民主集中制"]),(`representativeOrigin,["民主选举"]),(`centralLocalDivision,[])] do
    let s ← (db.atEdition (article3.key key) e).toOption
    let g ← Geometry.ofIndex s.record.tree.index
    let terms := s.record.tree.index.nodes.toList.zipIdx.filterMap fun (node,i) =>
      if node.row.exports.isEmpty then none else (g.positions[i]?).map g.text
    guard (terms == words)
  return true).getD false
#guard History.supportedEditions.all termExports3

private def snapshot3 : Snapshot := {law := "cn_01_001", edition := "2018-03-11", items := CnLawNational.N.Constitution.S001.items}
private def bindings3 := [centralism,representatives,accountability,division]
#guard reviewedVerdicts article3 bindings3 snapshot3 == List.replicate 4 .agrees
#guard reviewedVerdicts article3 [] snapshot3 == List.replicate 4 .unavailable
#guard reviewedVerdicts article3 (bindings3 ++ bindings3) snapshot3 == List.replicate 4 .unavailable
#guard reviewedVerdicts article3 bindings3 {snapshot3 with edition := "2004-03-14"} == List.replicate 4 .unavailable
#guard bindings3.all fun b => (CheckedSentence.regressions b snapshot3).all id &&
  !(CheckedSentence.checkedEvidence b snapshot3).isEmpty
#guard ["1","2","3","4"].all fun paragraph => (List.range 3).all fun edit =>
  let base := {snapshot3 with items := snapshot3.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 3 && item.loc.path == paragraph then
        {item with rules := match edit with
         | 0 => item.rules.map fun r => {r with exc := ["unsupported"]}
         | 1 => []
         | _ => item.rules ++ item.rules}
      else item}
  bindings3.all fun b => (!(CheckedSentence.checkedEvidence b base).isEmpty) == (b.source.provision.paragraph != paragraph)

private def changedProcedure3 (e : Edition) (representative : Bool) (mutation : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let owner := if representative then `representativeOrigin else `stateOrganAccountability
  let s ← (db.atEdition (article3.key owner) e).toOption
  let root := (← (query s owner).toOption).cursor
  let _ ← procedure representative .syntax root .procedure
  let [subject,predicate,_] ← root.children | none
  let actors ← subject.coordination
  let first ← actors.members.head?
  let last ← actors.members.getLast?
  let [marker,formation,_,responsible,_,supervised] ← predicate.children | none
  let [authority,_] ← responsible.children | none
  let [_ ,endpoint] ← authority.children | none
  let lastBinding ← (if representative then last.children.bind List.getLast? >>= Cursor.binding else last.binding)
  let newest ← (db.atEdition (article3.key `stateOrganAccountability) .amended2018).toOption
  let commission := (← (query newest `stateOrganAccountability.supervisionCommission).toOption).cursor
  let [currentCourtName,currentCommissionName] := [`stateOrganAccountability.court,`stateOrganAccountability.supervisionCommission] | none
  let court := (query s currentCourtName).toOption.map (·.cursor)
  let localCommission := (query s currentCommissionName).toOption.map (·.cursor)
  let rows := s.record.tree.rows
  let changed := rows.zipIdx.map fun (row,i) =>
    if mutation == 0 && i == marker.id then { row with grammar.dependency := some .obj }
    else if mutation == 1 && i == predicate.id then
      {row with shape := match row.shape with | .branch arity => .branch (arity - 1) | other => other}
    else if mutation == 1 && i == formation.id then
      {row with shape := match row.shape with | .branch arity => .branch (arity + 1) | other => other}
    else if mutation == 2 && i == endpoint.id then
      { row with value := some [⟨none, some ⟨"example.wrong"⟩, none, none⟩], grammar.references := row.grammar.references.filter (fun r => match r with | .alias .. | .exported _ => false | _ => true) }
    else if mutation == 3 && i == supervised.id then {row with grammar.dependency := some .obj}
    else if mutation == 4 && i == first.id then {row with value := some [lastBinding], grammar.references := row.grammar.references.filter (fun r => match r with | .alias .. | .exported _ => false | _ => true) }
    else if mutation == 5 && court.any (fun c => c.id == i) then {row with value := commission.node.row.value}
    else if mutation == 6 && localCommission.any (fun c => c.id == i) then {row with grammar.dependency := some .obj}
    else if mutation == 7 && localCommission.any (fun c => c.id == i) then {row with value := none}
    else if mutation == 8 && i == subject.id then {row with grammar.dependency := some .obj}
    else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
  let modified : Registry Edition := { db with record := alternate }
  let selected ← (modified.atEdition s.record.site.identity e).toOption
  let changedRoot := (← (query selected owner).toOption).cursor
  return (procedure representative .syntax changedRoot .procedure).isNone &&
    (procedure representative .extraction changedRoot .procedure).isNone
  ).getD false
#guard History.supportedEditions.all fun e => [0,1,2,3,4,8].all (changedProcedure3 e true) &&
  [0,1,2,3,4,5,8].all (changedProcedure3 e false)
#guard [6,7].all (changedProcedure3 .amended2018 false)

-- The two extraction conventions differ from the literal constituent split,
-- while the same source and typed relations are independently validated.
private def literalNorm3 : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  for (owner,representative,expected) in [(`representativeOrigin,true,Result.differs),(`stateOrganAccountability,false,.agrees)] do
    let s ← (db.atEdition (article3.key owner) .amended2018).toOption
    let root := (← (query s owner).toOption).cursor
    let literal ← procedure representative .syntax root .procedure
    let projected ← procedure representative .extraction root .procedure
    guard (compareRecord snapshot3 s.record.site.source literal == expected &&
      compareRecord snapshot3 s.record.site.source projected == .agrees)
  let s ← (db.atEdition (article3.key `centralLocalDivision) .amended2018).toOption
  let root := (← (query s `centralLocalDivision).toOption).cursor
  let literal ← allocation .syntax root .purpose
  let projected ← allocation .extraction root .purpose
  return compareRecord snapshot3 s.record.site.source literal == .differs &&
    compareRecord snapshot3 s.record.site.source projected == .agrees).getD false
#guard literalNorm3
private def change3 (edit : Norm → Norm) : Snapshot :=
  {snapshot3 with items := snapshot3.items.map fun item =>
    if item.loc.sec.articleId == .ordinary 3 then {item with rules := item.rules.map edit} else item}
#guard [change3 (fun r => {r with who := r.what}),change3 (fun r => {r with what := r.who}),
  change3 (fun r => {r with cond := ["unsupported"]}),change3 (fun r => {r with kind := .power})].all fun wrong =>
  reviewedVerdicts article3 bindings3 wrong == List.replicate 4 .differs
#guard reviewedVerdicts article3 bindings3 {snapshot3 with items := []} == List.replicate 4 .unavailable
#guard bindings3.all fun b =>
  align (change3 fun r => {r with quote := r.quote ++ " "}) b.source == .missingExactQuote &&
  (match align {snapshot3 with edition := "1999-03-15"} b.source with
   | .positionUnavailable .unavailableEdition => true | _ => false)
private def addedNorm3 : Snapshot :=
  { snapshot3 with items := snapshot3.items.map fun item =>
      if item.loc.sec.articleId == .ordinary 3 then
        { item with rules := item.rules.flatMap fun r => [r, { r with kind := .other }] }
      else item }
#guard reviewedVerdicts article3 bindings3 addedNorm3 == List.replicate 4 .unavailable
#guard bindings3.all fun b => match align addedNorm3 b.source with
  | .aligned [_,other] => other.kind == .other | _ => false

private def authenticLinks3 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article3.key `democraticCentralism) e).toOption
  let c := (← (query s `democraticCentralism.subject).toOption).cursor
  let [r] := c.node.row.grammar.references.filterMap (fun link => match link with | .exported name => some name | _ => none) | none
  let cite ← (c.resolve r).toOption
  guard (cite.targetKey == article1.key `stateNature && cite.target.edition == e &&
    cite.origin.spelling == "中华人民共和国" && cite.origin.identity == some ⟨"cn-prc"⟩)
  let s' ← (db.atEdition (article3.key `representativeOrigin) e).toOption
  let localLevel :=  (← (query s' `representativeOrigin.representativeLocalLevel).toOption).cursor
  let [t]  := localLevel.node.row.grammar.references.filterMap (fun link => match link with | .exported name => some name | _ => none) | none
  let level ← (localLevel.resolve t).toOption
  guard (level.targetKey == article2.key `powerOrgans && level.target.edition == e &&
    level.origin.spelling == "地方" && level.origin.identity == some ⟨"cn.constitution.localLevel"⟩)
  let firstPeople := (← (query s' `representativeOrigin.people).toOption).cursor
  let secondPeople := (← (query s' `representativeOrigin.supervisingPeople).toOption).cursor
  for who in [firstPeople,secondPeople] do
    let [t] := who.node.row.grammar.references.filterMap (fun link => match link with | .exported name => some name | _ => none) | none
    let people ← (who.resolve t).toOption
    guard (people.targetKey == article2.key `popularSovereignty && people.target.edition == e && people.origin.spelling == "人民" &&
      people.origin.identity == some ⟨"cn.constitution.people"⟩)
  let s'' ← (db.atEdition (article3.key `centralLocalDivision) e).toOption
  let root := (← (query s'' `centralLocalDivision).toOption).cursor
  let [topic,_,predicate,_] ← root.children | none
  let [_,principle] ← predicate.children | none
  let [restriction,_] ← principle.children | none
  let [scope,_] ← restriction.children | none
  let [ground,_,exercise] ← scope.children | none
  let [candidate] := ground.node.row.grammar.details.syntaxCandidates | none
  guard (candidate.key == some `divisionBackground && candidate.fromTargets == [`localExercisePhrase] &&
    candidate.target == `divisionTopic && !candidate.reason.isEmpty &&
    exercise.node.row.grammar.details.syntaxRef == some `localExercisePhrase && topic.node.row.grammar.details.syntaxRef == some `divisionTopic)
  return true).getD false
#guard History.supportedEditions.all authenticLinks3

open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization

private def allocationContract3 (e : Edition) (mutation : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article3.key `centralLocalDivision) e).toOption
  let root := (← (query s `centralLocalDivision).toOption).cursor
  let _ ← allocation .syntax root .purpose
  let _ ← allocation .extraction root .purpose
  let [topic,_,predicate,_] ← root.children | none
  let [govern,principle] ← predicate.children | none
  let [restriction,_] ← principle.children | none
  let [scope,_] ← restriction.children | none
  let [ground,_,exercise] ← scope.children | none
  let [_,leadership,_] ← ground.children | none
  let [leadModifier,_] ← leadership.children | none
  let [_,act,qualities] ← exercise.children | none
  let group ← qualities.projectedGroup
  let [first,last] := group.members | none
  let [localModifier] ← group.modifiersFor first | none
  let rows := s.record.tree.rows
  let changed := rows.zipIdx.map fun (row,i) =>
    if (mutation == 0 && i == govern.id) || (mutation == 3 && i == act.id) ||
       (mutation == 6 && i == last.id) then
      { row with value := row.value.map (List.map fun b => { b with identity := none }) }
    else if mutation == 1 && i == topic.id then { row with grammar.dependency := some .obj }
    else if mutation == 2 && i == principle.id then { row with grammar.dependency := some .nsubj }
    else if mutation == 4 && i == ground.id then { row with grammar.dependency := some .advmod }
    else if mutation == 5 && (i == first.id || i == last.id) then
      { row with value := row.value.map (List.map fun b => { b with identity :=
          if i == first.id then last.identity else first.identity }) }
    else if mutation == 7 && i == leadModifier.id then { row with grammar.dependency := some .amod }
    else if mutation == 8 && i == qualities.id then { row with grammar.dependency := some .iobj }
    else if mutation == 9 && i == localModifier.id then { row with grammar.dependency := some .amod }
    else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
  let modified : Registry Edition := { db with record := alternate }
  let selected ← (modified.atEdition s.record.site.identity e).toOption
  let changedRoot := (← (query selected `centralLocalDivision).toOption).cursor
  return (allocation .syntax changedRoot .purpose).isNone && (allocation .extraction changedRoot .purpose).isNone
  ).getD false
#guard History.supportedEditions.all fun e => (List.range 10).all (allocationContract3 e)

end CnLaw.ConstitutionArticle3Checks
CNLAW-END-TESTS -/
