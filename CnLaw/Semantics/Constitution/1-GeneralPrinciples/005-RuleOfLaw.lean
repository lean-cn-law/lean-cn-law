import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：法治、宪法遵守与责任

1999 年新增首款，旧四款只顺移。宪法约束的对象、违反后的追究，以及个案职权、
程序和处分分别判断；不从原则、禁止或追究要求直接推出处罚权限。
-/
namespace CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article5
  retained_from .enacted1982
  where
  | S ruleOfLawState source 5 "1" retained_from .amended1999
    -- AI 层级原文：句子｜中华人民共和国实行依法治国，建设社会主义法治国家。
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as state =>
        { explanation := "复用第一条的同一国家；两项谓语均归属于该主体。" }
    | VERB as stateTasks model principle : NKind := .purpose  -- AI 层级原文：动词短语｜实行依法治国，建设社会主义法治国家
      | VERB  -- AI 层级原文：动词短语｜实行依法治国
        | VERB "实行" =>
            model implementation : ObjectId := ⟨"cn.constitution.art5.implementRuleOfLaw"⟩ =>
              { explanation := "把国家与依法治国的治理原则相连，不授予特定机关一项新职权。" }
        | VERB .xcomp export_term lawBasedGovernanceTerm as governing  -- AI 层级原文：动词短语｜依法治国
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依法
            | ADP "依", { explanation := "把法作为治国的依据，不修饰后面的建设目标。" }
            | NOUN "法" .obl =>
                model basis : ObjectId := ⟨"cn.constitution.art5.governanceLegalBasis"⟩ =>
                  { explanation := "「依法」限定治国；本款未列举具体法律、机关权限或实施程序。" }
          | VERB  -- AI 层级原文：动词短语｜治国
            | VERB "治" =>
                model governs : ObjectId := ⟨"cn.constitution.art5.governUnderLaw"⟩ =>
                  { explanation := "治理对象为本句国家；治理方式由「依法」另行限定。" }
            | NOUN "国" .obj =>
                model governedState := ruleOfLawState.state =>
                  { explanation := "治国的对象与句首同属本款所指的国家，非其他国家。" }
          , { description := "「依法」修饰治国；整个「依法治国」是国家实行的治理原则。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜建设社会主义法治国家
        | VERB "建设" =>
            model building : ObjectId := ⟨"cn.constitution.art5.buildRuleOfLawState"⟩ =>
              { explanation := "建设的对象是后接的国家形态；不把目标当作某一时点已经达成。" }
        | NOUN .obj export_term socialistRuleOfLawStateTerm as target  -- AI 层级原文：名词短语｜社会主义法治国家
          | NOUN "社会主义" .compound =>
              use_term stateNature.socialismTerm as socialist =>
                { explanation := "复用第一条的社会主义术语；不额外推定法治目标已实现。" }
          | NOUN  -- AI 层级原文：名词短语｜法治国家
            | NOUN "法治" .compound =>
                model aimKind : ObjectId := ⟨"cn.constitution.art5.ruleOfLawStateKind"⟩ =>
                  { explanation := "限定建设目标的法治性质，不等同于目标已经实现。" }
            | NOUN "国家" =>
                model stateAim : ObjectId := ⟨"cn.constitution.art5.socialistRuleOfLawState"⟩ =>
                  { explanation := "国家形态是建设目标，不是现成登记的另一国家。" }
          , { description := "整个短语是建设目标，不是另登记一个现实国家。" }
      , { description := "两个谓语共享同一国家主体，但分别指向治理原则与建设目标。" }
    | PUNCT "。"

  | S legalUnity source 5 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜国家维护社会主义法制的统一和尊严。
      source 5 "2" retained_from .amended1999
      ({ conclusion := "国家维护同一社会主义法制的统一和尊严。",
         scopeNote := "义务分别涉及统一和尊严，不直接授予具体处置程序。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家是维护义务的主体；本句未授予具体机关处置职权。" }
    | VERB as maintenance  -- AI 层级原文：维护社会主义法制的统一和尊严
      | VERB "维护" =>
          model modality : NKind := .duty =>
            { explanation := "本句要求维护，不把这项义务缩成单一程序或处罚。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜社会主义法制的统一和尊严
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义法制的
          | NOUN export_term socialistLegalSystemTerm as systemCharacter  -- AI 层级原文：名词短语｜社会主义法制
            | NOUN "社会主义" .compound =>
                use_term stateNature.socialismTerm as socialist =>
                  { explanation := "复用社会主义术语；这里修饰法制而非国家目标。" }
            | NOUN "法制" =>
                model institutionalSystem : ObjectId := ⟨"cn.constitution.art5.socialistLegalSystem"⟩ =>
                  { explanation := "被维护的是制度；它的统一和尊严分别作为关系对象。" }
            , { description := "统一和尊严都是社会主义法制的性质；不与「社会主义法治国家」混同。" }
          | PART "的", { explanation := "将两项性质分别归于同一社会主义法制。" }
          , { description := "同一法制的归属分别适用每项性质。", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜统一和尊严
          | NOUN "统一" =>
              model unity : ObjectId := ⟨"cn.constitution.art5.legalSystemUnity"⟩ =>
                { explanation := "义务涵盖法制统一；本句不直接给出裁决规范冲突的程序。" }
          | CCONJ "和", { explanation := "统一和尊严都受维护。" }
          | NOUN "尊严" .conj =>
              model dignity : ObjectId := ⟨"cn.constitution.art5.legalSystemDignity"⟩ =>
                { explanation := "法制尊严与统一是两个并列的维护对象。" }
    | PUNCT "。"

  | S constitutionalSupremacy source 5 "2" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜一切法律、行政法规和地方性法规都不得同宪法相抵触。
      source 5 "3" retained_from .amended1999
    | NOUN .nsubj  -- AI 层级原文：名词短语｜一切法律、行政法规和地方性法规
      | DET "一切" .det =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "与后面的「都」相应，三种规范都逐一受约束。" }
      | NOUN .any as instruments condition  -- AI 层级原文：名词短语｜法律、行政法规和地方性法规
        | NOUN "法律" export_term nationalLawTerm =>
            model nationalLaw : ObjectId := ⟨"cn.constitution.art5.nationalLaw"⟩ =>
              { explanation := "这里与行政法规、地方性法规并列，区别于条文中较宽泛的「法律」用法。" }
        | PUNCT "、"
        | NOUN .conj condition administrativeRegulation export_term administrativeRegulationTerm  -- AI 层级原文：名词短语｜行政法规
          | NOUN "行政" .compound =>
              model administrativeScope : ObjectId := ⟨"cn.constitution.art5.administrativeScope"⟩ =>
                { explanation := "行政性质限定这里的法规类别；不是对所有行政文件的判断。" }
          | NOUN "法规" =>
              model administrativeRegulation : ObjectId := ⟨"cn.constitution.art5.administrativeRegulation"⟩ =>
                { explanation := "中心词采用本短语限定的法规类别，不把两类法规混用。" }
          , { description := "本款列出的一类规范，不自动纳入部门规章。" }
        | CCONJ "和", { explanation := "列明行政法规和地方性法规两类，均受不得抵触的约束。" }
        | NOUN .conj condition localRegulation export_term localRegulationTerm  -- AI 层级原文：名词短语｜地方性法规
          | ADJ "地方性" .amod =>
              model localScope : ObjectId := ⟨"cn.constitution.art5.localScope"⟩ =>
                { explanation := "地方性限定这里的法规类别；不据此推定每一时点的制发机关。" }
          | NOUN "法规" =>
              model localRegulation : ObjectId := ⟨"cn.constitution.art5.localRegulation"⟩ =>
                { explanation := "中心词采用本短语限定的法规类别，不把两类法规混用。" }
          , { description := "这里只列规范类别，不向早期版本回填现行制发主体。" }
    | VERB condition conflict  -- AI 层级原文：动词短语｜都不得同宪法相抵触
      | ADV "都" .advmod =>
          model each : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "分别覆盖原句列出的每一类规范，不要求三类同时成立。" }
      | AUX "不得" .aux =>
          model modality : NKind := .prohibition =>
            { explanation := "三类规范都不得抵触宪法；本句不直接裁判撤销或无效的程序和后果。" }
      | VERB  -- AI 层级原文：动词短语｜同宪法相抵触
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同宪法
          | ADP "同", { explanation := "引出抵触的比较基准，指向宪法。" }
          | NOUN "宪法" .obl export_term constitutionTerm =>
              model constitution : ObjectId := ⟨"cn.constitution.art5.constitution"⟩ =>
                { explanation := "抵触关系的比较基准；适用的具体版本仍以法源核对为准。" }
        | ADV "相" .advmod, { explanation := "依指定基准核对抵触关系，不倒推宪法违反下位法。" }
        | VERB "抵触" =>
            model conflict : ObjectId := ⟨"cn.constitution.art5.constitutionalConflict"⟩ =>
              { explanation := "是否抵触是需要独立证据的关系，不从规范类型本身推导。" }
      , { description := "同一候选规范的类型、适用范围与抵触事实都须先核对。" }
    | PUNCT "。"

  | S complianceDuty source 5 "3" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜一切国家机关和武装力量、各政党和各社会团体、各企业事业组织都必须遵守宪法和法律。
      source 5 "4" retained_from .amended1999
    | NOUN .nsubj  -- AI 层级原文：名词短语｜一切国家机关和武装力量、各政党和各社会团体、各企业事业组织
      | NOUN  -- AI 层级原文：名词短语｜一切国家机关和武装力量
        | DET "一切" =>
            model publicScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "覆盖并列的国家机关和武装力量。" }
        | NOUN export_term stateAuthorityTerm  -- AI 层级原文：名词短语｜国家机关
          | NOUN "国家" .compound =>
              model organState := stateNature.subject =>
                { explanation := "限定所说国家机关所属国家，不从国家身份倒推出机关。" }
          | NOUN "机关" =>
              model stateOrgans : ObjectId := ⟨"cn.constitution.art5.stateOrgans"⟩ =>
                { explanation := "中心词指该类机关；是否属于这类仍须核证。" }
          , { description := "「国家机关」是列举中的一类主体，不等同于某一具名机关。" }
        | CCONJ "和",
                { explanation := "国家机关、武装力量共享一切的范围。" }
        | NOUN "武装力量" .conj export_term armedForcesTerm =>
            model armedForces : ObjectId := ⟨"cn.constitution.art5.armedForces"⟩ =>
              { explanation := "与国家机关并列，服从遵守义务的联系不等于机构身份相同。" }
      | PUNCT "、"
      | NOUN .conj as civilBodies  -- AI 层级原文：名词短语｜各政党和各社会团体
        | NOUN  -- AI 层级原文：名词短语｜各政党
          | DET "各" =>
              model partyScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "逐一约束各政党。" }
          | NOUN "政党" =>
              model parties : ObjectId := ⟨"cn.constitution.art5.politicalParties"⟩ =>
                { explanation := "政党类别，不缩成具体单一政党。" }
        | CCONJ "和", { explanation := "政党和社会团体保留各自的量词。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜各社会团体
          | DET "各" =>
              model associationScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "逐一约束各社会团体。" }
          | NOUN "社会团体" export_term socialAssociationsTerm =>
              model associations : ObjectId := ⟨"cn.constitution.art5.socialAssociations"⟩ =>
                { explanation := "另一并列主体，本句未给出登记识别标准。" }
      | PUNCT "、"
      | NOUN .conj  -- AI 层级原文：名词短语｜各企业事业组织
        | DET "各" =>
            model unitScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "企业组织、事业组织共享这个范围。" }
        | NOUN  -- AI 层级原文：名词短语｜企业事业组织
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜企业事业
            | NOUN "企业" =>
                model enterpriseKind : ObjectId := ⟨"cn.constitution.art5.enterpriseOrganization"⟩ =>
                  { explanation := "企业分支修饰组织，不加国有条件。" }
            | NOUN "事业" .conj =>
                model institutionKind : ObjectId := ⟨"cn.constitution.art5.institutionOrganization"⟩ =>
                  { explanation := "事业分支同样修饰组织，不要求同时是企业。" }
          | NOUN "组织" =>
              model units : ObjectId := ⟨"cn.constitution.art5.enterpriseAndInstitutionOrganizations"⟩ =>
                { explanation := "是企业与事业共用的中心词，不把所有组织都纳入。" }
          , { description := "「企业事业」共享「组织」，保留原文分组；不推断分类已经穷尽。" }
    | VERB  -- AI 层级原文：动词短语｜都必须遵守宪法和法律
      | ADV "都" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖列明主体，不要求同一主体同时属于所有类别。" }
      | AUX "必须" =>
          model modality : NKind := .duty =>
            { explanation := "规定规范遵守义务，不授予个案职权。" }
      | VERB "遵守" =>
          model compliance : ObjectId := ⟨"cn.constitution.art5.complyWithLaw"⟩ =>
            { explanation := "对象为后接的宪法和法律。" }
      | NOUN .obj as sources  -- AI 层级原文：名词短语｜宪法和法律
        | NOUN "宪法" =>
            use_term constitutionalSupremacy.constitutionTerm as constitution =>
              { explanation := "复用前句的宪法术语；这里是遵守义务的对象之一。" }
        | CCONJ "和", { explanation := "每类主体分别遵守宪法和法律。" }
        | NOUN "法律" .conj =>
            model laws : ObjectId := ⟨"cn.constitution.art5.complianceLaws"⟩ =>
              { explanation := "此处作为遵守义务的对象，不按前款并列中的类型解释自动缩限。" }
      , { description := "所列主体类别满足其一即可；遵守对象包括宪法和法律，不把法律缩成前款的规范类型。" }
    | PUNCT "。"

  | S accountability source 5 "3" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜一切违反宪法和法律的行为，必须予以追究。
      source 5 "4" retained_from .amended1999
    | NOUN  -- AI 层级原文：名词短语｜一切违反宪法和法律的行为
      | DET "一切" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖符合条件的行为，不仅限于前句列举的主体。" }
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜违反宪法和法律的
        | VERB "违反" =>
            model violation : ObjectId := ⟨"cn.constitution.art5.violatesApplicableLaw"⟩ =>
              { explanation := "是否违反需对同一行为和适用的具体法源另行核查。" }
        | NOUN .any  -- AI 层级原文：名词短语｜宪法和法律
          | NOUN "宪法" =>
              use_term constitutionalSupremacy.constitutionTerm as constitution =>
                { explanation := "违反所涉法源之一。" }
          | CCONJ "和" as violationSources,
                  { explanation := "并列两项守法依据，任一违反事实须落在同一行为上。" }
          | NOUN "法律" .conj =>
              model laws := complianceDuty.laws =>
                { explanation := "与宪法并列，针对各自适用规范核查违规事实，不要求同一行为同时违反两者。" }
        | PART "的",
                { explanation := "把违反事实限定到待判断的行为，其他行为的证据不代入。" }
      | NOUN "行为" =>
          model matchesConduct : SourceOperation := .sameObject =>
            { explanation := "触发义务的违规证据必须属于本次判断的同一行为，不能用别的行为代替。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜必须予以追究
      | AUX "必须" =>
          model modality : NKind := .duty =>
            { explanation := "规定追究要求，不推定个案责任已经成立。" }
      | VERB  -- AI 层级原文：动词短语｜予以追究
        | VERB "予以",
                { explanation := "把已证违规触发的要求落实到「追究」这个动作，不推定已经追究。" }
        | VERB "追究" =>
            model pursuit : ObjectId := ⟨"cn.constitution.art5.pursueAccountability"⟩ =>
              { explanation := "追究是规范所要求的动作，责任性质、程序和执行主体须另核。" }
        , { description := "确立追究要求；本句不指定何种责任、处罚、程序或执行机关。" }
      , { description := "在法源适用且同一行为的违规事实确立时触发追究义务。" }
    | PUNCT "。"

  | S noPrivilege source 5 "4" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜任何组织或者个人都不得有超越宪法和法律的特权。
      source 5 "5" retained_from .amended1999
    | NOUN .nsubj  -- AI 层级原文：名词短语｜任何组织或者个人
      | DET "任何" =>
          model subjects : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "组织和个人均不预先排除，具体主体类型另核。" }
      | NOUN .any  -- AI 层级原文：名词短语｜组织或者个人
        | NOUN "组织" =>
            use_term prohibitUndermine.organizationTerm =>
              model organization : ObjectId := ⟨"cn.constitution.art5.organizations"⟩ =>
                { explanation := "复用主体类别的术语标识，不从第一条自动采用某个限缩解释。" }
        | CCONJ "或者", { explanation := "组织或个人任一类别成立即可。" }
        | NOUN "个人" .conj =>
            use_term prohibitUndermine.personTerm =>
              model person : ObjectId := ⟨"cn.constitution.art5.persons"⟩ =>
                { explanation := "主体可属于个人分支，不要求同时是组织。" }
    | VERB condition privilege  -- AI 层级原文：动词短语｜都不得有超越宪法和法律的特权
      | ADV "都" =>
          model each : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "把禁令分别加在两类主体上，不要求主体既是人又是组织。" }
      | AUX "不得" =>
          model modality : NKind := .prohibition =>
            { explanation := "禁止持有超越宪法与法律的特权；不直接生成处罚或程序。" }
      | VERB "有" =>
          model possession : ObjectId := ⟨"cn.constitution.art5.holdsPrivilege"⟩ =>
            { explanation := "表明主体与所称特权的持有关系，不禁止普通的依法权限。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜超越宪法和法律的特权
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜超越宪法和法律的
          | VERB "超越" =>
              model exceeds : ObjectId := ⟨"cn.constitution.art5.exceedsConstitutionAndLaws"⟩ =>
                { explanation := "只核特权是否超越这一规范边界，不把字面优惠当成已证。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜宪法和法律
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "宪法是这里的规范边界之一。" }
            | CCONJ "和", { explanation := "分别保留宪法和法律作为规范边界。" }
            | NOUN "法律" .conj =>
                model laws := complianceDuty.laws =>
                  { explanation := "与宪法并列，不借用前款并列中的狭义法律类型。" }
          | PART "的", { explanation := "只有所持特权超越所列规范边界，才属于本句的禁止对象。" }
        | NOUN "特权" =>
            model privilege : ObjectId := ⟨"cn.constitution.art5.extraLegalPrivilege"⟩ =>
              { explanation := "禁令指超越宪法和法律的特权，不把任何依法设定的权限或豁免都视为违法。" }
      , { description := "任一主体分支均适用；具体权利须先有证据证明超越了宪法和法律。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RuleOfLaw

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Facts
import CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLawNational.N.Constitution.S001
import CnLaw.Kernel.Syntax.Tree.ClassifiedDuty
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

namespace CnLaw.ConstitutionArticle5Checks
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Tests.Adapters CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
open CnLaw.Semantics.Constitution.Tests.Sources
open CnLawNormVerify CnLawNormVerify.ArticleAlignment

private def key5 (s : String) : ObjectId := ⟨"cn.constitution.art5." ++ s⟩
private def states5 : List FactStatus := [.established,.negated,.undetermined]
private def addresses5 := (HistoricalCorpus.checkedSites inputs article5).getD []
#guard addresses5.length == 33
#guard History.supportedEditions.all fun e =>
  (HistoricalCorpus.checkedSitesAt inputs article5 e).any fun selected =>
    selected.map (·.source.provision.paragraph) ==
      if [.enacted1982,.amended1988,.amended1993].contains e then ["1","2","3","3","4"] else ["1","2","3","4","4","5"]

private def selected5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  for (owner,kind) in [(`legalUnity,NKind.duty),(`constitutionalSupremacy,.prohibition),(`complianceDuty,.duty),(`accountability,.duty),(`noPrivilege,.prohibition)] do
    let s ← (db.atEdition (article5.key owner) e).toOption
    let root := (← (query s owner).toOption).cursor
    let recorded ← match owner with
      | `legalUnity => maintain root kind
      | `constitutionalSupremacy => superior root kind
      | `complianceDuty => comply root kind
      | `accountability => pursue root kind
      | _ => noExemption root kind
    guard (recorded.quote == s.record.site.source.quotation && recorded.kind == kind)
  let latest := (db.atEdition (article5.key `ruleOfLawState) e).toOption
  if [.enacted1982,.amended1988,.amended1993].contains e then return latest.isNone
  let s ← latest
  let root := (← (query s `ruleOfLawState).toOption).cursor
  let record ← govern root .purpose
  return record.quote == s.record.site.source.quotation && s.record.site.source.provision.paragraph == "1"
  ).getD false
#guard History.supportedEditions.all selected5

private def termEvidence5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `constitutionalSupremacy) e).toOption
  for (term,word,expected) in [("administrativeRegulationTerm","行政法规","administrativeRegulation"),("localRegulationTerm","地方性法规","localRegulation")] do
    let declared := s.record.tree.index.terms.toList.filter (fun p => p.1.getString! == term)
    let [(_, [id])] := declared | none
    let origin ← Cursor.at? s id
    guard (origin.spelling == word && origin.identity == some (key5 expected))
  for owner in [`complianceDuty,`accountability,`noPrivilege] do
    let t ← (db.atEdition (article5.key owner) e).toOption
    let constitution := (← (query t (owner ++ `constitution)).toOption).cursor
    let [ref] := constitution.node.row.grammar.references.filterMap (fun l => match l with | .exported name => some name | _ => none) | none
    let c ← (constitution.resolve ref).toOption
    let laws := (← (query t (owner ++ `laws)).toOption).cursor
    guard (c.targetKey == article5.key `constitutionalSupremacy && c.target.edition == e &&
      c.origin.identity == some (key5 "constitution") && c.origin.spelling == "宪法" &&
      laws.identity == some (key5 "complianceLaws") && laws.identity != some (key5 "nationalLaw"))
  return true).getD false
#guard History.supportedEditions.all termEvidence5

private def supremacyCases5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `constitutionalSupremacy) e).toOption
  let h ← (query s `constitutionalSupremacy).toOption
  let _ ← superior h.cursor .prohibition
  let plan ← (interpret h).toOption
  let [subject,predicate,_] ← h.cursor.children | none
  let [_,instruments] ← subject.children | none
  let group ← instruments.coordination
  let [national,admin,regional] := group.members | none
  let [adminScope,adminHead] ← admin.children | none
  let [localScope,regionalHead] ← regional.children | none
  let [_,_,verb] ← predicate.children | none
  let [oblique,_,action] ← verb.children | none
  let [_,constitution] ← oblique.children | none
  guard (adminScope.identity == some (key5 "administrativeScope") && localScope.identity == some (key5 "localScope") &&
    constitution.identity == some (key5 "constitution") && action.identity == some (key5 "constitutionalConflict"))
  let factFor (laws : List FactStatus) (clash : FactStatus) (field : Lean.Name) : FactStatus :=
    if field == `constitutionalSupremacy.conflict then clash
    else match (query s field).toOption.map (·.id) with
      | some id => if id == national.id then laws[0]?.getD .undetermined
        else if id == adminHead.id then laws[1]?.getD .undetermined
        else if id == regionalHead.id then laws[2]?.getD .undetermined else .undetermined
      | none => .undetermined
  return states5.all fun force => states5.all fun law => states5.all fun adminValue => states5.all fun localValue => states5.all fun conflict =>
    force.and (plan.evaluate (factFor [law,adminValue,localValue] conflict)) ==
      force.and (((law.or adminValue).or localValue).and conflict)
  ).getD false
#guard History.supportedEditions.all supremacyCases5

private def privilegeCases5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `noPrivilege) e).toOption
  let h ← (query s `noPrivilege).toOption
  let _ ← noExemption h.cursor .prohibition
  let plan ← (interpret h).toOption
  let [subject,predicate,_] ← h.cursor.children | none
  let [_,actors] ← subject.children | none
  let group ← actors.coordination
  let [organization,person] := group.members | none
  let [_,modal,possess,obj] ← predicate.children | none
  let [qualifier,privileged] ← obj.children | none
  let [exceeds,law,_] ← qualifier.children | none
  let ls ← law.coordination
  let ids ← ls.members.mapM (·.objectId.toOption)
  guard (ids == [key5 "constitution",key5 "complianceLaws"] && modal.modality == some .prohibition &&
    possess.identity == some (key5 "holdsPrivilege") && exceeds.identity == some (key5 "exceedsConstitutionAndLaws") &&
    privileged.identity == some (key5 "extraLegalPrivilege"))
  return states5.all fun force => states5.all fun org => states5.all fun p => states5.all fun conduct =>
    let facts : Facts := fun field => if field == `noPrivilege.privilege then conduct else
      match (query s field).toOption.map (·.id) with
      | some id => if id == organization.id then org else if id == person.id then p else .undetermined
      | none => .undetermined
    force.and (plan.evaluate facts) == force.and ((org.or p).and conduct)
  ).getD false
#guard History.supportedEditions.all privilegeCases5

private def accountabilityCases5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `accountability) e).toOption
  let root := (← (query s `accountability).toOption).cursor
  let _ ← pursue root .duty
  let [subject,_,predicate,_] ← root.children | none
  let [_,modifier,conduct] ← subject.children | none
  let [violate,law,_] ← modifier.children | none
  let [modal,verb] ← predicate.children | none
  let [_,act] ← verb.children | none
  let group ← law.coordination
  let [first,second] := group.members | none
  guard ((← first.objectId.toOption) == key5 "constitution" && (← second.objectId.toOption) == key5 "complianceLaws" &&
    violate.identity == some (key5 "violatesApplicableLaw") && act.identity == some (key5 "pursueAccountability") && modal.modality == some .duty)
  let event : ObjectId := ⟨"example.conduct"⟩
  let other : ObjectId := ⟨"example.other"⟩
  let compute (force a b : FactStatus) (same : Option ObjectId) : Option FactStatus := do
    let x ← (conduct.sameObject (some event) same).toOption
    let matched ← (law.evaluateMembers fun c =>
      if c.id == first.id then a else if c.id == second.id then
        if x == .established then b else .undetermined else .undetermined).toOption
    return force.and matched
  return states5.all fun force => states5.all fun a => states5.all fun b =>
    compute force a b (some event) == some (force.and (a.or b)) &&
    compute force a b (some other) == some (force.and (a.or .undetermined)) &&
    compute force a b none == some (force.and (a.or .undetermined))
  ).getD false
#guard History.supportedEditions.all accountabilityCases5

-- A fact from another event, candidate instrument, source occurrence or
-- constitutional boundary cannot answer a question about the selected one.
private def conflictEvidence5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `constitutionalSupremacy) e).toOption
  let h ← (query s `constitutionalSupremacy).toOption
  let _ ← superior h.cursor .prohibition
  let action := (← (query s `constitutionalSupremacy.conflict).toOption).cursor
  let boundary := (← (query s `constitutionalSupremacy.constitution).toOption).cursor
  let verb ← action.objectId.toOption
  let legalSource ← boundary.objectId.toOption
  let plan ← (interpret h).toOption
  let requested : FactKey Nat := ⟨s.record.site,action.id,1,.incident ⟨"event"⟩ ⟨"regulation"⟩ none verb (some legalSource)⟩
  let read (rows : Observations Nat) := plan.evaluate fun field =>
    if field == `constitutionalSupremacy.conflict then requested.read rows
    else if field == `constitutionalSupremacy.localRegulation then .established else .negated
  let otherLaw : FactKey Nat := {requested with role := .incident ⟨"event"⟩ ⟨"regulation"⟩ none verb (some (key5 "nationalLaw"))}
  let otherVerb : FactKey Nat := {requested with role := .incident ⟨"event"⟩ ⟨"regulation"⟩ none (key5 "complyWithLaw") (some legalSource)}
  let otherEvent : FactKey Nat := {requested with role := .incident ⟨"other"⟩ ⟨"regulation"⟩ none verb (some legalSource)}
  let otherInstrument : FactKey Nat := {requested with role := .incident ⟨"event"⟩ ⟨"other"⟩ none verb (some legalSource)}
  return states5.all fun status => read [(requested,status)] == status &&
    [otherLaw,otherVerb,otherEvent,otherInstrument,{requested with instanceId := 2},{requested with occurrence := boundary.id}].all
      (fun wrong => read [(wrong,status)] == .undetermined) &&
    read [(requested,status),(requested,status)] == .undetermined
  ).getD false
#guard History.supportedEditions.all conflictEvidence5

private def snapshot5 : Snapshot := {law := "cn_01_001",edition := "2018-03-11",items := CnLawNational.N.Constitution.S001.items}
private def reviewed5 := [governance,unity,supremacy,compliance,pursuit,privilege]
-- The independent extractor calls the pursuit requirement a penalty.
-- It is a discrepancy, not a typed penalty model or evidence of individual liability.
#guard reviewedVerdicts article5 reviewed5 snapshot5 == [.agrees,.agrees,.agrees,.agrees,.differs,.agrees]
#guard [governance,unity,supremacy,compliance,privilege].all fun b =>
  (CheckedSentence.regressions b snapshot5).all id && !(CheckedSentence.checkedEvidence b snapshot5).isEmpty
#guard (CheckedSentence.checkedEvidence pursuit snapshot5).isEmpty

private def changedSupremacy5 (e : Edition) (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `constitutionalSupremacy) e).toOption
  let before := (← (query s `constitutionalSupremacy).toOption).cursor
  let _ ← superior before .prohibition
  let [subject,predicate,_] ← before.children | none
  let [_,instruments] ← subject.children | none
  let group ← instruments.coordination
  let [_,admin,localRule] := group.members | none
  let [adminScope,_] ← admin.children | none
  let [localScope,_] ← localRule.children | none
  let [_,_,verb] ← predicate.children | none
  let [oblique,_,action] ← verb.children | none
  let [_,constitution] ← oblique.children | none
  let rows := s.record.tree.rows
  let changed := rows.zipIdx.map fun (row,i) =>
    if mode == 0 && i == localScope.id then {row with grammar.dependency := some .obj}
    else if mode == 1 && i == action.id then {row with grammar.dependency := some .obj}
    else if mode == 2 && i == constitution.id then
      {row with value := row.value.map (List.map fun b => {b with identity := some (key5 "nationalLaw")})}
    else if mode == 3 && i == adminScope.id then {row with grammar.dependency := some .amod}
    else if mode == 4 && i == instruments.id then {row with group := some .all}
    else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
  let modified : Registry Edition := {db with record := alternate}
  let selected ← (modified.atEdition s.record.site.identity e).toOption
  let after := (← (query selected `constitutionalSupremacy).toOption).cursor
  return (superior after .prohibition).isNone
  ).getD false
#guard History.supportedEditions.all fun e => (List.range 5).all (changedSupremacy5 e)

private def changedPrivilege5 (e : Edition) (mode : Nat) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `noPrivilege) e).toOption
  let before := (← (query s `noPrivilege).toOption).cursor
  let _ ← noExemption before .prohibition
  let [subject,predicate,_] ← before.children | none
  let [_,actors] ← subject.children | none
  let [_,_,possess,obj] ← predicate.children | none
  let [qualifier,privileged] ← obj.children | none
  let [_,law,_] ← qualifier.children | none
  let group ← law.coordination
  let [_,laws] := group.members | none
  let rows := s.record.tree.rows
  let changed := rows.zipIdx.map fun (row,i) =>
    if mode == 0 && i == qualifier.id then {row with grammar.dependency := some .advmod}
    else if mode == 1 && i == laws.id then
      { row with value := some [⟨none, some (key5 "nationalLaw"), none, none⟩], grammar.references := row.grammar.references.filter (fun l => match l with | .alias .. | .exported _ => false | _ => true) }
    else if mode == 2 && i == actors.id then {row with group := some .all}
    else if mode == 3 && i == privileged.id then {row with value := none}
    else if mode == 4 && i == possess.id then {row with value := none}
    else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record id edition
  let modified : Registry Edition := {db with record := alternate}
  let chosen ← (modified.atEdition s.record.site.identity e).toOption
  let after := (← (query chosen `noPrivilege).toOption).cursor
  return (noExemption after .prohibition).isNone
  ).getD false
#guard History.supportedEditions.all fun e => (List.range 5).all (changedPrivilege5 e)

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw

private def key5Duty (s : String) : ObjectId := ⟨"cn.constitution.art5." ++ s⟩
private def states5Duty : List FactStatus := [.established,.negated,.undetermined]
private def selectedDuty5 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `complianceDuty) e).toOption
  let r := (← (query s `complianceDuty).toOption).cursor
  let _ ← comply r .duty
  let verb := (← (query s `complianceDuty.compliance).toOption).cursor
  let frame ← verb.predication.toOption
  let duty ← frame.classifiedDuty.toOption
  let [organs,forces,parties,associations,units] := duty.classes | none
  guard (duty.action == key5Duty "complyWithLaw" && duty.frame.modality == some .duty &&
    duty.objects == [key5Duty "constitution",key5Duty "complianceLaws"] &&
    duty.classes.map (·.category) == ["stateOrgans","armedForces","politicalParties","socialAssociations","enterpriseAndInstitutionOrganizations"].map key5Duty &&
    units.branches.map Prod.snd == ["enterpriseOrganization","institutionOrganization"].map key5Duty &&
    [organs,forces,parties,associations].all fun c => c.branches.isEmpty)
  let event : ObjectId := ⟨"event5"⟩
  let actor : ObjectId := ⟨"actor5"⟩
  let other : ObjectId := ⟨"other5"⟩
  let factsFor (values : List FactStatus) : Observations ObjectId :=
    (duty.classes.zip values).map fun (c,v) => (c.demand event actor,v)
  let report (scope result : FactStatus) := match scope.and result with
    | .established => some duty.objects
    | .negated => some []
    | .undetermined => none
  guard (states5Duty.all fun force => states5Duty.all fun a => states5Duty.all fun b => states5Duty.all fun c => states5Duty.all fun d => states5Duty.all fun f =>
    let values := [a,b,c,d,f]
    duty.report event actor force (factsFor values) == report force (FactStatus.any values))
  let negOther : Observations ObjectId := ([organs,forces,parties,associations].map fun c => (c.demand event actor,.negated))
  let enterprise ← units.branch? event actor (key5Duty "enterpriseOrganization")
  let institution ← units.branch? event actor (key5Duty "institutionOrganization")
  guard (enterprise != institution && (units.branch? event actor ⟨"unknownType"⟩).isNone)
  guard (states5Duty.all fun force => states5Duty.all fun a => states5Duty.all fun b =>
    duty.report event actor force (negOther ++ [(enterprise,a),(institution,b)]) == report force (a.or b))
  guard (duty.report event actor .established (negOther ++ [(enterprise,.established)]) == some duty.objects &&
    (duty.report event actor .established (negOther ++ [(enterprise,.negated)])).isNone &&
    (duty.report event actor .established (negOther ++ [(enterprise,.established),(units.demand event actor,.negated)])).isNone &&
    (duty.report event actor .established (negOther ++ [(enterprise,.established),(enterprise,.established)])).isNone)
  guard (duty.report event actor .established (factsFor [.established,.negated,.negated,.negated,.negated]) == some duty.objects &&
    (duty.report event other .established (factsFor [.established,.negated,.negated,.negated,.negated])).isNone &&
    (duty.report other actor .established (factsFor [.established,.negated,.negated,.negated,.negated])).isNone &&
    (duty.report event actor .established []).isNone)
  return true).getD false
#guard History.supportedEditions.all selectedDuty5


private def stateAuthorityScope5 (e : Edition) (mutate : Bool) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article5.key `complianceDuty) e).toOption
  let root := (← (query s `complianceDuty).toOption).cursor
  let _ ← comply root .duty
  let [(_, [id])] := s.record.tree.index.terms.toList.filter (fun p => p.1.getString! == "stateAuthorityTerm") | none
  let origin ← Cursor.at? s id
  let [country,head] ← origin.children | none
  let head' ← origin.nominalHead.toOption
  let verb := (← (query s `complianceDuty.compliance).toOption).cursor
  let frame ← verb.predication.toOption
  let duty ← frame.classifiedDuty.toOption
  let klass ← duty.classes.head?
  guard (origin.spelling == "国家机关" && country.spelling == "国家" && head.spelling == "机关" && head.id == head'.id &&
    country.node.row.grammar.dependency == some .compound && country.identity == some ⟨"cn-prc"⟩ && head.identity == some ⟨"cn.constitution.art5.stateOrgans"⟩ &&
    origin.identity == head.identity && klass.head.id == head.id && klass.category == ⟨"cn.constitution.art5.stateOrgans"⟩)
  let rows := s.record.tree.rows
  let changed := rows.zipIdx.map fun (row,i) =>
    if i == country.id then if mutate then {row with grammar.dependency := some .obj}
      else {row with value := some [⟨none,some ⟨"other-state"⟩,none,none⟩], grammar.references := row.grammar.references.filter (fun l => match l with | .alias .. | .exported _ => false | _ => true)}
    else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (key : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if key == s.record.site.identity && edition == e then .ok ⟨s.record.site,tree⟩ else db.record key edition
  let modified : Registry Edition := {db with record := alternate}
  let selected ← (modified.atEdition s.record.site.identity e).toOption
  let after := (← (query selected `complianceDuty).toOption).cursor
  return (comply after .duty).isNone
  ).getD false
#guard History.supportedEditions.all (fun e => stateAuthorityScope5 e false)
#guard History.supportedEditions.all (fun e => stateAuthorityScope5 e true)

end CnLaw.ConstitutionArticle5Checks
CNLAW-END-TESTS -/
