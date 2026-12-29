import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：个体、私营和其他非公有制经济

1988 年增加私营经济条款，1999 年改写经济地位，2004 年扩展保障并明示依法监管。
经济地位、允许存在发展、保护合法权益、促进发展和监督管理分别建模。
-/
namespace CnLaw.Semantics.Constitution.NonPublicEconomy
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article11
  retained_from .enacted1982
  where
  | S individualSupplement source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜在法律规定范围内的城乡劳动者个体经济，是社会主义公有制经济的补充。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜在法律规定范围内的城乡劳动者个体经济
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
        | ADP "在",
            { explanation := "与内共同引出同一法定范围。", value := .term individualSupplement.statutorilyWithin }
        | NOUN model statutorilyWithin : SourceOperation := .inProvision  -- AI 层级原文：名词短语｜法律规定范围
          | NOUN .adjunction as individualScopeAuthority  -- AI 层级原文：名词短语·修饰｜法律规定
            | NOUN "法律" .nmod =>
                model individualScopeLaw : ObjectId := ⟨"cn.constitution.art11.individualScopeLaw"⟩ =>
                  { explanation := "只有适用于该经济活动的法律可以供核对范围。" }
            | NOUN "规定" =>
                model individualScopePrescription : ObjectId := ⟨"cn.constitution.art11.individualScopePrescription"⟩ =>
                  { explanation := "要求该法律确有相关规定。" }
          | NOUN "范围" =>
              model individualScope : ObjectId := ⟨"cn.constitution.art11.individualPermittedScope"⟩ =>
                { explanation := "原文范围限定同一经济活动，不能凭经济类型判断其已在范围内。" }
        | ADP "内", { explanation := "核同一法律、规定和范围的证据。", value := .term individualSupplement.statutorilyWithin }
        | PART "的" =>
            model restrictIndividual : SourceOperation := .conjunction =>
              { explanation := "上述范围限定后接的个体经济。" }
      | NOUN  -- AI 层级原文：名词短语｜城乡劳动者个体经济
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜城乡劳动者
          | NOUN "城乡" =>
              model workerAreas : ObjectId := ⟨"cn.constitution.art11.urbanAndRuralWorkers"⟩ =>
                { explanation := "不只限定城镇或乡村其中之一。" }
          | NOUN "劳动者" =>
              model individualWorkers : ObjectId := ⟨"cn.constitution.art11.individualEconomyWorkers"⟩ =>
                { explanation := "限定为劳动者的经济活动，不由其身份自动建立许可。" }
        | NOUN export_term individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
          | ADJ "个体" =>
              model individualCharacter : ObjectId := ⟨"cn.constitution.art11.individualCharacter"⟩ =>
                { explanation := "个体性质不同于后来条文中的私营。" }
          | NOUN "经济" =>
              model individualHead : ObjectId := ⟨"cn.constitution.art11.individualEconomy"⟩ =>
                { explanation := "旧版有条件分类的个体经济，不等同于全部非公有制经济。" }
      , { description := "在法律规定范围内的限制作用于所说的城乡劳动者个体经济。" }
    | PUNCT "，"
    | AUX "是" .cop =>
        model assertSupplement : SourceOperation := .attribution =>
            { explanation := "把补充地位断定于前述有法定范围限制的个体经济。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济的补充
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
        | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as publicIdeology =>
                { explanation := "这里修饰被补充的公有制经济。" }
          | NOUN "公有制" =>
              model complementedPublic := publicOwnershipFoundation.publicOwnership =>
                { explanation := "复用第六条的所有制概念，不把经济制度本身当作个体经济。" }
          | NOUN "经济" =>
              model publicEconomyHead := publicOwnershipFoundation.economicDomain =>
                { explanation := "中心词指公有制经济领域，不是该所有制的具体资产。" }
        | PART "的",
                { explanation := "把公有制经济作为补充所指向的对象。" }
      | NOUN "补充" =>
          model supplementRelation : ObjectId := ⟨"cn.constitution.art11.supplementRelation"⟩ =>
            { explanation := "这是旧版规定的制度地位，不表示1999年后的组成部分。" }

    | PUNCT "。"

  | S permitPrivateEconomy source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：句子｜国家允许私营经济在法律规定的范围内存在和发展。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as permittingState =>
        { explanation := "国家为许可规范的主体；本句不指定审批人员。" }
    | VERB  -- AI 层级原文：动词短语｜允许私营经济在法律规定的范围内存在和发展
      | VERB "允许" =>
          model permissionModality : NKind := .permission =>
            { explanation := "旧版是有条件允许，不推定个案已经获批。" }
      | S .ccomp  -- AI 层级原文：从句｜私营经济在法律规定的范围内存在和发展
        | NOUN .nsubj condition privateHead export_term privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
          | ADJ "私营" .amod =>
              model privateCharacter : ObjectId := ⟨"cn.constitution.art11.privateCharacter"⟩ =>
                { explanation := "限定经营形态，不与个体经济同义。" }
          | NOUN "经济" =>
              model privateHead : ObjectId := ⟨"cn.constitution.art11.privateEconomy"⟩ =>
                { explanation := "句中主体的经济类别，与其存在和发展分别核证。" }
        | VERB  -- AI 层级原文：动词短语｜在法律规定的范围内存在和发展
          | ADP .adjunction .obl condition privateScope  -- AI 层级原文：介词短语·修饰｜在法律规定的范围内
            , { adjunctDistribution := .distributive, description := "同一法定范围分别限定存在与发展。" }
            | ADP "在",
                { explanation := "与内共同引出存在和发展的法定范围。", value := .term permitPrivateEconomy.withinPrivateScope }
            | NOUN .obl model withinPrivateScope : SourceOperation := .inProvision  -- AI 层级原文：名词短语｜法律规定的范围
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜法律规定的
                | NOUN model privateScopeAuthority : SourceOperation := .attribution  -- AI 层级原文：名词短语｜法律规定
                  | NOUN "法律" .nmod =>
                      model privateScopeLaw : ObjectId := ⟨"cn.constitution.art11.privateScopeLaw"⟩ =>
                        { explanation := "须为适用于私营经济活动的法源。" }
                  | NOUN "规定" =>
                      model privateScopePrescription : ObjectId := ⟨"cn.constitution.art11.privateScopePrescription"⟩ =>
                        { explanation := "须核对具体规定，不以笼统合法推定范围。" }
                | PART "的", { explanation := "把范围限定为这个法律的具体规定。" }
              | NOUN "范围" =>
                  model privateScope : ObjectId := ⟨"cn.constitution.art11.privatePermittedScope"⟩ =>
                    { explanation := "法律规定范围共同限定存在和发展。" }
            | ADP "内" .case, { explanation := "只读取上述法律规定的范围证据。", value := .term permitPrivateEconomy.withinPrivateScope }
          | VERB  -- AI 层级原文：动词短语｜存在和发展
            | VERB "存在" =>
                model existence : ObjectId := ⟨"cn.constitution.art11.privateExistence"⟩ =>
                  { explanation := "存在是受条件允许的分支之一。" }
            | CCONJ "和", { explanation := "连接共同受法定范围限定的存在与发展。" }
            | VERB "发展" .conj =>
                model development : ObjectId := ⟨"cn.constitution.art11.privateDevelopment"⟩ =>
                  { explanation := "发展也在允许的范围内，不增加获得资助的权利。" }
      , { description := "存在、发展共受法律范围限制，不替代经营许可或个案审批。" }
    | PUNCT "。"

  | S marketComponent source 11 "1" retained_from .amended1999
    -- AI 层级原文：句子｜在法律规定范围内的个体经济、私营经济等非公有制经济，是社会主义市场经济的重要组成部分。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜在法律规定范围内的个体经济、私营经济等非公有制经济
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在法律规定范围内的
        | ADP "在", { explanation := "与内共同标明法定范围。", value := .term marketComponent.statutoryRange }
        | NOUN model statutoryRange : SourceOperation := .inProvision  -- AI 层级原文：名词短语｜法律规定范围
          | NOUN .adjunction as marketScopeAuthority  -- AI 层级原文：名词短语·修饰｜法律规定
            | NOUN "法律" .nmod =>
                model marketScopeLaw : ObjectId := ⟨"cn.constitution.art11.marketScopeLaw"⟩ =>
                  { explanation := "指规范同一非公有制经济活动的法律。" }
            | NOUN "规定" =>
                model marketScopeProvision : ObjectId := ⟨"cn.constitution.art11.marketScopeProvision"⟩ =>
                  { explanation := "须有该法律规定的具体范围依据。" }
          | NOUN "范围" =>
              model marketScope : ObjectId := ⟨"cn.constitution.art11.marketScope"⟩ =>
                { explanation := "同时限定个体、私营和列举之外的非公有制经济。" }
        | ADP "内", { explanation := "在…内共同要求有相应法律规定的范围依据。", value := .term marketComponent.statutoryRange }
        | PART "的" =>
            model restrictTo : SourceOperation := .conjunction =>
              { explanation := "法律范围修饰整个列举及其上位类别。" }
      | NOUN  -- AI 层级原文：名词短语｜个体经济、私营经济等非公有制经济
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜个体经济、私营经济等
          | NOUN export_term _root_.individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
            | ADJ "个体" =>
                model listedIndividualCharacter := individualSupplement.individualCharacter =>
                  { explanation := "复用本条旧句的个体性质，不能据此推出劳动者身份。" }
            | NOUN "经济" =>
                model listedIndividualHead := individualSupplement.individualHead =>
                  { explanation := "是列举中的个体经济一支。" }
          | PUNCT "、"
          | NOUN .conj export_term _root_.permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
            | ADJ "私营" =>
                model listedPrivateCharacter := permitPrivateEconomy.privateCharacter =>
                  { explanation := "复用同条旧句的私营性质。" }
            | NOUN "经济" =>
                model listedPrivateHead := permitPrivateEconomy.privateHead =>
                  { explanation := "是列举中的私营经济一支。" }
          | PART "等" =>
              model includingOthers : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                  { explanation := "列举不封闭，其他类别仍需归属证据。" }
        | NOUN export_term nonPublicEconomyTerm  -- AI 层级原文：名词短语｜非公有制经济
          | ADJ "非公有制" =>
              model nonPublicCharacter : ObjectId := ⟨"cn.constitution.art11.nonPublicOwnershipCharacter"⟩ =>
                { explanation := "是未封闭列举的上位所有制性质，不表示任何不属于公有的对象都是经济活动。" }
          | NOUN "经济" =>
              model nonPublicHead : ObjectId := ⟨"cn.constitution.art11.nonPublicEconomy"⟩ =>
                { explanation := "整个主语归在非公有制经济下。" }
    | PUNCT "，"
    | AUX "是" .cop,
            { explanation := "在法定范围内确立组成部分地位，不是对某项经营的许可。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义市场经济的重要组成部分
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义市场经济的
        | NOUN use_term marketComponent.marketEconomyTerm  -- AI 层级原文：名词短语｜社会主义市场经济
          | NOUN "社会主义" =>
              model marketSocialistQualifier := stateNature.ideology =>
                { explanation := "修饰市场经济，不能以此取代市场机制的含义。" }
          | NOUN "市场" =>
              model marketMechanism : ObjectId := ⟨"cn.constitution.art11.marketMechanism"⟩ =>
                { explanation := "标明体制中的市场机制，不表示个体或私营经济的个案许可。" }
          | NOUN "经济" =>
              model marketEconomyHead := establishSystem.market =>
                { explanation := "这是组成关系指向的经济体制，不是组成部分。" }
        | PART "的", { explanation := "以社会主义市场经济为组成关系的整体。", value := .term marketComponent.marketEconomyHead }
      | ADJ "重要" .amod =>
          model importance : ObjectId := ⟨"cn.constitution.art11.importantComponent"⟩ =>
            { explanation := "重要评价修饰组成部分；不据此决定具体政策或审批。" }
      | VERB "组成" =>
          model composition : ObjectId := ⟨"cn.constitution.art11.constitutesPart"⟩ =>
            { explanation := "以整体和组成部分为两端的关系，异于旧文的补充。" }
      | NOUN "部分" =>
          model componentRole : ObjectId := ⟨"cn.constitution.art11.componentRole"⟩ =>
            { explanation := "主语在总体经济体制中的部分地位，不是该体制的全部。" }

    | PUNCT "。"

  | S protectRights source 11 "1" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜国家保护个体经济的合法的权利和利益。
      source 11 "2" retained_from .amended1999
      ({ conclusion := "保护当版所列经济的合法权利和利益。",
         scopeNote := "旧版首款第二句仅列个体；1999 年移到第二款并列私营，2004 年扩至其他非公有制经济；权利和利益历版都分别核证。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家负有保障职责，不直接指定负责处理个案的机关。" }
    | VERB model protection := NKind.duty  -- AI 层级原文：保护个体经济的合法的权利和利益
      | VERB "保护" =>
          model protectAction : ObjectId := ⟨"cn.constitution.art11.protectLegalInterests"⟩ =>
            { explanation := "国家保护当版所列经济的合法权利和利益。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN .any
            | NOUN condition individualScope as individualCoverage use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
              | ADJ "个体" .amod =>
                  model individualCharacter := individualSupplement.individualCharacter =>
                    { explanation := "此项是个体经济，不把它和后来增加的私营、其他经济混同。" }
              | NOUN "经济" =>
                  model individualScope := individualSupplement.individualHead =>
                    { explanation := "保护对象所属的第一个经济类别，历版沿用。" }
            | NOUN .conj retained_from .amended1999 condition privateScope as privateEconomy
              -- AI 层级原文：名词短语｜、私营经济
              | PUNCT "、"
              | ADJ "私营" .amod =>
                  model privateCharacter := permitPrivateEconomy.privateCharacter =>
                    { explanation := "私营是本项经济的性质，不修饰相邻的个体经济。" }
              | NOUN "经济" =>
                  model privateScope := permitPrivateEconomy.privateHead =>
                    { explanation := "此句自 1999 年起另列私营经济。" }
            | NOUN .conj retained_from .amended2004
              -- AI 层级原文：名词短语｜等非公有制经济
              | PART "等", { explanation := "纳入经核属非公有制的其他经济。" }
              | NOUN condition otherScope as other  -- AI 层级原文：名词短语｜非公有制经济
                | ADJ "非公有制" .amod =>
                    model otherCharacter := marketComponent.nonPublicCharacter =>
                      { explanation := "2004 年扩展时的上位所有制性质。" }
                | NOUN "经济" =>
                    model otherScope := marketComponent.nonPublicHead =>
                      { explanation := "2004 年本句扩到其他经查属非公有制的经济。" }
          | PART "的", { explanation := "列举的经济类别共用后面的权利和利益。" }
          , { description := "归属条件分别适用权利和利益。", adjunctDistribution := .distributive }
        | ADJ .adjunction .amod condition lawfulness
          | ADJ "合法" =>
              model lawfulness : ObjectId := ⟨"cn.constitution.art11.lawfulProtectionObject"⟩ =>
                  { explanation := "权利与利益各自需要合法性证据。" }
          | PART "的", { explanation := "合法性同时限定两项，分别取证。" }
          , { description := "合法性条件分别适用每个成员。", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜权利和利益
          | NOUN "权利" =>
              model right : ObjectId := ⟨"cn.constitution.art11.protectedRight"⟩ =>
                  { explanation := "保护客体之一，与利益分别取证。" }
          | CCONJ "和", { explanation := "权利和利益并列受保护。" }
          | NOUN "利益" .conj =>
              model interest : ObjectId := ⟨"cn.constitution.art11.protectedInterest"⟩ =>
                  { explanation := "不从权利合法直接推出利益合法。" }
    | PUNCT "。"

  | S administerIndividual source 11 "2" retained_from .enacted1982 through .amended1993
    -- AI 层级原文：句子｜国家通过行政管理，指导、帮助和监督个体经济。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state => { explanation := "国家是本句三项行为的主体。" }
    | VERB as actions
      -- AI 层级原文：动词短语｜通过行政管理，指导、帮助和监督个体经济
      , { description := "指导、帮助和监督共享对象和途径；不据此赋予任意措施。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜通过行政管理
        , { adjunctDistribution := .distributive }
        | ADP "通过" => model instrumentRole : ArgumentStructure.ThetaRole := .instrument =>
            { explanation := "同一行政管理途径分别关联三个行为。" }
        | NOUN .obl export_term administrativeMeansTerm  -- AI 层级原文：名词短语｜行政管理
          | NOUN "行政" .compound =>
              model publicAdministration : ObjectId := ⟨"cn.constitution.art11.administrativeCapacity"⟩ =>
                { explanation := "把管理途径限定为行政管理，而不是泛称一切管理。" }
          | NOUN "管理" =>
              model administrativeMeans : ObjectId := ⟨"cn.constitution.art11.administrativeMeans"⟩ =>
                { explanation := "三项行为共用的途径是整个行政管理，不是任意管理。" }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜指导、帮助和监督
        | VERB "指导" =>
            model guideIndividual : ObjectId := ⟨"cn.constitution.art11.guideIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。" }
        | PUNCT "、"
        | VERB "帮助" .conj =>
            model helpIndividual : ObjectId := ⟨"cn.constitution.art11.helpIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。" }
        | CCONJ "和", { explanation := "依原文合为一组行为，各项保留自己的证据。" }
        | VERB "监督" .conj =>
            model superviseIndividual : ObjectId := ⟨"cn.constitution.art11.superviseIndividual"⟩ =>
              { explanation := "通过行政管理，针对个体经济采取本项行为。" }
      | NOUN .obj use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
        | ADJ "个体" .amod =>
            model objectCharacter := individualSupplement.individualCharacter =>
              { explanation := "旧款只列个体经济，不能扩大到全部非公有制经济。" }
        | NOUN "经济" =>
            model regulatedEconomy := individualSupplement.individualHead =>
              { explanation := "三项行为共享的是这一个经济类别。" }
    | PUNCT "。"

  | S privateSupplement source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：句子｜私营经济是社会主义公有制经济的补充。
    | NOUN .nsubj use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
      | ADJ "私营" =>
          model subjectCharacter := permitPrivateEconomy.privateCharacter =>
            { explanation := "旧版以私营性质限定本句主语，不是个体经济。" }
      | NOUN "经济" =>
          model subjectEconomy := permitPrivateEconomy.privateHead =>
            { explanation := "这是补充关系的主体，不是它补充的对象。" }
    | AUX "是" .cop =>
        model attributeSupplement : SourceOperation := .attribution =>
            { explanation := "把补充地位赋给私营经济。" }
    | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济的补充
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义公有制经济的
        | NOUN  -- AI 层级原文：名词短语｜社会主义公有制经济
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as complementedIdeology =>
                { explanation := "修饰补充关系的客体。" }
          | NOUN "公有制" =>
              model complementedOwnership := publicOwnershipFoundation.publicOwnership =>
                { explanation := "客体的所有制取自第六条，不改变私营经济本身的性质。" }
          | NOUN "经济" =>
              model complementedDomain := publicOwnershipFoundation.economicDomain =>
                { explanation := "以公有制经济为被补充者，而非某一资产。" }
        | PART "的",
                { explanation := "其后的补充地位以社会主义公有制经济为对象。" }
      | NOUN "补充" =>
          model privateSupplementRelation := individualSupplement.supplementRelation =>
              { explanation := "旧第三款定性为补充，不与 1999 年的市场经济组成部分混同。" }

    | PUNCT "。"

  | S protectAndAdministerPrivate source 11 "3" retained_from .amended1988 through .amended1993
    -- AI 层级原文：句子｜国家保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "这是该版句中的义务主体，并未指出具体执法机关。" }
    | VERB  -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益，对私营经济实行引导、监督和管理
      | VERB  -- AI 层级原文：动词短语｜保护私营经济的合法的权利和利益
        | VERB "保护" =>
            model protectionKind : NKind := .duty =>
              { explanation := "仅表达保护职责，不指明个案救济或管理措施。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜私营经济的合法的权利和利益
          | NOUN .adjunction condition protectedPrivate  -- AI 层级原文：名词短语·修饰｜私营经济的
            , { description := "同一私营经济归属限定两项保护对象。", adjunctDistribution := .distributive }
            | NOUN use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
              | ADJ "私营" .amod =>
                  model protectedCharacter := permitPrivateEconomy.privateCharacter =>
                    { explanation := "限定保护一支的经济性质。" }
              | NOUN "经济" =>
                  model protectedPrivate := permitPrivateEconomy.privateHead =>
                    { explanation := "保护一支对应的私营经济类别。" }
            | PART "的" .case, { explanation := "保护客体归属于相应私营经济。" }
          | ADJ .adjunction condition lawfulness  -- AI 层级原文：形容词短语·修饰｜合法的
            , { description := "两项对象的合法性分别核查。", adjunctDistribution := .distributive }
            | ADJ "合法" =>
                model lawfulness : ObjectId := ⟨"cn.constitution.art11.privateLawfulProtectionObject"⟩ =>
                  { explanation := "权利和利益分别核对合法性。" }
            | PART "的", { explanation := "权利和利益各自读取合法性证据。" }
          | NOUN  -- AI 层级原文：名词短语｜权利和利益
            | NOUN "权利" =>
                model right : ObjectId := ⟨"cn.constitution.art11.privateProtectedRight"⟩ =>
                  { explanation := "保护客体之一。" }
            | CCONJ "和", { explanation := "权利和利益都进入保护判断。" }
            | NOUN "利益" .conj =>
                model interest : ObjectId := ⟨"cn.constitution.art11.privateProtectedInterest"⟩ =>
                  { explanation := "保护利益并不由权利的证据代替。" }

      | PUNCT "，"
      | VERB .conj as regulation
        -- AI 层级原文：动词短语｜对私营经济实行引导、监督和管理
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对私营经济
          | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme =>
                  { explanation := "监管分支独立判定其对象。" }
          | NOUN .obl use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
            | ADJ "私营" .amod =>
                model regulatedCharacter := permitPrivateEconomy.privateCharacter =>
                  { explanation := "限定监管一支的经济性质。" }
            | NOUN "经济" =>
                model regulatedPrivate := permitPrivateEconomy.privateHead =>
                  { explanation := "监管一支对应的私营经济类别。" }
        | VERB "实行" .compound, { explanation := "语法支撑词，非另一个监管行为。" }
        | VERB  -- AI 层级原文：动词短语｜引导、监督和管理
          | VERB "引导" =>
              model guide : ObjectId := ⟨"cn.constitution.art11.guideRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。" }
          | PUNCT "、"
          | VERB "监督" .conj =>
              model supervise : ObjectId := ⟨"cn.constitution.art11.superviseRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。" }
          | CCONJ "和", { explanation := "连接引导、监督和管理，共用私营经济对象。" }
          | VERB "管理" .conj =>
              model manage : ObjectId := ⟨"cn.constitution.art11.manageRegulated"⟩ =>
                { explanation := "是本版监管并列中的独立行为。" }
        , { description := "此分支共同适用于私营经济，不以前项个案权益的合法性作为监管条件。" }
    | PUNCT "。"

  | S administerIndividualAndPrivate source 11 "2" retained_from .amended1999 through .amended1999
    -- AI 层级原文：句子｜国家对个体经济、私营经济实行引导、监督和管理。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "这是该版句中的义务主体，并未指出具体执法机关。" }
    | VERB as regulation  -- AI 层级原文：动词短语｜对个体经济、私营经济实行引导、监督和管理
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对个体经济、私营经济
        | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "两个实际监管对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜个体经济、私营经济
          | NOUN use_term individualSupplement.individualEconomyTerm  -- AI 层级原文：名词短语｜个体经济
            | ADJ "个体" .amod =>
                model individualCharacter := individualSupplement.individualCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
            | NOUN "经济" =>
                model individualObject := individualSupplement.individualHead =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
          | PUNCT "、"
          | NOUN .conj use_term permitPrivateEconomy.privateEconomyTerm  -- AI 层级原文：名词短语｜私营经济
            | ADJ "私营" .amod =>
                model privateCharacter := permitPrivateEconomy.privateCharacter =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
            | NOUN "经济" =>
                model privateObject := permitPrivateEconomy.privateHead =>
                  { explanation := "取本句列举的两类经济之一，不扩大到其余类别。" }
      | VERB "实行" .compound, { explanation := "语法支撑词，不另造独立监管行为。" }
      | VERB  -- AI 层级原文：动词短语｜引导、监督和管理
        | VERB "引导" =>
            model guide := protectAndAdministerPrivate.guide =>
              { explanation := "是本版监管并列中的独立行为。" }
        | PUNCT "、"
        | VERB "监督" .conj =>
            model supervise := protectAndAdministerPrivate.supervise =>
              { explanation := "是本版监管并列中的独立行为。" }
        | CCONJ "和", { explanation := "连接对两个所列对象实施的三项行为。" }
        | VERB "管理" .conj =>
            model manage := protectAndAdministerPrivate.manage =>
              { explanation := "是本版监管并列中的独立行为。" }
    | PUNCT "。"

  | S promoteAndSupervise source 11 "2" retained_from .amended2004
    -- AI 层级原文：句子｜国家鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理。
    -- 同一主体，两支分别取证；依法只限定监管。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家是两支的主体；本句不指定具体机关。" }
    | VERB model policyModality : NKind := .duty  -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展，并对非公有制经济依法实行监督和管理
      | VERB as promotion
        -- AI 层级原文：动词短语｜鼓励、支持和引导非公有制经济的发展
        | VERB  -- AI 层级原文：动词短语｜鼓励、支持和引导
          | VERB "鼓励" =>
              model encourage : ObjectId := ⟨"cn.constitution.art11.encourage"⟩ =>
                  { explanation := "促进发展，并不决定具体资助。" }
          | PUNCT "、"
          | VERB "支持" .conj =>
              model support : ObjectId := ⟨"cn.constitution.art11.support"⟩ =>
                  { explanation := "与鼓励、引导共用发展对象。" }
          | CCONJ "和", { explanation := "三项促进行为共用发展对象。" }
          | VERB "引导" .conj =>
              model guide : ObjectId := ⟨"cn.constitution.art11.guide"⟩ =>
                  { explanation := "此处是促进发展，不是依法监管。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜非公有制经济的发展
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜非公有制经济的
            | NOUN use_term marketComponent.nonPublicEconomyTerm  -- AI 层级原文：名词短语｜非公有制经济
              | ADJ "非公有制" .amod =>
                  model promotionCharacter := marketComponent.nonPublicCharacter =>
                    { explanation := "限定经济类别，不由动作是否具有法律依据反推。" }
              | NOUN "经济" =>
                  model promotionEconomy := marketComponent.nonPublicHead =>
                    { explanation := "本分支的经济对象，与另一分支分别由树定位。" }
            | PART "的" .case, { explanation := "发展的类别归属。" }
          | NOUN "发展" =>
              model development : ObjectId := ⟨"cn.constitution.art11.nonPublicDevelopment"⟩ =>
                  { explanation := "三项促进动作共同指向发展，不要求发展结果已经发生。" }
      | PUNCT "，"
      | VERB .conj as regulation
        -- AI 层级原文：动词短语｜并对非公有制经济依法实行监督和管理
        | CCONJ "并" .cc, { explanation := "两支并列，各自取证。" }
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对非公有制经济
          | ADP "对" => model targetRole : ArgumentStructure.ThetaRole := .theme => { explanation := "依法监管指向本分支的经济对象，不读取另一分支的发展结果。" }
          | NOUN .obl use_term marketComponent.nonPublicEconomyTerm  -- AI 层级原文：名词短语｜非公有制经济
            | ADJ "非公有制" .amod =>
                model supervisionCharacter := marketComponent.nonPublicCharacter =>
                  { explanation := "限定经济类别，不由动作是否具有法律依据反推。" }
            | NOUN "经济" =>
                model supervisionEconomy := marketComponent.nonPublicHead =>
                  { explanation := "本分支的经济对象，与另一分支分别由树定位。" }
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依法
          , { adjunctDistribution := .distributive }
          | ADP "依" => model basisMarker : CnLaw.NormativeBasis := .sourceRequired => { explanation := "分别核对监督、管理的法律依据。" }
          | NOUN "法" .obl =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art11.legalBasis"⟩ =>
                  { explanation := "依法限定监督和管理；由实际法律依据取证。" }
        | VERB "实行" .compound, { explanation := "语法支撑词。" }
        | VERB  -- AI 层级原文：动词短语｜监督和管理
          | VERB "监督" =>
              model supervise : ObjectId := ⟨"cn.constitution.art11.supervise"⟩ =>
                  { explanation := "对非公有制经济依法实施监督。" }
          | CCONJ "和", { explanation := "两项行为分别核对法律依据。" }
          | VERB "管理" .conj =>
              model manage : ObjectId := ⟨"cn.constitution.art11.manage"⟩ =>
                  { explanation := "对非公有制经济依法实施管理。" }
      , { description := "两支政策职责各自取证。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.NonPublicEconomy


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.EconomicRightsAndPolicy
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple EthnicRelations EconomicSystem CollectiveEconomy NonPublicEconomy EconomicOrder
open CnLaw.Semantics.Constitution.Tests.Semantics.EconomicRightsAndPolicy
#guard History.supportedEditions.all (fun e => privatePermission11 e == some true)
#guard History.supportedEditions.all rights11
#guard History.supportedEditions.all historical11
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article1,article4,article6,article8,article11,article15] article11).any (·.length == 24)
#guard History.supportedEditions.all fun e => regulation11 e == some true
#guard History.supportedEditions.all earlyAdministration11
CNLAW-END-TESTS -/
