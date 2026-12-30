import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：精神文明建设与公德教育

区分建设的两组途径与第二款倡导、教育、反对思想的国家职责。
2018 年只在第二款句内增加核心价值观的倡导；不把政策表述转成对个人的禁令或处罚。
-/
namespace CnLaw.Semantics.Constitution.CivicEducation
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article24
  retained_from .enacted1982
  where
  | S buildCivicCulture source 24 "1"
    -- AI 层级原文：句子｜国家通过普及理想教育、道德教育、文化教育、纪律和法制教育，通过在城乡不同范围的群众中制定和执行各种守则、公约，加强社会主义精神文明的建设。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "两组建设途径共用主体，不由本款给某团体设立制定罚则的权限。" }
    | ADP .adjunction .advcl  -- AI 层级原文：介词短语·修饰｜通过普及理想教育、道德教育、文化教育、纪律和法制教育
      | ADP "通过" => model educationRole : ArgumentStructure.ThetaRole := .instrument =>
          { explanation := "第一组建设途径是普及教育。" }
      | VERB .xcomp
        -- AI 层级原文：动词短语｜普及理想教育、道德教育、文化教育、纪律和法制教育
        | VERB "普及" =>
            model popularize : ObjectId := ⟨"cn.constitution.art24.promoteCivicTeaching"⟩ =>
              { explanation := "统领五种教育内容，不支配第二组制定执行。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜理想教育、道德教育、文化教育、纪律和法制教育
          | NOUN  -- AI 层级原文：名词短语｜理想教育
            | NOUN "理想" .compound =>
                model ideals : ObjectId := ⟨"cn.constitution.art24.ideals"⟩ =>
                    { explanation := "所普及教育的不同内容。" }
            | NOUN "教育" =>
                model idealEducation : ObjectId := ⟨"cn.constitution.art24.civicEducation"⟩ =>
                  { explanation := "理想是普及教育的内容，非个人制裁。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜道德教育
            | NOUN "道德" .compound =>
                model ethics : ObjectId := ⟨"cn.constitution.art24.ethics"⟩ =>
                    { explanation := "与理想、文化等教育并列。" }
            | NOUN "教育" =>
                model ethicsEducation := buildCivicCulture.idealEducation =>
                  { explanation := "承接同一教育中心语，道德内容另有绑定。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜文化教育
            | NOUN "文化" .compound =>
                model culture : ObjectId := ⟨"cn.constitution.art24.culture"⟩ =>
                    { explanation := "第一组途径的教育内容，不限定守则制定。" }
            | NOUN "教育" =>
                model culturalEducation := buildCivicCulture.idealEducation =>
                  { explanation := "限定文化教育这一项途径，保持同一教育身份。" }
          | PUNCT "、"
          | NOUN .conj  -- AI 层级原文：名词短语｜纪律和法制教育
            | NOUN .adjunction .compound  -- AI 层级原文：名词短语·修饰｜纪律和法制
              | NOUN "纪律" =>
                  model discipline : ObjectId := ⟨"cn.constitution.art24.discipline"⟩ =>
                      { explanation := "与法制共享教育中心语。" }
              | CCONJ "和"
              | NOUN "法制" .conj =>
                  model legalEducation : ObjectId := ⟨"cn.constitution.art24.legalEducation"⟩ =>
                      { explanation := "是法制教育，不是个人守法违法判定。" }
            | NOUN "教育" =>
                model sharedEducation := buildCivicCulture.idealEducation =>
                  { explanation := "纪律与法制共用的教育中心语。" }
        , { description := "普及教育的实际主体受本句国家主体控制。", controlledSubject := true }
    | PUNCT "，"
    | ADP .adjunction .advcl  -- AI 层级原文：介词短语·修饰｜通过在城乡不同范围的群众中制定和执行各种守则、公约
      | ADP "通过" => model communityRole : ArgumentStructure.ThetaRole := .instrument =>
          { explanation := "第二组途径共同受城乡群众范围限定。" }
      | VERB .xcomp  -- AI 层级原文：动词短语｜在城乡不同范围的群众中制定和执行各种守则、公约
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在城乡不同范围的群众中
          , { description := "群众范围共同限定制定和执行。", adjunctDistribution := .distributive }
          | ADP "在",
              { explanation := "与中共同限定制定和执行的范围。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜城乡不同范围的群众
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜城乡不同范围的
              | NOUN  -- AI 层级原文：名词短语｜城乡不同范围
                | NOUN "城乡" .nmod =>
                    model urbanRural : ObjectId := ⟨"cn.constitution.art24.urbanRuralApplicability"⟩ =>
                      { explanation := "城乡都在本途径范围内。" }
                | ADJ "不同" .amod =>
                    model scopeDiversity : ObjectId := ⟨"cn.constitution.art24.varyingCommunityScopes"⟩ =>
                      { explanation := "不规定一套固定范围适用于所有公约。" }
                | NOUN "范围" =>
                    model localScope : ObjectId := ⟨"cn.constitution.art24.communityScope"⟩ =>
                      { explanation := "须指向具体群众范围，不把规约放大为法律。" }
              | PART "的", { explanation := "限定群众所在范围。", value := .term buildCivicCulture.localScope }
            | NOUN "群众" =>
                model participants : ObjectId := ⟨"cn.constitution.art24.communityParticipants"⟩ =>
                  { explanation := "制定、执行均在群众中进行。" }
          | ADP "中" .case, { explanation := "与前置词共同限定群众范围。" }
        | VERB  -- AI 层级原文：动词短语｜制定和执行
          | VERB "制定" =>
              model enact : ObjectId := ⟨"cn.constitution.art24.enact"⟩ =>
                  { explanation := "制定并不证明已经执行。" }
          | CCONJ "和"
          | VERB "执行" .conj =>
              model implement : ObjectId := ⟨"cn.constitution.art24.implement"⟩ =>
                  { explanation := "执行不由制定自动推出。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜各种守则、公约
          | DET "各种" .det => model instrumentScope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
              { explanation := "逐类考察守则、公约，不限定数量。" }
          | NOUN .any  -- AI 层级原文：名词短语｜守则、公约
            | NOUN "守则" =>
                model codes : ObjectId := ⟨"cn.constitution.art24.codes"⟩ =>
                    { explanation := "规范对象之一，不从此授予罚则权限。" }
            | PUNCT "、"
            | NOUN "公约" .conj =>
                model conventions : ObjectId := ⟨"cn.constitution.art24.conventions"⟩ =>
                    { explanation := "与守则分别核对，不等同于法律。" }
        , { description := "城乡群众只限定本组途径；制定执行实际主体受国家主体控制。", controlledSubject := true }
    | PUNCT "，"
    | VERB model modality : NKind := .duty  -- AI 层级原文：动词短语｜加强社会主义精神文明的建设
      | VERB "加强" =>
          model strengthen : ObjectId := ⟨"cn.constitution.art24.strengthenCivilization"⟩ =>
            { explanation := "两组手段均指向加强建设。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜社会主义精神文明的建设
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义精神文明的
          | NOUN export_term spiritualCivilizationTerm  -- AI 层级原文：名词短语｜社会主义精神文明
            | NOUN "社会主义" .nmod =>
                model socialistCharacter := stateNature.ideology =>
                  { explanation := "限定精神文明的社会主义性质。" }
            | NOUN "精神" .compound =>
                model spiritual : ObjectId := ⟨"cn.constitution.art24.spiritualAspect"⟩ =>
                  { explanation := "与其他非此项文明目标有别。" }
            | NOUN "文明" =>
                model spiritualCivilization : ObjectId := ⟨"cn.constitution.art24.spiritualCivilization"⟩ =>
                    { explanation := "本款所述建设目标。" }
          | PART "的", { explanation := "限定建设对象。", value := .term buildCivicCulture.spiritualCivilization }
        | NOUN "建设" =>
            model construction : ObjectId := ⟨"cn.constitution.art24.civilizationConstruction"⟩ =>
              { explanation := "是加强的宾语，也是前两组活动的共同制度目标。" }
    | PUNCT "。"

  | S civicAdvocacy source 24 "2"
    -- AI 层级原文：句子｜国家提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想。
      ({ conclusion := "国家提倡公德、开展教育并反对腐朽思想；2018 年在同一句增列核心价值观的倡导。"
         scopeNote := "在人民中就近限定第一组教育；第二组独立取证。反对思想不直接设定个人禁令或制裁。" })
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "本句中的倡导、教育与反对等均为国家政策层面的事项。" }
    | VERB as policies
      -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想
      | VERB retained_from .amended2018 as advocacy model advocacyKind : NKind := .purpose  -- AI 层级原文：动词短语｜倡导社会主义核心价值观，
        | VERB "倡导" =>
            model advocate : ObjectId := ⟨"cn.constitution.art24.advocateCoreValues"⟩ =>
              { explanation := "2018 年新加的行为，不替换各版共有的提倡公德。" }
        | NOUN .obj export_term coreValuesTerm  -- AI 层级原文：名词短语｜社会主义核心价值观
          | NOUN "社会主义" .compound =>
              model valuesIdeology := stateNature.ideology =>
                { explanation := "限定本句所倡导的价值观。" }
          | ADJ "核心" .amod =>
              model coreCharacter : ObjectId := ⟨"cn.constitution.art24.coreCharacter"⟩ =>
                { explanation := "限定价值观的层级，不指代整款其余教育活动。" }
          | NOUN "价值观" =>
              model coreValues : ObjectId := ⟨"cn.constitution.art24.coreValues"⟩ =>
                  { explanation := "2018 年增加的倡导对象，不是对之前各版的回填。" }
        | PUNCT "，"
      | VERB .conj as virtue model virtueKind : NKind := .purpose  -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
        | VERB "提倡" =>
            model promoteVirtue : ObjectId := ⟨"cn.constitution.art24.promoteCivicVirtue"⟩ =>
              { explanation := "只表示提倡，不施加处罚。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的
            | VERB as virtues  -- AI 层级原文：动词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义
              | VERB  -- AI 层级原文：动词短语｜爱祖国
                | VERB "爱" =>
                    model loveCountry : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                      { explanation := "本支公德的行为，指向祖国。" }
                | NOUN "祖国" .obj =>
                    model homeland : ObjectId := ⟨"cn.constitution.art24.homeland"⟩ =>
                      { explanation := "独立的公德指向。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱人民
                | VERB "爱" =>
                    model lovePeople := civicAdvocacy.loveCountry =>
                      { explanation := "相同词仍须记录本处的对象人民。" }
                | NOUN "人民" .obj =>
                    use_term popularSovereignty.peopleTerm as peopleCareTarget =>
                      { explanation := "本支以人民为公德的对象。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱劳动
                | VERB "爱" => model loveWork := civicAdvocacy.loveCountry => { explanation := "作用于本支的劳动。" }
                | NOUN "劳动" .obj =>
                    model labor : ObjectId := ⟨"cn.constitution.art24.labor"⟩ =>
                      { explanation := "独立于爱科学的对象。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱科学
                | VERB "爱" => model loveScience := civicAdvocacy.loveCountry => { explanation := "作用于本支的科学。" }
                | NOUN "科学" .obj =>
                    model science : ObjectId := ⟨"cn.constitution.art24.science"⟩ =>
                      { explanation := "本处是提倡爱科学，不是奖励研究成果。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱社会主义
                | VERB "爱" =>
                    model loveSocialism := civicAdvocacy.loveCountry =>
                      { explanation := "作用于本支的社会主义。" }
                | NOUN "社会主义" .obj => model socialism := stateNature.ideology => { explanation := "第五项公德的对象。" }
            | PART "的" ,
                  { explanation := "限定提倡公德的五个方向。" }
          | NOUN "公德" =>
              model civicVirtue : ObjectId := ⟨"cn.constitution.art24.civicVirtue"⟩ =>
                  { explanation := "此项是国家提倡的公德，不产生个人制裁。" }
      | PUNCT "，"
      | VERB .conj as teachPublic model publicEducationKind : NKind := .duty
        -- AI 层级原文：动词短语｜在人民中进行爱国主义、集体主义和国际主义、共产主义的教育
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在人民中
          | ADP "在" ,
                { explanation := "引出群众范围，与中配对。" }
          | NOUN "人民" .obl =>
              use_term popularSovereignty.peopleTerm as audience =>
                { explanation := "第一组进行教育所面向的人民。" }
          | ADP "中" .case =>
              model inside : ObjectId := ⟨"cn.constitution.art24.withinPeople"⟩ =>
                { explanation := "与在共同限定第一组教育。" }
        | VERB "进行" =>
            model publicEducation : ObjectId := ⟨"cn.constitution.art24.publicEducation"⟩ =>
                { explanation := "在人民中开展本组教育内容。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义的教育
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜爱国主义、集体主义和国际主义、共产主义的
            | NOUN as publicTopics
              -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义
              | NOUN "爱国主义" =>
                  model patriotism : ObjectId := ⟨"cn.constitution.art24.patriotism"⟩ =>
                      { explanation := "本组教育内容之一，不是个人行为禁令。" }
              | PUNCT "、"
              | NOUN .conj as pairedTopics  -- AI 层级原文：名词短语｜集体主义和国际主义
                | NOUN "集体主义" =>
                    model collectivism : ObjectId := ⟨"cn.constitution.art24.collectivism"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。" }
                | CCONJ "和", { explanation := "集体主义与国际主义分别列明。" }
                | NOUN "国际主义" .conj =>
                    model internationalism : ObjectId := ⟨"cn.constitution.art24.internationalism"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。" }
              | PUNCT "、"
              | NOUN "共产主义" .conj =>
                  model communism : ObjectId := ⟨"cn.constitution.art24.communism"⟩ =>
                      { explanation := "本组教育内容之一，不是个人行为禁令。" }
            | PART "的" ,
                  { explanation := "限定第一组教育的内容。" }
          | NOUN "教育" =>
              model publicProgram : ObjectId := ⟨"cn.constitution.art24.publicEducationProgram"⟩ =>
                { explanation := "与四类教育内容共用。" }
      | PUNCT "，"
      | VERB .conj as teachMaterialism model materialistKind : NKind := .duty  -- AI 层级原文：动词短语｜进行辩证唯物主义和历史唯物主义的教育
        | VERB "进行" =>
            model materialistEducation : ObjectId := ⟨"cn.constitution.art24.materialistEducation"⟩ =>
                { explanation := "另一组教育，不把思想政策当作处罚依据。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义的教育
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜辩证唯物主义和历史唯物主义的
            | NOUN as doctrines  -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义
              | NOUN  -- AI 层级原文：名词短语｜辩证唯物主义
                | ADJ "辩证" .amod =>
                    model dialecticalAspect : ObjectId := ⟨"cn.constitution.art24.dialecticalAspect"⟩ =>
                      { explanation := "限定第一种唯物主义教育内容。" }
                | NOUN "唯物主义" =>
                    model dialectical : ObjectId := ⟨"cn.constitution.art24.dialectical"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。" }
              | CCONJ "和" ,
                    { explanation := "两类唯物主义各自作为教育内容。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜历史唯物主义
                | NOUN "历史" .compound =>
                    model historicalAspect : ObjectId := ⟨"cn.constitution.art24.historicalAspect"⟩ =>
                      { explanation := "限定另一种内容。" }
                | NOUN "唯物主义" =>
                    model historical : ObjectId := ⟨"cn.constitution.art24.historical"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。" }
            | PART "的" ,
                  { explanation := "限定第二组教育的内容。" }
          | NOUN "教育" =>
              model materialistProgram : ObjectId := ⟨"cn.constitution.art24.materialistProgram"⟩ =>
                { explanation := "与前组的内容分开。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜反对资本主义的、封建主义的和其他的腐朽思想
        | VERB "反对" =>
            model opposition : NKind := .purpose =>
              { explanation := "政策性反对不等于具体禁止某个人做某事，也不产生处罚依据。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜资本主义的、封建主义的和其他的腐朽思想
          | NOUN .adjunction .nmod as objectionKinds  -- AI 层级原文：名词短语·修饰｜资本主义的、封建主义的和其他的
            | NOUN  -- AI 层级原文：名词短语｜资本主义的
              | NOUN "资本主义" =>
                  model capitalist : ObjectId := ⟨"cn.constitution.art24.capitalistThoughtAspect"⟩ =>
                    { explanation := "限定思想，不直接判定某人的行为。" }
              | PART "的", { explanation := "限定资本主义的思想。" }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜封建主义的
              | NOUN "封建主义" =>
                  model feudal : ObjectId := ⟨"cn.constitution.art24.feudalThoughtAspect"⟩ =>
                    { explanation := "另一个政策反对类别，不直接处罚个人。" }
              | PART "的", { explanation := "限定封建主义的思想。" }
            | CCONJ "和", { explanation := "并列封建主义的与其他的腐朽思想。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他的
              | ADJ "其他" =>
                  model remainingThought : ObjectId := ⟨"cn.constitution.art24.otherThoughtAspect"⟩ =>
                    { explanation := "开放的其他类别，仍受腐朽一词限定。" }
              | PART "的", { explanation := "限定其他思想。" }
          | ADJ "腐朽" .amod =>
              model corrupt : ObjectId := ⟨"cn.constitution.art24.corruptCharacter"⟩ =>
                { explanation := "同时限定列举内容，不能按标签自动判定。" }
          | NOUN "思想" =>
              model corruptThought : ObjectId := ⟨"cn.constitution.art24.corruptThought"⟩ =>
                  { explanation := "反对的对象，不凭思想名称推出对个人的禁令。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicEducation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»
import CnLaw.Kernel.Syntax.Tree.Qualification

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.CivicEducation
private def articles24 := [GeneralPrinciple.article1,GeneralPrinciple.article2,EthnicRelations.article4,EconomicSystem.article6,article24]
private def sites24 := (HistoricalCorpus.checkedSites articles24 article24).getD []
#guard sites24.length == 12
#guard (sites24.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sites24.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sites24.filter (·.source.provision.paragraph == "2")).length == 6
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article24] article24).isSome

private def field24 (e : Edition) (owner name : Lean.Name) : Option ObjectId := do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key owner) e).toOption
  let q ← (query s name).toOption
  q.cursor.identity.orElse (fun _ => q.cursor.objectId.toOption)
private def present24 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key owner) e).toOption
  return (query s name).toOption.isSome).getD false
private def term24 (e : Edition) (owner name : Lean.Name) : Option (String × String) := do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key owner) e).toOption
  let term ← (s.term name).toOption
  return (term.spelling,s.record.site.source.provision.edition)
private def damaged24 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key owner) e).toOption
  let q ← (query s name).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with value := none, names := [], grammar.references := []} else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false

-- The controlled paths are selected by the actual host, not by an authored list.
-- This section requires controlled-targets-after-nominal-v4.patch and the
-- explicitly source-scoped distribution of 在城乡不同范围的群众中.
private def id24 (s : String) : ObjectId := ⟨"cn.constitution.art24." ++ s⟩
private def pathways24 (e : Edition) : Option (List (ObjectId × List ObjectId × List ObjectId)) := do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `buildCivicCulture) e).toOption
  let governing := (← (query s `buildCivicCulture.strengthen).toOption).cursor
  let frame ← governing.predication.toOption
  guard (frame.modality == some .duty && frame.subject.objectId.toOption == some ⟨"cn-prc"⟩)
  let methods ← frame.instrumentalComplements.toOption
  methods.mapM fun method => do
    let action ← method.predicate.objectId.toOption
    guard (method.subject.any (·.id == frame.subject.id))
    let targets ← method.targets.toOption
    let ids ← targets.mapM (·.head.objectId.toOption)
    let contexts ← method.obliques.mapM fun context => do
      let (_,participants) ← context.adposition .obl
      return (← participants.nominalHead.toOption).identity
    let contexts ← contexts.mapM id
    return (action,ids,contexts)
#guard History.supportedEditions.all fun e => pathways24 e == some [
  (id24 "promoteCivicTeaching",List.replicate 4 (id24 "civicEducation"),[]),
  (id24 "enact",[id24 "codes",id24 "conventions"],[id24 "communityParticipants"]),
  (id24 "implement",[id24 "codes",id24 "conventions"],[id24 "communityParticipants"])]
#guard History.supportedEditions.all fun e =>
  present24 e `civicAdvocacy `civicAdvocacy.advocate == (e == .amended2018) &&
  present24 e `civicAdvocacy `civicAdvocacy.coreValues == (e == .amended2018)
#guard (term24 .amended2004 `civicAdvocacy `civicAdvocacy.coreValuesTerm).isNone
#guard (term24 .amended2018 `civicAdvocacy `civicAdvocacy.coreValuesTerm).any (·.1 == "社会主义核心价值观")
#guard [`advocate,`valuesIdeology,`coreCharacter,`coreValues].all fun name =>
  damaged24 .amended2018 `civicAdvocacy (`civicAdvocacy ++ name)


-- Actual shared native pathway demands from selected source. No author-side
-- fold of the clauses or positional tuple of action categories is supplied.
private def state24 : ObjectId := ⟨"cn-prc"⟩
private def pathwayEvidence24 (e : Edition) (actor : ObjectId) (scope context : FactStatus)
    (qualify : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → FactStatus) : Option (List (ObjectId × ObjectId × FactStatus) × List (ObjectId × FactStatus)) := do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `buildCivicCulture) e).toOption
  let host := (← (query s `buildCivicCulture.strengthen).toOption).cursor
  let frame ← host.predication.toOption
  let paths ← (frame.instrumentalPathways (0 : Nat) actor).toOption
  let mut community := []
  let mut education := []
  for d in paths do
    let .instrumentalControl geometry := d.context.role | none
    let .participation method := d.method.role | none
    let .participation governing := d.governing.role | none
    let act ← method.predicate.identity
    let hostAct ← governing.predicate.identity
    guard (method.subject.identity == .object actor && governing.subject.identity == .object actor &&
      geometry.method == method.predicate && geometry.governor == governing.predicate)
    let facets ← d.method.participationQualificationDemands
    let hostFacets ← d.governing.participationQualificationDemands
    let contextStatus ← if geometry.contexts.isEmpty then pure .established else do
      let [actual] := geometry.contexts | none
      guard (actual.nominal.identity == id24 "communityParticipants" &&
        (actual.qualifications.map (·.member.identity)).contains (id24 "communityScope") &&
        (actual.qualifications.map (·.member.identity)).contains (id24 "urbanRuralApplicability") &&
        (actual.qualifications.map (·.member.identity)).contains (id24 "varyingCommunityScopes"))
      pure context
    let hostAssignments := hostFacets.map fun k => (k,match k.role with
      | .participationQualification q => qualify hostAct q.target.identity q.edge.member.identity
      | _ => .undetermined)
    let methodAssignments := facets.map fun k => (k,match k.role with
      | .participationQualification q => qualify act q.target.identity q.edge.member.identity
      | _ => .undetermined)
    let facts := [(d.context,contextStatus),(d.method,conduct act method.target.identity),
      (d.governing,.established)] ++ hostAssignments ++ methodAssignments
    let report ← d.report scope actor facts
    if act == id24 "promoteCivicTeaching" then
      let gov ← d.governing.qualifiedParticipationReport .established actor facts
      education := education ++ (facets.filterMap fun k => match k.role with
        | .participationQualification q => some (q.edge.member.identity,
          FactStatus.all [scope,contextStatus,gov.applicability,gov.observed,d.method.read facts,k.read facts])
        | _ => none)
    else community := community ++ [(act,method.target.identity,report.applicability.and report.observed)]
  return (community,education)
private def all24 : ObjectId → ObjectId → ObjectId → FactStatus := fun _ _ _ => .established
private def allActions24 : ObjectId → ObjectId → FactStatus := fun _ _ => .established
private def rowStatus24 (context enact execute member : FactStatus) :=
  (pathwayEvidence24 .enacted1982 state24 .established context all24
    (fun action _ => member.and (if action == id24 "enact" then enact else if action == id24 "implement" then execute else .undetermined))).map
    (fun rows => FactStatus.any (rows.1.map (·.2.2)))
#guard rowStatus24 .established .established .negated .established == some .established &&
  rowStatus24 .established .negated .established .established == some .established &&
  rowStatus24 .undetermined .established .established .established == some .undetermined
#guard (pathwayEvidence24 .enacted1982 state24 .established .established
  (fun action _ key => if action == id24 "strengthenCivilization" || key == id24 "discipline" then .established else .undetermined)
  allActions24).map (·.2) == some [(id24 "ideals",.undetermined),(id24 "ethics",.undetermined),
    (id24 "culture",.undetermined),(id24 "discipline",.established),(id24 "legalEducation",.undetermined)]
#guard (pathwayEvidence24 .enacted1982 state24 .established .established all24
  (fun a o => if a == id24 "enact" && o == id24 "conventions" then .established else .undetermined)).map
  (fun rows => rows.1.filter (·.2.2 == .established)) == some [(id24 "enact",id24 "conventions",.established)]
#guard (pathwayEvidence24 .enacted1982 state24 .established .established
  (fun action target key => if action == id24 "promoteCivicTeaching" && target == id24 "civicEducation" && key == id24 "legalEducation" then .undetermined else .established)
  allActions24).map (fun rows => rows.2.filter (·.2 == .undetermined)) == some [(id24 "legalEducation",.undetermined)]
#guard (pathwayEvidence24 .enacted1982 state24 .established .established all24
  (fun a o => .ofBool (a == id24 "implement" && o == id24 "conventions"))).map
  (fun rows => rows.1.filter (·.2.2 == .established)) == some [(id24 "implement",id24 "conventions",.established)]
#guard pathwayEvidence24 .enacted1982 ⟨"other"⟩ .established .established all24 allActions24 == some ([],[])
#guard (pathwayEvidence24 .enacted1982 state24 .established .undetermined all24 allActions24).any fun rows =>
  rows.2.length == 5 && rows.2.all (·.2 == .established) && rows.1.length == 4 && rows.1.all (·.2.2 == .undetermined)
#guard (pathwayEvidence24 .enacted1982 state24 .established .established
  (fun action target key => if action == id24 "strengthenCivilization" && target == id24 "civilizationConstruction" && key == id24 "spiritualAspect" then .undetermined else .established)
  allActions24).any fun rows => rows.2.all (·.2 == .undetermined) && rows.1.all (·.2.2 == .undetermined)
#guard History.supportedEditions.all fun e =>
  (pathwayEvidence24 e state24 .established .established all24 allActions24).any (fun rows =>
    rows.1.length == 4 && rows.2.length == 5 && rows.1.all (·.2.2 == .established) && rows.2.all (·.2 == .established))


-- The policy review exposes each actual topic or relative target separately;
-- it does not turn a policy purpose into a prohibition or penalty.
private def advocacyRows24 (e : Edition) (actor : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → FactStatus) :
    Option (List (NKind × ObjectId × FactStatus)) := do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `civicAdvocacy) e).toOption
  let field := fun name => (query s (`civicAdvocacy ++ name)).toOption.map (·.cursor)
  let mut rows := []
  if let some advocate := field `advocate then
    let frame ← advocate.predication.toOption
    let kind ← frame.modality
    let action ← advocate.objectId.toOption
    let (object,edges) ← frame.object.qualifiedConditionObject.toOption
    if (← frame.subject.objectId.toOption) != actor then return []
    rows := [(kind,object.identity,FactStatus.all (edges.map (fun edge => observe action object.identity edge.member.identity)))]
  let virtue ← field `promoteVirtue
  let frame ← virtue.predication.toOption
  if (← frame.subject.objectId.toOption) != actor then return []
  let kind ← frame.modality
  let action ← virtue.objectId.toOption
  let [acl] ← (frame.object.nominalDependents (· == .acl)).toOption | none
  let clauses ← acl.relativePredications.toOption
  for relative in clauses do
    let some obj := relative.object | none
    let (target,_) ← obj.qualifiedConditionObject.toOption
    let love ← relative.predicate.objectId.toOption
    rows := rows ++ [(kind,target.identity,observe action target.identity love)]
  for (actionName,topicName) in [(`publicEducation,`publicTopics),(`materialistEducation,`doctrines)] do
    let verb ← field actionName
    let frame ← verb.predication.toOption
    let kind ← frame.modality
    let action ← verb.objectId.toOption
    let topic ← field topicName
    guard (frame.object.node.start ≤ topic.node.start && topic.id ≤ frame.object.id)
    let targets ← topic.nominalGroupQualifications.toOption
    let content ← (verb.predicateContentFor none).toOption
    let context ← content.obliques.mapM fun oblique => do
      let (_,nominal) ← oblique.adposition .obl
      let (head,_) ← nominal.qualifiedConditionObject.toOption
      let parts ← oblique.children
      let [marker] := parts.filter (fun c => c.node.row.grammar.dependency == some .case) | none
      let inside ← marker.objectId.toOption
      return observe action head.identity inside
    rows := rows ++ targets.map (fun (head,edges) => (kind,head.identity,
      FactStatus.all (context ++ edges.map (fun edge => observe action head.identity edge.member.identity))))
  let opposition ← field `opposition
  let frame ← opposition.predication.toOption
  let kind ← frame.modality
  let object ← (← frame.object.nominalHead.toOption).objectId.toOption
  let topics ← field `objectionKinds
  let members ← topics.nominalGroupQualifications.toOption
  let corrupt ← field `corrupt
  let corruption ← corrupt.objectId.toOption
  guard (frame.object.node.start ≤ topics.node.start && topics.id ≤ frame.object.id &&
    corrupt.node.row.grammar.dependency == some .amod)
  return rows ++ members.map (fun (head,_) => (kind,head.identity,observe object head.identity corruption))
#guard (advocacyRows24 .amended2004 state24 all24).any (fun rows => !rows.any (·.2.1 == id24 "coreValues"))
#guard (advocacyRows24 .amended2018 state24 all24).any (fun rows => rows.length == 15 &&
  rows.contains (.purpose,id24 "coreValues",.established) && rows.all (fun row => row.1 != .prohibition && row.1 != .penalty))
#guard (advocacyRows24 .amended2018 state24 (fun action object property =>
  if action == id24 "advocateCoreValues" && object == id24 "coreValues" && [id24 "coreCharacter",(field24 .amended2018 `civicAdvocacy `civicAdvocacy.valuesIdeology).getD ⟨"test.unresolved"⟩].contains property then .established
  else if action == id24 "corruptThought" && object == id24 "feudalThoughtAspect" && property == id24 "corruptCharacter" then .undetermined
  else .negated)).any (fun rows => rows.contains (.purpose,id24 "feudalThoughtAspect",.undetermined) &&
  rows.all (fun row => row.1 != .prohibition && row.1 != .penalty))
#guard History.supportedEditions.all fun e =>
  advocacyRows24 e ⟨"other"⟩ all24 == some [] &&
  (advocacyRows24 e state24 (fun action _ key =>
    if action == id24 "publicEducation" && key == id24 "withinPeople" then .undetermined
    else if action == id24 "materialistEducation" && key == id24 "historicalAspect" then .negated else .established)).any (fun rows =>
      rows.length == (if e == .amended2018 then 15 else 14) &&
      (rows.filter (·.2.2 == .undetermined)).map (·.2.1) == [id24 "patriotism",id24 "collectivism",id24 "internationalism",id24 "communism"] &&
      rows.filter (·.2.2 == .negated) == [(.duty,id24 "historical",.negated)] &&
      rows.contains (.duty,id24 "dialectical",.established))
-- The two uses of 人民 refer to one expressly cited legal object, but
-- have different source occurrences and governing legal activity.
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `civicAdvocacy) e).toOption
  let field := fun n => (query s (`civicAdvocacy ++ n)).toOption.map Hit.cursor
  let care ← field `peopleCareTarget
  let audience ← field `audience
  let loves ← field `lovePeople
  let teaching ← field `publicEducation
  let a ← (care.resolve `popularSovereignty.peopleTerm).toOption
  let b ← (audience.resolve `popularSovereignty.peopleTerm).toOption
  return care.id != audience.id && loves.id != teaching.id &&
    care.node.row.grammar.dependency == some .obj && audience.node.row.grammar.dependency == some .obl &&
    a.targetKey == GeneralPrinciple.article2.key `popularSovereignty && a.targetKey == b.targetKey &&
    a.origin.id == b.origin.id && care.objectId.toOption == some ⟨"cn.constitution.people"⟩ &&
    audience.objectId.toOption == care.objectId.toOption &&
    (loves.parent?).any (fun p => (p.role .obj).any (fun object => object.id == care.id))).getD false
#guard [id24 "homeland",(⟨"cn.constitution.people"⟩ : ObjectId),id24 "labor",id24 "science"].all fun missing =>
  (advocacyRows24 .amended2018 state24 (fun action target _facet =>
    if action == id24 "promoteCivicVirtue" && target == missing && _facet == id24 "civicCare" then .undetermined else .established)).any
    (fun rows => rows.filter (·.2.2 != .established) == [(.purpose,missing,.undetermined)])


#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `buildCivicCulture) e).toOption
  let rows := s.record.tree.rows
  guard (rows.any (fun r => r.grammar.dependency == some .xcomp && r.grammar.details.controlledSubject))
  let wrong := rows.map fun r => if r.grammar.dependency == some .xcomp then
    {r with grammar.dependency := some .obj} else r
  let unbound := rows.map fun r => if r.grammar.dependency == some .xcomp then
    {r with grammar.details.controlledSubject := false} else r
  let wc ← certify wrong
  let uc ← certify unbound
  return wc.index.text == s.record.tree.index.text && uc.index.text == s.record.tree.index.text &&
    !validate s s.record.site wrong && !validate s s.record.site unbound).getD false

private def schoolQualifications24 (e : Edition) : Option (List (ObjectId × List ObjectId)) := do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `buildCivicCulture) e).toOption
  let host := (← (query s `buildCivicCulture.strengthen).toOption).cursor
  let frame ← host.predication.toOption
  let methods ← frame.instrumentalComplements.toOption
  let school := methods.filter (fun m => m.predicate.identity == some (id24 "promoteCivicTeaching"))
  let [school] := school | none
  let rows ← school.object.nominalGroupQualifications.toOption
  return rows.map (fun (head,edges) => (head.identity,edges.map (·.member.identity)))
#guard History.supportedEditions.all fun e => schoolQualifications24 e == some [
  (id24 "civicEducation",[id24 "ideals"]),(id24 "civicEducation",[id24 "ethics"]),
  (id24 "civicEducation",[id24 "culture"]),(id24 "civicEducation",[id24 "discipline",id24 "legalEducation"])]

-- Exact retained version/occurrence credential. Equal printed source is not authorization.
private def swap24 (e : Edition) (left right : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `civicAdvocacy) e).toOption
  let l ← (query s (`civicAdvocacy ++ left)).toOption
  let r ← (query s (`civicAdvocacy ++ right)).toOption
  let rows := s.record.tree.rows.mapIdx fun i row =>
    if i == l.id then {row with names := r.node.row.names} else
    if i == r.id then {row with names := l.node.row.names} else row
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false
#guard History.supportedEditions.all fun e =>
  [(`publicEducation,`materialistEducation),(`dialectical,`historical),
    (`dialecticalAspect,`historicalAspect),(`publicProgram,`materialistProgram)].all
    (fun (l,r) => swap24 e l r)
#guard (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let current ← (db.atEdition (article24.key `civicAdvocacy) .amended2018).toOption
  return (History.supportedEditions.dropLast.all fun e =>
    ((db.atEdition (article24.key `civicAdvocacy) e).toOption).any fun earlier =>
      validate earlier earlier.record.site earlier.record.tree.rows &&
      !validate earlier earlier.record.site current.record.tree.rows &&
      !validate current current.record.site earlier.record.tree.rows &&
      (term24 e `civicAdvocacy `civicAdvocacy.coreValuesTerm).isNone)).getD false

#guard [id24 "coreCharacter",(field24 .amended2018 `civicAdvocacy `civicAdvocacy.valuesIdeology).getD ⟨"test.unresolved"⟩].all fun missing =>
  (advocacyRows24 .amended2018 state24 (fun action target facet =>
    if action == id24 "advocateCoreValues" && target == id24 "coreValues" && facet == missing then .undetermined
    else .established)).any fun rows =>
      rows.filter (·.2.2 != .established) == [(.purpose,id24 "coreValues",.undetermined)]
#guard (show Option Bool from do
  let ideology ← field24 .amended2018 `civicAdvocacy `civicAdvocacy.socialism
  return (advocacyRows24 .amended2018 state24 (fun action target facet =>
    if action == id24 "promoteCivicVirtue" && target == ideology && facet == id24 "civicCare" then .undetermined
    else .established)).any fun rows =>
      rows.filter (·.2.2 != .established) == [(.purpose,ideology,.undetermined)]).getD false


#guard (advocacyRows24 .amended2018 state24 (fun action target facet =>
  if action == id24 "advocateCoreValues" && target == id24 "coreValues" &&
      [id24 "coreCharacter",(field24 .amended2018 `civicAdvocacy `civicAdvocacy.valuesIdeology).getD ⟨"test.unresolved"⟩].contains facet then .established
  else if action == id24 "corruptThought" && target == id24 "feudalThoughtAspect" && facet == id24 "corruptCharacter" then .undetermined
  else .negated)).any fun rows =>
    rows.contains (.purpose,id24 "coreValues",.established) &&
    rows.contains (.purpose,id24 "feudalThoughtAspect",.undetermined) &&
    rows.all (fun row => row.1 != .prohibition && row.1 != .penalty)


#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles24).toOption
  let s ← (db.atEdition (article24.key `civicAdvocacy) e).toOption
  let get := fun n => (query s (`civicAdvocacy ++ n)).toOption.map Hit.cursor
  let publicEducation ← get `publicEducation
  let materialist ← get `materialistEducation
  let opposition ← get `opposition
  let virtues ← get `promoteVirtue
  let publicFrame ← publicEducation.predication.toOption
  let materialistFrame ← materialist.predication.toOption
  let oppositionFrame ← opposition.predication.toOption
  let virtuesFrame ← virtues.predication.toOption
  let publicTopics ← get `publicTopics
  let doctrines ← get `doctrines
  let p ← publicTopics.nominalGroupQualifications.toOption
  let m ← doctrines.nominalGroupQualifications.toOption
  let object ← oppositionFrame.object.nominalHead.toOption
  return publicFrame.modality == some .duty && materialistFrame.modality == some .duty &&
    oppositionFrame.modality == some .purpose && virtuesFrame.modality == some .purpose &&
    object.identity == some (id24 "corruptThought") &&
    publicFrame.object.node.start ≤ publicTopics.node.start && publicTopics.id ≤ publicFrame.object.id &&
    materialistFrame.object.node.start ≤ doctrines.node.start && doctrines.id ≤ materialistFrame.object.id &&
    p.map (fun (head,_) => head.identity) == [id24 "patriotism",id24 "collectivism",id24 "internationalism",id24 "communism"] &&
    m.map (fun (head,_) => head.identity) == [id24 "dialectical",id24 "historical"]).getD false

CNLAW-END-TESTS -/
