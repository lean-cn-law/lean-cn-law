import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法总纲：精神文明建设与公德教育

区分建设的两组途径与第二款倡导、教育、反对思想的国家职责。
2018 年只在第二款句内增加核心价值观的倡导；不把政策表述转成对个人的禁令或处罚。
-/
namespace CnLaw.Semantics.Constitution.CivicEducation

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature popularSovereignty)
open CnLaw.Semantics.Constitution.EthnicRelations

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
          | NOUN  -- AI 层级原文：名词短语｜守则、公约
            | NOUN "守则" =>
                model codes : ObjectId := ⟨"cn.constitution.art24.codes"⟩ =>
                    { explanation := "规范对象之一，不从此授予罚则权限。" }
            | PUNCT "、"
            | NOUN "公约" .conj =>
                model conventions : ObjectId := ⟨"cn.constitution.art24.conventions"⟩ =>
                    { explanation := "与守则分别核对，不等同于法律。" }
        , { description := "城乡群众只限定本组途径；制定执行实际主体受国家主体控制。", controlledSubject := true }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜加强社会主义精神文明的建设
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
      , { formalization := fun node =>
            model modality : NKind := .duty => node }
    | PUNCT "。"

  | S civicAdvocacy source 24 "2"
    -- AI 层级原文：句子｜国家提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想。
      ({ conclusion := "国家提倡公德、开展教育并反对腐朽思想；2018 年在同一句增列核心价值观的倡导。"
         scopeNote := "在人民中就近限定第一组教育；第二组独立取证。反对思想不直接设定个人禁令或制裁。"
         value := some (state, advocacy.map Prod.fst, opposition, policies state,
           [(publicEducation, publicTopics), (materialistEducation, doctrines.map Prod.snd)], assess state) })
    | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "本句中的倡导、教育与反对等均为国家政策层面的事项。" }
    | VERB model policies :=
      -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德，在人民中进行爱国主义、集体主义和国际主义、共产主义的教育，进行辩证唯物主义和历史唯物主义的教育，反对资本主义的、封建主义的和其他的腐朽思想
        (fun (holder : ObjectId) (actor : ObjectId) =>
          if actor == holder then
            (advocacy.map Prod.fst).toList.map (fun value => (NKind.purpose, value)) ++
              [(NKind.purpose, virtue.subject), (NKind.duty, publicEducation),
               (NKind.duty, materialistEducation), (opposition, corruptThought)]
          else [])
      model assess :=
        (fun (holder : ObjectId) (actor : ObjectId) (evidence : ObjectId → ObjectId → ObjectId → FactStatus) =>
          if actor != holder then [] else
          advocacy.toList.map (fun (target, assess) => (NKind.purpose, target, assess evidence)) ++
          virtue.property.map (fun (act, target) => (NKind.purpose, target, evidence promoteVirtue target act)) ++
          publicTopics.map (fun topic => (NKind.duty, topic, teachPublic evidence topic)) ++
          both (teachMaterialism evidence) doctrines ++
          objectionKinds.map (fun kind =>
            (opposition, kind, evidence corruptThought kind corrupt)))
      | VERB retained_from .amended2018 model advocacy :=  -- AI 层级原文：动词短语｜倡导社会主义核心价值观，
          (coreValues, fun (evidence : ObjectId → ObjectId → ObjectId → FactStatus) =>
            (evidence advocate coreValues coreCharacter).and (evidence advocate coreValues valuesIdeology))
        | VERB "倡导" =>
            model advocate : ObjectId := ⟨"cn.constitution.art24.advocateCoreValues"⟩ =>
              { explanation := "2018 年新加的行为，不替换各版共有的提倡公德。" }
        | NOUN export_term coreValuesTerm  -- AI 层级原文：名词短语｜社会主义核心价值观
          | NOUN "社会主义" =>
              model valuesIdeology := stateNature.ideology =>
                { explanation := "限定本句所倡导的价值观。" }
          | ADJ "核心" =>
              model coreCharacter : ObjectId := ⟨"cn.constitution.art24.coreCharacter"⟩ =>
                { explanation := "限定价值观的层级，不指代整款其余教育活动。" }
          | NOUN "价值观" =>
              model coreValues : ObjectId := ⟨"cn.constitution.art24.coreValues"⟩ =>
                  { explanation := "2018 年增加的倡导对象，不是对之前各版的回填。" }
        | PUNCT "，"
      | VERB .conj model virtue :=  -- AI 层级原文：动词短语｜提倡爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
          (virtueScope civicVirtue virtues)
        | VERB "提倡" =>
            model promoteVirtue : ObjectId := ⟨"cn.constitution.art24.promoteCivicVirtue"⟩ =>
              { explanation := "只表示提倡，不施加处罚。" }
        | NOUN  -- AI 层级原文：名词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的公德
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义的
            | VERB as virtues  -- AI 层级原文：动词短语｜爱祖国、爱人民、爱劳动、爱科学、爱社会主义
              | VERB  -- AI 层级原文：动词短语｜爱祖国
                | VERB "爱" =>
                    model loveCountry : ObjectId := ⟨"cn.constitution.art24.civicCare"⟩ =>
                      { explanation := "本支公德的行为，指向祖国。" }
                | NOUN "祖国" =>
                    model homeland : ObjectId := ⟨"cn.constitution.art24.homeland"⟩ =>
                      { explanation := "独立的公德指向。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱人民
                | VERB "爱" =>
                    model lovePeople := civicAdvocacy.loveCountry =>
                      { explanation := "相同词仍须记录本处的对象人民。" }
                | NOUN "人民" =>
                    use_term popularSovereignty.peopleTerm =>
                      model peopleCareTarget : ObjectId := ⟨"cn.constitution.art24.peopleCareTarget"⟩ =>
                          { explanation := "本支以人民为公德的对象。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱劳动
                | VERB "爱" => model loveWork := civicAdvocacy.loveCountry => { explanation := "作用于本支的劳动。" }
                | NOUN "劳动" =>
                    model labor : ObjectId := ⟨"cn.constitution.art24.labor"⟩ =>
                      { explanation := "独立于爱科学的对象。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱科学
                | VERB "爱" => model loveScience := civicAdvocacy.loveCountry => { explanation := "作用于本支的科学。" }
                | NOUN "科学" =>
                    model science : ObjectId := ⟨"cn.constitution.art24.science"⟩ =>
                      { explanation := "本处是提倡爱科学，不是奖励研究成果。" }
              | PUNCT "、"
              | VERB .conj  -- AI 层级原文：动词短语｜爱社会主义
                | VERB "爱" =>
                    model loveSocialism := civicAdvocacy.loveCountry =>
                      { explanation := "作用于本支的社会主义。" }
                | NOUN "社会主义" => model socialism := stateNature.ideology => { explanation := "第五项公德的对象。" }
            | PART "的" =>
                model virtueScope : (ObjectId → List (ObjectId × ObjectId) →
                  PropertyAttribution ObjectId (List (ObjectId × ObjectId))) := PropertyAttribution.mk =>
                  { explanation := "限定提倡公德的五个方向。" }
          | NOUN "公德" =>
              model civicVirtue : ObjectId := ⟨"cn.constitution.art24.civicVirtue"⟩ =>
                  { explanation := "此项是国家提倡的公德，不产生个人制裁。" }
      | PUNCT "，"
      | VERB .conj model teachPublic :=
        -- AI 层级原文：动词短语｜在人民中进行爱国主义、集体主义和国际主义、共产主义的教育
          (fun (evidence : ObjectId → ObjectId → ObjectId → FactStatus) (topic : ObjectId) =>
            let group := among audience inside
            let program := subjectScope publicProgram topic
            (evidence publicEducation program.subject program.property).and
              (evidence publicEducation group.subject group.property))
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在人民中
          | ADP "在" =>
              model among : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) := PropertyAttribution.mk =>
                { explanation := "引出群众范围，与中配对。" }
          | NOUN "人民" =>
              use_term popularSovereignty.peopleTerm as audience =>
                { explanation := "第一组进行教育所面向的人民。" }
          | ADP "中" =>
              model inside : ObjectId := ⟨"cn.constitution.art24.withinPeople"⟩ =>
                { explanation := "与在共同限定第一组教育。" }
        | VERB "进行" =>
            model publicEducation : ObjectId := ⟨"cn.constitution.art24.publicEducation"⟩ =>
                { explanation := "在人民中开展本组教育内容。" }
        | NOUN  -- AI 层级原文：名词短语｜爱国主义、集体主义和国际主义、共产主义的教育
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜爱国主义、集体主义和国际主义、共产主义的
            | NOUN model publicTopics := (patriotism :: (pairedTopics ++ [communism]))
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
            | PART "的" =>
                model subjectScope : (ObjectId → ObjectId → PropertyAttribution ObjectId ObjectId) :=
                  PropertyAttribution.mk =>
                  { explanation := "限定第一组教育的内容。" }
          | NOUN "教育" =>
              model publicProgram : ObjectId := ⟨"cn.constitution.art24.publicEducationProgram"⟩ =>
                { explanation := "与四类教育内容共用。" }
      | PUNCT "，"
      | VERB .conj model teachMaterialism :=  -- AI 层级原文：动词短语｜进行辩证唯物主义和历史唯物主义的教育
          (fun (evidence : ObjectId → ObjectId → ObjectId → FactStatus) (aspect topic : ObjectId) =>
            let program := doctrineScope materialistProgram topic
            (evidence materialistEducation program.subject program.property).and
              (evidence materialistEducation topic aspect))
        | VERB "进行" =>
            model materialistEducation : ObjectId := ⟨"cn.constitution.art24.materialistEducation"⟩ =>
                { explanation := "另一组教育，不把思想政策当作处罚依据。" }
        | NOUN  -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义的教育
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜辩证唯物主义和历史唯物主义的
            | NOUN as doctrines  -- AI 层级原文：名词短语｜辩证唯物主义和历史唯物主义
              | NOUN  -- AI 层级原文：名词短语｜辩证唯物主义
                | ADJ "辩证" =>
                    model dialecticalAspect : ObjectId := ⟨"cn.constitution.art24.dialecticalAspect"⟩ =>
                      { explanation := "限定第一种唯物主义教育内容。" }
                | NOUN "唯物主义" =>
                    model dialectical : ObjectId := ⟨"cn.constitution.art24.dialectical"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。" }
              | CCONJ "和" =>
                  model both : ((ObjectId → ObjectId → FactStatus) → List (ObjectId × ObjectId) →
                    List (NKind × ObjectId × FactStatus)) :=
                  (fun assess pairs => pairs.map fun (aspect, topic) => (NKind.duty, topic, assess aspect topic)) =>
                    { explanation := "两类唯物主义各自作为教育内容。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜历史唯物主义
                | NOUN "历史" =>
                    model historicalAspect : ObjectId := ⟨"cn.constitution.art24.historicalAspect"⟩ =>
                      { explanation := "限定另一种内容。" }
                | NOUN "唯物主义" =>
                    model historical : ObjectId := ⟨"cn.constitution.art24.historical"⟩ =>
                        { explanation := "本组教育内容之一，不是个人行为禁令。" }
            | PART "的" =>
                model doctrineScope := civicAdvocacy.subjectScope =>
                  { explanation := "限定第二组教育的内容。" }
          | NOUN "教育" =>
              model materialistProgram : ObjectId := ⟨"cn.constitution.art24.materialistProgram"⟩ =>
                { explanation := "与前组的内容分开。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜反对资本主义的、封建主义的和其他的腐朽思想
        | VERB "反对" =>
            model opposition : NKind := .purpose =>
              { explanation := "政策性反对不等于具体禁止某个人做某事，也不产生处罚依据。" }
        | NOUN  -- AI 层级原文：名词短语｜资本主义的、封建主义的和其他的腐朽思想
          | NOUN .adjunction as objectionKinds  -- AI 层级原文：名词短语·修饰｜资本主义的、封建主义的和其他的
            | NOUN  -- AI 层级原文：名词短语｜资本主义的
              | NOUN "资本主义" =>
                  model capitalist : ObjectId := ⟨"cn.constitution.art24.capitalistThoughtAspect"⟩ =>
                    { explanation := "限定思想，不直接判定某人的行为。" }
              | PART "的", { explanation := "限定资本主义的思想。", value := .term civicAdvocacy.subjectScope }
            | PUNCT "、"
            | NOUN .conj  -- AI 层级原文：名词短语｜封建主义的
              | NOUN "封建主义" =>
                  model feudal : ObjectId := ⟨"cn.constitution.art24.feudalThoughtAspect"⟩ =>
                    { explanation := "另一个政策反对类别，不直接处罚个人。" }
              | PART "的", { explanation := "限定封建主义的思想。", value := .term civicAdvocacy.subjectScope }
            | CCONJ "和", { explanation := "并列封建主义的与其他的腐朽思想。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜其他的
              | ADJ "其他" =>
                  model remainingThought : ObjectId := ⟨"cn.constitution.art24.otherThoughtAspect"⟩ =>
                    { explanation := "开放的其他类别，仍受腐朽一词限定。" }
              | PART "的", { explanation := "限定其他思想。", value := .term civicAdvocacy.subjectScope }
          | ADJ "腐朽" =>
              model corrupt : ObjectId := ⟨"cn.constitution.art24.corruptCharacter"⟩ =>
                { explanation := "同时限定列举内容，不能按标签自动判定。" }
          | NOUN "思想" =>
              model corruptThought : ObjectId := ⟨"cn.constitution.art24.corruptThought"⟩ =>
                  { explanation := "反对的对象，不凭思想名称推出对个人的禁令。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CivicEducation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«024-CivicEducation»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CivicEducation

-- Case observations for actual semantic participants and facets;
-- no author-side mapping of source operands.
open buildCivicCulture in
private def context24 (state : FactStatus) (frame : SourcePredicateFrame)
    (argument : SourceArgumentBinding) : FactStatus :=
  match argument.role, argument.nominalFrames with
  | .obl, [nominal] =>
    if [enact,implement].contains (frame.predicate.getD strengthen) &&
      nominal.head == participants &&
      nominal.qualifiers == [localScope,urbanRural,scopeDiversity] then state
    else .undetermined
  | _, _ => .undetermined

open buildCivicCulture in
private def native24 (edition : Edition) (actor : ObjectId) (scope context : FactStatus)
    (evidence : ObjectId → ObjectId → ObjectId → FactStatus)
    (conduct : ObjectId → ObjectId → FactStatus) : Option (List InstrumentalPathwayReport) := do
  let [source] := (article24.nativeSourcesAt edition).filter (fun src => src.reading.source.provision.paragraph == "1") | none
  let facts : InstrumentalPathwaysCase := {
    party := actor
    scope := scope
    governing := fun frame target =>
      match frame.predicate with
      | some action => FactStatus.all (target.qualifications.map (fun edge =>
          evidence action target.head edge.modifier.value))
      | none => .undetermined
    context := fun frame argument _ => context24 context frame argument
    performed := fun frame target =>
      frame.predicate.map (fun action => conduct action target.head) |>.getD .undetermined
    qualification := fun frame _ edge =>
      frame.predicate.map (fun action => evidence action edge.governed.value edge.modifier.value) |>.getD .undetermined }
  (source.instrumentalPathways facts).toOption

open buildCivicCulture in
private def educationRows24 (reports : List InstrumentalPathwayReport) : List (ObjectId × FactStatus) :=
  (reports.filter (fun r => r.frame.predicate == some popularize)).flatMap fun report =>
    report.targets.flatMap fun target =>
      target.qualifications.filterMap fun observed =>
        observed.member.value.map (fun key => (key,observed.status))

open buildCivicCulture in
private def communityRows24 (reports : List InstrumentalPathwayReport) :
    List (ObjectId × ObjectId × FactStatus) :=
  reports.flatMap fun report =>
    match report.frame.predicate with
    | some action => if [enact,implement].contains action then
        report.targets.map (fun target => (action,target.target.head,target.observation)) else []
    | none => []

open buildCivicCulture in
#guard (native24 .enacted1982 state .established .established (fun _ _ _ => .established)
    (fun _ _ => .established)).any fun reports =>
  (reports.find? (fun report => report.frame.predicate == some popularize)).any (fun report =>
    report.targets.map (fun row => (row.target.head,row.target.qualifiers)) ==
    [(idealEducation,[ideals]),(ethicsEducation,[ethics]),(culturalEducation,[culture]),
      (sharedEducation,[discipline,legalEducation])])

private def sentences := article24.reviewProjection.get.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

private def civic := buildCivicCulture.model.expected
#guard buildCivicCulture.modality == .duty
open buildCivicCulture in
#guard
  let status := fun (context a b member : FactStatus) =>
    (native24 .enacted1982 state .established context (fun _ _ _ => .established)
      (fun action _ => member.and (if action == enact then a else if action == implement then b
        else .undetermined))).map (fun rows => FactStatus.any ((communityRows24 rows).map (·.2.2)))
  status .established .established .negated .established == some .established &&
  status .established .negated .established .established == some .established &&
  status .undetermined .established .established .established == some .undetermined

#guard (civicAdvocacy.modelAt .amended2004).any (fun m => m.expected.2.1.isNone && m.expected.2.2.1 == .purpose)
#guard (civicAdvocacy.modelAt .amended2018).any (fun m =>
  m.expected.2.1 == some civicAdvocacy.coreValues && m.expected.2.2.1 == .purpose)

open buildCivicCulture in
#guard (native24 .enacted1982 state .established .established
  (fun action _ key => if action == strengthen || key == discipline then .established else .undetermined)
  (fun _ _ => .established)).any fun reports =>
  educationRows24 reports ==
    [(ideals,.undetermined),(ethics,.undetermined),(culture,.undetermined),
      (discipline,.established),(legalEducation,.undetermined)]
open buildCivicCulture in
#guard (native24 .enacted1982 state .established .established (fun _ _ _ => .established)
  (fun a o => if a == enact && o == conventions then .established else .undetermined)).any fun reports =>
  (communityRows24 reports).filter (fun row => row.2.2 == .established) ==
    [(enact,conventions,.established)]

private def policies (e : Edition) :=
  (civicAdvocacy.modelAt e).map fun m => m.expected.2.2.2.1 civicAdvocacy.state

#guard (policies .amended2004).any (fun rows => !(rows.any (·.2 == civicAdvocacy.coreValues)))
#guard (policies .amended2018).any (fun rows =>
  rows.contains (.purpose, civicAdvocacy.coreValues) &&
  rows.contains (.purpose, civicAdvocacy.corruptThought) &&
  rows.all (fun row => row.1 != .prohibition && row.1 != .penalty))
#guard (civicAdvocacy.modelAt .amended2018).any (fun m => m.expected.2.2.2.2.1 ==
  [(civicAdvocacy.publicEducation, [civicAdvocacy.patriotism, civicAdvocacy.collectivism,
    civicAdvocacy.internationalism, civicAdvocacy.communism]),
   (civicAdvocacy.materialistEducation, [civicAdvocacy.dialectical, civicAdvocacy.historical])])

#guard !(civicAdvocacy.termOccurrencesAt .amended2004).any (·.spelling == "社会主义核心价值观")
#guard (civicAdvocacy.termOccurrencesAt .amended2018).any (fun e =>
  e.declaresTerm && e.spelling == "社会主义核心价值观")

private def eraseCoreValueModel (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let changed := match label with
      | .terminal cate token =>
        if token.text == "价值观" then .terminal { cate with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node changed children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun tree =>
  let bad := eraseCoreValueModel tree
  (tree.components.map (·.text)) == (bad.components.map (·.text)) &&
  (civicAdvocacy.retainedSource.evaluate .amended2018 bad).isNone

open buildCivicCulture in
#guard (native24 .enacted1982 state .established .established
  (fun action school subject =>
    if action == popularize && school == sharedEducation && subject == legalEducation then .undetermined
    else .established) (fun _ _ => .established)).any fun reports =>
  (educationRows24 reports).filter (·.2 == .undetermined) == [(legalEducation,.undetermined)]

open buildCivicCulture in
#guard (native24 .enacted1982 state .established .established
  (fun _ _ _ => .established) (fun action kind =>
    if action == implement && kind == conventions then .established else .negated)).any fun reports =>
  (communityRows24 reports).filter (·.2.2 == .established) == [(implement,conventions,.established)]

private def detailedCivic (edition : Edition) :=
  (civicAdvocacy.modelAt edition).map fun m => m.expected.2.2.2.2.2 civicAdvocacy.state (fun action object property =>
      if action == civicAdvocacy.advocate && object == civicAdvocacy.coreValues &&
        [civicAdvocacy.coreCharacter, civicAdvocacy.valuesIdeology].contains property then .established
      else if action == civicAdvocacy.corruptThought && object == civicAdvocacy.feudal &&
        property == civicAdvocacy.corrupt then .undetermined else .negated)

#guard (detailedCivic .amended2004).any
  (fun all => !(all.any (fun row => row.2.1 == civicAdvocacy.coreValues)))
#guard (detailedCivic .amended2018).any
  (fun all => all.contains (.purpose, civicAdvocacy.coreValues, .established) &&
    all.contains (.purpose, civicAdvocacy.feudal, .undetermined) &&
    all.all (fun row => row.1 != .prohibition && row.1 != .penalty))

private def unbindCivicWord (key : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == key) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | other => other
    RoseTree.node result children
#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun original =>
  let changed := unbindCivicWord `advocate original
  (changed.components.map (·.text)) == (original.components.map (·.text)) &&
    (civicAdvocacy.retainedSource.evaluate .amended2018 changed).isNone

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation

private def swapCivicKeys (left right : Lean.Name) (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        let changed := category.anchor.map fun (anchor : CnLaw.Syntax.Anchor) =>
          if anchor.slot == left then { anchor with slot := right }
          else if anchor.slot == right then { anchor with slot := left } else anchor
        .terminal { category with anchor := changed } token
      | other => other
    RoseTree.node result children

private def civicEditions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]

#guard civicEditions.all fun edition =>
  ((civicAdvocacy.retainedSyntax edition).join).any fun tree =>
    [(`publicEducation, `materialistEducation), (`dialectical, `historical),
     (`dialecticalAspect, `historicalAspect), (`publicProgram, `materialistProgram)].all fun (left, right) =>
      let changed := swapCivicKeys left right tree
      (changed.components.map (·.text)) == (tree.components.map (·.text)) &&
        (civicAdvocacy.retainedSource.evaluate edition changed).isNone

#guard ((civicAdvocacy.retainedSyntax .amended2018).join).any fun current =>
  [`advocate, `valuesIdeology, `coreCharacter, `coreValues].all (fun key =>
    (civicAdvocacy.retainedSource.evaluate .amended2018 (unbindCivicWord key current)).isNone) &&
  civicEditions.dropLast.all fun edition =>
    ((civicAdvocacy.retainedSyntax edition).join).any fun earlier =>
      (civicAdvocacy.retainedSource.evaluate edition earlier).isSome &&
      (civicAdvocacy.retainedSource.evaluate edition current).isNone &&
      (civicAdvocacy.retainedSource.evaluate .amended2018 earlier).isNone &&
      (civicAdvocacy.termOccurrencesAt edition).all (·.spelling != "社会主义核心价值观")

open civicAdvocacy in
#guard civicEditions.all fun edition =>
  (modelAt edition).any fun m =>
    let assess := m.expected.2.2.2.2.2
    let results := assess state (fun act target facet =>
      if act == publicEducation && target == audience && facet == inside then .undetermined
      else if act == materialistEducation && target == historical && facet == historicalAspect then .negated
      else .established)
    (assess ⟨"other"⟩ (fun _ _ _ => .established)).isEmpty &&
    results.length == (if edition == .amended2018 then 15 else 14) &&
    (results.filter (·.2.2 == .undetermined)).map (·.2.1) ==
      [patriotism, collectivism, internationalism, communism] &&
    results.filter (·.2.2 == .negated) == [(.duty, historical, .negated)] &&
    results.contains (.duty, dialectical, .established)

open civicAdvocacy in
#guard (modelAt .amended2018).any fun m =>
  let assess := m.expected.2.2.2.2.2 state
  let virtues := [homeland, peopleCareTarget, labor, science, socialism]
  virtues.all (fun missing =>
    let rows := assess fun act target facet =>
      if act == promoteVirtue && target == missing && facet == loveCountry then .undetermined
      else .established
    rows.filter (·.2.2 != .established) == [(.purpose, missing, .undetermined)]) &&
  [coreCharacter, valuesIdeology].all fun missing =>
    (assess (fun act target key =>
      if act == advocate && target == coreValues && key == missing then .undetermined
      else .established)).filter (·.2.2 != .established) == [(.purpose, coreValues, .undetermined)]

open buildCivicCulture in
#guard native24 .enacted1982 ⟨"other"⟩ .established .established (fun _ _ _ => .established)
    (fun _ _ => .established) == some [] &&
  (native24 .enacted1982 state .established .undetermined (fun _ _ _ => .established)
    (fun _ _ => .established)).any (fun rows =>
      (communityRows24 rows).all (·.2.2 == .undetermined) &&
      (rows.filter (fun report => [enact,implement].contains (report.frame.predicate.getD strengthen))).map
        (fun r => (r.frame.predicate,r.targets.map (·.target.head))) ==
          [(some enact,[codes,conventions]),(some implement,[codes,conventions])])

open buildCivicCulture in
#guard
  let review := fun actor area aim =>
    native24 .enacted1982 actor .established area
      (fun action obj key => if action == strengthen && obj == construction && key == spiritual
        then aim else .established) (fun _ _ => .established)
  review ⟨"other"⟩ .established .established == some [] &&
  (review state .undetermined .established).any (fun reports =>
    let topics := educationRows24 reports
    let rules := communityRows24 reports
    topics.length == 5 && topics.all (·.2 == .established) &&
    rules.length == 4 && rules.all (·.2.2 == .undetermined)) &&
  (review state .established .undetermined).any (fun reports =>
    (educationRows24 reports).all (·.2 == .undetermined) &&
    (communityRows24 reports).all (·.2.2 == .undetermined))

-- The six actual source selections retain the same controlled pathways;
-- changing the control or the adpositional complement cannot pass merely
-- because all evidence providers answer affirmatively.
#guard article24.retainedEditions.all fun edition =>
  (native24 edition buildCivicCulture.state .established .established
    (fun _ _ _ => .established) (fun _ _ => .established)).any fun reports =>
      reports.map (·.frame.predicate) ==
      [some buildCivicCulture.popularize,some buildCivicCulture.enact,some buildCivicCulture.implement]
#guard
  match ((article24.nativeSourcesAt .enacted1982).filter (fun source => source.reading.source.provision.paragraph == "1")).head? with
  | none => false
  | some src =>
    let facts : InstrumentalPathwaysCase := {
      party := buildCivicCulture.state
      scope := .established
      context := fun _ _ _ => .established
      performed := fun _ _ => .established
      qualification := fun _ _ _ => .established
      selector := fun _ => .dependency .obj
      governing := fun _ _ => .established }
    let changed : ClauseTree ReviewTypeBinding := src.tree.fold fun label children =>
      let node := (RoseTree.node label children : ClauseTree ReviewTypeBinding)
      if label.cat.dependency == some .xcomp then ClauseTree.withDependency node .obj else node
    let unbound : ClauseTree ReviewTypeBinding := src.tree.fold fun label children =>
      let updated := match label with
        | .phrase cat kind => .phrase {cat with note := cat.note.map (fun note =>
            {note with controlledSubject := false})} kind
        | _ => label
      RoseTree.node updated children
    (({src with originCertificate := none, tree := changed}).instrumentalPathways facts).toOption.isNone &&
    (({src with originCertificate := none, tree := unbound}).instrumentalPathways facts).toOption.isNone

CNLAW-END-TESTS -/
