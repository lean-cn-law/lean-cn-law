import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：公共财产保护

区分公共财产不可侵犯的原则、国家保护职责和侵占或破坏的禁令。
末句按国家或集体财产核对客体，不由财产名称推定个案权属，也不由禁令推出处罚。
-/
namespace CnLaw.Semantics.Constitution.PublicProperty
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article12
  retained_from .enacted1982
  where
  | S inviolability source 12 "1"  -- AI 层级原文：句子｜社会主义的公共财产神圣不可侵犯。
    | NOUN export_term socialistPublicPropertyTerm model property : ObjectId := ⟨"cn.constitution.art12.socialistPublicProperty"⟩  -- AI 层级原文：名词短语｜社会主义的公共财产
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜社会主义的
        | NOUN "社会主义" =>
            use_term stateNature.socialismTerm as publicIdeology =>
              { explanation := "修饰公共财产，不单以政治制度推定具体财产权属。" }
        | PART "的",
                { explanation := "社会主义修饰公共财产整体，不由财产名称反推权属。" }
      | NOUN  -- AI 层级原文：名词短语｜公共财产
        | ADJ "公共" .amod =>
            model publicCharacter : ObjectId := ⟨"cn.constitution.art12.publicCharacter"⟩ =>
              { explanation := "限定财产的公共性质，不等同于只归国家所有。" }
        | NOUN "财产" =>
            model propertyDomain : ObjectId := ⟨"cn.constitution.art12.propertyDomain"⟩ =>
              { explanation := "中心词为财产，公有制或组织身份本身不是这里的客体。" }
      , { description := "原文所称社会主义的公共财产；不由字面认定具体权属。" }
    | ADJ model principle : NKind := .purpose  -- AI 层级原文：形容词短语｜神圣不可侵犯
      | ADJ "神圣" =>
          model solemnCharacter : ObjectId := ⟨"cn.constitution.art12.solemnCharacter"⟩ =>
            { explanation := "表明原则的郑重性质，不直接规定限制或处罚的等级。" }
      | VERB  -- AI 层级原文：动词短语｜不可侵犯
        | ADV "不" => model deny : SourceOperation := .booleanComplement => { explanation := "否定可侵犯，不否定财产的公共性质。" }
        | VERB  -- AI 层级原文：动词短语｜可侵犯
          | AUX "可" =>
              model permissible : Bool := true =>
                { explanation := "这里的可指规范上的许可，不断言现实中不能发生侵犯。" }
          | VERB "侵犯" =>
              model infringement : ObjectId := ⟨"cn.constitution.art12.infringement"⟩ =>
                { explanation := "首款的概括性行为，不限于下款具体列举的侵占、破坏。" }
      , { description := "本句陈述不可侵犯原则；具体行为、主体和客体由下款禁令另行判断。" }
    | PUNCT "。"

  | S protectProperty source 12 "2"  -- AI 层级原文：句子｜国家保护社会主义的公共财产。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "国家负保护职责，不指定一个具体机关承担个案措施。" }
    | VERB model rule := NKind.duty  -- AI 层级原文：动词短语｜保护社会主义的公共财产
      | VERB "保护" =>
          model protection : ObjectId := ⟨"cn.constitution.art12.protectPublicProperty"⟩ =>
            { explanation := "国家对首款所涉公共财产负保护职责。" }
      | NOUN .obj use_term inviolability.socialistPublicPropertyTerm  -- AI 层级原文：名词短语｜社会主义的公共财产
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜社会主义的
          | NOUN "社会主义" =>
              use_term stateNature.socialismTerm as protectedIdeology =>
                { explanation := "承接第一款的法定修饰范围。" }
          | PART "的" .case, { explanation := "与首款同一修饰关系。" }
        | NOUN condition protectedProperty  -- AI 层级原文：名词短语｜公共财产
          | ADJ "公共" .amod =>
              model protectedCharacter := inviolability.publicCharacter =>
                { explanation := "保护的公共性质与首款相同。" }
          | NOUN "财产" =>
              model protectedProperty := inviolability.property =>
                { explanation := "保护职责指向首款的整个公共财产类别。" }
    | PUNCT "。"

  | S prohibitPropertyHarm source 12 "2"
    -- AI 层级原文：句子｜禁止任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产。
    | VERB  -- AI 层级原文：动词短语｜禁止任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产
      | VERB "禁止" =>
          model prohibitionKind : NKind := .prohibition =>
            { explanation := "本句结论是禁止，不由此推断处罚。" }
      | S .ccomp  -- AI 层级原文：从句｜任何组织或者个人用任何手段侵占或者破坏国家的和集体的财产
        | NOUN .nsubj  -- AI 层级原文：名词短语｜任何组织或者个人
          | DET "任何" .det =>
              model anyActor : ScopeQuantifier := .universal =>
                { explanation := "组织和个人共用同一个全称主体范围。" }
          | NOUN .any model actorAlternative  -- AI 层级原文：名词短语｜组织或者个人
            | NOUN "组织" =>
                use_term prohibitUndermine.organizationTerm =>
                  model organization : ObjectId := ⟨"cn.constitution.art12.organization"⟩ =>
                    { explanation := "本禁令的法定主体类别之一。" }
            | CCONJ "或者", { explanation := "组织、个人是独立主体分支，任一成立即可。", value := .term prohibitPropertyHarm.actorAlternative }
            | NOUN "个人" .conj =>
                use_term prohibitUndermine.personTerm =>
                  model person : ObjectId := ⟨"cn.constitution.art12.person"⟩ =>
                    { explanation := "本禁令的法定主体类别之一。" }
        | VERB  -- AI 层级原文：动词短语｜用任何手段侵占或者破坏国家的和集体的财产
          | ADP .adjunction .obl
            -- AI 层级原文：介词短语·修饰｜用任何手段
            , { description := "作用于侵占与破坏两项，不设手段限制。", adjunctDistribution := .distributive }
            | ADP "用", { explanation := "将手段限定分别连到侵占和破坏；「任何」不增加指定手段的证据条件。" }
            | NOUN .obl  -- AI 层级原文：名词短语｜任何手段
              | DET "任何" .det =>
                  model anyMeans : ScopeQuantifier := .universal =>
                    { explanation := "手段不限；不要求某一种手段已有证据。" }
              | NOUN "手段" =>
                  model means : ObjectId := ⟨"cn.constitution.art12.means"⟩ =>
                    { explanation := "方式范围限定同一行为，任何手段不是另一个行为或被侵害客体。" }
          | VERB .any model conductAlternative  -- AI 层级原文：动词短语｜侵占或者破坏
            | VERB "侵占" =>
                model encroach : ObjectId := ⟨"cn.constitution.art12.encroach"⟩ =>
                  { explanation := "与破坏择一，使用同一个财产范围。" }
            | CCONJ "或者", { explanation := "侵占和破坏是独立行为分支，不要求同时成立。", value := .term prohibitPropertyHarm.conductAlternative }
            | VERB "破坏" .conj =>
                model destroy : ObjectId := ⟨"cn.constitution.art12.destroy"⟩ =>
                  { explanation := "与侵占择一，适用同样的主体和客体。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜国家的和集体的财产
            | NOUN .adjunction .nmod .any model ownershipAlternative  -- AI 层级原文：名词短语·修饰｜国家的和集体的
              | NOUN  -- AI 层级原文：名词短语｜国家的
                | NOUN "国家" =>
                    model stateAssets : ObjectId := ⟨"cn.constitution.art12.stateAssets"⟩ =>
                      { explanation := "国家财产这一权属分支，不据名称推定权属。" }
                | PART "的" .case, { explanation := "国家为权属一支，财产中心词由两支共用。" }
              | CCONJ "和", { explanation := "把国家财产和集体财产都纳入保护，不要求同一财产同时归双方。", value := .term prohibitPropertyHarm.ownershipAlternative }
              | NOUN .conj  -- AI 层级原文：名词短语｜集体的
                | NOUN "集体" =>
                    model collectiveAssets : ObjectId := ⟨"cn.constitution.art12.collectiveAssets"⟩ =>
                      { explanation := "集体财产是独立分支，不要求同时属于国家。" }
                | PART "的" .case, { explanation := "集体为另一权属分支，共享财产中心词。" }
            | NOUN "财产" =>
                model assets := inviolability.propertyDomain =>
                  { explanation := "两类权属均须针对该行为指向的财产，不是针对另一笔资产。" }
            , { description := "两个修饰语共享「财产」，保护两类财产，不要求个案同时属于国家和集体。" }
      , { description := "两类主体、两项行为、两类权属各自择一；缺乏证据不当作不成立。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicProperty

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ConductSourceScope
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Semantics.ConductSourceScope
open CnLaw.Semantics.Constitution.PublicProperty CnLaw.Semantics.Constitution.Tests.Sources
#guard History.supportedEditions.all fun e => sameBan e false
#guard History.supportedEditions.all publicDuty12
#guard (HistoricalCorpus.checkedSites sources9and12 article12).any (·.length == 18)
#guard History.supportedEditions.all fun e => badBan9and12 e false
#guard History.supportedEditions.all fun e => concreteCase9and12 e false
CNLAW-END-TESTS -/
