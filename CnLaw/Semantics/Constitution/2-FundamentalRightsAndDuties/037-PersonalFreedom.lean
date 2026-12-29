import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：人身自由、逮捕程序与禁止非法拘禁、搜查

第三十七条自 1982 年宪法以来三款正文未改。第一款确认中华人民共和国公民的
人身自由不受侵犯；第二款规定任何公民非经人民检察院批准、决定或者人民法院
决定，并由公安机关执行，不受逮捕；第三款分别禁止非法拘禁、以其他方法非法
剥夺或者限制公民的人身自由，以及非法搜查公民的身体。

「非法」及批准、决定和执行等条件仍须依其他法源和事实核定；本条不认定
个案行为合法或应受处罚。1982 年前不同条号的有关规定不作本条沿革。
-/
namespace CnLaw.Semantics.Constitution.PersonalFreedom
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article37
  retained_from .enacted1982
  where
  | S personalFreedomInviolable source 37 "1" model entitlement  -- AI 层级原文：句子｜中华人民共和国公民的人身自由不受侵犯。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国公民的人身自由
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
        | NOUN condition citizenClass  -- AI 层级原文：名词短语｜中华人民共和国公民
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
              { explanation := "公民所属国家复用第三十三条。" }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizenClass := defineCitizenship.citizenClass =>
                  { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。" }
        | PART "的",
          { explanation := "公民是人身自由的享有者。", value := .term personalFreedomInviolable.citizenClass }
      | NOUN export_term personalFreedomTerm  -- AI 层级原文：名词短语｜人身自由
        | NOUN "人身" .compound =>
            model personalSphere : ObjectId := ⟨"cn.constitution.art37.personalSphere"⟩ =>
              { explanation := "限定本款自由涉及人的人身，不泛指财产或其他自由。" }
        | NOUN "自由" =>
            model personalFreedom : ObjectId :=
              ⟨"cn.constitution.art37.personalFreedom"⟩ =>
              { explanation := "人身自由是本条保护的权利客体；具体范围和限制另依法源与事实核对。" }
    | VERB  -- AI 层级原文：动词短语｜不受侵犯
      | ADV "不", { explanation := "否定侵犯。", value := .term personalFreedomInviolable.inviolability }
      | AUX "受" .aux => model inviolability : NKind := .right =>
          { explanation := "公民的人身自由受宪法保护，不预判具体行为是否构成侵犯或引致责任。" }
      | VERB "侵犯" =>
          model infringement : ObjectId := ⟨"action.infringe.personal-freedom"⟩ =>
            { explanation := "被否定的侵害行为，不表示行为已经发生。" }
    | PUNCT "。"

  | S arrestProtection source 37 "2"
    -- AI 层级原文：句子｜任何公民，非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜任何公民
      | DET "任何" =>
          model quantified : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "逐一覆盖任何公民；不把某一公民的经历当作全称规则。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizenForArrest := defineCitizenship.citizenClass =>
              { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕
      | S .conditional .not  -- AI 层级原文：从句｜非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行
        , { description := "「非」否定授权与执行的组合，任一环节明确欠缺即不满足程序要求。",
            scope := [("共同条件", "不论采用哪一种批准或决定路径，均须由公安机关执行。")] }
        | ADV "非" .advmod,
          { explanation := "否定本从句的程序条件整体，缺证时保留未知。" }
        | ADP "经", { explanation := "引出法定批准或决定的途径。" }
        | S as authorizationRoutes  -- AI 层级原文：从句｜人民检察院批准或者决定或者人民法院决定
          , { description := "「或者」连接两类机关的三条择一授权路径。" }
          | S  -- AI 层级原文：从句｜人民检察院批准或者决定
            | PROPN "人民检察院" .nsubj =>
                model procuratorateOrganization := stateOrganAccountability.procuratorate =>
                  { explanation := "复用宪法第一百三十四条界定的人民检察院类别；具体机关层级另核。" }
            | VERB as procuratorateRoutes  -- AI 层级原文：动词短语｜批准或者决定
              , { description := "检察院批准和检察院决定择一。" }
              | VERB "批准" =>
                  model procuratorateApproval : ObjectId :=
                    ⟨"cn.constitution.art37.procuratorateApproval"⟩ =>
                      { explanation := "人民检察院批准逮捕这一授权路径；具体批准行为另证。" }
              | CCONJ "或者" .any
              | VERB "决定" .conj =>
                  model procuratorateDecision : ObjectId :=
                    ⟨"cn.constitution.art37.procuratorateDecision"⟩ =>
                      { explanation := "人民检察院决定逮捕这一授权路径，与批准并列而非同一动作。" }
          | CCONJ "或者" .any,
            { explanation := "检察院的两条路径与法院决定择一。" }
          | S .conj  -- AI 层级原文：从句｜人民法院决定
            | PROPN "人民法院" .nsubj =>
                model courtOrganization := stateOrganAccountability.court =>
                  { explanation := "复用宪法第一百二十八条界定的人民法院类别；具体法院层级另核。" }
            | VERB "决定" =>
                model courtDecision : ObjectId :=
                  ⟨"cn.constitution.art37.courtDecision"⟩ =>
                    { explanation := "人民法院决定逮捕这一授权路径；不与其他两种路径混同。" }
        | PUNCT "，"
        | VERB  -- AI 层级原文：动词短语｜并由公安机关执行
          | ADV "并",
            { explanation := "执行条件与授权条件须共同满足。", value := .term arrestProtection.publicSecurityExecution }
          | ADP "由", { explanation := "指定执行机关。", value := .term arrestProtection.publicSecurityOrganization }
          | S  -- AI 层级原文：从句｜公安机关执行
            | PROPN "公安机关" .nsubj =>
                model publicSecurityOrganization : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.public_security_organ"⟩) =>
                  { explanation := "复用宪法第一百四十条提到的公安机关类别；具体执行机关另核。" }
            | VERB "执行" =>
                model publicSecurityExecution : ObjectId :=
                  ⟨"cn.constitution.art37.publicSecurityExecution"⟩ =>
                    { explanation := "公安机关执行逮捕这一要件，与授权路径共同构成前提。" }
      | PUNCT "，"
      | VERB model arrestRuleFromTree := NKind.prohibition  -- AI 层级原文：动词短语｜不受逮捕
        | ADV "不", { explanation := "欠缺法定程序时禁止逮捕。" }
        | AUX "受", { explanation := "受逮捕的对象是本句公民。", value := .term arrestProtection.arrest }
        | VERB "逮捕" =>
            model arrest : ObjectId :=
              ⟨"cn.constitution.art37.arrest"⟩ =>
              { explanation := "逮捕是被规范判断的行为；是否实际发生及执行主体另证。" }
        , { description := "公民享有不受违反法定程序逮捕的保障。个案中没有法定批准或决定，或没有公安机关执行时，不得逮捕。" }
    | PUNCT "。"

  | S prohibitDetentionAndSearch source 37 "3"
    -- AI 层级原文：句子｜禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由，禁止非法搜查公民的身体。
    | VERB  -- AI 层级原文：动词短语｜禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由
      | VERB "禁止" =>
          model detentionModality : NKind := .prohibition =>
            { explanation := "本分句的规范类型为禁止，不推出具体处罚。" }
      | VERB .any as libertyScopeTest  -- AI 层级原文：动词短语｜非法拘禁和以其他方法非法剥夺或者限制公民的人身自由
        | VERB condition  -- AI 层级原文：动词短语｜非法拘禁
          | ADV "非法" .advmod =>
              model unlawfulDetention : ObjectId := ⟨"cn.constitution.art37.unlawfulDetention"⟩ =>
                { explanation := "与拘禁证据独立；缺证不判为合法。" }
          | VERB "拘禁" =>
              model detentionAction : ObjectId := ⟨"cn.constitution.art37.detention"⟩ =>
                { explanation := "拘禁行为；是否非法另由证据核定。" }
        | CCONJ "和",
          { explanation := "连接两类独立禁止的行为。", value := .term prohibitDetentionAndSearch.detentionModality }
        | VERB .conj condition  -- AI 层级原文：动词短语｜以其他方法非法剥夺或者限制公民的人身自由
          | ADP .adjunction .obl condition otherMeans  -- AI 层级原文：介词短语·修饰｜以其他方法
            | ADP "以" => model methodRole : ArgumentStructure.ThetaRole := .instrument => { explanation := "引入方式限定。" }
            | NOUN .obl  -- AI 层级原文：名词短语｜其他方法
              | ADJ "其他" =>
                  model otherCategory : ObjectId := ⟨"cn.constitution.art37.otherMethodsCharacter"⟩ =>
                    { explanation := "与上一分支的拘禁相区分；只限定所选句法树的修饰范围，不以此证明行为非法。" }
              | NOUN "方法" =>
                  model otherMeans : ObjectId := ⟨"cn.constitution.art37.otherMeans"⟩ =>
                    { explanation := "只限定备选句法树选定的动作范围；不取代非法性证据。" }
            , { description := "「以其他方法」是方式修饰语，默认覆盖其后的「剥夺或者限制」。",
                syntaxRef := some `otherMethodPhrase }
          | ADV "非法" .advmod =>
              model unlawfulOther : ObjectId := ⟨"cn.constitution.art37.unlawfulOther"⟩ =>
                { explanation := "与剥夺或者限制的行为类别独立。" }
          | VERB .any  -- AI 层级原文：动词短语｜剥夺或者限制
            | VERB  -- AI 层级原文：动词短语｜剥夺
              | VERB "剥夺" =>
                  model deprivationAction : ObjectId := ⟨"cn.constitution.art37.deprivation"⟩ =>
                    { explanation := "剥夺公民的人身自由；其他方法与非法性另证。" }
              , { description := "「剥夺」是并列行为中的第一项，备选读法可只由此项承接「以其他方法」。",
                  syntaxRef := some `deprivationOnly }
            | CCONJ "或者",
              { explanation := "剥夺和限制择一，均以人身自由为对象。", value := .term prohibitDetentionAndSearch.libertyObject }
            | VERB .conj  -- AI 层级原文：动词短语｜限制
              | VERB "限制" =>
                  model restrictionAction : ObjectId := ⟨"cn.constitution.art37.restriction"⟩ =>
                    { explanation := "限制公民的人身自由；所需方式随选定读法而定。" }
            , { description := "默认修饰对象是两个行为的并列组。", syntaxRef := some `deprivationOrRestriction }
          | NOUN .obj  -- AI 层级原文：名词短语｜公民的人身自由
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公民的
              | NOUN "公民" =>
                  use_term protectListedOwnership.citizenTerm =>
                    model citizenForDeprivation := defineCitizenship.citizenClass =>
                      { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。" }
              | PART "的",
                { explanation := "公民的人身自由。", value := .term prohibitDetentionAndSearch.citizenForDeprivation }
            | NOUN as libertyScope use_term personalFreedomInviolable.personalFreedomTerm  -- AI 层级原文：名词短语｜人身自由
              | NOUN "人身" .compound =>
                  model libertySphere := personalFreedomInviolable.personalSphere =>
                    { explanation := "复用第一款的人身范围，仍需核对同一公民是否遭受剥夺或限制。" }
              | NOUN "自由" =>
                  model libertyObject :=
                    personalFreedomInviolable.personalFreedom =>
                    { explanation := "复用第一款的人身自由概念；本款禁止对其非法剥夺或限制。" }
          , { description := "「非法拘禁」单列，不以已证公民身份为前提；「公民的人身自由」限定以其他方法剥夺或限制的一项。",
              syntaxCandidates := [{
                key := some `onlyDeprivation
                modifiers := [[`otherMethodPhrase]]
                fromTargets := [`deprivationOrRestriction]
                target := `deprivationOnly
                reason := "「以其他方法」也可只就近限定「剥夺」，不及于「限制」。只有明确选中这项才按该限定范围推理。" }] }
    | PUNCT "，"
    | VERB .conj  -- AI 层级原文：动词短语｜禁止非法搜查公民的身体
      | VERB "禁止" =>
          model searchModality : NKind := .prohibition =>
            { explanation := "本分句的规范类型为禁止，不推出具体处罚。" }
      | VERB .all as searchScope condition  -- AI 层级原文：动词短语｜非法搜查公民的身体
        | ADV "非法" .advmod =>
            model unlawfulSearch : ObjectId := ⟨"cn.constitution.art37.unlawfulSearch"⟩ =>
              { explanation := "只限定身体搜查，不与拘禁的合法性混用。" }
        | VERB "搜查" =>
            model searchAction : ObjectId := ⟨"cn.constitution.art37.search"⟩ =>
              { explanation := "搜查公民身体；是否非法另由证据核定。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜公民的身体
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公民的
            | NOUN "公民" =>
                use_term protectListedOwnership.citizenTerm =>
                  model citizenForSearch := defineCitizenship.citizenClass =>
                    { explanation := "沿用第三十三条第一款的公民身份认定；缺证不作否定。" }
            | PART "的",
              { explanation := "搜查对象为公民的身体。", value := .term prohibitDetentionAndSearch.citizenForSearch }
          | NOUN "身体" =>
              model searchObject : ObjectId :=
                ⟨"cn.constitution.art37.body"⟩ =>
                { explanation := "身体是搜查行为的对象；不由此认定任何具体检查程序。" }
        , { description := "非法搜查公民身体的行为受禁止；合法性判断和个案证据仍须另核。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PersonalFreedom

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.History
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Attachments
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

namespace Source37
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution PersonalFreedom Tests.Sources
private def editions :=
  ["1982-12-04", "1988-04-12", "1993-03-29", "1999-03-15", "2004-03-14", "2018-03-11"]

private def firstQuotation := "中华人民共和国公民的人身自由不受侵犯。"
private def secondQuotation :=
  "任何公民，非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕。"
private def thirdQuotation :=
  "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由，禁止非法搜查公民的身体。"

private def source37 (e : Edition) : Option Bool := do
  let db ← (History.registryFor [article37]).toOption
  let sites ← History.indexed article37 e
  guard (sites.map (fun site => (site.source.provision.paragraph,site.source.quotation)) ==
    [("1", firstQuotation), ("2", secondQuotation), ("3", thirdQuotation)])
  let mut views := []
  for site in sites do
    let s ← (db.atEdition site.identity e).toOption
    let v ← Geometry.ofIndex s.record.tree.index
    guard (s.record.site == site && String.join v.tokens == site.source.quotation)
    views := views ++ [v]
    if site.source.provision.paragraph == "1" then
      let hit ← (query s `personalFreedomInviolable.infringement).toOption
      guard (v.tokens[7]? == some "侵犯" && hit.cursor.spelling == "侵犯" &&
        (← hit.cursor.objectId.toOption).key == "action.infringe.personal-freedom")
    if site.source.provision.paragraph == "2" then
      let root := (← (query s `arrestProtection).toOption).cursor
      let [_,_,verb,_] ← root.children | none
      let [clause,comma,main] ← verb.children | none
      guard (clause.node.row.grammar.link == some .conditional &&
        clause.node.row.group == some (.not .all) &&
        [clause,comma,main].map Cursor.spelling ==
          ["非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行", "，", "不受逮捕"])
      let [negation,via,route,_,execution] ← clause.children | none
      let [prosecutor,join,court] ← route.children | none
      let [procuratorate,choices] ← prosecutor.children | none
      let [approval,either,decision] ← choices.children | none
      let [tribunal,judgment] ← court.children | none
      let [_,_,executor] ← execution.children | none
      let [police,perform] ← executor.children | none
      guard (negation.spelling == "非" && via.spelling == "经" &&
        route.id == (← (query s `arrestProtection.authorizationRoutes).toOption).id &&
        choices.id == (← (query s `arrestProtection.procuratorateRoutes).toOption).id &&
        [join,either].all (fun i => i.spelling == "或者") &&
        [procuratorate,tribunal,police].all (fun n => n.node.row.grammar.dependency == some .nsubj))
      for (actor,act,subject,key) in
          [(procuratorate,approval,"人民检察院",`arrestProtection.procuratorateApproval),
           (procuratorate,decision,"人民检察院",`arrestProtection.procuratorateDecision),
           (tribunal,judgment,"人民法院",`arrestProtection.courtDecision),
           (police,perform,"公安机关",`arrestProtection.publicSecurityExecution)] do
        guard (actor.spelling == subject && act.id == (← (query s key).toOption).id)
    if site.source.provision.paragraph == "3" then
      let [reading] ← s.attachments.toOption | none
      guard (reading.key == `onlyDeprivation &&
        reading.groups.map (·.map Cursor.spelling) == [["以其他方法"]] &&
        reading.prior.map Cursor.spelling == ["剥夺或者限制"] && reading.target.spelling == "剥夺")
  let [a,b,c] := views | none
  return a.hasSpan "中华人民共和国公民" && a.hasSpan "人身自由" &&
    a.siblings "中华人民共和国公民的" "人身自由" &&
    a.siblings "中华人民共和国公民的人身自由" "不受侵犯" && a.siblings "人身" "自由" &&
    b.hasSpan "人民检察院批准或者决定" && b.hasSpan "人民法院决定" &&
    b.hasSpan "并由公安机关执行" && b.siblings "人民检察院批准或者决定" "人民法院决定" &&
    b.tokens.take 5 == ["任何","公民","，","非","经"] &&
    b.siblings "非" "经" && b.siblings "经" "人民检察院批准或者决定或者人民法院决定" &&
    b.siblings "非" "并由公安机关执行" &&
    b.siblings "人民检察院批准或者决定或者人民法院决定" "并由公安机关执行" &&
    b.siblings "任何公民" "非经人民检察院批准或者决定或者人民法院决定，并由公安机关执行，不受逮捕" &&
    b.siblings "批准" "决定" &&
    c.siblings "禁止非法拘禁和以其他方法非法剥夺或者限制公民的人身自由" "禁止非法搜查公民的身体" &&
    c.siblings "非法拘禁" "以其他方法非法剥夺或者限制公民的人身自由" &&
    c.siblings "剥夺" "限制"

#guard (History.supportedEditions.filterMap fun e => (History.metadata e).map (·.1.key)) == editions
#guard History.supportedEditions.all fun e => source37 e == some true
end Source37

namespace Procedure37
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution GeneralPrinciple PersonalFreedom PrivateProperty CitizenshipAndRights
private def procedureCases (e : Edition) : Option Bool := do
  let db ← (History.registryFor [article3,article37]).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) e).toOption
  let root ← (query s `arrestProtection).toOption
  let p ← root.procedure.toOption
  let person : ObjectId := ⟨"example.person"⟩
  let rule := p.rule 1 person .established .established .established
  let demands := p.demands 1 person
  let keys := [`arrestProtection.procuratorateApproval,`arrestProtection.procuratorateDecision,
    `arrestProtection.courtDecision,`arrestProtection.publicSecurityExecution]
  guard (demands.map Prod.fst == keys && rule.effect == (NKind.prohibition,⟨"cn.constitution.art37.arrest"⟩))
  let agency := fun (key : String) => ObjectRef.category ⟨"cn.classification.state-organ"⟩ ⟨"prc." ++ key⟩
  let prosecution := agency "people_procuratorate"
  let court := agency "people_court"
  let police := agency "public_security_organ"
  guard (p.steps.map (·.actor) == [prosecution,prosecution,court,police] &&
    p.steps.map (·.action.key) == ["procuratorateApproval","procuratorateDecision",
      "courtDecision","publicSecurityExecution"].map ("cn.constitution.art37." ++ ·))
  let [a,b,c,d] := demands.map Prod.snd | none
  let values := [FactStatus.established,.negated,.undetermined]
  for x in values do
    for y in values do
      for z in values do
        for performed in values do
          let facts := [(a,x),(b,y),(c,z),(d,performed)]
          guard (rule.activeStatus facts == ((x.or (y.or z)).and performed).not)
  let observations := [(a,FactStatus.established),(b,.negated),(c,.negated),(d,.established)]
  let [step,_,_,_] := p.steps | none
  for wrong in [{a with role := .performance person step.action court},
      {a with role := .performance ⟨"other"⟩ step.action prosecution},
      {a with instanceId := 2},{a with occurrence := b.occurrence}] do
    guard (rule.activeStatus ((wrong,.established)::observations.tail) == .undetermined)
  guard (rule.activeStatus ((a,.negated)::observations) == .undetermined)
  let quantified := (← (query s `arrestProtection.quantified).toOption).cursor
  guard (quantified.parent?.map Cursor.id == some p.subject.id &&
    quantified.binding.bind (·.meaning) == some (.quantifier .universal))
  let failed := [(a,FactStatus.negated),(b,.negated),(c,.negated),(d,.established)]
  let [approval,decision,judgment,_] := p.steps | none
  for (actor,act) in [(court,approval.action),(prosecution,judgment.action),(police,decision.action)] do
    let claimed := (p.steps.zip [a,b,c]).map fun (step,key) =>
      (key,FactStatus.ofBool (step.actor == actor && step.action == act))
    guard (rule.activeStatus ((d,.established)::claimed) == .established)
  let .error .undetermined := rule.conclusion observations.dropLast | none
  for status in values do
    guard ((p.rule 1 person status .established .established).activeStatus failed == status &&
      (p.rule 1 person .established status .established).activeStatus failed == status &&
      (p.rule 1 person .established .established status).activeStatus failed == status)
  for granted in [a,b,c] do
    let rest := [a,b,c].map fun k => (k,FactStatus.ofBool (k == granted))
    for performed in values do
      guard (rule.activeStatus ((d,performed)::rest.reverse) == performed.not)
  guard (rule.activeStatus observations.reverse == .negated &&
    rule.activeStatus observations.dropLast == .undetermined &&
    (p.rule 2 person .established .established .established).activeStatus observations == .undetermined)
  let [_,sentence,_] := article37.sentences | none
  let [_,_,predicate,_] ← root.cursor.children | none
  let [condition,_,focus] ← predicate.children | none
  let condRow ← sentence.rows[condition.id]?
  let focusRow ← sentence.rows[focus.id]?
  let changed := fun group => sentence.rows.set condition.id
    {condRow with row := {condRow.row with group}}
  let shifted := (sentence.rows.set condition.id {condRow with row :=
    {condRow.row with grammar := {condRow.row.grammar with link := none}}}).set focus.id
    {focusRow with row := {focusRow.row with grammar := {focusRow.row.grammar with link := some .conditional}}}
  for (rows,i) in [shifted,changed (some (.not .any)),changed none].zipIdx do
    let alt := {article37 with sentences := article37.sentences.set 1 {sentence with rows}}
    let other ← (History.registryFor [article3,alt]).toOption
    let variant ← (other.atEdition (alt.key `arrestProtection) e).toOption
    guard (variant.record.site == s.record.site && !validate s s.record.site variant.record.tree.rows)
    let h ← (query variant `arrestProtection).toOption
    if i == 0 then
      let .error .wrongSource := h.procedure | none
      pure ()
    else
      let q ← h.procedure.toOption
      let only := [(a,FactStatus.established),(b,.negated),(c,.negated),(d,.negated)]
      guard (rule.activeStatus only == .established &&
        (q.rule 1 person .established .established .established).activeStatus only == .negated)
  return (match rule.conclusion failed with
    | .ok (.prohibition,act) => act == p.action
    | _ => false) && (match rule.conclusion observations with
    | .error .negated => true
    | _ => false)

#guard History.supportedEditions.all fun e => procedureCases e == some true

#print axioms CnLaw.Syntax.Static.Procedure.active

private def citizenshipLinks (e : Edition) : Option Bool := do
  let db ← (History.registryFor [article1,article3,article13,article33,article37]).toOption
  let source ← (db.atEdition (article33.key `defineCitizenship) e).toOption
  let kind ← (query source `defineCitizenship.definitionKind).toOption
  let country := (← (query source `defineCitizenship.citizenshipState).toOption).cursor
  let citizen := (← (query source `defineCitizenship.citizenClass).toOption).cursor
  let value ← citizen.objectId.toOption
  guard (kind.cursor.modality == some .definition && value.key == "cn.constitution.citizen")
  for (owner,name) in [(`personalFreedomInviolable,`citizenClass),(`arrestProtection,`citizenForArrest),
      (`prohibitDetentionAndSearch,`citizenForDeprivation),(`prohibitDetentionAndSearch,`citizenForSearch)] do
    let selected ← (db.atEdition (article37.key owner) e).toOption
    let leaf := (← (query selected (owner ++ name)).toOption).cursor
    let cited ← (leaf.resolve `protectListedOwnership.citizenTerm).toOption
    let host := match e with
      | .amended2004 | .amended2018 => `privatePropertyRight
      | _ => `protectListedOwnership
    guard (cited.targetKey == article13.key host && cited.origin.spelling == "公民" &&
      (← leaf.objectId.toOption) == value &&
      leaf.node.row.grammar.references.any (fun ref => match ref with
        | .alias _ `defineCitizenship.citizenClass _ => true
        | _ => false))
  let first ← (db.atEdition (article37.key `personalFreedomInviolable) e).toOption
  let state := (← (query first `personalFreedomInviolable.country).toOption).cursor
  let term ← (first.term `personalFreedomInviolable.personalFreedomTerm).toOption
  let last ← (db.atEdition (article37.key `prohibitDetentionAndSearch) e).toOption
  let mention := (← (query last `prohibitDetentionAndSearch.libertyScope).toOption).cursor
  let link ← (mention.resolve `personalFreedomInviolable.personalFreedomTerm).toOption
  return (← state.objectId.toOption) == (← country.objectId.toOption) && term.spelling == "人身自由" &&
    link.targetKey == article37.key `personalFreedomInviolable && link.origin.id == term.origin.id

#guard History.supportedEditions.all fun e => citizenshipLinks e == some true

private def picked37 : Option (CompiledCondition Facts) := do
  let db ← (History.registryFor [article3,article37]).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) .amended2018).toOption
  let root ← (query s `arrestProtection).toOption
  return (← root.procedure.toOption).plan

private def read37 (a b c d : FactStatus) : Facts := fun key =>
  if key == `arrestProtection.procuratorateApproval then a
  else if key == `arrestProtection.procuratorateDecision then b
  else if key == `arrestProtection.courtDecision then c
  else if key == `arrestProtection.publicSecurityExecution then d
  else .undetermined

private def each37 (p : FactStatus → Bool) : Bool :=
  p .established && p .negated && p .undetermined

private theorem each37_true {p : FactStatus → Bool} (h : each37 p = true)
    (v : FactStatus) : p v = true := by
  simp only [each37,Bool.and_eq_true] at h
  cases v <;> simp_all

private theorem verified37 : (each37 fun a => each37 fun b => each37 fun c => each37 fun d =>
    decide ((picked37.map fun plan => plan.evaluate (read37 a b c d)) =
      some ((a.or (b.or c)).and d).not)) = true := by decide +kernel

private theorem compiled37 (a b c d : FactStatus) :
    (picked37.map fun plan => plan.evaluate (read37 a b c d)) =
      some ((a.or (b.or c)).and d).not :=
  of_decide_eq_true (each37_true (each37_true (each37_true (each37_true verified37 a) b) c) d)

private def citizenPlan : Option (CompiledCondition Facts) := do
  let db ← (History.registryFor [article1,article13,article33]).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .amended2018).toOption
  let root ← (query s `defineCitizenship).toOption
  let kind ← (query s `defineCitizenship.definitionKind).toOption
  let citizen ← (query s `defineCitizenship.citizenClass).toOption
  guard (kind.cursor.modality == some .definition &&
    (← citizen.cursor.objectId.toOption).key == "cn.constitution.citizen")
  (interpret root).toOption

private def eligibility (person nationality : FactStatus) : Option FactStatus :=
  citizenPlan.map fun plan => plan.evaluate fun key =>
    if key == `defineCitizenship.person then person
    else if key == `defineCitizenship.nationality then nationality else .undetermined

private theorem citizen37 (person nationality : FactStatus) :
    eligibility person nationality = some (person.and nationality) := by
  have h : (each37 fun x => each37 fun y =>
      decide (eligibility x y = some (x.and y))) = true := by decide +kernel
  exact of_decide_eq_true (each37_true (each37_true h person) nationality)

private def arrestStatus (scope citizen arrest a b c execution : FactStatus) :=
  picked37.map fun plan =>
    (plan.toRule () (fun _ => [scope,citizen,arrest])).activeStatus (read37 a b c execution)

private theorem arrestAll (scope citizen arrest a b c execution : FactStatus) :
    arrestStatus scope citizen arrest a b c execution =
      some (scope.and (citizen.and (arrest.and ((a.or (b.or c)).and execution).not))) := by
  have h := compiled37 a b c execution
  unfold arrestStatus
  generalize picked37 = p at h ⊢
  cases p with
  | none => contradiction
  | some plan =>
    simp only [Option.map_some, Option.some.injEq] at h ⊢
    change (scope.and (citizen.and (arrest.and (plan.evaluate (read37 a b c execution))))).and .established = _
    rw [FactStatus.and_established,h]

private theorem arrestNationalityAll (scope person nationality arrest a b c execution : FactStatus) :
    (eligibility person nationality).bind (fun citizen =>
      arrestStatus scope citizen arrest a b c execution) =
      some (scope.and ((person.and nationality).and (arrest.and ((a.or (b.or c)).and execution).not))) := by
  rw [citizen37]
  exact arrestAll scope _ arrest a b c execution

private theorem arrestRepresentative (scope citizen arrest a b c execution : FactStatus) :
    let key := (a.or (b.or c)).and execution
    arrestStatus scope citizen arrest a b c execution =
      arrestStatus scope citizen arrest key .negated .negated .established := by
  dsimp only
  rw [arrestAll,arrestAll]
  generalize (a.or (b.or c)).and execution = key
  cases key <;> rfl

#print axioms arrestRepresentative
#print axioms arrestNationalityAll

end Procedure37

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.PersonalFreedom
open CnLaw.Semantics.OrganizationAuthority
open prohibitDetentionAndSearch (freedomRuleForSyntax article37ConductStatusForEvidence)

private def firstSentence := personalFreedomInviolable.model.expected
private def nativeEffect37 (frame : SourceNormativeFrame) : Option (NKind × ObjectId) := do
  let [position] := frame.positions | none
  let interest ← frame.governing.subjectBinding?.bind (·.value)
  return (position.modality.value, interest)
-- The act is the lexical object. Only the whole negative predicate asserts a right.
#guard personalFreedomInviolable.infringement ==
  (⟨"action.infringe.personal-freedom"⟩ : CnLaw.Objects.ObjectId)
#guard personalFreedomInviolable.inviolability == NKind.right
#guard personalFreedomInviolable.supportedEditions.get.length == 6 &&
  personalFreedomInviolable.supportedEditions.get.all fun edition =>
    (personalFreedomInviolable.modelAt edition).any fun rule =>
      nativeEffect37 rule.expected.entitlement.effect == some (NKind.right, ⟨"cn.constitution.art37.personalFreedom"⟩)
#guard personalFreedomInviolable.personalFreedom ==
  (⟨"cn.constitution.art37.personalFreedom"⟩ : CnLaw.Objects.ObjectId)
#guard nativeEffect37 firstSentence.entitlement.effect ==
  some (.right, personalFreedomInviolable.personalFreedom)
#guard firstSentence.entitlement.activeStatus (.established, .established) == .established
#guard firstSentence.entitlement.activeStatus (.established, .negated) == .negated
#guard firstSentence.entitlement.activeStatus (.negated, .established) == .negated
#guard firstSentence.entitlement.activeStatus (.established, .undetermined) == .undetermined

private def peopleProcuratorateClass37 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨peopleProcuratorateType.key⟩
private def peopleCourtClass37 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨peopleCourtType.key⟩
private def publicSecurityClass37 : CnLaw.Objects.ObjectRef :=
  .category ⟨"cn.classification.state-organ"⟩ ⟨publicSecurityType.key⟩

private def statuses : List FactStatus := [.established, .negated, .undetermined]

-- Read the realized local groups independently of the projected rule.
open CnLaw.Organization in
private def localGroups := prohibitDetentionAndSearch.syntax.subtrees.filterMap fun part => do
  let op ← part.value.cat.conditionGrouping
  let c ← (ClauseTree.compileCondition (Facts := Unit) part
    (fun _ => some (fun _ => .undetermined))).toOption
  return (op, c.inputs)

#guard localGroups == [(.all, [`unlawfulDetention, `detentionAction]),
  (.any, [`deprivationAction, `restrictionAction]),
  (.all, [`unlawfulSearch, `searchAction])]

private def thirdSentence := prohibitDetentionAndSearch.model.expected
#guard prohibitDetentionAndSearch.personalFreedom == personalFreedomInviolable.personalFreedom
#guard prohibitDetentionAndSearch.detentionModality == .prohibition
#guard prohibitDetentionAndSearch.searchModality == .prohibition
#guard thirdSentence.freedomDeprivationBan.effect ==
  (.prohibition, prohibitDetentionAndSearch.personalFreedom)
#guard thirdSentence.bodySearchBan.effect ==
  (.prohibition, prohibitDetentionAndSearch.body)

private def freedomBan := thirdSentence.freedomDeprivationBan
#guard freedomBan.activeStatus
  (.established, .established, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .established, .negated, .established)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .negated, .established, .established)
  == .established
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .negated, .negated, .negated, .negated)
  == .negated
#guard freedomBan.activeStatus
  (.established, .established, .negated, .negated, .established, .undetermined, .negated, .established)
  == .undetermined
#guard freedomBan.activeStatus
  (.established, .negated, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .undetermined, .established, .established, .negated, .negated, .negated, .negated)
  == .established
#guard freedomBan.activeStatus
  (.established, .negated, .negated, .negated, .established, .established, .negated, .established)
  == .negated
#guard freedomBan.activeStatus
  (.established, .undetermined, .negated, .negated, .established, .negated, .established, .established)
  == .undetermined
#guard freedomBan.activeStatus
  (.negated, .established, .established, .established, .negated, .negated, .negated, .negated)
  == .negated

private def searchBan := thirdSentence.bodySearchBan
#guard searchBan.activeStatus (.established, .established, .established, .established)
  == .established
#guard searchBan.activeStatus (.established, .established, .established, .negated)
  == .negated
#guard searchBan.activeStatus (.established, .established, .undetermined, .established)
  == .undetermined
#guard searchBan.activeStatus (.established, .negated, .established, .established)
  == .negated

-- 核三种禁止的外层范围，包含只删搜查适用前提的变异。
#guard statuses.all fun scope =>
  (article37ConductStatusForEvidence scope .established (fun _ => .established)).toOption ==
    some (scope, scope)
#guard statuses.all fun scope => statuses.all fun citizen =>
  statuses.all fun search => statuses.all fun unlawful =>
    searchBan.activeStatus (scope, citizen, search, unlawful) ==
      (scope.and citizen).and (search.and unlawful)

-- 以逐项析取独立核对两种读法。只有「限制」的方式要求随选择改变。
#guard [none, some `onlyDeprivation].all fun choice =>
  (freedomRuleForSyntax choice).toOption.any fun rule =>
    statuses.all fun scope => statuses.all fun citizen =>
    statuses.all fun detention => statuses.all fun illegal =>
    statuses.all fun method => statuses.all fun deprive =>
    statuses.all fun restrict => statuses.all fun unlawful =>
      let limited := if choice.isSome then restrict else restrict.and method
      let other := ((deprive.and method).or limited).and (citizen.and unlawful)
      rule.activeStatus (scope, citizen, detention, illegal, method, deprive, restrict, unlawful) ==
        scope.and ((detention.and illegal).or other)

-- Given the same facts, the materialized reading changes the result. A failed
-- choice cannot silently return the default rule.
#guard (freedomRuleForSyntax none).toOption.any fun rule =>
  rule.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .established) == .negated
#guard (freedomRuleForSyntax (some `onlyDeprivation)).toOption.any fun rule =>
  rule.activeStatus
    (.established, .established, .negated, .negated, .negated, .negated, .established, .established) == .established
#guard match freedomRuleForSyntax (some `absent) with
  | .error .unknownCandidate => true
  | _ => false

-- Sibling legal inputs do not substitute for unknown legality of a concrete act.
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == prohibitDetentionAndSearch.searchAction then .established
    else if key == prohibitDetentionAndSearch.unlawfulSearch then .undetermined
    else .negated)).toOption == some (.negated, .undetermined)
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == prohibitDetentionAndSearch.restrictionAction ||
    key == prohibitDetentionAndSearch.unlawfulOther then .established else .negated)).toOption ==
    some (.negated, .negated)
#guard (article37ConductStatusForEvidence .established .established
  (fun key => if key == prohibitDetentionAndSearch.restrictionAction ||
    key == prohibitDetentionAndSearch.unlawfulOther then .established else .negated)
  (some `onlyDeprivation)).toOption == some (.established, .negated)

-- Each action must read its own identity and the correct legality evidence.
private def conductCases : List (CnLaw.Objects.ObjectId × CnLaw.Objects.ObjectId × Bool) :=
  [(prohibitDetentionAndSearch.detentionAction, prohibitDetentionAndSearch.unlawfulDetention, false),
   (prohibitDetentionAndSearch.deprivationAction, prohibitDetentionAndSearch.unlawfulOther, false),
   (prohibitDetentionAndSearch.restrictionAction, prohibitDetentionAndSearch.unlawfulOther, false),
   (prohibitDetentionAndSearch.searchAction, prohibitDetentionAndSearch.unlawfulSearch, true)]

private def conductStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard (conductCases.map (·.1)).eraseDups.length == 4
#guard [prohibitDetentionAndSearch.unlawfulDetention, prohibitDetentionAndSearch.unlawfulOther,
    prohibitDetentionAndSearch.unlawfulSearch].eraseDups.length == 3
#guard conductCases.all (fun (action, legality, isSearch) =>
  conductStatuses.all (fun act =>
    conductStatuses.all (fun legal =>
      let status := act.and legal
      let result := if isSearch then (.negated, status) else (status, .negated)
      (article37ConductStatusForEvidence .established .established (fun key =>
        if key == action then act else if key == legality then legal
        else if key == prohibitDetentionAndSearch.otherMeans then .established
        else .negated)).toOption == some result)))

private def detentionVersusDeprivation (action : CnLaw.Objects.ObjectId) (method : FactStatus) :=
  (article37ConductStatusForEvidence .established .established (fun key =>
    if key == action || key == prohibitDetentionAndSearch.unlawfulDetention ||
      key == prohibitDetentionAndSearch.unlawfulOther then .established
    else if key == prohibitDetentionAndSearch.otherMeans then method
    else .negated)).toOption

#guard [.negated, .undetermined].all (fun method =>
  detentionVersusDeprivation prohibitDetentionAndSearch.detentionAction method == some (.established, .negated) &&
  detentionVersusDeprivation prohibitDetentionAndSearch.deprivationAction method == some (method, .negated))

#guard (firstSentence.entitlement.effect.governing.argumentAt? .nsubj).any fun arg =>
  arg.nominalStructure.any fun member =>
    member.headBinding.any (·.value == some personalFreedomInviolable.personalFreedom) &&
    (member.ownerAlong? [.compound]).any (·.value == some personalFreedomInviolable.personalSphere)
#guard prohibitDetentionAndSearch.libertyScope.head == personalFreedomInviolable.personalFreedom
#guard (prohibitDetentionAndSearch.libertyScope.modifierAt? .compound).any
  (·.value == personalFreedomInviolable.personalSphere)

open CnLaw.Objects CnLaw.Semantics.Constitution
private def person37 : ObjectId := ⟨"case.person"⟩
private def event37 : ObjectId := ⟨"case.arrest"⟩
#guard statuses.all fun status =>
  let q : QualifiedNominalEvidence :=
    ⟨person37, fun _ _ => .undetermined, fun who kind country =>
      if who == person37 && country == GeneralPrinciple.stateNature.subject &&
        kind == PrivateProperty.protectListedOwnership.citizen then status else .undetermined⟩
  (personalFreedomInviolable.entitlement.query.evaluate (NormativeAscriptionCase.mk .established q
    (fun _ _ => .undetermined))).toOption == some (status, [(.right,[.undetermined])])

-- The holder can invoke the safeguard before any arrest. Its content
-- is the conditional prohibition, never an individual's power to arrest.
private def right37 := (personalFreedomInviolable.modelAtKnown .amended2018).reading
private def ban37 := (arrestProtection.modelAtKnown .amended2018).reading
private abbrev Observation37 := CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText
private def observed37 (key : ObjectId) (roles : List (ObjectId × ObjectId))
    (answer : Bool) (untilDay : Nat := 20210101) : Observation37 :=
  let id : ObjectId := ⟨"case.observation"⟩
  ⟨fun role => roles.lookup role,
    ⟨id, [], [⟨id, key, answer, ⟨fun d => d < untilDay⟩, .recorded ban37.source⟩]⟩⟩

private def link37 (key act : ObjectId) (answer : Bool) : Observation37 :=
  observed37 key [(⟨"role.interest"⟩, personalFreedomInviolable.personalFreedom),
    (⟨"role.prohibited-action"⟩, act),
    (⟨"role.holder-category"⟩, PrivateProperty.protectListedOwnership.citizen)] answer 20201202

private def data37 (rows : List Observation37) : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
  let keys : List ObjectId := [⟨"relation.safeguards"⟩, ⟨"relation.restricts"⟩,
    arrestProtection.arrest, arrestProtection.procuratorateApproval, arrestProtection.procuratorateDecision,
    arrestProtection.courtDecision, arrestProtection.publicSecurityExecution]
  let basis := CnLaw.LegalModel.PropertyBasis.recorded right37.source
  ⟨20201201, [⟨personalFreedomInviolable.personalFreedom, [right37], []⟩,
      ⟨CnLaw.Objects.RelationClaims.classificationKey, [right37], []⟩] ++
      keys.map (fun id => ⟨id, [ban37], []⟩),
    [CnLaw.Objects.RelationClaims.existenceRecord ⟨"case.exists"⟩ person37
      ⟨fun day => day >= 20200101⟩ basis true,
     CnLaw.Objects.RelationClaims.classificationRecord ⟨"case.category"⟩
       CnLaw.Objects.RelationClaims.identitySystem person37 PrivateProperty.protectListedOwnership.citizen
       ⟨fun _ => true⟩ basis true] ++ rows, fun _ _ => true⟩

private def protection37 := link37 ⟨"relation.safeguards"⟩ arrestProtection.arrest true
private def case37 (who : ObjectId) (act : ObjectId) (org : Option CnLaw.Objects.ObjectRef) (answer : Bool) :=
  observed37 act ([(⟨"role.holder"⟩, who), (⟨"role.event"⟩, event37)] ++
    match org with
    | some (.category system kind) => [(⟨"role.authoritySystem"⟩, system), (⟨"role.authority"⟩, kind)]
    | _ => []) answer

private def safeguard37 :=
  CnLaw.Syntax.RelationClaims.linkedProhibition
    (Instant := Nat) .right personalFreedomInviolable.entitlement.query arrestProtection.arrestRuleFromTree.query

private def result37 (rows : List Observation37) (event := event37) :=
  match safeguard37 (data37 (protection37 :: rows)) person37 with
  | .ok (.ok (holder, (.right, freedom), effect, check)) =>
    if holder == person37 && freedom == personalFreedomInviolable.personalFreedom &&
        effect == (NKind.prohibition, arrestProtection.arrest) then some (check event) else none
  | _ => none

#guard
  let occurred := case37 person37 arrestProtection.arrest none true
  let executed := fun who org => case37 who arrestProtection.publicSecurityExecution (some org) false
  let denied := executed person37 publicSecurityClass37
  result37 [] == some .undetermined &&
    result37 [case37 person37 arrestProtection.arrest none false, denied] == some .negated &&
    result37 [occurred, denied] == some .established &&
    result37 [occurred, denied] ⟨"case.other.event"⟩ == some .undetermined &&
    result37 [occurred, executed person37 (.category ⟨"other.system"⟩ ⟨"prc.public_security_organ"⟩)] == some .undetermined &&
  result37 [occurred] == some .undetermined &&
    result37 [occurred, executed ⟨"case.other"⟩ publicSecurityClass37] == some .undetermined &&
    result37 [occurred, executed person37 peopleCourtClass37] == some .undetermined &&
    result37 [occurred, case37 person37 arrestProtection.publicSecurityExecution (some publicSecurityClass37) true,
      case37 person37 arrestProtection.courtDecision (some peopleCourtClass37) true] == some .negated

#guard
  let data := data37 [protection37]
  let absent := fun facts who status =>
    match safeguard37 facts who with
    | .ok (.error s) => s == status
    | _ => false
  absent data ⟨"case.other"⟩ .undetermined &&
    absent { data with instant := 20190101 } person37 .undetermined &&
    absent { data with instant := 20201202 } person37 .undetermined &&
    absent { data with readingApplies := fun reading _ => reading.source != ban37.source }
      person37 .undetermined &&
    absent { data with definitions := data.definitions ++ [⟨arrestProtection.arrest, [ban37], []⟩] }
      person37 .undetermined &&
    absent (data37 [link37 ⟨"relation.safeguards"⟩ arrestProtection.courtDecision true]) person37 .undetermined &&
    absent (data37 [link37 ⟨"relation.safeguards"⟩ arrestProtection.arrest false]) person37 .negated &&
    absent (data37 [protection37, link37 ⟨"relation.safeguards"⟩ arrestProtection.arrest false])
      person37 .undetermined

-- Citation must preserve the real typed modality even with the same
-- subject and text. Construct an independent synthetic annotation and
-- re-read its actual source instead of just pretending a right is a power.
private def syntheticPower37 :=
  let original := personalFreedomInviolable.entitlement.query
  let changed : ClauseTree LegalModel.ReviewTypeBinding := original.tree.fold fun label children =>
    let update (cat : ClauseCategory LegalModel.ReviewTypeBinding) :=
      { cat with payloads := cat.payloads.map fun item =>
          if item.declaration == some ``personalFreedomInviolable.inviolability then
            { item with meaning := some (.modality .power) }
          else item }
    let next := match label with
      | .terminal c t => .terminal (update c) t
      | .phrase c k => .phrase (update c) k
      | .trace n c => .trace n (update c)
      | .bind n c => .bind n (update c)
    RoseTree.node next children
  (changed.normativeFrameFor? original.name).map fun frame =>
    { original with originCertificate := none, tree := changed, value := { original.value with effect := frame } }

#guard syntheticPower37.any fun power =>
  let original := personalFreedomInviolable.entitlement.query
  nativeEffect37 (original.field.select original.model.expected).effect ==
    some (.right, personalFreedomInviolable.personalFreedom) &&
    nativeEffect37 (power.field.select power.model.expected).effect ==
      some (.power, personalFreedomInviolable.personalFreedom)

-- Synthetic power, not a grant to arrest. A safeguard cannot stand in for
-- a restriction. A stale source/model pair may not produce a link.
#guard syntheticPower37.any fun power =>
  let query := fun kind rule rows =>
    CnLaw.Syntax.RelationClaims.linkedProhibition kind rule arrestProtection.arrestRuleFromTree.query
      (data37 rows) person37
  let limitation := link37 ⟨"relation.restricts"⟩ arrestProtection.arrest true
  (match query .right power [protection37] with | .error .incompatibleEffects => true | _ => false) &&
    (match query .power power [protection37] with | .ok (.error .undetermined) => true | _ => false) &&
    (match query .power power [limitation] with | .ok (.ok _) => true | _ => false) &&
    (match query .power { power with value := { power.value with blocked := fun _ => .established } } [limitation] with
     | .ok (.error .negated) => true | _ => false) &&
    (match query .power { power with originCertificate := none, tree := personalFreedomInviolable.syntax } [limitation] with
     | .error .incompatibleEffects => true | _ => false)

open prohibitDetentionAndSearch in
private def selected37 (action target record : ObjectId) (method : FactStatus)
    (choice : Option Lean.Name) :=
  article37ConductStatusForEvidence .established .established
    (evidenceFor person37 event37 fun who event key object =>
      if who != person37 || event != record then .undetermined
      else if key == otherMeans then
        if object == otherCategory then method else .undetermined
      else if key == action || key == unlawfulOther || key == unlawfulSearch || key == unlawfulDetention then
        if object == target then .established else .undetermined
      else .negated) choice

open prohibitDetentionAndSearch in
#guard statuses.all fun method =>
  let query := selected37 restrictionAction personalFreedom event37 method
  (query none).toOption == some (method, .negated) &&
  (query (some `onlyDeprivation)).toOption == some (.established, .negated) &&
  (selected37 deprivationAction personalFreedom event37 method (some `onlyDeprivation)).toOption ==
    some (method, .negated) &&
  (selected37 detentionAction person37 event37 method none).toOption == some (.established, .negated) &&
  (selected37 searchAction body event37 method (some `onlyDeprivation)).toOption == some (.negated, .established)
open prohibitDetentionAndSearch in
#guard (selected37 searchAction personalFreedom event37 .established none).toOption ==
  some (.negated, .undetermined)
open prohibitDetentionAndSearch in
#guard (selected37 searchAction body person37 .established none).toOption ==
  some (.undetermined, .undetermined)
open prohibitDetentionAndSearch in
#guard match selected37 restrictionAction personalFreedom event37 .negated (some `absent) with
  | .error .unknownCandidate => true
  | _ => false
CNLAW-END-TESTS -/
