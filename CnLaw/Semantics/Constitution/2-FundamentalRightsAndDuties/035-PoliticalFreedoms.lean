import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法第二章：言论、出版、集会、结社、游行、示威的自由

第三十五条自 1982 年宪法以来正文未改。本句以中华人民共和国公民为主语，
以「有」引出六项并列自由；六项分别进入同一项权利规则，互不替代，
也不以行使其中一项为另一项条件。条文未在本句设置许可或例外条件；
具体行使仍须核对其他法律的适用范围。

-/
namespace CnLaw.Semantics.Constitution.PoliticalFreedoms
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article35
  retained_from .enacted1982
  where
  | S politicalFreedoms source 35 "1"
    | NOUN .nsubj condition citizen
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定公民身份所属国家。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "六项自由的共同适用主体；不把特定活动的参加者当作公民的定义。" }
    | VERB
      | VERB "有" =>
          model entitlementAscription : NormativeAscription := .ascribes =>
            { explanation := "连接公民主体与六项自由，不等于已实际行使某项自由。" }
      | NOUN .obj export_term speechFreedomTerm ["言论", "自由"] export_term publicationFreedomTerm ["出版", "自由"]
        export_term assemblyFreedomTerm ["集会", "自由"]
        export_term associationFreedomTerm ["结社", "自由"]
        export_term processionFreedomTerm ["游行", "自由"]
        export_term demonstrationFreedomTerm ["示威", "自由"]
        | VERB .adjunction .acl
          | NOUN "言论" export_term speechTerm =>
              model speech : ObjectId := ⟨"cn.constitution.art35.speech"⟩ =>
                model speechRight : PositionId := ⟨"cn.constitution.art35.freedomOfSpeech"⟩ =>
                { explanation := "表达意见的内容或活动，不等于其法律保障。" }
          | PUNCT "、"
          | VERB "出版" .conj export_term publicationTerm =>
              model publication : ObjectId := ⟨"cn.constitution.art35.publication"⟩ =>
                model publicationRight : PositionId := ⟨"cn.constitution.art35.freedomOfPublication"⟩ =>
                { explanation := "出版活动，不等于出版自由本身。" }
          | PUNCT "、"
          | VERB "集会" .conj export_term assemblyTerm =>
              model assembly : ObjectId := ⟨"cn.constitution.art35.assembly"⟩ =>
                model assemblyRight : PositionId := ⟨"cn.constitution.art35.freedomOfAssembly"⟩ =>
                { explanation := "集会活动，不由此认定特定集会已经举行或获准。" }
          | PUNCT "、"
          | VERB "结社" .conj export_term associationTerm =>
              model association : ObjectId := ⟨"cn.constitution.art35.association"⟩ =>
                model associationRight : PositionId := ⟨"cn.constitution.art35.freedomOfAssociation"⟩ =>
                { explanation := "结社活动，不由此认定特定组织已经登记或成立。" }
          | PUNCT "、"
          | VERB "游行" .conj export_term processionTerm =>
              model procession : ObjectId := ⟨"cn.constitution.art35.procession"⟩ =>
                model processionRight : PositionId := ⟨"cn.constitution.art35.freedomOfProcession"⟩ =>
                { explanation := "游行活动，与集会、示威分别识别。" }
          | PUNCT "、"
          | VERB "示威" .conj export_term demonstrationTerm =>
              model demonstration : ObjectId := ⟨"cn.constitution.art35.demonstration"⟩ =>
                model demonstrationRight : PositionId := ⟨"cn.constitution.art35.freedomOfDemonstration"⟩ =>
                { explanation := "示威活动，与集会、游行分别识别。" }
          | PART "的", { explanation := "六项并列活动一起限定自由。", value := .term politicalFreedoms.freedomHead }
        | NOUN "自由" =>
            model freedomHead : ObjectId := ⟨"cn.constitution.art35.politicalFreedoms"⟩ =>
              model generalFreedom : NKind := .right =>
              { explanation := "六项并列动作共同修饰「自由」。" }
      , { description :=
            "六项以顿号并列，共用「的」修饰中心语「自由」；六项分别写入同一权利效果，互不设定前提。" }
    | PUNCT "。"

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«035-PoliticalFreedoms»

open CnLaw.Semantics.Constitution.Tests.Sources

open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution PoliticalFreedoms
open CnLaw.Objects CnLaw.Organization GeneralPrinciple PrivateProperty
private def exactCountrySourceMissing (e : CnLaw.Semantics.Constitution.Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article1,article13,article35]).toOption
  let selected ← (db.atEdition (article35.key `politicalFreedoms) e).toOption
  let country := (← (query selected `politicalFreedoms.country).toOption).cursor
  let relay ← (country.resolve `stateNature.prcTerm).toOption
  let .error .missingEvidence := relay.origin.resolve `preamble.paragraph5.sentence1.prcTerm | none
  return country.objectId.toOption.isNone

#guard HistoricalCorpus.supportedEditions.all fun e => exactCountrySourceMissing e == some true

private def inspectPositions (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article13,article35]).toOption
  let key := article35.key `politicalFreedoms
  let s ← (db.atEdition key e).toOption
  let root := (← (query s `politicalFreedoms).toOption).cursor
  let expected := ["Speech","Publication","Assembly","Association","Procession","Demonstration"]
  let positions ← root.ascriptions
  let contents ← positions.mapM (·.content)
  let shared := (← (query s `politicalFreedoms.generalFreedom).toOption).cursor
  let subject ← root.role .nsubj
  guard (positions.length == expected.length && positions.all (fun p =>
    p.nominal.id == shared.id && p.holder.id == subject.id && p.kind == .right))
  guard (contents.map (·.occurrence.spelling) == ["言论","出版","集会","结社","游行","示威"])
  for (c,name) in contents.zip expected do
    guard (c.action.key == "cn.constitution.art35." ++ name.decapitalize &&
      c.identity.key == "cn.constitution.art35.freedomOf" ++ name)
  let p ← (← (query s `politicalFreedoms).toOption).positionScope.toOption
  guard (p.authority.key == "cn-prc" && p.category.key == "cn.constitution.citizen" &&
    p.head.key == "cn.constitution.art35.politicalFreedoms" && p.kind == .right)
  let person : ObjectId := ⟨"case.speaker"⟩
  let member := p.membership 1 person
  let rule := p.rule .established
  guard (rule.effect == contents.map (·.identity) &&
    Observation.ruleOnMember rule id ⟨"unlisted"⟩ (fun _ _ => .established) == .negated)
  let states : List FactStatus := [.established,.negated,.undetermined]
  for force in states do
    for status in states do
      guard ((p.rule force).activeStatus (fun _ => status) == force.and status)
  let token := fun (c : Cursor s) =>
    (s.record.tree.index.nodes.toList.take c.id).countP (·.children.isEmpty)
  for ((c,name),i) in (contents.zip expected).zipIdx do
    let leaf ← (s.term (`politicalFreedoms ++ Lean.Name.mkSimple (name.decapitalize ++ "Term"))).toOption
    let term ← (s.term (`politicalFreedoms ++ Lean.Name.mkSimple (name.decapitalize ++ "FreedomTerm"))).toOption
    guard (leaf.origin.id == c.occurrence.id && leaf.spelling == c.occurrence.spelling &&
      term.spelling == leaf.spelling ++ "自由" && term.segments.map Cursor.id == [leaf.origin.id,shared.id] &&
      term.segments.map token == [3 + 2*i,15])
    let without := {rule with effect := rule.effect.filter (· != c.identity)}
    let only := {rule with effect := [c.identity]}
    guard (Observation.ruleOnMember without id c.identity (fun _ _ => .established) == .negated &&
      Observation.ruleOnMember only id c.identity (fun _ _ => .undetermined) == .undetermined &&
      (p.demand 1 person c.identity).isNone)
    let (right,fact) ← p.demand 1 person c.action
    guard (right == c.identity && fact.occurrence == c.occurrence.id &&
      fact.role == .qualifiedRelation person c.action p.head right)
    for status in states do
      let facts := [(member,FactStatus.established),(fact,status)]
      let report ← p.assess 1 person c.action .established facts
      guard (report.identity == right && report.kind == .right && report.eligible == .established &&
        report.incident == status)
      let other ← p.assess 1 ⟨"other"⟩ c.action .established facts
      guard (other.eligible == .undetermined)
    for wrong in [{fact with instanceId := 2},{fact with occurrence := shared.id},
        {fact with role := .qualifiedRelation person c.action p.head c.action},
        {fact with role := .qualifiedRelation person right p.head right}] do
      let report ← p.assess 1 person c.action .established [(member,.established),(wrong,.established)]
      guard (report.eligible == .established && report.incident == .undetermined)
    let conflict ← p.assess 1 person c.action .established
      [(member,.established),(fact,.established),(fact,.negated)]
    guard (conflict.incident == .undetermined)
  let [sentence] := article35.sentences | none
  let [first,second,_,_,_,_] := contents | none
  let frame ← root.frame
  let acl ← frame.object.role .acl
  guard ((← root.children).map Cursor.spelling ==
    ["中华人民共和国公民","有言论、出版、集会、结社、游行、示威的自由","。"] &&
    (← frame.object.children).map Cursor.id == [acl.id,shared.id] &&
    (← acl.children).map Cursor.spelling == ["言论","、","出版","、","集会","、","结社","、","游行","、","示威","的"])
  let [_,p] ← first.occurrence.node.row.value | none
  let [a,_] ← second.occurrence.node.row.value | none
  let mutations : List (Nat × Row Label Bindings) :=
    [(shared.id,{shared.node.row with value := none}),
     (second.occurrence.id,{second.occurrence.node.row with value := some [a,p]}),
     (second.occurrence.id,{second.occurrence.node.row with value := some [a]}),
     (acl.id,{acl.node.row with grammar := {acl.node.row.grammar with dependency := some .obj}}),
     (second.occurrence.id,{second.occurrence.node.row with grammar :=
       {second.occurrence.node.row.grammar with dependency := some .obj}})]
  for (i,row) in mutations do
    let old ← sentence.rows[i]?
    let bad := {article35 with sentences := [{sentence with rows := sentence.rows.set i {old with row}}]}
    let alt ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,article1,article13,bad]).toOption
    let other ← (alt.atEdition key e).toOption
    let hit ← (query other `politicalFreedoms).toOption
    guard (other.record.site == s.record.site && !validate s other.record.site other.record.tree.rows &&
      hit.cursor.ascriptions.isNone)
  return true
#guard HistoricalCorpus.supportedEditions.eraseDups.length == 6
#guard HistoricalCorpus.supportedEditions.all fun e => inspectPositions e == some true
CNLAW-END-TESTS -/
