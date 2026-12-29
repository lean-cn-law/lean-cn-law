import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 婚姻家庭保护及家庭成员的义务

亲子关系按父母在前、子女在后取证。未成年、成年分别取证，不从一项缺证推定另一项。
两项禁令核具体行为，不推定已经违法或应受何种处罚。
-/

namespace CnLaw.Semantics.Constitution.FamilyProtection
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article49
  retained_from .enacted1982
  where
  | S protectFamily source 49 "1" model protectionRule  -- AI 层级原文：句子｜婚姻、家庭、母亲和儿童受国家的保护。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜婚姻、家庭、母亲和儿童
      | NOUN "婚姻" export_term marriageTerm =>
          model marriage : ObjectId := ⟨"cn.constitution.art49.marriage"⟩ =>
            { explanation := "与家庭并列的保护对象。" }
      | PUNCT "、"
      | NOUN "家庭" .conj export_term familyTerm =>
          model family : ObjectId := ⟨"cn.constitution.art49.family"⟩ =>
            { explanation := "保护家庭本身，区别于家庭生活领域的平等。" }
      | PUNCT "、"
      | NOUN "母亲" .conj export_term motherTerm =>
          model mother : ObjectId := ⟨"cn.constitution.art49.mother"⟩ =>
            { explanation := "母亲是单独列举的保护对象。" }
      | CCONJ "和", { explanation := "连接最后两项。" }
      | NOUN "儿童" .conj export_term childrenTerm =>
          model children := cultivateFullDevelopment.children =>
            { explanation := "沿用第四十六条的儿童，不与亲子关系中的子女混同。" }
    | VERB  -- AI 层级原文：动词短语｜受国家的保护
      | VERB "受" => model protection : NKind := .duty =>
          { explanation := "前列四项都是受保护对象；承担保护义务的是国家。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国家的保护
        | NOUN .adjunction .nmod condition  -- AI 层级原文：名词短语·修饰｜国家的
          | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state => { explanation := "保护职责归于国家。" }
          | PART "的", { explanation := "限定保护的主体。", value := .term protectFamily.state }
        | NOUN "保护" => model protectionAction : ObjectId := ⟨"cn.constitution.art49.protection"⟩ =>
            { explanation := "保护行为，区别于规范所赋予国家的义务。" }
    | PUNCT "。"
  | S spousalPlanning source 49 "2"  -- AI 层级原文：句子｜夫妻双方有实行计划生育的义务。
    | NOUN .nsubj condition spouses  -- AI 层级原文：名词短语｜夫妻双方
      | NOUN "夫妻" export_term spousesTerm =>
          model spouses : ObjectId := ⟨"cn.constitution.art49.spouses"⟩ =>
            { explanation := "配偶关系须由个案证据确定。" }
      | NUM "双方" .nummod => model both : Nat := 2 => { explanation := "分别核对每一方，不以一方行为替代另一方。" }
    | VERB  -- AI 层级原文：动词短语｜有实行计划生育的义务
      | VERB "有", { explanation := "将义务归于双方。", value := .term spousalPlanning.planningDuty }
      | NOUN .obj  -- AI 层级原文：名词短语｜实行计划生育的义务
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜实行计划生育的
          | VERB as planningContents  -- AI 层级原文：动词短语｜实行计划生育
            | VERB "实行" =>
                model practice : ObjectId := ⟨"cn.constitution.art49.practice"⟩ =>
                  { explanation := "夫妻实行，与国家推行是不同的行为。" }
            | NOUN "计划生育" .obj =>
                use_term populationPolicy.familyPlanningTerm =>
                  model policy := populationPolicy.policy =>
                    { explanation := "沿用第二十五条的政策对象。" }
          | PART "的", { explanation := "限定义务内容。", value := .term spousalPlanning.practice }
        | NOUN "义务" => model planningDuty : NKind := .duty => { explanation := "未规定具体生育数量或处罚。" }
      , { description := "夫妻双方分别履行，同一证据不得替代另一方。" }
    | PUNCT "。"
  | S familyCare source 49 "3"  -- AI 层级原文：句子｜父母有抚养教育未成年子女的义务，成年子女有赡养扶助父母的义务。
    | VERB as raising  -- AI 层级原文：动词短语｜父母有抚养教育未成年子女的义务
      | NOUN "父母" .nsubj export_term parentTerm =>
          model parent : ObjectId := ⟨"cn.constitution.art49.parent"⟩ =>
            { explanation := "以对应亲子关系确定父母。" }
      | VERB  -- AI 层级原文：动词短语｜有抚养教育未成年子女的义务
        | VERB "有", { explanation := "义务归于本分句主语。", value := .term familyCare.raiseDuty }
        | NOUN .obj  -- AI 层级原文：名词短语｜抚养教育未成年子女的义务
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜抚养教育未成年子女的
            | VERB  -- AI 层级原文：动词短语｜抚养教育未成年子女
              , { description := "实际义务内容的句法范围。", syntaxRef := some `careContents }
              | VERB  -- AI 层级原文：动词短语｜抚养教育
                | VERB "抚养" =>
                    model nurture : ObjectId := ⟨"cn.constitution.art49.nurture"⟩ =>
                      { explanation := "抚养义务单独核对。" }
                | VERB "教育" .conj =>
                    model educate : ObjectId := ⟨"cn.constitution.art49.educate"⟩ =>
                      { explanation := "教育义务单独核对。" }
              | NOUN .obj condition  -- AI 层级原文：名词短语｜未成年子女
                | ADJ "未成年" .amod =>
                    model minor : ObjectId := ⟨"cn.constitution.art49.minor"⟩ =>
                      { explanation := "仅限定本分句的子女。" }
                | NOUN "子女" export_term childTerm =>
                    model child : ObjectId := ⟨"cn.constitution.art49.child"⟩ =>
                      { explanation := "子女由亲子关系确定，不等同于儿童。" }
            | PART "的", { explanation := "两项行为均属义务内容。", value := .term familyCare.nurture }
          | NOUN "义务" => model raiseDuty : NKind := .duty => { explanation := "本分句的法定义务。" }
      , { description := "未成年是亲子关系中该子女的资格，各自观察抚养和教育。" }
    | PUNCT "，"
    | VERB .conj as supporting  -- AI 层级原文：动词短语｜成年子女有赡养扶助父母的义务
      | NOUN .nsubj condition  -- AI 层级原文：名词短语｜成年子女
        | ADJ "成年" .amod =>
            model adult : ObjectId := ⟨"cn.constitution.art49.adult"⟩ =>
              { explanation := "仅限定本分句的子女。" }
        | NOUN "子女" =>
            use_term familyCare.childTerm as adultChild =>
              { explanation := "子女由亲子关系确定，不等同于儿童。" }
      | VERB  -- AI 层级原文：动词短语｜有赡养扶助父母的义务
        | VERB "有", { explanation := "义务归于本分句主语。", value := .term familyCare.supportDuty }
        | NOUN .obj  -- AI 层级原文：名词短语｜赡养扶助父母的义务
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜赡养扶助父母的
            | VERB  -- AI 层级原文：动词短语｜赡养扶助父母
              , { description := "实际义务内容的句法范围。", syntaxRef := some `supportContents }
              | VERB  -- AI 层级原文：动词短语｜赡养扶助
                | VERB "赡养" =>
                    model maintain : ObjectId := ⟨"cn.constitution.art49.maintain"⟩ =>
                      { explanation := "赡养义务单独核对。" }
                | VERB "扶助" .conj =>
                    model assist : ObjectId := ⟨"cn.constitution.art49.assist"⟩ =>
                      { explanation := "扶助义务单独核对。" }
              | NOUN "父母" .obj =>
                  use_term familyCare.parentTerm as recipient =>
                    { explanation := "以对应亲子关系确定父母。" }
            | PART "的", { explanation := "两项行为均属义务内容。", value := .term familyCare.maintain }
          | NOUN "义务" => model supportDuty : NKind := .duty => { explanation := "本分句的法定义务。" }
      , { description := "成年是亲子关系中该子女的资格，各自观察赡养和扶助。" }
    | PUNCT "。"
  | S familyProhibitions source 49 "4"  -- AI 层级原文：句子｜禁止破坏婚姻自由，禁止虐待老人、妇女和儿童。
    | VERB as prohibitionFrames  -- AI 层级原文：动词短语｜禁止破坏婚姻自由，禁止虐待老人、妇女和儿童
      | VERB  -- AI 层级原文：动词短语｜禁止破坏婚姻自由
        | VERB "禁止" .aux => model disruptBan : NKind := .prohibition => { explanation := "仅支配后接的行为和对象。" }
        | VERB  -- AI 层级原文：动词短语｜破坏婚姻自由
          | VERB "破坏" =>
              model disrupt : ObjectId := ⟨"cn.constitution.art49.disrupt"⟩ =>
                { explanation := "由具体行为证据确定。" }
          | NOUN .obj export_term marriageFreedomTerm  -- AI 层级原文：名词短语｜婚姻自由
            | NOUN "婚姻" .nmod =>
                use_term protectFamily.marriageTerm as marriage =>
                  { explanation := "限定自由的领域。" }
            | NOUN "自由" =>
                model marriageFreedom : ObjectId := ⟨"cn.constitution.art49.marriageFreedom"⟩ =>
                  { explanation := "破坏行为的对象是婚姻自由。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜禁止虐待老人、妇女和儿童
        | VERB "禁止" .aux => model abuseBan : NKind := .prohibition => { explanation := "仅支配后接的行为和对象。" }
        | VERB  -- AI 层级原文：动词短语｜虐待老人、妇女和儿童
          | VERB "虐待" =>
              model abuse : ObjectId := ⟨"cn.constitution.art49.abuse"⟩ =>
                { explanation := "由具体行为证据确定。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜老人、妇女和儿童
            | NOUN "老人" export_term elderlyTerm =>
                model elderly : ObjectId := ⟨"cn.constitution.art49.elderly"⟩ =>
                  { explanation := "老人独立列举，不预设年龄界线。" }
            | PUNCT "、"
            | NOUN "妇女" .conj => use_term equalLifeRights.womenTerm as women => { explanation := "沿用第四十八条妇女。" }
            | CCONJ "和", { explanation := "连接最后两项。" }
            | NOUN "儿童" .conj => use_term protectFamily.childrenTerm as children => { explanation := "与首款儿童同义。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.FamilyProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«049-FamilyProtection»
import CnLawNational.N.Constitution.S001.Part001

namespace SelectedScope49
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open FamilyProtection

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check49 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article49]).toOption
  let s ← (db.atEdition (article49.key `spousalPlanning) epoch).toOption
  let region ← (query s `spousalPlanning).toOption
  let endpoint ← (query s `spousalPlanning.planningDuty).toOption
  guard (endpoint.cursor.modality == some .duty)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`spousalPlanning.spouses])
  guard (states.all fun a =>
    plan.evaluate (fun key =>
      if key == `spousalPlanning.spouses then a else
      .undetermined) == a)
  let s ← (db.atEdition (article49.key `familyCare) epoch).toOption
  let region ← (query s `familyCare.raising).toOption
  let endpoint ← (query s `familyCare.raiseDuty).toOption
  guard (endpoint.cursor.modality == some .duty)
  let wrong ← (query s `familyCare.supportDuty).toOption
  guard (region.node.start ≤ endpoint.id && endpoint.id < region.id)
  guard (wrong.id < region.node.start || region.id < wrong.id)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`familyCare.minor, `familyCare.child])
  guard (states.all fun a => states.all fun b =>
    plan.evaluate (fun key =>
      if key == `familyCare.minor then a else
      if key == `familyCare.child then b else
      .undetermined) == a.and b)

  let subject ← region.cursor.role .nsubj
  let who ← (query s `familyCare.parent).toOption
  let recipient ← (query s `familyCare.child).toOption
  let other ← (query s `familyCare.adultChild).toOption
  guard (subject.node.start ≤ who.id && who.id ≤ subject.id && subject.id < recipient.id)
  guard (region.node.start ≤ recipient.id && recipient.id < region.id)
  guard (other.id < region.node.start || other.id > region.id)
  let s ← (db.atEdition (article49.key `familyCare) epoch).toOption
  let region ← (query s `familyCare.supporting).toOption
  let endpoint ← (query s `familyCare.supportDuty).toOption
  guard (endpoint.cursor.modality == some .duty)
  let wrong ← (query s `familyCare.raiseDuty).toOption
  guard (region.node.start ≤ endpoint.id && endpoint.id < region.id)
  guard (wrong.id < region.node.start || region.id < wrong.id)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`familyCare.adult, `familyCare.adultChild])
  guard (states.all fun a => states.all fun b =>
    plan.evaluate (fun key =>
      if key == `familyCare.adult then a else
      if key == `familyCare.adultChild then b else
      .undetermined) == a.and b)

  let subject ← region.cursor.role .nsubj
  let who ← (query s `familyCare.adultChild).toOption
  let recipient ← (query s `familyCare.recipient).toOption
  let other ← (query s `familyCare.parent).toOption
  guard (subject.node.start ≤ who.id && who.id ≤ subject.id && subject.id < recipient.id)
  guard (region.node.start ≤ recipient.id && recipient.id < region.id)
  guard (other.id < region.node.start || other.id > region.id)
  let otherBranch ← (query s `familyCare.raising).toOption
  guard (otherBranch.id != region.id && (query s `familyProhibitions.disrupt).toOption.isNone)
  let duplicate := s.record.tree.rows.map fun row =>
    if row.names.contains `familyCare.supporting then
      { row with names := `familyCare.raising :: row.names } else row
  guard (duplicate.map (·.shape) == s.record.tree.rows.map (·.shape) && (prepare duplicate).isNone)
  return true
#guard History.supportedEditions.all fun e => check49 e == some true
end SelectedScope49

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.FamilyProtection
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article49] article49).getD []
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open PopulationPolicy
open CnLawNational.N.Constitution.S001

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article49] article49 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    match site.source.provision.paragraph with
    | "1" => groups.contains ["婚姻","、","家庭","、","母亲","和","儿童"] &&
             groups.contains ["受","国家的保护"]
    | "2" => groups.contains ["夫妻","双方"] && groups.contains ["实行","计划生育"]
    | "3" => groups.contains ["父母","有抚养教育未成年子女的义务"] &&
             groups.contains ["成年子女","有赡养扶助父母的义务"] &&
             groups.contains ["抚养教育","未成年子女"] && groups.contains ["赡养扶助","父母"]
    | "4" => groups.contains ["破坏","婚姻自由"] && groups.contains ["虐待","老人、妇女和儿童"]
    | _ => false
)).isSome

private def national49 := i_113.rules ++ i_114.rules ++ i_115.rules ++ i_116.rules
#guard History.supportedEditions.all fun e =>
  ScopeEvidence.modalities article49 e
    [(`protectFamily,[`protection]),(`spousalPlanning,[`planningDuty]),
     (`familyCare,[`raiseDuty,`supportDuty]),(`familyProhibitions,[`disruptBan,`abuseBan])] ==
    some (national49.map (·.kind))
#guard [i_113.rules, i_114.rules, i_115.rules, i_116.rules].map
  (fun rs => String.intercalate "，" (rs.map (·.quote))) == (sentences.map (·.source.quotation)).eraseDups

private def event49 : ObjectId := ⟨"event"⟩
private def one49 : ObjectId := ⟨"person1"⟩
private def two49 : ObjectId := ⟨"person2"⟩
private def known49 (ok : Bool) : FactStatus := if ok then .established else .undetermined
private def statuses49 : List FactStatus := [.established,.undetermined,.negated]
private def state49 (org : ObjectId) := known49 (org == GeneralPrinciple.stateNature.subject)
private def protected49 := [protectFamily.marriage,protectFamily.family,protectFamily.mother,
  EducationRights.cultivateFullDevelopment.children]
#guard protectFamily.protectionRule.effect.governing.membersAt? .nsubj == some protected49
#guard (protectFamily.protectionRule.effect.governing.argumentAt? .obj).any fun arg =>
  arg.nominalFrames.any (fun nominal => nominal.head == protectFamily.protectionAction &&
    nominal.directQualifications.any (fun edge => edge.role == .nmod && edge.modifier.value == protectFamily.state))

private def nativeFamily49 (event : ObjectId) scope (actor : ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → FactStatus) :=
  let facts : NormativeMemberCase (ObjectId → FactStatus) :=
    ⟨scope, actor, .dependency .nsubj, fun modality frame item =>
      ((do
        let arg ← frame.argumentAt? .obj
        let [nominal] := arg.nominalFrames | none
        let [owner] := nominal.directQualifications.filter (·.role == .nmod) | none
        let actual ← item.value
        if modality.value == .duty then some (observed event owner.modifier.value actual) else none) :
          Option FactStatus).getD .undetermined⟩
  let evaluated : Except ConditionError (FactStatus × List (NKind × List (List NormativeMemberReport))) :=
    protectFamily.protectionRule.query.evaluate facts
  evaluated.toOption.map fun (due, reports) =>
    reports.flatMap (fun (entry : NKind × List (List NormativeMemberReport)) => entry.2.flatten.map fun (report : NormativeMemberReport) => (report.member.value, due, report.status))

#guard nativeFamily49 event49 .established state49
    (fun e s t => (state49 s).and (known49 (e == event49 && t == protectFamily.mother))) ==
  some (protected49.map fun t => (some t, .established, known49 (t == protectFamily.mother)))
#guard (nativeFamily49 event49 .established (fun _ => .negated)
    (fun _ _ _ => .established)).any (·.all fun r => r.2.1 == .negated)
#guard (nativeFamily49 event49 .established (fun who => known49 (who == one49))
    (fun _ _ _ => .undetermined)).any (·.all fun r => r.2.1 == .undetermined)
#guard (nativeFamily49 event49 .established state49
    (fun e s _ => known49 (e == two49 && s == protectFamily.state))).any
      (·.all fun r => r.2.2 == .undetermined)

#guard spousalPlanning.policy == populationPolicy.policy && spousalPlanning.practice != populationPolicy.promote
#guard populationPolicy.modality == .purpose && spousalPlanning.planningDuty == .duty
private def planningAt49 (event first second : ObjectId) (scope : FactStatus)
    (relation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  ((do
    let frame := spousalPlanning.planningContents
    let action ← frame.predicate
    let [target] ← frame.membersAt? .obj | none
    let [party] ← (spousalPlanning.syntax.fieldOccurrence? ``spousalPlanning.spouses).bind
      (fun (_, part) => part.nominalMembers?) | none
    let plan ← ScopeEvidence.conditions article49 `spousalPlanning `spousalPlanning
    let due ← ScopeEvidence.observe plan scope [(`spousalPlanning.spouses,
      if [first,second].eraseDups.length == spousalPlanning.both
      then relation event party first second else .negated)]
    return Observation.assessMembers [first,second]
      (fun person => (person, (person, action, target))) (fun _ _ => due) (observed event)) :
      Option (List (ObjectId × FactStatus × FactStatus))).getD []

-- The same native action/member reader supplies the independent family
-- obligations. Kinship orientation selects the child in the case, not
-- a copied author list of actions or invented legal object.
private def careContents49 (support : Bool) : Option (List SourcePredicateFrame) := do
  let ref := if support then `supportContents else `careContents
  let (path, _) ← resolveSourceEndpoint? (sourceOccurrences familyCare.syntax) ref
  familyCare.syntax.predicateExtentFrames? path true

private def relativeCare49 (support : Bool) (event actor recipient : ObjectId) (scope : FactStatus)
    (relation qualify : ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  ((do
    let frames ← careContents49 support
    let (parent, child) := if support then (recipient, actor) else (actor, recipient)
    let key := if support then `familyCare.supporting else `familyCare.raising
    let age := if support then `familyCare.adult else `familyCare.minor
    let person := if support then `familyCare.adultChild else `familyCare.child
    let db ← (History.registryFor [article49]).toOption
    let s ← (db.atEdition (article49.key `familyCare) .amended2018).toOption
    let hit ← (Static.query s key).toOption
    let plan ← (Static.interpret hit).toOption
    let criterion := (← (Static.query s age).toOption).cursor
    guard (criterion.node.row.grammar.dependency == some .amod &&
      hit.node.start ≤ criterion.id && criterion.id < hit.id)
    let due ← ScopeEvidence.observe plan scope
      [(age,qualify event child (← criterion.identity)),(person,relation event parent child)]
    let actions ← frames.mapM fun frame => do
      let action ← frame.predicate
      return action
    return Observation.assessMembers actions (fun action => (action,(actor,action,recipient)))
      (fun _ _ => due) (performed event)) :
      Option (List (ObjectId × FactStatus × FactStatus))).getD []

#guard (careContents49 false).map (·.map (·.predicate)) == some [some familyCare.nurture,some familyCare.educate]
#guard (careContents49 true).map (·.map (·.predicate)) == some [some familyCare.maintain,some familyCare.assist]
private def planning49 (other action : ObjectId) :=
  planningAt49 event49 one49 other .established
    (fun e rel a b => known49 (e == event49 && rel == spousalPlanning.spouses && a == one49 && b == two49))
    (fun e who step obj => known49 (e == event49 && who == one49 && step == action && obj == populationPolicy.policy))
#guard planning49 two49 spousalPlanning.practice ==
  [(one49,.established,.established),(two49,.established,.undetermined)]
#guard (planning49 two49 populationPolicy.promote).all (·.2.2 == .undetermined)
#guard (planning49 one49 spousalPlanning.practice).all (·.2.1 == .negated)
#guard (planning49 event49 spousalPlanning.practice).all (·.2.1 == .undetermined)

private def kin49 (e p c : ObjectId) := known49 (e == event49 && p == one49 && c == two49)
private def age49 (key : ObjectId) (status : FactStatus) (e who criterion : ObjectId) :=
  if e == event49 && who == two49 && criterion == key then status else .undetermined
private def care49 (e actor step recipient : ObjectId) :=
  known49 (e == event49 && ((actor == one49 && step == familyCare.nurture && recipient == two49) ||
    (actor == two49 && step == familyCare.assist && recipient == one49)))
#guard familyCare.minor != familyCare.adult && familyCare.child == familyCare.adultChild &&
  familyCare.parent == familyCare.recipient && familyCare.child != protectFamily.children
#guard statuses49.all fun s =>
  relativeCare49 false event49 one49 two49 .established kin49 (age49 familyCare.minor s) care49 ==
    [(familyCare.nurture,s,.established),(familyCare.educate,s,.undetermined)] &&
  relativeCare49 true event49 two49 one49 .established kin49 (age49 familyCare.adult s) care49 ==
    [(familyCare.maintain,s,.undetermined),(familyCare.assist,s,.established)]
#guard (relativeCare49 false event49 two49 one49 .established kin49
    (fun _ _ _ => .established) care49).all (·.2 == (.undetermined,.undetermined))
#guard (relativeCare49 true event49 one49 two49 .established kin49
    (fun _ _ _ => .established) care49).all (·.2 == (.undetermined,.undetermined))
#guard (relativeCare49 false event49 one49 two49 .established kin49
    (age49 familyCare.adult .established) care49).all (·.2.1 == .undetermined)
#guard (relativeCare49 true event49 two49 one49 .established kin49
    (age49 familyCare.minor .established) care49).all (·.2.1 == .undetermined)

private def familyBans49 (edition : Edition) : Option NativeSentenceSource :=
  (article49.nativeSourcesAt edition).find? fun source => source.reading.source.provision.paragraph == "4"

private def familyBanAt49 (action event actor target : ObjectId) (scope : FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (ObjectId × FactStatus) :=
  ((do
    let some source := familyBans49 .enacted1982 | none
    let rows ← (source.predicateObservations {
      party := .observed (fun _ => .established)
      scope
      context := fun _ _ _ => .established
      performed := fun frame member =>
        (frame.predicate.map (fun act => observed event actor act target member.head)).getD .undetermined
      qualification := fun _ _ _ => .established }).toOption
    let [row] := rows.filter (fun row => row.frame.predicate == some action) | none
    guard (row.frame.modality? == some .prohibition)
    return row.targets.map (fun result => (result.target.head,result.observation))) :
      Option (List (ObjectId × FactStatus))).getD []

private def harm49 (e actor act target group : ObjectId) :=
  known49 (e == event49 && actor == one49 && act == familyProhibitions.abuse &&
    target == two49 && group == EqualRights.equalLifeRights.women)
#guard familyBanAt49 familyProhibitions.abuse event49 one49 two49 .established harm49 ==
  [(familyProhibitions.elderly,.undetermined),(EqualRights.equalLifeRights.women,.established),
   (protectFamily.children,.undetermined)]
#guard (familyBanAt49 familyProhibitions.abuse event49 two49 one49 .established harm49).all (·.2 == .undetermined)
#guard familyBanAt49 familyProhibitions.disrupt event49 one49 two49 .established harm49 ==
  [(familyProhibitions.marriageFreedom,.undetermined)]
#guard familyBanAt49 familyProhibitions.disrupt event49 one49 two49 .established
  (fun e a step t k => known49 (e == event49 && a == one49 && step == familyProhibitions.disrupt &&
    t == two49 && k == familyProhibitions.marriageFreedom)) == [(familyProhibitions.marriageFreedom,.established)]

-- The modality must still govern the corresponding verb and object in
-- the instantiated sentence. These two fields have the same Lean type.
#guard article49.retainedEditions.all fun edition =>
  (familyBans49 edition).any fun source =>
    source.predicateFrames?.any fun frames =>
      frames.map (·.predicate) == [some familyProhibitions.disrupt,some familyProhibitions.abuse] &&
      frames.all (fun frame => frame.modality? == some .prohibition) &&
      frames.map (fun frame => frame.membersAt? .obj) ==
        [some [familyProhibitions.marriageFreedom],
         some [familyProhibitions.elderly,familyProhibitions.women,familyProhibitions.children]] &&
      match frames with
      | [first,second] =>
        first.source != second.source &&
        (source.tree.subtreeAt first.source).any (fun (node : ClauseTree LegalModel.ReviewTypeBinding) =>
          String.join (node.components.map (·.text)) == "禁止破坏婚姻自由") &&
        (source.tree.subtreeAt second.source).any (fun (node : ClauseTree LegalModel.ReviewTypeBinding) =>
          String.join (node.components.map (·.text)) == "禁止虐待老人、妇女和儿童")
      | _ => false

#guard (familyBans49 .enacted1982).any fun source =>
  source.predicateFrames?.any fun frames =>
    let altered : ClauseTree LegalModel.ReviewTypeBinding := source.tree.fold fun label children =>
      let node : ClauseTree LegalModel.ReviewTypeBinding := RoseTree.node label children
      if node.components.map (·.text) == ["老人","、","妇女","和","儿童"] then
        node.withDependency .obl else node
    altered.components.map (·.text) == source.tree.components.map (·.text) &&
    (altered.predicateExtentFrames? ⟨[]⟩ false).any (fun mutated =>
      mutated.map (fun frame => frame.membersAt? .obj) ==
        [some [familyProhibitions.marriageFreedom], none]) &&
    frames.map (fun frame => frame.membersAt? .obj) ==
      [some [familyProhibitions.marriageFreedom],
       some [familyProhibitions.elderly,familyProhibitions.women,familyProhibitions.children]]

CNLAW-END-TESTS -/
