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
  | S protectFamily source 49 "1"  -- AI 层级原文：句子｜婚姻、家庭、母亲和儿童受国家的保护。
    | NOUN .nsubj model protectedTheme : ArgumentStructure.ThetaRole := .theme  -- AI 层级原文：名词短语｜婚姻、家庭、母亲和儿童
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
        | NOUN .adjunction .nmod condition state model protectionAgent : ArgumentStructure.ThetaRole := .agent  -- AI 层级原文：名词短语·修饰｜国家的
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
      | VERB "有" => model planningAscription : NormativeAscription := .ascribes => { explanation := "将义务归于双方。", value := .term spousalPlanning.planningDuty }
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
    | S as raising  -- AI 层级原文：动词短语｜父母有抚养教育未成年子女的义务
      | NOUN "父母" .nsubj export_term parentTerm =>
          model parent : ObjectId := ⟨"cn.constitution.art49.parent"⟩ =>
            { explanation := "以对应亲子关系确定父母。" }
      | VERB  -- AI 层级原文：动词短语｜有抚养教育未成年子女的义务
        | VERB "有" => model raisingAscription : NormativeAscription := .ascribes => { explanation := "义务归于本分句主语。", value := .term familyCare.raiseDuty }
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
    | S .conj as supporting  -- AI 层级原文：动词短语｜成年子女有赡养扶助父母的义务
      | NOUN .nsubj condition  -- AI 层级原文：名词短语｜成年子女
        | ADJ "成年" .amod =>
            model adult : ObjectId := ⟨"cn.constitution.art49.adult"⟩ =>
              { explanation := "仅限定本分句的子女。" }
        | NOUN "子女" =>
            use_term familyCare.childTerm as adultChild =>
              { explanation := "子女由亲子关系确定，不等同于儿童。" }
      | VERB  -- AI 层级原文：动词短语｜有赡养扶助父母的义务
        | VERB "有" => model supportingAscription : NormativeAscription := .ascribes => { explanation := "义务归于本分句主语。", value := .term familyCare.supportDuty }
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
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«025-PopulationPolicy»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«046-EducationRights»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«048-EqualRights»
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

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.FamilyProtection
private def inputs49 := [GeneralPrinciple.article1,EthnicRelations.article4,PopulationPolicy.article25,EducationRights.article46,EqualRights.article48,article49]
private def id49 (n : String) : ObjectId := ⟨"cn.constitution.art49." ++ n⟩
private def child46 : ObjectId := ⟨"cn.constitution.art46.children"⟩
private def woman48 : ObjectId := ⟨"cn.constitution.art48.women"⟩
private def policy25 : ObjectId := ⟨"cn.constitution.art25.familyPlanning"⟩
private def promote25 : ObjectId := ⟨"cn.constitution.art25.implementPolicy"⟩
private def state : ObjectId := ⟨"cn-prc"⟩
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs49 article49).getD []
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
open PopulationPolicy
open CnLawNational.N.Constitution.S001

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs49 article49 (fun site index =>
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
private def state49 (org : ObjectId) := known49 (org == (state))
private def protected49 := [id49 "marriage",id49 "family",id49 "mother",child46]
private def familyDemands49 (edition : Edition) (event : ObjectId) : Option (List (FactKey ObjectId)) := do
  let db ← (History.registryFor inputs49).toOption
  let s ← (db.atEdition (article49.key `protectFamily) edition).toOption
  let h ← (query s `protectFamily.protection).toOption
  let p ← h.cursor.predication.toOption
  let keys ← (p.participationDemands event).toOption
  let action ← (query s `protectFamily.protectionAction).toOption
  let agent ← (query s `protectFamily.state).toOption
  guard (p.modality == some .duty)
  let actual ← keys.mapM fun key => do
    let .participation evidence := key.role | none
    guard (evidence.predicate.occurrence == h.id && evidence.subject == evidence.target.asReference &&
      evidence.participant.occurrence == agent.id && evidence.participant.identity == .object state &&
      evidence.role == .thematic .agent && evidence.nominalAction.any (fun a => a.occurrence == action.id && a.identity == id49 "protection") &&
      evidence.nominalQualifications.any (fun edge => edge.governor == action.id && edge.member.occurrence == agent.id))
    return evidence.target.identity
  guard (actual == protected49)
  return keys
#guard History.supportedEditions.all fun e => (familyDemands49 e event49).isSome
private def nativeFamily49 (event : ObjectId) (scope : FactStatus) (actor : ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → FactStatus) : Option (List (Option ObjectId × FactStatus × FactStatus)) := do
  let keys ← familyDemands49 .enacted1982 event
  keys.mapM fun key => do
    let .participation evidence := key.role | none
    let .object provider := evidence.participant.identity | none
    let due := scope.and (actor provider)
    let report ← key.participationReport due [(key,observed event provider evidence.target.identity)]
    return (some evidence.target.identity,report.applicability,report.observed)
#guard nativeFamily49 event49 .established state49
    (fun e s t => (state49 s).and (known49 (e == event49 && t == (id49 "mother")))) ==
  some (protected49.map fun t => (some t, .established, known49 (t == (id49 "mother"))))
#guard (nativeFamily49 event49 .established (fun _ => .negated)
    (fun _ _ _ => .established)).any (·.all fun r => r.2.1 == .negated)
#guard (nativeFamily49 event49 .established (fun who => known49 (who == one49))
    (fun _ _ _ => .undetermined)).any (·.all fun r => r.2.1 == .undetermined)
#guard (nativeFamily49 event49 .established state49
    (fun e s _ => known49 (e == two49 && s == (state)))).any
      (·.all fun r => r.2.2 == .undetermined)

private def planningSource49 (edition : Edition) : Option (ObjectId × ObjectId × ObjectId × Nat) := do
  let db ← (History.registryFor inputs49).toOption
  let s ← (db.atEdition (article49.key `spousalPlanning) edition).toOption
  let root ← (query s `spousalPlanning).toOption
  let act ← (query s `spousalPlanning.practice).toOption
  let frame ← (root.cursor.ascribedAction act.cursor).toOption
  let target ← frame.object
  let party ← (frame.position.holder.nominalHead).toOption
  let count ← (query s `spousalPlanning.both).toOption
  let some (.quantityMagnitude n) := count.cursor.binding.bind (·.meaning) | none
  let canonical ← (db.atEdition (PopulationPolicy.article25.key `populationPolicy) edition).toOption
  let origin ← (query canonical `populationPolicy.policy).toOption
  let localPolicy ← (query s `spousalPlanning.policy).toOption
  let citation ← (localPolicy.cursor.resolve `populationPolicy.familyPlanningTerm).toOption
  guard (citation.target.record.site == canonical.record.site &&
    (← origin.cursor.objectId.toOption) == policy25 &&
    (← localPolicy.cursor.objectId.toOption) == policy25)
  guard (frame.position.kind == .duty && frame.subject.isNone && count.cursor.node.row.grammar.dependency == some .nummod &&
    frame.position.holder.node.start ≤ count.id && count.id ≤ frame.position.holder.id)
  return (← act.cursor.identity,← target.objectId.toOption,← party.objectId.toOption,n)
#guard History.supportedEditions.all fun e => planningSource49 e == some (id49 "practice",policy25,id49 "spouses",2)
#guard id49 "practice" != promote25
#guard History.supportedEditions.all fun e => ScopeEvidence.modalities article25 e [(`populationPolicy,[`modality])] == some [.purpose] &&
  (planningSource49 e).isSome
private def planningAt49 (event first second : ObjectId) (scope : FactStatus)
    (relation : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  ((do
    let (action,target,party,count) ← planningSource49 .amended2018
    let plan ← ScopeEvidence.conditions article49 `spousalPlanning `spousalPlanning
    let due ← ScopeEvidence.observe plan scope [(`spousalPlanning.spouses,
      if [first,second].eraseDups.length == count then relation event party first second else .negated)]
    let db ← (History.registryFor inputs49).toOption
    let selected ← (db.atEdition (article49.key `spousalPlanning) .amended2018).toOption
    let root ← (query selected `spousalPlanning).toOption
    let act ← (query selected `spousalPlanning.practice).toOption
    let frame ← (root.cursor.ascribedAction act.cursor).toOption
    [first,second].mapM fun person => do
      let key ← (frame.conductDemand event person).toOption
      let .relation holder predicate object := key.role | none
      guard (holder == person && predicate == action && object == target)
      return (person,due,key.read [(key,observed event holder predicate object)])) :
      Option (List (ObjectId × FactStatus × FactStatus))).getD []

-- The same native action/member reader supplies the independent family
-- obligations. Kinship orientation selects the child in the case, not
-- a copied author list of actions or invented legal object.
private def careContents49 (support : Bool) : Option (List ObjectId) := do
  let db ← (History.registryFor inputs49).toOption
  let s ← (db.atEdition (article49.key `familyCare) .amended2018).toOption
  let name := if support then `familyCare.supporting else `familyCare.raising
  let root ← (query s name).toOption
  let [position] ← root.cursor.ascriptions | none
  let [acl] := position.modifiers | none
  let frames ← acl.relativePredications.toOption
  guard (position.kind == .duty)
  frames.mapM fun p => do
    let actual ← (root.cursor.ascribedAction p.predicate).toOption
    let target ← actual.object
    let holder ← actual.position.holder.nominalHead.toOption
    let targetHead ← target.nominalHead.toOption
    guard (actual.subject.isNone && (← holder.objectId.toOption) == (if support then id49 "child" else id49 "parent") &&
      (← targetHead.objectId.toOption) == (if support then id49 "parent" else id49 "child"))
    p.predicate.objectId.toOption

private def relativeCare49 (support : Bool) (event actor recipient : ObjectId) (scope : FactStatus)
    (relation qualify : ObjectId → ObjectId → ObjectId → FactStatus)
    (performed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :=
  ((do
    let actions ← careContents49 support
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
    let db ← (History.registryFor inputs49).toOption
    let selected ← (db.atEdition (article49.key `familyCare) .amended2018).toOption
    let root ← (query selected key).toOption
    let [position] ← root.cursor.ascriptions | none
    let [acl] := position.modifiers | none
    let frames ← acl.relativePredications.toOption
    let rows ← frames.mapM fun frame => do
      let actual ← (root.cursor.ascribedAction frame.predicate).toOption
      let demand ← (actual.conductDemand (event,recipient) actor).toOption
      let action ← frame.predicate.objectId.toOption
      let target ← actual.object
      let targetHead ← target.nominalHead.toOption
      guard ((← targetHead.objectId.toOption) == (if support then id49 "parent" else id49 "child"))
      let validKey : Bool := match demand.role with
        | .relation holder predicate object => holder == actor && predicate == action &&
            object == (if support then id49 "parent" else id49 "child")
        | .qualifiedCondition holder predicate object _ => holder == actor && predicate.identity == some action &&
            object.identity == (if support then id49 "parent" else id49 "child")
        | _ => false
      guard validKey
      return (action,due,demand.read [(demand,performed event actor action recipient)])
    guard (rows.map (·.1) == actions)
    return rows) :
      Option (List (ObjectId × FactStatus × FactStatus))).getD []

#guard careContents49 false == some [(id49 "nurture"),(id49 "educate")]
#guard careContents49 true == some [(id49 "maintain"),(id49 "assist")]
private def planning49 (other action : ObjectId) :=
  planningAt49 event49 one49 other .established
    (fun e rel a b => known49 (e == event49 && rel == (id49 "spouses") && a == one49 && b == two49))
    (fun e who step obj => known49 (e == event49 && who == one49 && step == action && obj == (policy25)))
#guard planning49 two49 (id49 "practice") ==
  [(one49,.established,.established),(two49,.established,.undetermined)]
#guard let rows := planning49 two49 promote25
  rows.length == 2 && rows.all (·.2.2 == .undetermined)
#guard let rows := planning49 one49 (id49 "practice")
  rows.length == 2 && rows.all (·.2.1 == .negated)
#guard let rows := planning49 event49 (id49 "practice")
  rows.length == 2 && rows.all (·.2.1 == .undetermined)

private def kin49 (e p c : ObjectId) := known49 (e == event49 && p == one49 && c == two49)
private def age49 (key : ObjectId) (status : FactStatus) (e who criterion : ObjectId) :=
  if e == event49 && who == two49 && criterion == key then status else .undetermined
private def care49 (e actor step recipient : ObjectId) :=
  known49 (e == event49 && ((actor == one49 && step == (id49 "nurture") && recipient == two49) ||
    (actor == two49 && step == (id49 "assist") && recipient == one49)))
#guard (show Option Bool from do
  let db ← (History.registryFor inputs49).toOption
  let s ← (db.atEdition (article49.key `familyCare) .amended2018).toOption
  let minor ← (query s `familyCare.minor).toOption
  let adult ← (query s `familyCare.adult).toOption
  let child ← (query s `familyCare.child).toOption
  let adultChild ← (query s `familyCare.adultChild).toOption
  let parent ← (query s `familyCare.parent).toOption
  let recipient ← (query s `familyCare.recipient).toOption
  return minor.cursor.identity == some (id49 "minor") && adult.cursor.identity == some (id49 "adult") &&
    minor.cursor.identity != adult.cursor.identity && child.cursor.identity == some (id49 "child") &&
    adultChild.cursor.objectId.toOption == child.cursor.objectId.toOption && child.id != adultChild.id &&
    parent.cursor.identity == some (id49 "parent") && recipient.cursor.objectId.toOption == parent.cursor.objectId.toOption &&
    parent.id != recipient.id && child.cursor.identity != some child46).getD false
#guard statuses49.all fun s =>
  relativeCare49 false event49 one49 two49 .established kin49 (age49 (id49 "minor") s) care49 ==
    [((id49 "nurture"),s,.established),((id49 "educate"),s,.undetermined)] &&
  relativeCare49 true event49 two49 one49 .established kin49 (age49 (id49 "adult") s) care49 ==
    [((id49 "maintain"),s,.undetermined),((id49 "assist"),s,.established)]
#guard let rows := (relativeCare49 false event49 two49 one49 .established kin49
    (fun _ _ _ => .established) care49)
  rows.length == 2 && rows.all (·.2 == (.undetermined,.undetermined))
#guard let rows := (relativeCare49 true event49 one49 two49 .established kin49
    (fun _ _ _ => .established) care49)
  rows.length == 2 && rows.all (·.2 == (.undetermined,.undetermined))
#guard let rows := (relativeCare49 false event49 one49 two49 .established kin49
    (age49 (id49 "adult") .established) care49)
  rows.length == 2 && rows.all (·.2.1 == .undetermined)
#guard let rows := (relativeCare49 true event49 two49 one49 .established kin49
    (age49 (id49 "minor") .established) care49)
  rows.length == 2 && rows.all (·.2.1 == .undetermined)

private structure FamilyBanCase49 where
  event : ObjectId
  actor : ObjectId
  target : ObjectId
  deriving DecidableEq
private def familyBanAt49 (action event actor target : ObjectId) (scope : FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : List (ObjectId × FactStatus) :=
  ((do
    let db ← (History.registryFor inputs49).toOption
    let s ← (db.atEdition (article49.key `familyProhibitions) .enacted1982).toOption
    let fields := [`familyProhibitions.disrupt,`familyProhibitions.abuse]
    let frames ← fields.mapM fun name => do
      let hit ← (query s name).toOption
      hit.cursor.predicateContentFor none |>.toOption
    let [frame] := frames.filter (fun p => p.predicate.identity == some action) | none
    guard (frame.subject.isNone && frame.modal.any (·.modality == some .prohibition))
    let targets ← frame.targets.toOption
    targets.mapM fun t => do
      let k : FamilyBanCase49 := ⟨event,actor,target⟩
      let (key,adjuncts) ← (t.observationDemands k).toOption
      let .predicateObservation actual := key.role | none
      guard (adjuncts.isEmpty && actual.subject.isNone)
      let report ← (t.observationReport k scope [(key,observed event actor action target actual.target.identity)]).toOption
      return (actual.target.identity,report.observed)) : Option (List (ObjectId × FactStatus))).getD []

private def harm49 (e actor act target group : ObjectId) :=
  known49 (e == event49 && actor == one49 && act == (id49 "abuse") &&
    target == two49 && group == (woman48))
#guard familyBanAt49 (id49 "abuse") event49 one49 two49 .established harm49 ==
  [((id49 "elderly"),.undetermined),((woman48),.established),
   ((child46),.undetermined)]
#guard let rows := familyBanAt49 (id49 "abuse") event49 two49 one49 .established harm49
  rows.length == 3 && rows.all (·.2 == .undetermined)
#guard familyBanAt49 (id49 "disrupt") event49 one49 two49 .established harm49 ==
  [((id49 "marriageFreedom"),.undetermined)]
#guard familyBanAt49 (id49 "disrupt") event49 one49 two49 .established
  (fun e a step t k => known49 (e == event49 && a == one49 && step == (id49 "disrupt") &&
    t == two49 && k == (id49 "marriageFreedom"))) == [((id49 "marriageFreedom"),.established)]

-- The modality must still govern the corresponding verb and object in
-- the instantiated sentence. These two fields have the same Lean type.
private def banGeometry49 (edition : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs49).toOption
  let s ← (db.atEdition (article49.key `familyProhibitions) edition).toOption
  let a ← (query s `familyProhibitions.disrupt).toOption
  let b ← (query s `familyProhibitions.abuse).toOption
  let first ← a.cursor.predicateContentFor none |>.toOption
  let second ← b.cursor.predicateContentFor none |>.toOption
  let m1 ← first.modal
  let m2 ← second.modal
  let site1 ← m1.parent?
  let site2 ← m2.parent?
  let targets1 ← first.targets.toOption
  let targets2 ← second.targets.toOption
  return first.predicate.identity == some (id49 "disrupt") && second.predicate.identity == some (id49 "abuse") &&
    first.subject.isNone && second.subject.isNone && m1.modality == some .prohibition && m2.modality == some .prohibition && m1.id != m2.id &&
    (targets1.mapM fun t => t.head.objectId.toOption) == some [id49 "marriageFreedom"] &&
    (targets2.mapM fun t => t.head.objectId.toOption) == some [id49 "elderly",woman48,child46] &&
    site1.spelling == "禁止破坏婚姻自由" && site2.spelling == "禁止虐待老人、妇女和儿童").getD false
#guard History.supportedEditions.all banGeometry49
#guard (show Option Bool from do
  let db ← (History.registryFor inputs49).toOption
  let s ← (db.atEdition (article49.key `familyProhibitions) .enacted1982).toOption
  let b ← (query s `familyProhibitions.abuse).toOption
  let second ← b.cursor.predicateContentFor none |>.toOption
  let target ← second.object
  let altered := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == target.id then {row with grammar := {row.grammar with dependency := some .obl}} else row
  let certified ← certify altered
  guard (certified.index.text == s.record.tree.index.text && !validate s s.record.site altered)
  let key := article49.key `familyProhibitions
  let edited : Registry Edition := {db with record := fun id epoch =>
    if id == key && epoch == .enacted1982 then .ok ⟨s.record.site,certified⟩ else db.record id epoch}
  let changed ← (edited.atEdition key .enacted1982).toOption
  let first ← (query changed `familyProhibitions.disrupt).toOption
  let second ← (query changed `familyProhibitions.abuse).toOption
  let firstFrame ← first.cursor.predicateContentFor none |>.toOption
  let firstTargets ← firstFrame.targets.toOption
  let secondFrame ← second.cursor.predicateContentFor none |>.toOption
  return (firstTargets.mapM fun t => t.head.objectId.toOption) == some [id49 "marriageFreedom"] &&
    secondFrame.object.isNone && secondFrame.targets.toOption.isNone && banGeometry49 .enacted1982).getD false

CNLAW-END-TESTS -/
