import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：外国人的合法权益和庇护

第一款分别规定境内外国人受保护和遵守法律；第二款另设国家可以授予庇护的情形。
提出请求、存在政治原因和已经获得庇护是不同的事实，不能互相替代。
-/
namespace CnLaw.Semantics.Constitution.ForeignPersons
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article32
  retained_from .enacted1982
  where
  | S protectAndComply source 32 "1"
    -- AI 层级原文：句子｜中华人民共和国保护在中国境内的外国人的合法权利和利益，在中国境内的外国人必须遵守中华人民共和国的法律。
    | S  -- AI 层级原文：从句｜中华人民共和国保护在中国境内的外国人的合法权利和利益
      | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as state =>
          { explanation := "第一分句的保护主体；不是确定的案件办理机构。" }
      | VERB model protection := NKind.right  -- AI 层级原文：动词短语｜保护在中国境内的外国人的合法权利和利益
        | VERB "保护" =>
            model protect : ObjectId := ⟨"cn.constitution.art32.protect"⟩ =>
              { explanation := "保护适用于符合本分句条件的具体合法权利或利益。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜在中国境内的外国人的合法权利和利益
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜在中国境内的外国人的
            , { description := "权利和利益共同属于同一受限定的外国人。", adjunctDistribution := .distributive }
            | ADP .adjunction .nmod condition territory  -- AI 层级原文：介词短语·修饰｜在中国境内的
              | ADP "在", { explanation := "引入属地限定。", value := .term protectAndComply.territory }
              | NOUN .obl  -- AI 层级原文：名词短语｜中国境内
                | PROPN "中国" .nmod =>
                    model territoryCountry := stateNature.subject =>
                      { explanation := "属地证据要对应中华人民共和国。" }
                | NOUN "境内" =>
                    model territory : ObjectId := ⟨"cn.constitution.art32.withinChina"⟩ =>
                      { explanation := "属地是本款条件；不由外国人身份推出。" }
              | PART "的",
                { explanation := "在中国境内限定受保护的外国人。", value := .term protectAndComply.territory }
            | NOUN export_term foreignPersonTerm condition foreignPerson  -- AI 层级原文：名词短语｜外国人
              , { description := "境内与外国人身份是两个证据项；无证据不能预设国籍、身份或在境内。" }
              | ADJ "外国" .amod =>
                  model foreignLink : ObjectId := ⟨"cn.constitution.art32.foreignIdentityCharacter"⟩ =>
                    { explanation := "外籍自然人身份单独查证。" }
              | NOUN "人" =>
                  model foreignPerson : ObjectId := ⟨"cn.constitution.art32.foreignPerson"⟩ =>
                    { explanation := "外国自然人；不把第十八条的外国企业、组织并入。" }
            | PART "的", { explanation := "权利和利益属于该外国人。", value := .term protectAndComply.foreignPerson }
          | NOUN condition lawfulness  -- AI 层级原文：名词短语｜合法权利和利益
            | ADJ .adjunction .amod
              , { description := "合法同时修饰权利和利益，证据须对应所主张的那一项。", adjunctDistribution := .distributive }
              | ADJ "合法" =>
                  model lawfulness : ObjectId := ⟨"cn.constitution.art32.lawfulItem"⟩ =>
                    { explanation := "证据对应所主张的权益。" }
            | NOUN  -- AI 层级原文：名词短语｜权利和利益
              | NOUN "权利" =>
                  model protectedRight : ObjectId := ⟨"cn.constitution.art32.protectedRight"⟩ =>
                    { explanation := "独立核证的受保护对象类别。" }
              | CCONJ "和"
              | NOUN "利益" .conj =>
                  model protectedInterest : ObjectId := ⟨"cn.constitution.art32.protectedInterest"⟩ =>
                    { explanation := "独立核证的受保护对象类别。" }
        , { description := "合法同时限定权利和利益；查清一项权利是否合法，不等于核实所有其他权益。" }
    | PUNCT "，"
    | S .conj  -- AI 层级原文：从句｜在中国境内的外国人必须遵守中华人民共和国的法律
      | NOUN .nsubj as obligedPersons  -- AI 层级原文：名词短语｜在中国境内的外国人
        | ADP .adjunction .nmod condition complianceTerritory  -- AI 层级原文：介词短语·修饰｜在中国境内的
          | ADP "在", { explanation := "引入守法主体的属地。", value := .term protectAndComply.complianceTerritory }
          | NOUN .obl  -- AI 层级原文：名词短语｜中国境内
            | PROPN "中国" .nmod =>
                model complianceCountry := stateNature.subject =>
                  { explanation := "守法条款核对同一国家的境内事实。" }
            | NOUN "境内" =>
                model complianceTerritory := protectAndComply.territory =>
                  { explanation := "守法分句也要求境内；不要求当事人另行主张利益。" }
          | PART "的", { explanation := "在中国境内限定守法主体。", value := .term protectAndComply.compliancePerson }
        | NOUN condition compliancePerson use_term protectAndComply.foreignPersonTerm  -- AI 层级原文：名词短语｜外国人
          | ADJ "外国" .amod =>
              model complianceForeignLink := protectAndComply.foreignLink =>
                { explanation := "守法分句复用同一外国自然人范围。" }
          | NOUN "人" =>
              model compliancePerson := protectAndComply.foreignPerson =>
                { explanation := "与保护分句相同的身份类别。" }
      | VERB as complianceFrame  -- AI 层级原文：动词短语｜必须遵守中华人民共和国的法律
        | AUX "必须" .aux => model mandatory : NKind := .duty => { explanation := "必须遵守是义务。" }
        | VERB "遵守" =>
            model obey : ObjectId := ⟨"cn.constitution.art32.obey"⟩ =>
              { explanation := "核对遵守中国法律的义务，不从权利主张推出。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜中华人民共和国的法律
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国的
            | PROPN "中华人民共和国" => use_term stateNature.prcTerm as jurisdiction =>
                { explanation := "法律所属国家，区别于守法主体。" }
            | PART "的", { explanation := "限定法律归属。", value := .term protectAndComply.jurisdiction }
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm as complianceLaw =>
                { explanation := "原文所指为中华人民共和国的法律。" }
        , { description := "第二分句主体是相同范围的境内外国人；守法义务不以另行主张合法权益为前提。" }
    | PUNCT "。"

  | S asylum source 32 "2"  -- AI 层级原文：句子｜中华人民共和国对于因为政治原因要求避难的外国人，可以给予受庇护的权利。
    | PROPN "中华人民共和国" .nsubj => use_term stateNature.prcTerm as state =>
        { explanation := "可以给予庇护的国家主体，本句没有指定审理程序或机关。" }
    | VERB  -- AI 层级原文：动词短语｜对于因为政治原因要求避难的外国人，可以给予受庇护的权利
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对于因为政治原因要求避难的外国人
        | ADP "对于", { explanation := "指明可以给予权利的对象。", value := .term asylum.applicant }
        | NOUN as applicants  -- AI 层级原文：名词短语｜因为政治原因要求避难的外国人
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜因为政治原因要求避难的
            | ADP .adjunction condition politicalGround  -- AI 层级原文：介词短语·修饰｜因为政治原因
              | ADP "因为", { explanation := "政治原因限定要求避难。", value := .term asylum.politicalGround }
              | NOUN  -- AI 层级原文：名词短语｜政治原因
                | ADJ "政治" =>
                    model political : ObjectId := ⟨"cn.constitution.art32.politicalCharacter"⟩ =>
                      { explanation := "限定请求的原因属于政治因素。" }
                | NOUN "原因" =>
                    model politicalGround : ObjectId := ⟨"cn.constitution.art32.politicalGround"⟩ =>
                      { explanation := "关联的是本人的避难请求原因，不是国家作出授予的原因。" }
            | VERB condition asylumRequest  -- AI 层级原文：动词短语｜要求避难
              | VERB "要求" =>
                  model asylumRequest : ObjectId := ⟨"cn.constitution.art32.asylumRequest"⟩ =>
                    { explanation := "所请求的是避难；请求不能代替给予庇护的事实。" }
              | VERB "避难" =>
                  model refuge : ObjectId := ⟨"cn.constitution.art32.refugeSought"⟩ =>
                    { explanation := "被请求的是避难；与实际授予的权利分开。" }
            | PART "的", { explanation := "请求行为限定申请人。", value := .term asylum.asylumRequest }
          | NOUN condition applicant use_term protectAndComply.foreignPersonTerm  -- AI 层级原文：名词短语｜外国人
            | ADJ "外国" =>
                model applicantForeignLink := protectAndComply.foreignLink =>
                  { explanation := "复用外国人身份条件，不从第一款引入属地限制。" }
            | NOUN "人" =>
                model applicant := protectAndComply.foreignPerson =>
                  { explanation := "复用本条第一款的外国自然人类别，不继承境内条件。" }
      | PUNCT "，"
      | AUX "可以" => model discretion : NKind := .permission => { explanation := "可以授予，不是必须授予。" }
      | VERB "给予" =>
          model decision : ObjectId := ⟨"cn.constitution.art32.asylumGrant"⟩ =>
            { explanation := "实际有效的授予另待核证，不由申请成立推出。" }
      | NOUN  -- AI 层级原文：名词短语｜受庇护的权利
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜受庇护的
          | AUX "受", { explanation := "申请人是庇护的接受者。", value := .term asylum.shelter }
          | VERB "庇护" =>
              model shelter : ObjectId := ⟨"cn.constitution.art32.shelter"⟩ =>
                { explanation := "受庇护是权利内容，不由申请成立推出。" }
          | PART "的", { explanation := "受庇护限定权利的内容。", value := .term asylum.shelter }
        | NOUN "权利" =>
            model right : ObjectId := ⟨"cn.constitution.art32.rightToAsylum"⟩ =>
              { explanation := "实际赋权须另有有效授予事实。" }
      , { description := "国家可以授予；提出符合本条描述的请求并不自动取得权利，也不从第一款抄入未重述的属地条件。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignPersons

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«032-ForeignPersons»
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
namespace SelectedScope32
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open ForeignPersons

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check32 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article32]).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) epoch).toOption
  let region ← (query s `protectAndComply.obligedPersons).toOption
  let endpoint ← (query s `protectAndComply.mandatory).toOption
  guard (endpoint.cursor.modality == some .duty)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`protectAndComply.complianceTerritory, `protectAndComply.compliancePerson])
  guard (states.all fun a => states.all fun b =>
    plan.evaluate (fun key =>
      if key == `protectAndComply.complianceTerritory then a else
      if key == `protectAndComply.compliancePerson then b else
      .undetermined) == a.and b)
  let s ← (db.atEdition (article32.key `asylum) epoch).toOption
  let region ← (query s `asylum.applicants).toOption
  let endpoint ← (query s `asylum.discretion).toOption
  guard (endpoint.cursor.modality == some .permission)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`asylum.politicalGround, `asylum.asylumRequest, `asylum.applicant])
  guard (states.all fun a => states.all fun b => states.all fun c =>
    plan.evaluate (fun key =>
      if key == `asylum.politicalGround then a else
      if key == `asylum.asylumRequest then b else
      if key == `asylum.applicant then c else
      .undetermined) == a.and (b.and c))
  return true
#guard History.supportedEditions.all fun e => check32 e == some true
end SelectedScope32

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.ForeignPersons
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.RuleOfLaw
private def articles32 := [article1,article5,article32]
private def sites32 := (HistoricalCorpus.checkedSites articles32 article32).getD []
#guard sites32.length == 12
#guard (sites32.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sites32.filter (·.source.provision.paragraph == "2")).length == 6
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article32] article32 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    if site.source.provision.paragraph == "1" then
      groups.contains ["在中国境内的外国人的", "合法权利和利益"] &&
      groups.contains ["合法", "权利和利益"] &&
      groups.contains ["在中国境内的外国人", "必须遵守中华人民共和国的法律"] &&
      groups.contains ["必须", "遵守", "中华人民共和国的法律"]
    else
      groups.contains ["因为政治原因", "要求避难", "的"] &&
      groups.contains ["因为政治原因要求避难的", "外国人"] &&
      groups.contains ["受庇护的", "权利"]
)).isSome

private def field32 (e : Edition) (owner name : Lean.Name) : Option ObjectId := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key owner) e).toOption
  let q ← (query s name).toOption
  q.cursor.identity.orElse (fun _ => q.cursor.objectId.toOption)
private def present32 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key owner) e).toOption
  return (query s name).toOption.isSome).getD false
private def term32 (e : Edition) (owner name : Lean.Name) : Option (String × String) := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key owner) e).toOption
  let term ← (s.term name).toOption
  return (term.spelling,s.record.site.source.provision.edition)
private def damaged32 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key owner) e).toOption
  let q ← (query s name).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with value := none, names := [], grammar.references := []} else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false

#guard (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) .amended2018).toOption
  return (← (query s `protectAndComply.protection).toOption).cursor.modality == some .right).getD false
#guard term32 .enacted1982 `protectAndComply `protectAndComply.foreignPersonTerm == some ("外国人","1982-12-04")
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `asylum) e).toOption
  let applicant := (← (query s `asylum.applicant).toOption).cursor
  let parent ← applicant.parent?
  let [name] := parent.node.row.grammar.references.filterMap (fun r => match r with | .exported name => some name | _ => none) | none
  let cited ← (parent.resolve name).toOption
  return cited.origin.spelling == "外国人" && cited.targetKey == article32.key `protectAndComply).getD false

private def id32 (s : String) : ObjectId := ⟨"cn.constitution.art32." ++ s⟩
private def state32 : ObjectId := ⟨"cn-prc"⟩
private def states32 : List FactStatus := [.established,.negated,.undetermined]
private def protectedItems32 : List ObjectId := [id32 "protectedRight",id32 "protectedInterest"]
private def protection32 (e : Edition) (who item : ObjectId) (evidence : ObjectId → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) e).toOption
  let root ← (query s `protectAndComply.protection).toOption
  let verb := (← (query s `protectAndComply.protect).toOption).cursor
  let frame ← verb.predication.toOption
  let actor ← frame.subject.objectId.toOption
  let members ← frame.targets.toOption
  let ids ← members.mapM fun t => t.head.objectId.toOption
  guard (ids == protectedItems32 && frame.modality == some .right)
  if actor != who || !ids.contains item then return .negated
  let [target] := members.filter (·.head.identity == some item) | none
  let (plan,inputs) ← root.conditionInputs.toOption
  guard (plan.inputs == [`protectAndComply.territory,`protectAndComply.foreignPerson,`protectAndComply.lawfulness] &&
    target.nominalAttachments.any (fun c => c.node.row.grammar.dependency == some .nmod) &&
    target.nominalAttachments.any (fun c => c.node.row.grammar.dependency == some .amod))
  let [location,person,lawful] := inputs | none
  let country := (← (query s `protectAndComply.territoryCountry).toOption).cursor
  let aspect := (← (query s `protectAndComply.foreignLink).toOption).cursor
  guard (location.owner.node.start ≤ country.id && country.id ≤ location.owner.id && country.identity == some state32 &&
    country.node.row.grammar.dependency == some .nmod && person.owner.node.start ≤ aspect.id && aspect.id ≤ person.owner.id &&
    aspect.identity == some (id32 "foreignIdentityCharacter") && aspect.node.row.grammar.dependency == some .amod &&
    target.nominalAttachments.any (fun c => c.node.start ≤ lawful.binding.id && lawful.binding.id ≤ c.id))
  let act ← verb.objectId.toOption
  let rows ← inputs.mapM fun i => do
    let identity ← i.binding.objectId.toOption
    return (i.name,evidence identity)
  CnLaw.Semantics.Constitution.Tests.ScopeEvidence.observe plan (evidence act) rows
#guard protection32 .amended2018 state32 (id32 "protectedRight") (fun key => if key == id32 "lawfulItem" then .undetermined else .established) == some .undetermined
#guard protection32 .amended2018 state32 (id32 "protectedInterest") (fun key => if key == id32 "withinChina" then .negated else .established) == some .negated
#guard protection32 .amended2018 state32 ⟨"unlisted"⟩ (fun _ => .established) == some .negated
#guard protection32 .amended2018 ⟨"wrong-authority"⟩ (id32 "protectedRight") (fun _ => .established) == some .negated
#guard states32.all fun scope => states32.all fun loc => states32.all fun identity => states32.all fun lawful =>
  protection32 .amended2018 state32 (id32 "protectedRight") (fun key =>
    if key == id32 "protect" then scope else if key == id32 "withinChina" then loc
    else if key == id32 "foreignPerson" then identity else if key == id32 "lawfulItem" then lawful else .undetermined) ==
  some ((scope.and loc).and (identity.and lawful))

private def compliance32 (e : Edition) (law : ObjectId) (ev : ObjectId → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) e).toOption
  let subject ← (query s `protectAndComply.obligedPersons).toOption
  let verb := (← (query s `protectAndComply.obey).toOption).cursor
  let frame ← verb.predication.toOption
  let [member] ← frame.targets.toOption | none
  let head ← member.head.objectId.toOption
  let act ← verb.objectId.toOption
  let (plan,inputs) ← subject.conditionInputs.toOption
  let [location,person] := inputs | none
  let country := (← (query s `protectAndComply.complianceCountry).toOption).cursor
  let aspect := (← (query s `protectAndComply.complianceForeignLink).toOption).cursor
  guard (location.owner.node.start ≤ country.id && country.id ≤ location.owner.id && country.identity == some state32 &&
    person.owner.node.start ≤ aspect.id && aspect.id ≤ person.owner.id && aspect.identity == some (id32 "foreignIdentityCharacter"))
  let rows ← inputs.mapM fun i => do
    let id ← i.binding.objectId.toOption
    return (i.name,ev id)
  guard (plan.inputs == [`protectAndComply.complianceTerritory,`protectAndComply.compliancePerson] && frame.modality == some .duty)
  CnLaw.Semantics.Constitution.Tests.ScopeEvidence.observe plan ((FactStatus.ofBool (head == law)).and (ev act)) rows
private def law32 := field32 .amended2018 `protectAndComply `protectAndComply.complianceLaw
#guard law32.any fun law => compliance32 .amended2018 law (fun key => if key == id32 "lawfulItem" then .negated else .established) == some .established
#guard law32.any fun law => compliance32 .amended2018 law (fun key => if key == id32 "withinChina" then .undetermined else .established) == some .undetermined
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) e).toOption
  let verb := (← (query s `protectAndComply.obey).toOption).cursor
  let p ← verb.predication.toOption
  let [member] ← p.targets.toOption | none
  return p.modality == some .duty && p.predicate.identity == some (id32 "obey") &&
    member.head.objectId.toOption == law32 && p.subject.node.row.grammar.dependency == some .nsubj).getD false

private def asylum32 (e : Edition) (actor : ObjectId) (force : FactStatus) (ev : ObjectId → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `asylum) e).toOption
  let root ← (query s `asylum.applicants).toOption
  let state := (← (query s `asylum.state).toOption).cursor
  let authority ← state.objectId.toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let rows ← inputs.mapM fun i => do
    let id ← i.binding.objectId.toOption
    return (i.name,ev id)
  guard (plan.inputs == [`asylum.politicalGround,`asylum.asylumRequest,`asylum.applicant])
  CnLaw.Semantics.Constitution.Tests.ScopeEvidence.observe plan (force.and (.ofBool (authority == actor))) rows
#guard asylum32 .amended2018 state32 .established (fun key => if key == id32 "politicalGround" then .undetermined else .established) == some .undetermined
#guard asylum32 .amended2018 state32 .established (fun key => if key == id32 "withinChina" then .negated else .established) == some .established
#guard asylum32 .amended2018 ⟨"other"⟩ .established (fun _ => .established) == some .negated

structure RequestCase32 where
  claimant : ObjectId
  request : ObjectId
  deriving DecidableEq
private def claimant32 : ObjectId := ⟨"case.claimant"⟩
private def requestOne32 : ObjectId := ⟨"case.request-one"⟩
private def requestTwo32 : ObjectId := ⟨"case.request-two"⟩
private def linkedRequest32 (motivatedRequest effectiveGrant : ObjectId)
    (grant : FactStatus := .established) : Option (FactStatus × FactStatus) := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `asylum) .amended2018).toOption
  let root ← (query s `asylum.applicants).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let [cause,request,identity] := inputs | none
  let origin := (← (query s `asylum.applicantForeignLink).toOption).cursor
  let reason := (← (query s `asylum.political).toOption).cursor
  let refuge := (← (query s `asylum.refuge).toOption).cursor
  let act := (← (query s `asylum.decision).toOption).cursor
  let right := (← (query s `asylum.right).toOption).cursor
  let shelter := (← (query s `asylum.shelter).toOption).cursor
  let event := fun id => ({claimant := claimant32,request := id} : RequestCase32)
  let causeKey := fun id => (⟨s.record.site,cause.owner.id,event id,.qualifiedRelation claimant32
    (id32 "asylumRequest") (id32 "politicalCharacter") (id32 "politicalGround")⟩ : FactKey RequestCase32)
  let requestKey := (⟨s.record.site,request.owner.id,event requestOne32,.relation claimant32
    (id32 "asylumRequest") (id32 "refugeSought")⟩ : FactKey RequestCase32)
  let identityKey := (⟨s.record.site,identity.owner.id,event requestOne32,.state claimant32 (id32 "foreignPerson")⟩ : FactKey RequestCase32)
  guard (origin.identity == some (id32 "foreignIdentityCharacter") && reason.identity == some (id32 "politicalCharacter") &&
    refuge.identity == some (id32 "refugeSought") && shelter.identity == some (id32 "shelter") &&
    right.identity == some (id32 "rightToAsylum") && act.identity == some (id32 "asylumGrant"))
  let keys := [(cause.name,causeKey requestOne32),(request.name,requestKey),(identity.name,identityKey)]
  let facts := [(causeKey motivatedRequest,.established),(requestKey,.established),(identityKey,.established)]
  let eligible := (bindConditionObservations plan keys).evaluate facts
  let grantKey := fun id => (⟨s.record.site,act.id,event id,.qualifiedRelation claimant32
    (id32 "asylumGrant") (id32 "shelter") (id32 "rightToAsylum")⟩ : FactKey RequestCase32)
  return (eligible,eligible.and ((grantKey requestOne32).read [(grantKey effectiveGrant,grant)]))
#guard linkedRequest32 requestOne32 requestOne32 == some (.established,.established)
#guard linkedRequest32 requestTwo32 requestOne32 == some (.undetermined,.undetermined)
#guard linkedRequest32 requestOne32 requestTwo32 == some (.established,.undetermined)
#guard linkedRequest32 requestOne32 requestOne32 .undetermined == some (.established,.undetermined)
#guard linkedRequest32 requestOne32 requestOne32 .negated == some (.established,.negated)

private def covered32 (actor holder item : ObjectId) (inside : FactStatus) :=
  protection32 .amended2018 actor item (fun key => if key == id32 "withinChina" then
    if holder == claimant32 then inside else .undetermined
    else if key == id32 "foreignPerson" then if holder == claimant32 then .established else .undetermined
    else if key == id32 "lawfulItem" then if holder == claimant32 && item == id32 "protectedInterest" then .established else .undetermined
    else .established)
private def duty32 (holder law : ObjectId) (inside : FactStatus) :=
  compliance32 .amended2018 law (fun key => if key == id32 "withinChina" then
    if holder == claimant32 then inside else .undetermined
    else if key == id32 "foreignPerson" then if holder == claimant32 then .established else .undetermined else .established)
#guard states32.all fun status => covered32 state32 claimant32 (id32 "protectedInterest") status == some status &&
  law32.any (fun law => duty32 claimant32 law status == some status)
#guard covered32 state32 claimant32 (id32 "protectedRight") .established == some .undetermined
#guard covered32 ⟨"other"⟩ claimant32 (id32 "protectedInterest") .established == some .negated
#guard law32.any fun law => duty32 ⟨"other"⟩ law .established == some .undetermined
#guard duty32 claimant32 (id32 "rightToAsylum") .established == some .negated

-- Independent performance evidence, keyed to the selected target occurrence.
private def observedProtection32 (item : ObjectId) : Option FactStatus := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) .amended2018).toOption
  let verb := (← (query s `protectAndComply.protect).toOption).cursor
  let frame ← verb.predication.toOption
  let targets ← frame.targets.toOption
  let ids ← targets.mapM fun target => target.head.objectId.toOption
  guard (ids == protectedItems32)
  if !ids.contains item then return .negated
  let [selected] := targets.filter (·.head.identity == some item) | none
  let actor ← frame.subject.objectId.toOption
  let action ← verb.objectId.toOption
  let wanted : FactKey ObjectId := ⟨s.record.site,selected.member.id,claimant32,.relation actor action item⟩
  let right ← targets.find? (·.head.identity == some (id32 "protectedRight"))
  let given : FactKey ObjectId := ⟨s.record.site,right.member.id,claimant32,.relation actor action (id32 "protectedRight")⟩
  return wanted.read [(given,.established)]
#guard observedProtection32 (id32 "protectedRight") == some .established
#guard observedProtection32 (id32 "protectedInterest") == some .undetermined
#guard observedProtection32 (id32 "rightToAsylum") == some .negated
private def observedCompliance32 (holder : ObjectId) (status : FactStatus) : Option FactStatus := do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) .amended2018).toOption
  let verb := (← (query s `protectAndComply.obey).toOption).cursor
  let frame ← verb.predication.toOption
  let [member] ← frame.targets.toOption | none
  let (law,edges) ← member.member.qualifiedConditionObject.toOption
  let [country] := edges | none
  let action ← verb.predicateOccurrence.toOption
  guard (country.member.identity == state32 && country.governor == law.occurrence &&
    action.identity == some (id32 "obey") && some law.identity == law32)
  let key : FactKey ObjectId := ⟨s.record.site,member.member.id,holder,.qualifiedCondition holder action law edges⟩
  return key.read [(key,status)]
#guard states32.all fun status => observedCompliance32 claimant32 status == some status
#guard states32.all fun status => linkedRequest32 requestOne32 requestOne32 status == some (.established,status)


-- Old #37: same 81-state result already passes; explicitly retain the old
-- source default-conjunction boundary (no authored competing group).
#guard (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) .amended2018).toOption
  let root ← (query s `protectAndComply.protection).toOption
  let plan ← (interpret root).toOption
  return root.node.row.group.isNone && states32.all (fun a => states32.all (fun b => states32.all (fun c =>
    plan.evaluate (fun key => if key == `protectAndComply.territory then a
      else if key == `protectAndComply.foreignPerson then b
      else if key == `protectAndComply.lawfulness then c else .undetermined) == a.and (b.and c))))).getD false

-- Old #38: all six editions must preserve the actual qualified subject and
-- qualified national-law object (not only the modal and grammatical role).
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← (History.registryFor articles32).toOption
  let s ← (db.atEdition (article32.key `protectAndComply) e).toOption
  let verb := (← (query s `protectAndComply.obey).toOption).cursor
  let p ← verb.predication.toOption
  let [target] ← p.targets.toOption | none
  let (subject,subEdges) ← p.subject.qualifiedConditionObject.toOption
  let (law,objEdges) ← target.member.qualifiedConditionObject.toOption
  let person ← (query s `protectAndComply.compliancePerson).toOption
  let territory ← (query s `protectAndComply.complianceTerritory).toOption
  let jurisdiction ← (query s `protectAndComply.jurisdiction).toOption
  let foreign ← (query s `protectAndComply.complianceForeignLink).toOption
  let canonicalLaw ← (db.atEdition (RuleOfLaw.article5.key `constitutionalSupremacy) e).toOption
  let expected ← (query canonicalLaw `constitutionalSupremacy.nationalLaw).toOption
  return p.modality == some .duty && p.predicate.identity == some (id32 "obey") &&
    subject.occurrence == person.id && subject.identity == id32 "foreignPerson" &&
    subEdges.any (fun q => q.governor == subject.occurrence && q.relation == .nmod && q.member.occurrence == territory.id) &&
    subEdges.any (fun q => q.governor == subject.occurrence && q.relation == .amod && q.member.occurrence == foreign.id) &&
    law.identity == (← expected.cursor.objectId.toOption) &&
    objEdges.any (fun q => q.governor == law.occurrence && q.relation == .nmod && q.member.occurrence == jurisdiction.id && q.member.identity == state32)).getD false
CNLAW-END-TESTS -/
