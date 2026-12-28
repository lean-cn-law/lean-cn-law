import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 宪法总纲：外国人的合法权益和庇护

第一款分别规定境内外国人受保护和遵守法律；第二款另设国家可以授予庇护的情形。
提出请求、存在政治原因和已经获得庇护是不同的事实，不能互相替代。
-/
namespace CnLaw.Semantics.Constitution.ForeignPersons

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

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
      | NOUN .nsubj model compliance := protectAndComply.mandatory  -- AI 层级原文：名词短语｜在中国境内的外国人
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
    | PROPN "中华人民共和国" => use_term stateNature.prcTerm as state =>
        { explanation := "可以给予庇护的国家主体，本句没有指定审理程序或机关。" }
    | VERB  -- AI 层级原文：动词短语｜对于因为政治原因要求避难的外国人，可以给予受庇护的权利
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对于因为政治原因要求避难的外国人
        | ADP "对于", { explanation := "指明可以给予权利的对象。", value := .term asylum.applicant }
        | NOUN model grant := asylum.discretion  -- AI 层级原文：名词短语｜因为政治原因要求避难的外国人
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
      , { description := "国家可以授予；提出符合本条描述的请求并不自动取得权利，也不从第一款抄入未重述的属地条件。",
          formalization := fun node =>
            model grantFor : Observation.MemberQualification :=
              (fun who inScope evidence =>
                Observation.onMember [asylum.state] who fun _ =>
                  asylum.grant.activeStatus
                    (inScope, Observation.read asylum.politicalGround evidence,
                     Observation.read asylum.asylumRequest evidence, Observation.read asylum.applicant evidence)) =>
            model conferred :
              (FactStatus × FactStatus → FactStatus) :=
              (fun (applicableScope, effectiveGrant) => applicableScope.and effectiveGrant) =>
            model conferredFor : Observation.MemberQualification :=
              (fun who inScope evidence =>
                asylum.conferred (asylum.grantFor who inScope evidence, Observation.read asylum.decision evidence)) =>
            model considerRequest :
              (ObjectId → FactStatus → ObjectId → ObjectId → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                FactStatus × FactStatus) :=
              (fun who scope person request identity requested motivated granted =>
                let eligible := if who == asylum.state then
                  asylum.grant.activeStatus
                    (scope, motivated person request asylum.asylumRequest asylum.politicalGround asylum.political,
                     requested person request asylum.asylumRequest asylum.refuge,
                     identity person asylum.applicant asylum.applicantForeignLink)
                  else .negated
                (eligible, eligible.and (granted person request asylum.decision asylum.shelter asylum.right))) =>
              node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ForeignPersons

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«032-ForeignPersons»

open CnLaw CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.ForeignPersons

private def sentences := article32.reviewProjection.get.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard protectAndComply.protection.effect == .right
#guard protectAndComply.compliance.effect == .duty
#guard protectAndComply.protection.activeStatus (.established, .established, .established, .undetermined)
  == .undetermined
#guard protectAndComply.compliance.activeStatus (.established, .established, .established) == .established
#guard protectAndComply.protection.activeStatus (.established, .established, .negated, .established) == .negated
#guard protectAndComply.compliance.activeStatus (.established, .established, .undetermined) == .undetermined

private def decision := asylum.model.expected
#guard asylum.grant.effect == .permission
#guard asylum.grant.activeStatus (.established, .established, .established, .established) == .established
#guard asylum.grant.activeStatus (.established, .established, .negated, .established) == .negated
#guard asylum.grant.activeStatus (.established, .established, .established, .undetermined) == .undetermined
#guard asylum.conferred (.established, .undetermined) == .undetermined
#guard asylum.conferred (.established, .negated) == .negated
#guard asylum.conferred (.established, .established) == .established

open CnLaw.Objects

#guard protectAndComply.termEntries.get.any (fun row => row.declaresTerm && row.spelling == "外国人")
#guard asylum.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "外国人")

private def protectionFrame32 :=
  protectAndComply.syntax.predicateFrameFor? ``protectAndComply.protection
private def protectedItems32 : List ObjectId :=
  (protectionFrame32.bind (·.membersAt? .obj)).getD []

private def protectedMember32 (key : ObjectId) : Option SourceNominalFrame := do
  let frame ← protectionFrame32
  let arg ← frame.argumentAt? .obj
  let [member] := arg.nominalFrames.filter (·.head == key) | none
  return member

private def protection (who item : ObjectId) (evidence : ObjectId → FactStatus) : FactStatus :=
  ((do
    let frame ← protectionFrame32
    let actor ← frame.subjectBinding?.bind (·.value)
    let action ← frame.predicate
    if actor != who || !protectedItems32.contains item then return .negated
    let member ← protectedMember32 item
    let [holder] := member.directQualifications.filter (·.role == .nmod) | none
    let [lawful] := member.directQualifications.filter (·.role == .amod) | none
    let [place] := member.qualifications.filter (fun edge =>
      edge.governed == holder.modifier && edge.role == .nmod) | none
    return protectAndComply.protection.activeStatus
      (evidence action, evidence place.modifier.value, evidence holder.modifier.value,
        evidence lawful.modifier.value)) : Option FactStatus).getD .undetermined
private def compliance (law : ObjectId) (evidence : ObjectId → FactStatus) : FactStatus :=
  ((do
    let frame := protectAndComply.complianceFrame
    let action ← frame.predicate
    let [subject] := (← frame.argumentAt? .nsubj).nominalFrames | none
    let [place] := subject.directQualifications.filter (·.role == .nmod) | none
    let [target] := (← frame.argumentAt? .obj).nominalFrames | none
    return (FactStatus.ofBool (target.head == law)).and
      (protectAndComply.compliance.activeStatus
        (evidence action, evidence place.modifier.value, evidence subject.head))) :
          Option FactStatus).getD .undetermined
#guard protection protectAndComply.state protectAndComply.protectedRight
  (fun key => if key == protectAndComply.lawfulness then .undetermined else .established) == .undetermined
#guard protection protectAndComply.state protectAndComply.protectedInterest
  (fun key => if key == protectAndComply.territory then .negated else .established) == .negated
#guard protection protectAndComply.state ⟨"unlisted"⟩ (fun _ => .established) == .negated
#guard protection ⟨"wrong-authority"⟩ protectAndComply.protectedRight
  (fun _ => .established) == .negated
#guard compliance protectAndComply.complianceLaw
  (fun key => if key == protectAndComply.lawfulness then .negated else .established) == .established
#guard compliance protectAndComply.complianceLaw
  (fun key => if key == protectAndComply.complianceTerritory then .undetermined else .established) == .undetermined

#guard asylum.grantFor asylum.state .established (fun key =>
  if key == asylum.politicalGround then .undetermined else .established) == .undetermined
#guard asylum.grantFor asylum.state .established (fun key =>
  if key == protectAndComply.territory then .negated else .established) == .established
#guard asylum.grantFor ⟨"other"⟩ .established (fun _ => .established) == .negated
#guard asylum.conferredFor asylum.state .established (fun key =>
  if key == asylum.decision then .undetermined else .established) == .undetermined

private def claimant : ObjectId := ⟨"case.claimant"⟩
private def requestOne : ObjectId := ⟨"case.request-one"⟩
private def requestTwo : ObjectId := ⟨"case.request-two"⟩

private def linkedRequest (motivatedRequest effectiveGrant : ObjectId) :=
  asylum.considerRequest asylum.state .established claimant requestOne
    (fun person category aspect => if person == claimant && category == asylum.applicant &&
      aspect == asylum.applicantForeignLink then .established else .negated)
    (fun person request action objective =>
      if person == claimant && request == requestOne && action == asylum.asylumRequest && objective == asylum.refuge
        then .established else .negated)
    (fun person request action reason nature =>
      if person == claimant && request == motivatedRequest && action == asylum.asylumRequest &&
        reason == asylum.politicalGround && nature == asylum.political then .established else .undetermined)
    (fun person request act content right =>
      if person == claimant && request == effectiveGrant && act == asylum.decision &&
        content == asylum.shelter && right == asylum.right then .established else .undetermined)
#guard linkedRequest requestOne requestOne == (.established, .established)
#guard linkedRequest requestTwo requestOne == (.undetermined, .undetermined)
#guard linkedRequest requestOne requestTwo == (.established, .undetermined)

#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
  if row.source.provision.paragraph == "1" then
    groups.contains ["在中国境内的外国人的", "合法权利和利益"] &&
    groups.contains ["合法", "权利和利益"] &&
    groups.contains ["在中国境内的外国人", "必须遵守中华人民共和国的法律"] &&
    groups.contains ["必须", "遵守", "中华人民共和国的法律"]
  else
    groups.contains ["因为政治原因", "要求避难", "的"] &&
    groups.contains ["因为政治原因要求避难的", "外国人"] &&
    groups.contains ["受庇护的", "权利"]

open CnLaw.Semantics.Constitution
#guard protectedItems32 ==
  [protectAndComply.protectedRight, protectAndComply.protectedInterest]

private def identityFor (holder category aspect : ObjectId) : FactStatus :=
  if holder == claimant && category == protectAndComply.foreignPerson &&
    aspect == protectAndComply.foreignLink then .established else .undetermined

private def presenceEvidence (status : FactStatus) (holder : ObjectId) (country : ObjectId)
    (location : ObjectId) : FactStatus :=
  if holder == claimant && country == GeneralPrinciple.stateNature.subject &&
    location == protectAndComply.territory then status else .undetermined

private def covered (who : ObjectId) (holder key : ObjectId) (inside : FactStatus) :=
  ((do
    let frame ← protectionFrame32
    let actor ← frame.subjectBinding?.bind (·.value)
    if actor != who || !protectedItems32.contains key then return .negated
    let item ← protectedMember32 key
    let [person] := item.directQualifications.filter (·.role == .nmod) | none
    let [lawful] := item.directQualifications.filter (·.role == .amod) | none
    let [place] := item.qualifications.filter (fun edge =>
      edge.governed == person.modifier && edge.role == .nmod) | none
    let [identity] := item.qualifications.filter (fun edge =>
      edge.governed == person.modifier && edge.role == .amod) | none
    let [country] := item.qualifications.filter (fun edge => edge.governed == place.modifier) | none
    let memberStatus := if holder == claimant && item.head == protectAndComply.protectedInterest &&
      lawful.modifier.value == protectAndComply.lawfulness then FactStatus.established else .undetermined
    return protectAndComply.protection.activeStatus (.established,
      presenceEvidence inside holder country.modifier.value place.modifier.value,
      identityFor holder person.modifier.value identity.modifier.value, memberStatus)) :
      Option FactStatus).getD .undetermined

private def dutyOf (holder law : ObjectId) (inside : FactStatus) :=
  ((do
    let frame := protectAndComply.complianceFrame
    let [subject] := (← frame.argumentAt? .nsubj).nominalFrames | none
    let [target] := (← frame.argumentAt? .obj).nominalFrames | none
    let [place] := subject.directQualifications.filter (·.role == .nmod) | none
    let [country] := subject.qualifications.filter (·.governed == place.modifier) | none
    let [identity] := subject.directQualifications.filter (·.role == .amod) | none
    return (FactStatus.ofBool (target.head == law)).and
      (protectAndComply.compliance.activeStatus (.established,
        presenceEvidence inside holder country.modifier.value place.modifier.value,
        identityFor holder subject.head identity.modifier.value))) :
          Option FactStatus).getD .undetermined

#guard [.established, .negated, .undetermined].all fun status =>
  covered GeneralPrinciple.stateNature.subject claimant protectAndComply.protectedInterest status == status &&
  dutyOf claimant RuleOfLaw.constitutionalSupremacy.nationalLaw status == status
#guard covered protectAndComply.state claimant protectAndComply.protectedRight .established == .undetermined
#guard covered ⟨"other"⟩ claimant protectAndComply.protectedInterest .established == .negated
#guard dutyOf ⟨"other"⟩ protectAndComply.complianceLaw .established == .undetermined
#guard dutyOf claimant asylum.right .established == .negated

-- 规范适用与实际保护、实际守法分开取证。
private def observedProtection (key : ObjectId) :=
  ((do
    let frame ← protectionFrame32
    let actor ← frame.subjectBinding?.bind (·.value)
    let act ← frame.predicate
    if !protectedItems32.contains key then return .negated
    let item ← protectedMember32 key
    return if actor == GeneralPrinciple.stateNature.subject && act == protectAndComply.protect &&
      item.head == protectAndComply.protectedRight then FactStatus.established else .undetermined) :
        Option FactStatus).getD .undetermined

#guard observedProtection protectAndComply.protectedRight == .established
#guard observedProtection protectAndComply.protectedInterest == .undetermined
#guard observedProtection asylum.right == .negated
private def complianceInFact32 (holder : ObjectId)
    (observe : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  ((do
    let frame := protectAndComply.complianceFrame
    let action ← frame.predicate
    let [target] := (← frame.argumentAt? .obj).nominalFrames | none
    let [country] := target.directQualifications.filter (·.role == .nmod) | none
    return observe holder action country.modifier.value target.head) : Option FactStatus).getD .undetermined

#guard [.established, .negated, .undetermined].all fun status =>
  complianceInFact32 claimant (fun person act country law =>
    if person == claimant && act == protectAndComply.obey &&
       country == GeneralPrinciple.stateNature.subject &&
       law == RuleOfLaw.constitutionalSupremacy.nationalLaw then status else .undetermined) == status

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (protectAndComply.syntax.fieldOccurrence? ``protectAndComply.compliance).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `complianceTerritory [`compliancePerson]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b =>
      protectAndComply.compliance.activeStatus (.established, a, b) ==
        plan.evaluate (a, b)

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (protectAndComply.syntax.fieldOccurrence? ``protectAndComply.protection).any fun (_, part) =>
  part.value.cat.conditionGrouping.isNone &&
  (ClauseTree.compileTuple part `territory [`foreignPerson, `lawfulness]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c =>
      protectAndComply.protection.activeStatus (.established, a, b, c) ==
        plan.evaluate (a, b, c)

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (asylum.syntax.fieldOccurrence? ``asylum.grant).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `politicalGround [`asylumRequest, `applicant]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b => states.all fun c =>
      asylum.grant.activeStatus (.established, a, b, c) ==
        plan.evaluate (a, b, c)

#guard article32.retainedEditions.all fun edition =>
  (protectAndComply.complianceFrame.queryAt edition).any fun q =>
    q.value.modality? == some .duty && q.value.predicate == some protectAndComply.obey &&
    (q.value.argumentAt? .nsubj).any (fun argument => argument.nominalFrames.any (fun subject =>
      subject.head == protectAndComply.compliancePerson &&
      subject.directQualifications.any (fun edge => edge.modifier.value == protectAndComply.complianceTerritory))) &&
    (q.value.argumentAt? .obj).any (fun argument => argument.nominalFrames.any (fun target =>
      target.head == protectAndComply.complianceLaw &&
      target.directQualifications.any (fun edge => edge.modifier.value == protectAndComply.jurisdiction)))
CNLAW-END-TESTS -/
