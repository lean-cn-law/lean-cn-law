import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 公民行使自由和权利的界限

行使行为是本条禁令的适用条件。分别返回禁令是否适用、各对象的损害是否
落入禁令。仅有权利不能证明发生了行使，未证明损害也不推出行使合法。
-/

namespace CnLaw.Semantics.Constitution.ExerciseLimits
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article51
  retained_from .enacted1982
  where
  | S exerciseLimits source 51 "1"
    -- AI 层级原文：句子｜中华人民共和国公民在行使自由和权利的时候，不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定行使者的公民身份。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "本条禁令的主体。" }
    | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在行使自由和权利的时候
      | ADP "在", { explanation := "引入禁令适用的情境。", value := .term exerciseLimits.exercise }
      | NOUN .obl  -- AI 层级原文：名词短语｜行使自由和权利的时候
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜行使自由和权利的
          | VERB as exerciseFrame  -- AI 层级原文：动词短语｜行使自由和权利
            | VERB "行使" =>
                model exercise : ObjectId := ⟨"cn.constitution.art51.exercise"⟩ =>
                  { explanation := "须有该公民在该事件中实际行使的证据。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜自由和权利
              | NOUN "自由" export_term freedomTerm =>
                  model freedom : ObjectId := ⟨"cn.constitution.art51.freedom"⟩ =>
                    { explanation := "可单独行使自由，不要求同时行使两类。" }
              | CCONJ "和", { explanation := "并列两类行使对象。" }
              | NOUN "权利" .conj export_term rightTerm =>
                  model entitlement := protectOverseas.right =>
                    { explanation := "权利本身与行使权利的行为有别。" }
          | PART "的", { explanation := "以行使行为限定时候。", value := .term exerciseLimits.exercise }
        | NOUN "时候" => model eventTime : PredicativeNominalContent := .duringEvent => { explanation := "以实际行使行为的时段为适用范围。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利
      | AUX "不得" .aux => model ban : NKind := .prohibition => { explanation := "统摄损害行为及其两组对象。" }
      | VERB  -- AI 层级原文：动词短语｜损害国家的、社会的、集体的利益和其他公民的合法的自由和权利
        | VERB "损害" =>
            model harm : ObjectId := ⟨"cn.constitution.art51.harm"⟩ =>
              { explanation := "须分别证明本次行使造成的损害。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜国家的、社会的、集体的利益和其他公民的合法的自由和权利
          | NOUN  -- AI 层级原文：名词短语｜国家的、社会的、集体的利益
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的、社会的、集体的
              | NOUN  -- AI 层级原文：名词短语·修饰｜国家的
                | NOUN "国家" =>
                    model state := stateNature.subject =>
                      { explanation := "国家作为利益归属者，沿用国家主体标识。" }
                | PART "的" .case, { explanation := "与其余归属者共用利益这一中心词。", value := .term exerciseLimits.state }
              | PUNCT "、"
              | NOUN .conj  -- AI 层级原文：名词短语·修饰｜社会的
                | NOUN "社会" =>
                    model society := protectRetiredLife.society =>
                      { explanation := "社会的利益不等同于国家的利益。" }
                | PART "的",
                  { explanation := "与其余归属者共用利益这一中心词。", value := .term exerciseLimits.society }
              | PUNCT "、"
              | NOUN .conj  -- AI 层级原文：名词短语·修饰｜集体的
                | NOUN "集体" =>
                    model collective : ObjectId := ⟨"cn.constitution.art51.collective"⟩ =>
                      { explanation := "不限于特定所有制中的集体。" }
                | PART "的",
                  { explanation := "与其余归属者共用利益这一中心词。", value := .term exerciseLimits.collective }
            | NOUN "利益" => model interest := protectOverseas.interest => { explanation := "三项归属均限定利益。" }
          | CCONJ "和", { explanation := "连接利益与其他公民的合法自由和权利。", value := .term exerciseLimits.harm }
          | NOUN .conj  -- AI 层级原文：名词短语｜其他公民的合法的自由和权利
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜其他公民的
              | NOUN  -- AI 层级原文：名词短语｜其他公民
                | DET "其他" .det => model otherReferent : ReferentConstraint := (.distinctFromDependency .nsubj) => { explanation := "受损公民须异于行使者。" }
                | NOUN "公民" =>
                    use_term protectListedOwnership.citizenTerm =>
                      model otherCitizen := exerciseLimits.citizen =>
                        { explanation := "独立核对受损人的公民身份。" }
              | PART "的" .case,
                { explanation := "限定受保护的自由和权利的归属。", value := .term exerciseLimits.otherCitizen }
              , { description := "两项共同限定。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜合法的自由和权利
              | ADJ .adjunction .amod  -- AI 层级原文：形容词短语·修饰｜合法的
                | ADJ "合法" =>
                    model lawful := protectOverseas.lawful =>
                      { explanation := "同时限定其他公民的自由和权利，不扩及前组利益。" }
                | PART "的" .case, { explanation := "修饰后接的并列短语。", value := .term exerciseLimits.lawful }
                , { description := "两项共同限定。", adjunctDistribution := .distributive }
              | NOUN  -- AI 层级原文：名词短语｜自由和权利
                | NOUN "自由" =>
                    use_term exerciseLimits.freedomTerm as otherFreedom =>
                      { explanation := "他人的自由，独立于本次行使的对象。" }
                | CCONJ "和",
                  { explanation := "两类对象各自核对合法性。" }
                | NOUN "权利" .conj =>
                    use_term exerciseLimits.rightTerm as otherRight =>
                      { explanation := "他人的权利亦受合法限定。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.ExerciseLimits


/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.TemporalProhibition
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«050-OverseasChinese»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«051-ExerciseLimits»
import CnLawNational.N.Constitution.S001.Part001

namespace CheckSelected51
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open ExerciseLimits Tests.InstitutionEvidence
private def sentences := (Tests.Sources.HistoricalCorpus.checkedSites [article51] article51).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def national51 := CnLawNational.N.Constitution.S001.i_118.rules
#guard national51.map (·.quote) == (sentences.map (·.source.quotation)).eraseDups
private def registry51 := (History.registryFor [GeneralPrinciple.article1,PrivateProperty.article13,
  RetirementAndSupport.article44,OverseasChinese.article50,article51]).toOption

private def event51 : ObjectId := ⟨"event"⟩
private def actor51 : ObjectId := ⟨"actor"⟩
private def victim51 : ObjectId := ⟨"victim"⟩
private def missing51 : ObjectId := ⟨"unrelated"⟩
private def known51 (ok : Bool) : FactStatus := if ok then .established else .undetermined
private def statuses51 : List FactStatus := [.established,.negated,.undetermined]
private def state : ObjectId := ⟨"cn-prc"⟩
private def society : ObjectId := ⟨"cn.constitution.art44.society"⟩
private def collective : ObjectId := ⟨"cn.constitution.art51.collective"⟩
private def freedom : ObjectId := ⟨"cn.constitution.art51.freedom"⟩
private def entitlement : ObjectId := ⟨"cn.constitution.art50.right"⟩
private def interest : ObjectId := ⟨"cn.constitution.art50.interest"⟩
private def citizen : ObjectId := ⟨"cn.constitution.citizen"⟩
private def exercise : ObjectId := ⟨"cn.constitution.art51.exercise"⟩
private def harm : ObjectId := ⟨"cn.constitution.art51.harm"⟩
private def lawful : ObjectId := ⟨"cn.constitution.art50.lawful"⟩
private def owners51 : List ObjectId := [state,society,collective]
private def types51 : List ObjectId := [freedom,entitlement]

private def selected51 (db : Registry Edition) (e : Edition) :=
  db.atEdition (article51.key `exerciseLimits) e

private def plan51 {db : Registry Edition} {k : ProvisionId} (s : Selected db k) :
    Option (TemporalProhibition s) := do
  let h ← loc s `exerciseLimits.harm
  h.temporalProhibition.toOption

private def checkGeometry51 (e : Edition) : Option Bool := do
  let db ← registry51
  let s ← (selected51 db e).toOption
  let rule ← plan51 s
  let period ← loc s `exerciseLimits.eventTime
  let act ← loc s `exerciseLimits.exercise
  let ban ← loc s `exerciseLimits.ban
  let [context] := rule.contexts | none
  guard (rule.frame.modal.map (·.id) == some ban.id && ban.modality == some .prohibition &&
    context.scope.period.id == period.id && context.scope.content.predicate.id == act.id &&
    act.identity == some exercise && context.members.map (·.identity) == types51)
  let publicCases := rule.targets.filter (·.object.identity == .object interest)
  let personalCases := rule.targets.filter (·.object.identity != .object interest)
  guard (publicCases.map (·.owner.member.identity) == owners51.map ObjectRef.object &&
    publicCases.all (fun r => r.qualifications.isEmpty && r.owner.referring.isNone) &&
    personalCases.map (·.object.identity) == types51.map ObjectRef.object &&
    personalCases.all (fun r =>
      r.owner.member.identity == .object citizen &&
      r.owner.referring.any (fun (_,c) => c == .distinctFromDependency .nsubj) &&
      r.qualifications.map (fun q => (q.relation,q.member.identity)) == [(.amod,.object lawful)] &&
      r.owner.governor == r.object.occurrence && r.qualifications.all (·.governor == r.object.occurrence)))
  let originalState ← (db.atEdition (GeneralPrinciple.article1.key `stateNature) e).toOption
  let stateNode ← loc originalState `stateNature.subject
  let originalSociety ← (db.atEdition (RetirementAndSupport.article44.key `protectRetiredLife) e).toOption
  let societyNode ← loc originalSociety `protectRetiredLife.society
  -- The exported citizen term moves to the replacement sentence in 2004.
  -- Resolve the current selected source, rather than querying an expired owner.
  let citizenNode ← loc s `exerciseLimits.citizen
  let citizenLink ← (citizenNode.resolve `protectListedOwnership.citizenTerm).toOption
  let otherNode ← loc s `exerciseLimits.otherCitizen
  let otherLink ← (otherNode.resolve `protectListedOwnership.citizenTerm).toOption
  guard (citizenLink.target.record.site.source.provision.article == .ordinary 13 &&
    citizenLink.target.record.site.source.provision.edition == s.record.site.source.provision.edition &&
    otherLink.targetKey == citizenLink.targetKey &&
    otherLink.target.record.site == citizenLink.target.record.site &&
    otherLink.origin.id == citizenLink.origin.id &&
    citizenNode.objectId.toOption == some citizen && otherNode.objectId.toOption == some citizen)
  let originalInterest ← (db.atEdition (OverseasChinese.article50.key `protectOverseas) e).toOption
  let citizenRef := citizenLink.origin
  let interestRef ← loc originalInterest `protectOverseas.interest
  let lawfulRef ← loc originalInterest `protectOverseas.lawful
  return rule.actorClass.identity == citizen && rule.jurisdiction.map (·.identity) == some state &&
    idAt stateNode == some state && idAt societyNode == some society && idAt citizenRef == some citizen &&
    idAt interestRef == some interest && idAt lawfulRef == some lawful &&
    owners51.eraseDups.length == 3 && freedom != entitlement

#guard national51.map (·.kind) == [NKind.prohibition] &&
  History.supportedEditions.all fun e => checkGeometry51 e == some true

private def citizen51 (e person org category : ObjectId) :=
  known51 (e == event51 && [actor51,victim51].contains person && org == state && category == citizen)

-- Caller supplies only independent case evidence. Each key is obtained
-- from the common actual source reader; no callback constructs law.
private def nativeLimitUsing {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (rule : TemporalProhibition s) (event actor kind other : ObjectId) (scope : FactStatus)
    (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (action : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (valid : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (damage : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    FactStatus × List (ObjectId × FactStatus) × List (ObjectId × FactStatus) := Id.run do
  let factsFor (key : FactKey ObjectId) : FactStatus :=
    match key.role with
    | .membership person org category => identity key.instanceId person org category
    | .relation actor step item => action key.instanceId actor step item
    | .association owner criterion target => valid key.instanceId owner criterion target
    | .contextualAction actor step contexts target owner =>
      match contexts with
      | [context] => damage key.instanceId actor context.member.identity step owner target
      | _ => .undetermined
    | _ => .undetermined
  let [actual] := rule.contexts | return (.undetermined,[],[])
  let demands := rule.demands event actor [⟨actual.scope.period.id,kind⟩] other
  let keys := match demands with
    | .error _ => []
    | .ok plan =>
      [plan.holder] ++ plan.contexts.filterMap (fun (context : TemporalScopeDemand ObjectId) =>
        context.observation) ++ plan.reports.flatMap fun (r : ProtectedObservation ObjectId) =>
        r.membership.toList ++ r.qualifiers ++ r.damage.toList
  let facts := keys.eraseDups.map fun k => (k,factsFor k)
  let (due,reports) := match demands with
    | .ok prepared => prepared.evaluate scope facts
    | .error .outside => (.negated,[])
    | .error _ => (.undetermined,[])
  let publicCases := reports.filterMap fun r => do
    guard (r.target == .object interest)
    let .object owner := r.owner | none
    return (owner,r.status)
  let personalCases := reports.filterMap fun r => do
    guard (r.target != .object interest)
    let .object target := r.target | none
    return (target,r.status)
  return (due,publicCases,personalCases)
private def nativeLimitAt (event actor kind other : ObjectId) (scope : FactStatus)
    (identity action valid : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (damage : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    FactStatus × List (ObjectId × FactStatus) × List (ObjectId × FactStatus) := Id.run do
  let some db := registry51 | return (.undetermined,[],[])
  let .ok s := selected51 db .amended2018 | return (.undetermined,[],[])
  let some rule := plan51 s | return (.undetermined,[],[])
  return nativeLimitUsing rule event actor kind other scope identity action valid damage

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article51] article51 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["中华人民共和国公民","在行使自由和权利的时候","，",
      "不得损害国家的、社会的、集体的利益和其他公民的合法的自由和权利","。"] &&
    parts.contains ["行使","自由和权利"] &&
    parts.contains ["国家的","、","社会的","、","集体的"] &&
    parts.contains ["国家的、社会的、集体的","利益"] &&
    parts.contains ["国家的、社会的、集体的利益","和","其他公民的合法的自由和权利"] &&
    parts.contains ["其他公民的","合法的自由和权利"] &&
    parts.contains ["合法的","自由和权利"] && parts.count ["自由","和","权利"] == 2
)).isSome

private def query51Using {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (rule : TemporalProhibition s) (kind other owner target : ObjectId) (exercised valid injury : FactStatus) :=
  nativeLimitUsing rule event51 actor51 kind other .established citizen51
    (fun e p step item => if e == event51 && p == actor51 && step == exercise && item == kind
      then exercised else .undetermined)
    (fun e p criterion item => if e == event51 && p == victim51 && criterion == lawful && item == target
      then valid else .undetermined)
    (fun e p item step who what =>
      if e == event51 && p == actor51 && item == kind && step == harm && who == owner && what == target
      then injury else .undetermined)

private def withPlan51 (check : {db : Registry Edition} → {k : ProvisionId} →
    {s : Selected db k} → TemporalProhibition s → Bool) : Bool := (show Option Bool from do
  let db ← registry51
  let s ← (selected51 db .amended2018).toOption
  return check (← plan51 s)).getD false

private def query51 (kind other owner target : ObjectId) (exercised valid injury : FactStatus) :=
  (show Option (FactStatus × List (ObjectId × FactStatus) × List (ObjectId × FactStatus)) from do
    let db ← registry51
    let s ← (selected51 db .amended2018).toOption
    return query51Using (← plan51 s) kind other owner target exercised valid injury).getD (.undetermined,[],[])

-- 合法性缺证或明确否定均不改变国家、社会、集体利益的判定。
#guard withPlan51 fun rule => types51.all fun k => owners51.all fun owner => statuses51.all fun injury =>
  statuses51.all fun valid =>
    let (due, publicCases, _) := query51Using rule k victim51 owner interest .established valid injury
    due == .established && publicCases == owners51.map fun x =>
      (x, if x == owner then injury else .undetermined)
#guard withPlan51 fun rule => types51.all fun k => types51.all fun t => statuses51.all fun injury =>
  statuses51.all fun valid => statuses51.all fun exercised =>
    let (due, _, hits) := query51Using rule k victim51 victim51 t exercised valid injury
    due == exercised && hits == types51.map fun x =>
      (x, exercised.and (if x == t then valid.and injury else .undetermined))
#guard let rows := (query51 freedom actor51 actor51 entitlement .established .established .established).2.2
  rows.map (·.1) == types51 && rows.all (·.2 == .negated)
#guard (query51 interest victim51 state interest .established .established .established).1 == .negated
#guard (nativeLimitAt event51 actor51 freedom victim51 .established (fun _ _ _ _ => .negated)
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).1 == .negated

-- 对应的是权利存在、另一个人、另一次行使或另一类行使的事实，均不能拼入本案。
#guard (nativeLimitAt event51 actor51 entitlement victim51 .established citizen51
  (fun _ _ step _ => known51 (step == entitlement)) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).1 == .undetermined
#guard [(missing51,actor51,freedom),(event51,missing51,freedom),(event51,actor51,entitlement)].all
  fun key =>
    let (due, pubHits, personalHits) := nativeLimitAt event51 actor51 freedom victim51 .established citizen51
      (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
      (fun e p item _ _ _ => known51 ((e,p,item) == key))
    due == .established && pubHits.map (·.1) == owners51 && personalHits.map (·.1) == types51 &&
      (pubHits ++ personalHits).all (·.2 == .undetermined)
#guard (nativeLimitAt event51 missing51 freedom victim51 .established citizen51
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).1 == .undetermined
#guard (query51 freedom missing51 state interest .established .undetermined .established).1 == .established
#guard let rows := (nativeLimitAt event51 actor51 freedom missing51 .established citizen51
  (fun _ _ _ _ => .established) (fun _ _ _ _ => .established)
  (fun _ _ _ _ _ _ => .established)).2.2
  rows.map (·.1) == types51 && rows.all (·.2 == .undetermined)
end CheckSelected51
CNLAW-END-TESTS -/
