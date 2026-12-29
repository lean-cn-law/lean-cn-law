import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 国家主席根据有权机关决定实施的行为

逐项核对主席身份、职务或事项、决定机关、决定本身及其所依据的权限。2004 年起用进入紧急状态替换发布戒严令。
-/

namespace CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article80
  retained_from .enacted1982
  source 80
  where
  | S domestic source "1"
    -- AI 层级原文：句子｜中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，发布戒严令，宣布战争状态，发布动员令。
      -- 国家主席根据有权机关决定实施所列行为。；实际决定和决定权限各自独立查证。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国主席
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定国家主席职务所属国家。" }
      | NOUN "主席" =>
          model headOfState := election.electPresident =>
            { explanation := "复用第七十九条的国家主席职务。" }
    | VERB model powerKind : NKind := .power
      -- AI 层级原文：动词短语｜根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，发布戒严令，宣布战争状态，发布动员令
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定
        , { description := "各列举行为共用实际决定依据。", adjunctDistribution := .distributive }
        | ADP "根据", { explanation := "引出实际决定依据。" }
        | NOUN .obl
          -- AI 层级原文：名词短语｜全国人民代表大会的决定和全国人民代表大会常务委员会的决定
          | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会的决定
            | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜全国人民代表大会的
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congressDecisionBody =>
                  { explanation := "沿用第二条的全国人民代表大会。" }
              | PART "的" .case, { explanation := "规定该决定所属全国人大。" }
            | NOUN "决定" =>
                model decisionKind : ObjectId := ⟨"cn.constitution.art80.decisionKind"⟩ =>
                  { explanation := "具体决定及权限须核对。" }
          | CCONJ "和",
              { explanation := "两机关按各自职权作出决定。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的决定
            | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
              | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committeeDecisionBody =>
                  { explanation := "沿用第五十七条的全国人大常委会。" }
              | PART "的" .case, { explanation := "规定该决定属于全国人大常委会。" }
            | NOUN "决定" => model committeeDecisionKind := domestic.decisionKind =>
                { explanation := "复指作为依据的决定。" }
      | PUNCT "，"
      | VERB as decisionFrames
        | VERB  -- AI 层级原文：动词短语｜公布法律
          | VERB "公布" =>
              model promulgation : ObjectId := ⟨"cn.presidency.action.promulgate"⟩ =>
                { explanation := "公布法律与决定法律内容为不同动作。" }
          | NOUN "法律" .obj =>
              use_term constitutionalSupremacy.nationalLawTerm as legalDocument =>
                { explanation := "沿用第五条的法律类别。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
          | VERB "任免" =>
              model appointment : ObjectId := ⟨"cn.presidency.action.appointOrRemove"⟩ =>
                { explanation := "限于条文所列国务院职务。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
            | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜国务院
              , { description := "国务院共同限定所列每一职务。", adjunctDistribution := .distributive }
              | PROPN "国务院" =>
                  model cabinetInstitution :=
                    CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution =>
                    { explanation := "国务院限定整组任免职务。" }
            | NOUN
              -- AI 层级原文：名词短语｜总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长
              | NOUN "总理" =>
                  model premierPost : ObjectId := ⟨"cn.office.premier"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
              | PUNCT "、"
              | NOUN "副总理" .conj =>
                  model vicePremierPost : ObjectId := ⟨"cn.office.vicePremier"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
              | PUNCT "、"
              | NOUN "国务委员" .conj =>
                  model stateCouncillorPost : ObjectId := ⟨"cn.office.stateCouncillor"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
              | PUNCT "、"
              | NOUN "各部部长" .conj =>
                  model ministerPost : ObjectId := ⟨"cn.office.minister"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
              | PUNCT "、"
              | NOUN "各委员会主任" .conj =>
                  model commissionDirectorPost : ObjectId := ⟨"cn.office.commissionDirector"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
              | PUNCT "、"
              | NOUN "审计长" .conj =>
                  model auditorGeneralPost : ObjectId := ⟨"cn.office.auditorGeneral"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
              | PUNCT "、"
              | NOUN "秘书长" .conj =>
                  model secretaryGeneralPost : ObjectId := ⟨"cn.office.secretaryGeneral"⟩ =>
                    { explanation := "任免明确列举的国务院职务。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜授予国家的勋章和荣誉称号
          | VERB "授予" =>
              model award : ObjectId := ⟨"cn.presidency.action.awardHonor"⟩ =>
                { explanation := "执行相应的授勋或荣誉决定。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜国家的勋章和荣誉称号
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的
              , { description := "国家分别限定勋章和荣誉称号。", adjunctDistribution := .distributive }
              | NOUN "国家" =>
                  model awardCountry := stateNature.subject =>
                    { explanation := "限定勋章和荣誉称号为国家授予。" }
              | PART "的" .case, { explanation := "国家修饰两个并列对象。" }
            | NOUN "勋章" =>
                model awardTarget : ObjectId := ⟨"cn.constitution.art80.awardTarget"⟩ =>
                  { explanation := "第一类授予对象。" }
            | CCONJ "和",
                { explanation := "连接勋章和荣誉称号。" }
            | NOUN "荣誉称号" .conj =>
                model honoraryTitle : ObjectId := ⟨"cn.constitution.art80.honoraryTitle"⟩ =>
                  { explanation := "第二类授予对象。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜发布特赦令
          | VERB "发布" =>
              model pardon : ObjectId := ⟨"cn.presidency.action.issuePardon"⟩ =>
                { explanation := "发布特赦令。" }
          | NOUN "特赦令" .obj =>
              model pardonOrder : ObjectId := ⟨"cn.constitution.art80.pardonOrder"⟩ =>
                { explanation := "本项行为的对象。" }
        | PUNCT "，"
        | VERB .conj through .amended1999  -- AI 层级原文：动词短语｜发布戒严令
          | VERB "发布" =>
              model martial : ObjectId := ⟨"cn.presidency.action.publishMartialLaw"⟩ =>
                { explanation := "2004年修改前发布戒严令。" }
          | NOUN "戒严令" .obj =>
              model martialOrder : ObjectId := ⟨"cn.constitution.art80.martialOrder"⟩ =>
                { explanation := "旧版明确列举的戒严令。" }
        | VERB .conj retained_from .amended2004  -- AI 层级原文：动词短语｜宣布进入紧急状态
          | VERB "宣布" =>
              model emergency : ObjectId := ⟨"cn.presidency.action.announceEmergency"⟩ =>
                { explanation := "2004年修改起宣布进入紧急状态。" }
          | S .ccomp  -- AI 层级原文：从句｜进入紧急状态
            | VERB "进入" => model enterStatus : ObjectId := ⟨"cn.action.enterStatus"⟩ =>
                { explanation := "宣布所指为进入该状态，与宣布本身区分。" }
            | NOUN "紧急状态" .obj =>
                model emergencyStatus : ObjectId := ⟨"cn.constitution.art80.emergencyStatus"⟩ =>
                  { explanation := "新版替代戒严令的状态。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜宣布战争状态
          | VERB "宣布" =>
              model war : ObjectId := ⟨"cn.presidency.action.announceWarState"⟩ =>
                { explanation := "根据适用的战争状态决定宣布。" }
          | NOUN "战争状态" .obj =>
              model warState : ObjectId := ⟨"cn.constitution.art80.warState"⟩ =>
                { explanation := "区别于一般国防行为。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜发布动员令
          | VERB "发布" =>
              model mobilize : ObjectId := ⟨"cn.presidency.action.issueMobilization"⟩ =>
                { explanation := "依有权机关的动员决定发布命令。" }
          | NOUN "动员令" .obj =>
              model mobilizationOrder : ObjectId := ⟨"cn.constitution.art80.mobilizationOrder"⟩ =>
                { explanation := "须匹配该次动员及范围。" }
      , { description := "核对行动、对象、出处和实际决定。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialDomesticPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency.DecisionQueries
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«080-PresidentialDomesticPowers»

namespace CheckScope80
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence PresidentialDomesticPowers
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article80] article80).getD []
private def reference := CnLawNational.N.Constitution.S001.i_167.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.EffectVerification
private def congress : ObjectId := ⟨"cn-npc"⟩
private def committee : ObjectId := ⟨"cn-npcsc"⟩
private def president : ObjectId := ⟨"cn.office.president"⟩
private def appointment : ObjectId := ⟨"cn.presidency.action.appointOrRemove"⟩
private def cabinet : ObjectId := ⟨"cn-state-council"⟩
private def offices : List ObjectId := [⟨"cn.office.premier"⟩,⟨"cn.office.vicePremier"⟩,
  ⟨"cn.office.stateCouncillor"⟩,⟨"cn.office.minister"⟩,⟨"cn.office.commissionDirector"⟩,
  ⟨"cn.office.auditorGeneral"⟩,⟨"cn.office.secretaryGeneral"⟩]

private def actions80 (e : Edition) :=
  [`domestic.promulgation,`domestic.appointment,`domestic.award,`domestic.pardon,
    if e == .amended2004 || e == .amended2018 then `domestic.emergency else `domestic.martial,
    `domestic.war,`domestic.mobilize]

private def routes80 {db : Registry Edition} (rs : List (DomesticDecision db)) :=
  rs.flatMap fun r => r.branches.flatMap (·.routes)

private def rules80 {db : Registry Edition} (rs : List (DomesticDecision db)) :=
  (DecisionScope.actionTargets (rs.flatMap fun r => r.branches.map (·.scope))).eraseDups

private def withDecisions (e : Edition)
    (check : {db : Registry Edition} → List (DomesticDecision db) → Bool) : Bool := Id.run do
  let .ok db := decisionRegistry | return false
  let .ok decisions := (actions80 e).mapM (domesticDecision db e) | return false
  return check decisions

private abbrev Observation80 := ObjectId → ObjectId → ObjectId → Option ObjectId →
  ObjectId → ObjectId → ObjectId → ObjectId → FactStatus

private def assess80 {db : Registry Edition} (ds : List (DomesticDecision db))
    (holder act : ObjectId) (office : Option ObjectId) (kind target record occasion issuer : ObjectId)
    (competent decided : Observation80) : FactStatus :=
  let read := fun (observe : Observation80) (c : DecisionCase db ObjectId ObjectId ObjectId) =>
    observe c.authority.issuer c.occasion c.action c.office c.target c.subject c.record c.basis
  FactStatus.any (ds.flatMap fun d => d.branches.map fun branch =>
    branch.assess holder issuer act kind office target record occasion (read competent) (read decided))

#guard History.supportedEditions.all fun e => withDecisions e fun ds =>
  let operations := (routes80 ds).filterMap fun route =>
    if route.issuer == committee then route.grant.objectId.toOption else none
  ([⟨"cn.action.chooseCabinetNominee"⟩, ⟨"cn.action.decideAwards"⟩, ⟨"cn.action.decideSpecialPardon"⟩, ⟨"cn.action.decideStateOfWar"⟩,
    ⟨"cn.action.decideMobilization"⟩, ⟨"cn.action.decideEmergencyStatus"⟩] : List ObjectId).all operations.contains
private def event : ObjectId := ⟨"event"⟩
private def document : ObjectId := ⟨"document"⟩
private def decision : ObjectId := ⟨"decision"⟩
private def different : ObjectId := ⟨"different"⟩

#guard History.supportedEditions.all fun e => withDecisions e fun ds => Id.run do
  let _ :: personnel :: _ := ds | return false
  let some listed := personnel.branches.mapM (fun b => b.member.nominalHead.toOption.bind (·.objectId.toOption))
    | return false
  let rules := rules80 ds
  let modern := e == .amended2004 || e == .amended2018
  let first :: _ := ds | return false
  return listed == offices && (first.branches.flatMap (·.routes)).map (·.issuer) == [congress,committee] &&
    ds.all (fun d => !d.branches.isEmpty && d.branches.all (fun b =>
      b.governing.holder == president && b.governing.issuers == [congress,committee])) &&
    rules.map (·.1) == [⟨"cn.presidency.action.promulgate"⟩, ⟨"cn.presidency.action.appointOrRemove"⟩, ⟨"cn.presidency.action.awardHonor"⟩, ⟨"cn.presidency.action.awardHonor"⟩, ⟨"cn.presidency.action.issuePardon"⟩,
      if modern then ⟨"cn.presidency.action.announceEmergency"⟩ else ⟨"cn.presidency.action.publishMartialLaw"⟩,
      ⟨"cn.presidency.action.announceWarState"⟩, ⟨"cn.presidency.action.issueMobilization"⟩]
#guard withDecisions .amended2018 fun reading =>
  let query := assess80 reading
  let statute := (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId)
  let pardon := (⟨"cn.constitution.art80.pardonOrder"⟩ : ObjectId)
  let personnel := (⟨"cn-state-council"⟩ : ObjectId)
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  states.all fun competent => states.all fun decided =>
    let scope := fun issuer occasion act office targetKind target record kind =>
      if (issuer,occasion,act,office,targetKind,target,record,kind) ==
        (committee,event,⟨"cn.presidency.action.promulgate"⟩,none,statute,document,decision,⟨"cn.constitution.art80.decisionKind"⟩)
      then competent else .undetermined
    let actual := fun issuer occasion act office targetKind target record kind =>
      if (issuer,occasion,act,office,targetKind,target,record,kind) ==
        (committee,event,⟨"cn.presidency.action.promulgate"⟩,none,statute,document,decision,⟨"cn.constitution.art80.decisionKind"⟩)
      then decided else .undetermined
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document decision event committee scope actual ==
      competent.and decided &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document different event committee confirmed actual ==
      .undetermined &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document decision event congress confirmed actual ==
      .undetermined &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.issuePardon"⟩ none pardon document decision event congress confirmed confirmed ==
      .negated &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨"cn.office.premier"⟩) personnel document decision event committee
      confirmed confirmed == .negated &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨"cn.office.premier"⟩) personnel document decision event congress
      confirmed confirmed == .established &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨"cn.office.militaryChair"⟩) personnel document decision event congress
      confirmed confirmed == .negated

#guard withDecisions .amended2018 fun reading =>
  let rules := rules80 reading
  let query := assess80 reading
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  let missing := fun _ _ _ _ _ _ _ _ => FactStatus.undetermined
  (rules.filter (·.1 != ⟨"cn.presidency.action.appointOrRemove"⟩)).all fun (act, kind) =>
    query ⟨"cn.office.president"⟩ act none kind document decision event committee confirmed confirmed == .established &&
    query ⟨"cn.office.president"⟩ act none kind document decision event committee missing confirmed == .undetermined &&
    query ⟨"cn.office.president"⟩ act none kind document decision event committee confirmed missing == .undetermined &&
    query ⟨"cn.office.president"⟩ act none kind document decision event congress confirmed confirmed ==
      (if act == ⟨"cn.presidency.action.promulgate"⟩ || act == ⟨"cn.presidency.action.announceWarState"⟩ then .established else .negated)
#guard withDecisions .amended1999 fun reading =>
  let query := assess80 reading
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.publishMartialLaw"⟩ none ⟨"cn.constitution.art80.martialOrder"⟩
    document decision event committee confirmed confirmed == .established &&
  query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.announceEmergency"⟩ none ⟨"cn.constitution.art80.emergencyStatus"⟩
    document decision event committee confirmed confirmed == .negated

private def grantsFor {db : Registry Edition} (r : DecisionGrant db) (name : Lean.Name) : Bool :=
  match query r.source name with
  | .error _ => false
  | .ok hit => r.conditions.any (fun c => c.node.start ≤ hit.id && hit.id ≤ c.id)

#guard History.supportedEditions.all fun e => Id.run do
  let .ok db := decisionRegistry | return false
  let .ok ds := domesticDecision db e `domestic.appointment | return false
  let mut listed := []
  let mut permitted := []
  for b in ds.branches do
    let .ok target := b.member.nominalHead.bind Cursor.objectId | return false
    listed := listed ++ [target]
    for r in b.routes do
      if r.issuer == committee then
        unless grantsFor r `powers.congressInRecess3Binding &&
          grantsFor r `powers.nominationForThisAppointmentBinding do return false
        permitted := permitted ++ [target]
  return listed == offices && permitted == offices.drop 3

#guard Id.run do
  let .ok db := decisionRegistry | return false
  let .ok d := domesticDecision db .amended2018 `domestic.appointment | return false
  let exercise := fun (office : ObjectId) status target =>
    FactStatus.any (d.branches.map fun branch =>
      branch.assess president committee appointment target (some office) document decision event
        (fun c => if c.authority.conditions.isEmpty then .negated else status) (fun _ => .established))
  return (offices.drop 3).all (fun role => states.all fun status => exercise role status cabinet == status) &&
    (offices.take 3).all (fun role => exercise role .established cabinet == .negated) &&
    exercise ⟨"cn.office.minister"⟩ .established ⟨"wrong.institution"⟩ == .negated

#guard History.supportedEditions.all fun e => withDecisions e fun ds =>
  let modern := e == .amended2004 || e == .amended2018
  let acts := (rules80 ds).map (·.1)
  let emergency : ObjectId := ⟨"cn.presidency.action.announceEmergency"⟩
  let martial : ObjectId := ⟨"cn.presidency.action.publishMartialLaw"⟩
  ds.all (fun d => d.source.edition == e && d.branches.all fun b =>
    b.routes.all (fun g => g.source.edition == e && g.source.ref == d.source.ref &&
      g.source.record.site.source.provision.edition == d.source.record.site.source.provision.edition)) &&
    acts.contains (if modern then emergency else martial) &&
    !acts.contains (if modern then martial else emergency)
end CheckScope80
CNLAW-END-TESTS -/
