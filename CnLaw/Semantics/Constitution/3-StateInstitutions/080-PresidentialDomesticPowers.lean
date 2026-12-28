import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»

/-!
# 国家主席根据有权机关决定实施的行为

逐项核对主席身份、职务或事项、决定机关、决定本身及其所依据的权限。2004 年起用进入紧急状态替换发布戒严令。
-/

namespace CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PresidentialElection (election)

formalized_article article80
  retained_from .enacted1982
  source 80
  where
  | S domestic source "1"
    -- AI 层级原文：句子｜中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，发布戒严令，宣布战争状态，发布动员令。
      ({ conclusion := "国家主席根据有权机关决定实施所列行为。", scopeNote := "实际决定和决定权限各自独立查证。", value := some decisionFrames })
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国主席
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定国家主席职务所属国家。" }
      | NOUN "主席" =>
          model headOfState := election.electPresident.id =>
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
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency.DecisionQueries
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.EffectVerification
open CnLaw.Semantics.Constitution.PresidentialDomesticPowers
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article80.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_167.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def editions : List Edition :=
  [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]
#guard editions.all fun edition => (StandingCommitteePowers.powers.modelAt edition).any fun model =>
  let operations := model.expected.items.flatMap fun (_, item) => match item with
    | .governed clauses => clauses.flatMap (·.actions)
    | .openClause _ _ => []
  ([⟨"cn.action.chooseCabinetNominee"⟩, ⟨"cn.action.decideAwards"⟩, ⟨"cn.action.decideSpecialPardon"⟩, ⟨"cn.action.decideStateOfWar"⟩,
    ⟨"cn.action.decideMobilization"⟩, ⟨"cn.action.decideEmergencyStatus"⟩] : List ObjectId).all operations.contains
private def event : ObjectId := ⟨"event"⟩
private def document : ObjectId := ⟨"document"⟩
private def decision : ObjectId := ⟨"decision"⟩
private def different : ObjectId := ⟨"different"⟩
#guard editions.all fun edition => (prepareDomesticDecision? edition).any fun reading =>
  let holder := reading.holder
  let bodies := reading.issuers
  let offices := reading.scopes.filterMap SourceBoundDecisionScope.office?
  let rules := (DecisionScope.actionTargets (reading.scopes.map (·.scope))).eraseDups
  let modern := edition == .amended2004 || edition == .amended2018
  holder == ⟨"cn.office.president"⟩ && bodies == [powerOrgans.npc, standing.committee] &&
    bodies == LegislativePower.legislation.actors &&
    offices == [⟨"cn.office.premier"⟩, ⟨"cn.office.vicePremier"⟩, ⟨"cn.office.stateCouncillor"⟩, ⟨"cn.office.minister"⟩, ⟨"cn.office.commissionDirector"⟩, ⟨"cn.office.auditorGeneral"⟩,
      ⟨"cn.office.secretaryGeneral"⟩] &&
    rules.map (·.1) == [⟨"cn.presidency.action.promulgate"⟩, ⟨"cn.presidency.action.appointOrRemove"⟩, ⟨"cn.presidency.action.awardHonor"⟩, ⟨"cn.presidency.action.awardHonor"⟩, ⟨"cn.presidency.action.issuePardon"⟩,
      if modern then ⟨"cn.presidency.action.announceEmergency"⟩ else ⟨"cn.presidency.action.publishMartialLaw"⟩,
      ⟨"cn.presidency.action.announceWarState"⟩, ⟨"cn.presidency.action.issueMobilization"⟩]
#guard (prepareDomesticDecision? .amended2018).any fun reading =>
  let query := fun holder act office kind target record occasion issuer competent decided =>
    reading.assess holder act office kind target record occasion issuer (fun _ => competent) decided
  let statute := (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId)
  let pardon := (⟨"cn.constitution.art80.pardonOrder"⟩ : ObjectId)
  let personnel := (⟨"cn-state-council"⟩ : ObjectId)
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  states.all fun competent => states.all fun decided =>
    let scope := fun issuer occasion act office targetKind target record kind =>
      if (issuer,occasion,act,office,targetKind,target,record,kind) ==
        (standing.committee,event,⟨"cn.presidency.action.promulgate"⟩,none,statute,document,decision,⟨"cn.constitution.art80.decisionKind"⟩)
      then competent else .undetermined
    let actual := fun issuer occasion act office targetKind target record kind =>
      if (issuer,occasion,act,office,targetKind,target,record,kind) ==
        (standing.committee,event,⟨"cn.presidency.action.promulgate"⟩,none,statute,document,decision,⟨"cn.constitution.art80.decisionKind"⟩)
      then decided else .undetermined
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document decision event standing.committee scope actual ==
      competent.and decided &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document different event standing.committee confirmed actual ==
      .undetermined &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.promulgate"⟩ none statute document decision event powerOrgans.npc confirmed actual ==
      .undetermined &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.issuePardon"⟩ none pardon document decision event powerOrgans.npc confirmed confirmed ==
      .negated &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨"cn.office.premier"⟩) personnel document decision event standing.committee
      confirmed confirmed == .negated &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨"cn.office.premier"⟩) personnel document decision event powerOrgans.npc
      confirmed confirmed == .established &&
    query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.appointOrRemove"⟩ (some ⟨"cn.office.militaryChair"⟩) personnel document decision event powerOrgans.npc
      confirmed confirmed == .negated

#guard (prepareDomesticDecision? .amended2018).any fun reading =>
  let rules := (DecisionScope.actionTargets (reading.scopes.map (·.scope))).eraseDups
  let query := fun holder act office kind target record occasion issuer competent decided =>
    reading.assess holder act office kind target record occasion issuer (fun _ => competent) decided
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  let missing := fun _ _ _ _ _ _ _ _ => FactStatus.undetermined
  (rules.filter (·.1 != ⟨"cn.presidency.action.appointOrRemove"⟩)).all fun (act, kind) =>
    query ⟨"cn.office.president"⟩ act none kind document decision event standing.committee confirmed confirmed == .established &&
    query ⟨"cn.office.president"⟩ act none kind document decision event standing.committee missing confirmed == .undetermined &&
    query ⟨"cn.office.president"⟩ act none kind document decision event standing.committee confirmed missing == .undetermined &&
    query ⟨"cn.office.president"⟩ act none kind document decision event powerOrgans.npc confirmed confirmed ==
      (if act == ⟨"cn.presidency.action.promulgate"⟩ || act == ⟨"cn.presidency.action.announceWarState"⟩ then .established else .negated)
#guard (prepareDomesticDecision? .amended1999).any fun reading =>
  let query := fun holder act office kind target record occasion issuer competent decided =>
    reading.assess holder act office kind target record occasion issuer (fun _ => competent) decided
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.publishMartialLaw"⟩ none ⟨"cn.constitution.art80.martialOrder"⟩
    document decision event standing.committee confirmed confirmed == .established &&
  query ⟨"cn.office.president"⟩ ⟨"cn.presidency.action.announceEmergency"⟩ none ⟨"cn.constitution.art80.emergencyStatus"⟩
    document decision event standing.committee confirmed confirmed == .negated

-- The source grants, rather than the old "every office except premier"
-- function, decide the standing organ's exact four listed posts.
#guard editions.all fun edition => (prepareDomesticDecision? edition (some domestic.appointment)).any fun reading =>
  let appointed := reading.scopes.filterMap SourceBoundDecisionScope.office?
  let permitted := (reading.scopes.filter fun scope =>
    scope.authority.any (·.issuer == standing.committee)).filterMap SourceBoundDecisionScope.office?
  appointed == [domestic.premierPost,domestic.vicePremierPost,domestic.stateCouncillorPost,
    domestic.ministerPost,domestic.commissionDirectorPost,domestic.auditorGeneralPost,domestic.secretaryGeneralPost] &&
  permitted == [domestic.ministerPost,domestic.commissionDirectorPost,domestic.auditorGeneralPost,domestic.secretaryGeneralPost] &&
  reading.scopes.all fun scope =>
    let standingRoutes := scope.authority.filter (·.issuer == standing.committee)
    standingRoutes.all fun route =>
      !route.conditions.isEmpty &&
      (route.conditions.flatMap fun tree => tree.values.filterMap (fun node => node.binding.bind (·.identity))).contains
        ⟨"cn.qualifier.congressInRecess"⟩ &&
      (route.conditions.flatMap fun tree => tree.values.filterMap (fun node => node.binding.bind (·.identity))).contains
        ⟨"cn.qualifier.nominationForThisAppointment"⟩
#guard (prepareDomesticDecision? .amended2018 (some domestic.appointment)).any fun reading =>
  let confirmed := fun _ _ _ _ _ _ _ _ => FactStatus.established
  let exercise := fun (office : ObjectId) status target =>
    reading.assess domestic.headOfState domestic.appointment (some office) target document decision event
      standing.committee (fun route _ _ _ _ _ _ _ _ =>
        if route.conditions.isEmpty then .negated else status) confirmed
  [domestic.ministerPost,domestic.commissionDirectorPost,domestic.auditorGeneralPost,domestic.secretaryGeneralPost].all
    (fun office => states.all fun status => exercise office status domestic.cabinetInstitution == status) &&
  [domestic.premierPost,domestic.vicePremierPost,domestic.stateCouncillorPost].all
    (fun office => exercise office .established domestic.cabinetInstitution == .negated) &&
  exercise domestic.ministerPost .established ⟨"wrong.institution"⟩ == .negated
#guard editions.all fun edition =>
  let modern := edition == .amended2004 || edition == .amended2018
  (prepareDomesticDecision? edition).any fun reading =>
    reading.scopes.all (fun scope => scope.authority.all (fun route =>
      route.source.provision.edition == ((article80.nativeSourcesAt edition).head?.map (·.reading.source.provision.edition)).getD "")) &&
    (reading.scopes.map (·.scope.action)).contains (if modern then domestic.emergency else domestic.martial) &&
    !(reading.scopes.map (·.scope.action)).contains (if modern then domestic.martial else domestic.emergency)

CNLAW-END-TESTS -/
