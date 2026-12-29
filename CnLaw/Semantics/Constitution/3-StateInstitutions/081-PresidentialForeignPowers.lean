import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 国家主席的对外职权及决定依据

分号前列独立职权。分号后两组行为共用常委会决定，驻外全权代表与外国条约及重要协定各自取证。2004 年增列国事活动。
-/

namespace CnLaw.Semantics.Constitution.PresidentialForeignPowers
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article81
  retained_from .enacted1982
  where
  | S foreign source 81 "1"
    -- AI 层级原文：句子｜中华人民共和国主席代表中华人民共和国，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定。
      -- 分号前是独立职权，分号后须常委会的适用决定。；按当版所列行动、对象及其关系取证。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国主席
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as presidentState =>
          { explanation := "限定中华人民共和国。" }
      | NOUN "主席" =>
          model president := election.electPresident =>
            { explanation := "沿用第七十九条的国家职务。" }
    | VERB as foreignFrames model powerKind : NKind := .power
      | VERB as directFrames
        -- AI 层级原文：动词短语｜代表中华人民共和国，接受外国使节
        | VERB
          -- AI 层级原文：动词短语｜代表中华人民共和国
          | VERB "代表" =>
              model represent : ObjectId := ⟨"cn.constitution.art81.represent"⟩ =>
                { explanation := "代表国家。" }
          | PROPN "中华人民共和国" .obj => use_term stateNature.prcTerm as representedState =>
              { explanation := "限定中华人民共和国。" }
        | PUNCT "，"
        | VERB .conj retained_from .amended2004
          -- AI 层级原文：动词短语｜进行国事活动
          | VERB "进行" =>
              model conduct : ObjectId := ⟨"cn.constitution.art81.conduct"⟩ =>
                { explanation := "新增的国事活动职权。" }
          | NOUN "国事活动" .obj =>
              model affairs : ObjectId := ⟨"cn.constitution.art81.affairs"⟩ =>
                { explanation := "该活动独立于接受使节。" }
        | PUNCT "，" retained_from .amended2004
        | VERB .conj
          -- AI 层级原文：动词短语｜接受外国使节
          | VERB "接受" =>
              model receive : ObjectId := ⟨"cn.constitution.art81.receive"⟩ =>
                { explanation := "接受外国使节是独立职权。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜外国使节
            | NOUN "外国" .nmod =>
                model foreignEnvoy : ObjectId := ⟨"cn.qualifier.foreignCounterparty"⟩ =>
                  { explanation := "限定使节为外国使节。" }
            | NOUN "使节" =>
                model envoy : ObjectId := ⟨"cn.constitution.art81.envoy"⟩ =>
                  { explanation := "本行为的对象是外国使节。" }
      | PUNCT "；"
      | VERB .conj as decisionFrames
        -- AI 层级原文：动词短语｜根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定
        | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据全国人民代表大会常务委员会的决定
          , { description := "仅分号后的两组行为共用该实际决定。", adjunctDistribution := .distributive }
          | ADP "根据", { explanation := "统领分号后两组行为。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的决定
            | PROPN .adjunction .nmod  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
              | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as standingDecider =>
                  { explanation := "沿用第五十七条的全国人大常委会。" }
              | PART "的" .case, { explanation := "决定属于常委会。" }
            | NOUN "决定" =>
                model decide : ObjectId := ⟨"cn.constitution.art81.decide"⟩ =>
                  { explanation := "须匹配行动、对象和该次决定。" }
        | PUNCT "，"
        | VERB  -- AI 层级原文：动词短语｜派遣和召回驻外全权代表
          | VERB  -- AI 层级原文：动词短语｜派遣和召回
            | VERB "派遣" =>
                model dispatch : ObjectId := ⟨"cn.constitution.art81.dispatch"⟩ =>
                  { explanation := "派遣驻外全权代表。" }
            | CCONJ "和",
              { explanation := "连接派遣和召回，二者共用对象。" }
            | VERB "召回" .conj =>
                model recallAgent : ObjectId := ⟨"cn.constitution.art81.recallAgent"⟩ =>
                  { explanation := "召回驻外全权代表。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜驻外全权代表
            | ADJ "驻外" .amod =>
                model location : ObjectId := ⟨"cn.qualifier.stationedAbroad"⟩ =>
                  { explanation := "限定代表驻外。" }
            | ADJ "全权" .amod =>
                model plenipotentiary : ObjectId := ⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩ =>
                  { explanation := "区别驻外全权代表和一般人员。" }
            | NOUN "代表" =>
                model plenipotentiaryKey : ObjectId := ⟨"cn.constitution.art81.plenipotentiaryKey"⟩ =>
                  { explanation := "派遣、召回共有的对象。" }
        | PUNCT "，"
        | VERB .conj  -- AI 层级原文：动词短语｜批准和废除同外国缔结的条约和重要协定
          | VERB  -- AI 层级原文：动词短语｜批准和废除
            | VERB "批准" =>
                model ratify : ObjectId := ⟨"cn.constitution.art81.ratify"⟩ =>
                  { explanation := "批准外国条约与重要协定。" }
            | CCONJ "和",
              { explanation := "连接批准与废除。" }
            | VERB "废除" .conj =>
                model abrogate : ObjectId := ⟨"cn.constitution.art81.abrogate"⟩ =>
                  { explanation := "废除外国条约与重要协定。" }
          | NOUN .obj  -- AI 层级原文：名词短语｜同外国缔结的条约和重要协定
            | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜同外国缔结的
              , { description := "缔结关系分别限定条约和重要协定。", adjunctDistribution := .distributive }
              | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同外国
                | ADP "同",
                    { explanation := "引出缔结关系的外方。" }
                | NOUN "外国" .obl =>
                    model otherState : ObjectId := ⟨"cn.qualifier.foreignCounterparty"⟩ =>
                      { explanation := "对方须为外国。" }
              | VERB "缔结" =>
                  model concluded : ObjectId := ⟨"cn.qualifier.concludedWithForeignState"⟩ =>
                    { explanation := "限于与外国缔结的对象。" }
              | PART "的" .mark,
                  { explanation := "同时限定条约与重要协定。" }
            | NOUN  -- AI 层级原文：名词短语｜条约和重要协定
              | NOUN "条约" =>
                  model treatyKey : ObjectId := ⟨"cn.constitution.art81.treaty"⟩ =>
                    { explanation := "与外国缔结的条约。" }
              | CCONJ "和",
                  { explanation := "连接条约和重要协定。" }
              | NOUN .conj  -- AI 层级原文：名词短语｜重要协定
                | ADJ "重要" .amod =>
                    model important : ObjectId := ⟨"cn.qualifier.importantAgreement"⟩ =>
                      { explanation := "重要性只限定协定。" }
                | NOUN "协定" =>
                    model agreementKey : ObjectId := ⟨"cn.constitution.art81.agreement"⟩ =>
                      { explanation := "受重要性限定的协定。" }
        , { description := "常委会的决定限及分号后两组活动。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialForeignPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«081-PresidentialForeignPowers»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Decision

namespace VerifiedScope81
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence PresidentialForeignPowers
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  RuleOfLaw.article5,
  CongressStatus.article57,
  LegislativePower.article58,
  StateInstitution.article62,
  StandingCommitteePowers.article67,
  PresidentialElection.article79,
  PresidentialForeignPowers.article81]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def committee : ObjectRef := .object ⟨"cn-npcsc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article81] article81).getD []
private def reference := CnLawNational.N.Constitution.S001.i_168.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def stage : ObjectId := ⟨"occasion"⟩
private def decision : ObjectId := ⟨"decision"⟩
private def person : ObjectId := ⟨"envoy"⟩
private def dispatch : ObjectId := ⟨"cn.constitution.art81.dispatch"⟩
private def ratify : ObjectId := ⟨"cn.constitution.art81.ratify"⟩
private def treaty : ObjectId := ⟨"cn.constitution.art81.treaty"⟩
private def representative : ObjectId := ⟨"cn.constitution.art81.plenipotentiaryKey"⟩

private structure Route {db : Registry Edition} (s : Selected db (article81.key `foreign)) where
  holder : ObjectId
  action : ObjectId
  target : ObjectId
  qualifications : List ObjectId
  condition : Option ObjectId
  detail : Option ObjectId
  decision : Option (DecisionBranch s)

private def routes {db : Registry Edition} (s : Selected db (article81.key `foreign)) :
    Option (List (Route s)) := do
  let grant ← (db.atEdition (StandingCommitteePowers.article67.key `powers) s.edition).toOption
  let items ← loc grant `powers.items
  let modern := s.edition == .amended2004 || s.edition == .amended2018
  let direct ← loc s `foreign.directFrames
  let governed ← loc s `foreign.decisionFrames
  guard ((loc s `foreign.conduct).isSome == modern)
  let operations : List Lean.Name := [`foreign.represent] ++ (if modern then [`foreign.conduct] else []) ++
    [`foreign.receive,`foreign.dispatch,`foreign.recallAgent,`foreign.ratify,`foreign.abrogate]
  let mut result : List (Route s) := []
  for name in operations do
    let verb ← loc s name
    let frame ← verb.predication.toOption
    guard (frame.predicate.id == verb.id && frame.modality == some .power)
    let action ← idAt verb
    let holder ← idAt frame.subject
    let free := direct.node.start ≤ verb.id && verb.id < direct.id
    let dependent := governed.node.start ≤ verb.id && verb.id < governed.id
    guard (free != dependent)
    for t in (← frame.targets.toOption) do
      let target ← idAt t.member
      let mut quals : List ObjectId := []
      let mut condition : Option ObjectId := none
      for c in t.nominalAttachments do
        if c.node.row.grammar.dependency == some .acl then
          let (_,state) ← (← c.role .obl).adposition .obl
          let concluded ← loc s `foreign.concluded
          guard ((← concluded.parent?).id == c.id && state.id == (← loc s `foreign.otherState).id &&
            idAt state == some ⟨"cn.qualifier.foreignCounterparty"⟩ && condition.isNone)
          condition := some (← idAt concluded)
        else
          guard ([some UD.DepRel.amod,some .nmod].contains c.node.row.grammar.dependency)
          quals := quals ++ [← idAt c]
      if free then
        guard (frame.distributed.isEmpty && frame.decisionBasis.toOption.isNone)
        result := result ++ [⟨holder,action,target,quals,condition,none,none⟩]
      else
        let basis ← frame.decisionBasis.toOption
        guard (basis.issuers == [⟨"cn-npcsc"⟩] && basis.basis == (← idAt (← loc s `foreign.decide)))
        let posting := target == representative
        let routeKey := if posting then `powers.decideForeignRepresentativeAppointmentBinding
          else `powers.decideTreatyActionBinding
        let qualifier := if posting then `powers.plenipotentiaryRepresentativeAbroadBinding
          else if target == treaty then `powers.treatyBinding else `powers.importantAgreementBinding
        let decisionKind := if posting then `powers.underlyingAppointmentAndRemovalBinding
          else if action == ratify then `powers.approvalOfAgreementBinding else `powers.abrogationOfAgreementBinding
        let route ← (items.numberedGrant routeKey [qualifier,decisionKind]).toOption
        let detail ← idAt (← loc grant qualifier)
        let decision ← (basis.bindTarget t false [route]).toOption
        result := result ++ [⟨holder,action,target,quals,condition,some detail,some decision⟩]
  return result

private def exercise81 (edition : Edition) (holder act kind instanceId occasion decision : ObjectId)
    (issuer : ObjectRef) (eligible : ObjectId → ObjectId → ObjectId → FactStatus)
    (adopted : ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do

  let some db := registry | return .undetermined
  let some s := (db.atEdition (article81.key `foreign) edition).toOption | return .undetermined
  let some rows := routes s | return .undetermined
  let found := rows.filter (fun r => r.action == act && r.holder == holder && r.target == kind)
  let [r] := found | return if found.isEmpty then .negated else .undetermined
  let facts := r.qualifications ++ r.condition.toList ++ (if kind == treaty then r.detail.toList else [])
  let valid := FactStatus.all (facts.map (eligible instanceId occasion))
  let some branch := r.decision | return valid
  let some detail := r.detail | return .undetermined
  let .object body := issuer | return .negated
  return branch.assess holder body act kind none instanceId decision occasion
    (fun req => if req.authority.conditions.isEmpty && req.authority.restrictions.isEmpty then valid else .undetermined)
    (fun req => adopted (.object req.authority.issuer) req.record req.occasion req.action req.subject detail)

private def openEvidence := fun (_ _ _ : ObjectId) => FactStatus.established
#guard
  let exercise := exercise81 .amended2018
  let missing := fun _ _ _ _ _ _ => FactStatus.undetermined
  exercise ⟨"cn.office.president"⟩ (⟨"cn.constitution.art81.receive"⟩ : ObjectId) (⟨"cn.constitution.art81.envoy"⟩ : ObjectId) person stage decision
    .unidentified openEvidence missing == .established &&
  states.all fun status =>
    let evidence := fun issuer record event act target kind =>
      if (issuer,record,event,act,target,kind) ==
        (committee,decision,stage,dispatch,person,(⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩ : ObjectId))
      then status else .undetermined
    exercise ⟨"cn.office.president"⟩ dispatch representative person stage decision committee
      openEvidence evidence == status &&
    exercise ⟨"cn.office.president"⟩ dispatch treaty person stage decision committee
      openEvidence evidence == .negated &&
    exercise ⟨"cn.office.president"⟩ ratify representative person stage decision committee
      openEvidence evidence == .negated &&
    exercise ⟨"cn.office.president"⟩ dispatch representative person stage decision npc
      openEvidence evidence == .negated

private def editions : List Edition := [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]


#guard editions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article81.key `foreign) e).toOption
  let rows ← routes s
  let direct := rows.filter (·.decision.isNone)
  let delegated := rows.filter (·.decision.isSome)
  let modern := e == .amended2004 || e == .amended2018
  return direct.map (fun r => (r.action,r.target)) == [((⟨"cn.constitution.art81.represent"⟩ : ObjectId),⟨"cn-prc"⟩)] ++
    (if modern then [((⟨"cn.constitution.art81.conduct"⟩ : ObjectId),(⟨"cn.constitution.art81.affairs"⟩ : ObjectId))] else []) ++ [((⟨"cn.constitution.art81.receive"⟩ : ObjectId),(⟨"cn.constitution.art81.envoy"⟩ : ObjectId))] &&
    delegated.map (fun r => (r.action,r.target)) ==
      [(dispatch,representative),((⟨"cn.constitution.art81.recallAgent"⟩ : ObjectId),representative),(ratify,treaty),
        (ratify,(⟨"cn.constitution.art81.agreement"⟩ : ObjectId)),((⟨"cn.constitution.art81.abrogate"⟩ : ObjectId),treaty),((⟨"cn.constitution.art81.abrogate"⟩ : ObjectId),(⟨"cn.constitution.art81.agreement"⟩ : ObjectId))]) == some true

#guard editions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article81.key `foreign) e).toOption
  let governed := (← routes s).filter (·.decision.isSome)
  return governed.length == 6 && governed.all fun r =>
    (r.decision.any fun branch => branch.routes.length == 1 && branch.governing.issuers == [⟨"cn-npcsc"⟩]) &&
    if r.target == representative then
      r.qualifications == [(⟨"cn.qualifier.stationedAbroad"⟩ : ObjectId),(⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩ : ObjectId)] && r.condition.isNone
    else r.condition == some (⟨"cn.qualifier.concludedWithForeignState"⟩ : ObjectId) &&
      r.qualifications == (if r.target == treaty then [] else [(⟨"cn.qualifier.importantAgreement"⟩ : ObjectId)])) == some true
#guard
  let exercise := exercise81 .amended2018
  let decided := fun _ _ _ _ _ _ => FactStatus.established
  let evidence := fun _ _ qualifier =>
    if qualifier == (⟨"cn.qualifier.concludedWithForeignState"⟩ : ObjectId) then .undetermined else .established
  exercise (⟨"cn.office.president"⟩ : ObjectId) (⟨"cn.constitution.art81.ratify"⟩ : ObjectId) treaty person stage decision committee evidence decided == .undetermined &&
  exercise (⟨"cn.office.president"⟩ : ObjectId) (⟨"cn.constitution.art81.ratify"⟩ : ObjectId) (⟨"cn.constitution.art81.agreement"⟩ : ObjectId) person stage decision committee evidence decided == .undetermined &&
  exercise (⟨"cn.office.president"⟩ : ObjectId) (⟨"cn.constitution.art81.dispatch"⟩ : ObjectId) representative person stage decision committee
    (fun _ _ qualifier => if qualifier == (⟨"cn.qualifier.stationedAbroad"⟩ : ObjectId) then .negated else .established) decided == .negated &&
  exercise (⟨"cn.office.president"⟩ : ObjectId) (⟨"cn.constitution.art81.receive"⟩ : ObjectId) (⟨"cn.constitution.art81.envoy"⟩ : ObjectId) person stage decision .unidentified openEvidence
    (fun _ _ _ _ _ _ => .negated) == .established

end VerifiedScope81
CNLAW-END-TESTS -/
