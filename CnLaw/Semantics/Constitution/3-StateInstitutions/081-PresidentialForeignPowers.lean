import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»

/-!
# 国家主席的对外职权及决定依据

分号前列独立职权。分号后两组行为共用常委会决定，驻外全权代表与外国条约及重要协定各自取证。2004 年增列国事活动。
-/

namespace CnLaw.Semantics.Constitution.PresidentialForeignPowers
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)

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
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency.DecisionQueries
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.EffectVerification
open CnLaw.Semantics.Constitution.PresidentialForeignPowers
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article81.reviewProjection.get.sentences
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

private def exercise81 (edition : Edition) (holder act kind instanceId occasion decision : ObjectId)
    (issuer : ObjectRef) (eligible : ObjectId → ObjectId → ObjectId → FactStatus)
    (adopted : ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let [source] := article81.nativeSourcesAt edition | return .undetermined
  let some frames := source.predicateFrames? | return .undetermined
  let candidates := frames.filter (fun frame => frame.predicate == some act)
  let [frame] := candidates | return if candidates.isEmpty then .negated else .undetermined
  unless frame.membersAt? .nsubj == some [holder] do return .negated
  let some objects := frame.argumentAt? .obj | return .undetermined
  let targets := objects.nominalStructure.filter (fun m => m.headBinding.any (·.value == some kind))
  let [target] := targets | return if targets.isEmpty then .negated else .undetermined
  let observation : QualifiedNominalSelectionCase := {
    candidate := kind
    member := fun head candidate =>
      (FactStatus.ofBool (head.value == some candidate)).and
        (if candidate == foreign.treatyKey then eligible instanceId occasion StandingCommitteePowers.powers.treatyBinding
        else .established)
    modifier := fun _ bound _ => (bound.value.map (eligible instanceId occasion)).getD .undetermined
    predicate := fun _ frame _ =>
      if frame.predicate == some foreign.concluded && frame.membersAt? .obl == some [foreign.otherState]
      then eligible instanceId occasion foreign.concluded else .undetermined }
  let some report := (observation.assess source.tree target).toOption | return .undetermined
  let some direct := source.nativeFramesFor? ``foreign.directFrames | return .undetermined
  if direct.contains frame then
    unless (frame.argumentAt? .advmod).isNone do return .undetermined
    return report.status
  let some governed := source.nativeFramesFor? ``foreign.decisionFrames | return .undetermined
  unless governed.contains frame do return .undetermined
  let some prepared := prepareForeignDecision? edition (some act) | return .undetermined
  let detail :=
    if kind == foreign.plenipotentiaryKey then foreign.plenipotentiary
    else if kind == foreign.treatyKey then StandingCommitteePowers.powers.treatyBinding
    else foreign.important
  return prepared.assess holder act none kind instanceId decision occasion issuer
    (fun route _ _ _ _ _ _ _ _ =>
      if route.conditions.isEmpty && route.restrictions.isEmpty then report.status else .undetermined)
    (fun body when action _ _ item record _ => adopted body record when action item detail)

private def openEvidence := fun (_ _ _ : ObjectId) => FactStatus.established
#guard
  let exercise := exercise81 .amended2018
  let missing := fun _ _ _ _ _ _ => FactStatus.undetermined
  exercise ⟨"cn.office.president"⟩ foreign.receive foreign.envoy person stage decision
    .unidentified openEvidence missing == .established &&
  states.all fun status =>
    let evidence := fun issuer record event act target kind =>
      if (issuer,record,event,act,target,kind) ==
        (standing.committee,decision,stage,dispatch,person,foreign.plenipotentiary)
      then status else .undetermined
    exercise ⟨"cn.office.president"⟩ dispatch representative person stage decision standing.committee
      openEvidence evidence == status &&
    exercise ⟨"cn.office.president"⟩ dispatch treaty person stage decision standing.committee
      openEvidence evidence == .negated &&
    exercise ⟨"cn.office.president"⟩ ratify representative person stage decision standing.committee
      openEvidence evidence == .negated &&
    exercise ⟨"cn.office.president"⟩ dispatch representative person stage decision powerOrgans.npc
      openEvidence evidence == .negated

private def editions : List Edition := [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018]

#guard editions.all fun edition => Id.run do
  let [source] := article81.nativeSourcesAt edition | return false
  let some direct := source.nativeFramesFor? ``foreign.directFrames | return false
  let some dependent := source.nativeFramesFor? ``foreign.decisionFrames | return false
  let modern := edition == .amended2004 || edition == .amended2018
  let targets := fun (frames : List SourcePredicateFrame) =>
    frames.flatMap fun frame => (frame.membersAt? .obj).getD [] |>.map (fun target => (frame.predicate,target))
  return direct.all (fun frame => (frame.argumentAt? .advmod).isNone) &&
    targets direct == [(some foreign.represent,foreign.representedState)] ++
      (if modern then [(some foreign.conduct,foreign.affairs)] else []) ++
      [(some foreign.receive,foreign.envoy)] &&
    targets dependent == [(some foreign.dispatch,representative),(some foreign.recallAgent,representative),
      (some foreign.ratify,treaty),(some foreign.ratify,foreign.agreementKey),
      (some foreign.abrogate,treaty),(some foreign.abrogate,foreign.agreementKey)] &&
    (source.decisionBranches? (scope := some ``foreign.decisionFrames)).any (fun branches =>
      branches.all fun branch => branch.issuers? [.nmod] == some [standing.committee] &&
        branch.basis? == some foreign.decide) &&
    (source.decisionBranches? (scope := some ``foreign.directFrames)).isNone

-- Nationality/foreign posting and full powers are distinct source
-- qualifiers; the relative foreign-conclusion predicate applies to both
-- documents, while importance belongs only to the agreement.
#guard editions.all fun edition => (prepareForeignDecision? edition).any fun prepared =>
  prepared.scopes.length == 6 && prepared.issuers == [standing.committee] &&
  prepared.scopes.all (fun scope => scope.authority.length == 1) &&
  (prepared.scopes.filter (fun scope => scope.scope.action == foreign.dispatch)).all (fun scope =>
    (scope.member.ownerAlong? [.amod]).isNone && scope.member.attachments.countP (·.role == .amod) == 2) &&
  (prepared.scopes.filter (fun scope => scope.scope.action == foreign.ratify)).all (fun scope =>
    scope.member.attachments.any (·.role == .acl))

#guard
  let exercise := exercise81 .amended2018
  let decided := fun _ _ _ _ _ _ => FactStatus.established
  let evidence := fun _ _ qualifier =>
    if qualifier == foreign.concluded then .undetermined else .established
  exercise foreign.president foreign.ratify treaty person stage decision standing.committee evidence decided == .undetermined &&
  exercise foreign.president foreign.ratify foreign.agreementKey person stage decision standing.committee evidence decided == .undetermined &&
  exercise foreign.president foreign.dispatch representative person stage decision standing.committee
    (fun _ _ qualifier => if qualifier == foreign.location then .negated else .established) decided == .negated &&
  exercise foreign.president foreign.receive foreign.envoy person stage decision .unidentified openEvidence
    (fun _ _ _ _ _ _ => .negated) == .established

CNLAW-END-TESTS -/
