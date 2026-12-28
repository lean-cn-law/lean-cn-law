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
      ({ conclusion := "分号前是独立职权，分号后须常委会的适用决定。",
         scopeNote := "按当版所列行动、对象及其关系取证。",
         value := assessDecision president directMeasures receive foreignEnvoy })
    | NOUN  -- AI 层级原文：名词短语｜中华人民共和国主席
      | PROPN "中华人民共和国" => use_term stateNature.prcTerm as presidentState =>
          { explanation := "限定中华人民共和国。" }
      | NOUN "主席" =>
          model president := election.electPresident =>
            { explanation := "沿用第七十九条的国家职务。" }
    | VERB as directInTextOrder model directMeasures :=
        (directInTextOrder.filter (fun measure => some measure != stateAffair) ++ stateAffair.toList)
      -- AI 层级原文：动词短语｜代表中华人民共和国，接受外国使节
      | VERB model representation := ((represent, Sum.inl (β := ObjectId) representedState))
        -- AI 层级原文：动词短语｜代表中华人民共和国
        | VERB "代表" =>
            model represent : ObjectId := ⟨"cn.constitution.art81.represent"⟩ =>
              { explanation := "代表国家。" }
        | PROPN "中华人民共和国" => use_term stateNature.prcTerm as representedState =>
            { explanation := "限定中华人民共和国。" }
      | PUNCT "，"
      | VERB .conj retained_from .amended2004 model stateAffair := ((conduct, Sum.inr (α := ObjectId) affairs))
        -- AI 层级原文：动词短语｜进行国事活动
        | VERB "进行" =>
            model conduct : ObjectId := ⟨"cn.constitution.art81.conduct"⟩ =>
              { explanation := "新增的国事活动职权。" }
        | NOUN "国事活动" =>
            model affairs : ObjectId := ⟨"cn.constitution.art81.affairs"⟩ =>
              { explanation := "该活动独立于接受使节。" }
      | PUNCT "，" retained_from .amended2004
      | VERB .conj model receiving := ((receive, Sum.inr (α := ObjectId) envoy))
        -- AI 层级原文：动词短语｜接受外国使节
        | VERB "接受" =>
            model receive : ObjectId := ⟨"cn.constitution.art81.receive"⟩ =>
              { explanation := "接受外国使节是独立职权。" }
        | NOUN  -- AI 层级原文：名词短语｜外国使节
          | NOUN "外国" .compound =>
              model foreignEnvoy : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.foreignCounterparty"⟩⟩ =>
                { explanation := "限定使节为外国使节。" }
          | NOUN "使节" =>
              model envoy : ObjectId := ⟨"cn.constitution.art81.envoy"⟩ =>
                { explanation := "本行为的对象是外国使节。" }
    | PUNCT "；"
    | VERB model assessDecision :=
      -- AI 层级原文：动词短语｜根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定
        (fun (president : (ClauseKey `office)) (direct : List (ObjectId × (ObjectId ⊕ ObjectId)))
            (receive : ObjectId) (foreignEnvoy : (ClauseKey `qualifier)) =>
          let dependent := agents.map (fun act => (act, [plenipotentiary])) ++
            agreements.map (fun act => (act, [(⟨⟨"cn.qualifier.treaty"⟩⟩ : (ClauseKey `qualifier)), important]))
          some (president, direct, dependent, standingDecider,
            fun (holder : (ClauseKey `office)) (act : ObjectId) (objectKind : ObjectId ⊕ ObjectId)
                (instanceId occasion decision : ObjectId) (issuer : CnLaw.Objects.ObjectRef)
                (eligible : ObjectId → ObjectId → (ClauseKey `qualifier) → FactStatus)
                (adopted : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId →
                  (ClauseKey `qualifier) → FactStatus) =>
              (FactStatus.ofBool (holder == president)).and
                (if direct.contains (act, objectKind) then
                  if act == receive then eligible instanceId occasion foreignEnvoy else .established
                else
                  match dependent.find? (fun rule => rule.1 == act), objectKind with
                  | some (_, kinds), .inr key =>
                    match kinds.find? (fun detail =>
                      (detail == plenipotentiary && key == plenipotentiaryKey) ||
                      (detail == (⟨⟨"cn.qualifier.treaty"⟩⟩ : (ClauseKey `qualifier)) && key == treatyKey) ||
                      (detail == important && key == agreementKey)) with
                    | some detail =>
                      FactStatus.all [.ofBool (issuer == standingDecider), eligible instanceId occasion detail,
                        (if detail == plenipotentiary then .established else
                          eligible instanceId occasion concluded),
                        adopted issuer decision occasion act instanceId detail]
                    | none => .negated
                  | _, _ => .negated)))
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜根据全国人民代表大会常务委员会的决定
        | ADP "根据",
            { explanation := "统领分号后两组行为。", value := .term (⟨"cn.constitution.art81.decision"⟩ : ObjectId) }
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会的决定
          | PROPN .adjunction  -- AI 层级原文：专名短语·修饰｜全国人民代表大会常务委员会的
            | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as standingDecider =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
            | PART "的", { explanation := "决定属于常委会。", value := .term standing.committee }
          | NOUN "决定" =>
              model decide : ObjectId := ⟨"cn.constitution.art81.decide"⟩ =>
                { explanation := "须匹配行动、对象和该次决定。" }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜派遣和召回驻外全权代表
        | VERB as agents  -- AI 层级原文：动词短语｜派遣和召回
          | VERB "派遣" =>
              model dispatch : ObjectId := ⟨"cn.constitution.art81.dispatch"⟩ =>
                { explanation := "派遣驻外全权代表。" }
          | CCONJ "和",
            { explanation := "连接派遣和召回，二者共用对象。", value := .term (⟨"cn.constitution.art81.dispatch"⟩ : ObjectId) }
          | VERB "召回" =>
              model recallAgent : ObjectId := ⟨"cn.constitution.art81.recallAgent"⟩ =>
                { explanation := "召回驻外全权代表。" }
        | NOUN  -- AI 层级原文：名词短语｜驻外全权代表
          | ADJ "驻外" .amod =>
              model location : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩⟩ =>
                { explanation := "限定代表驻外。" }
          | ADJ "全权" .amod =>
              model plenipotentiary : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩⟩ =>
                { explanation := "区别驻外全权代表和一般人员。" }
          | NOUN "代表" =>
              model plenipotentiaryKey : ObjectId := ⟨"cn.constitution.art81.plenipotentiaryKey"⟩ =>
                { explanation := "派遣、召回共有的对象。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜批准和废除同外国缔结的条约和重要协定
        | VERB as agreements  -- AI 层级原文：动词短语｜批准和废除
          | VERB "批准" =>
              model ratify : ObjectId := ⟨"cn.constitution.art81.ratify"⟩ =>
                { explanation := "批准外国条约与重要协定。" }
          | CCONJ "和",
            { explanation := "连接批准与废除。", value := .term (⟨"cn.constitution.art81.ratify"⟩ : ObjectId) }
          | VERB "废除" =>
              model abrogate : ObjectId := ⟨"cn.constitution.art81.abrogate"⟩ =>
                { explanation := "废除外国条约与重要协定。" }
        | NOUN  -- AI 层级原文：名词短语｜同外国缔结的条约和重要协定
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜同外国缔结的
            | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜同外国
              | ADP "同",
                  { explanation := "引出缔结关系的外方。", value := .term (⟨⟨"cn.qualifier.concludedWithForeignState"⟩⟩ : (ClauseKey `qualifier)) }
              | NOUN "外国" =>
                  model otherState : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.foreignCounterparty"⟩⟩ =>
                    { explanation := "对方须为外国。" }
            | VERB "缔结" =>
                model concluded : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.concludedWithForeignState"⟩⟩ =>
                  { explanation := "限于与外国缔结的对象。" }
            | PART "的",
                { explanation := "同时限定条约与重要协定。", value := .term (⟨⟨"cn.qualifier.concludedWithForeignState"⟩⟩ : (ClauseKey `qualifier)) }
          | NOUN  -- AI 层级原文：名词短语｜条约和重要协定
            | NOUN "条约" =>
                model treatyKey : ObjectId := ⟨"cn.constitution.art81.treaty"⟩ =>
                  { explanation := "与外国缔结的条约。" }
            | CCONJ "和",
                { explanation := "连接条约和重要协定。", value := .term (⟨⟨"cn.qualifier.importantAgreement"⟩⟩ : (ClauseKey `qualifier)) }
            | NOUN .conj  -- AI 层级原文：名词短语｜重要协定
              | ADJ "重要" .amod =>
                  model important : (ClauseKey `qualifier) := ⟨⟨"cn.qualifier.importantAgreement"⟩⟩ =>
                    { explanation := "重要性只限定协定。" }
              | NOUN "协定" =>
                  model agreementKey : ObjectId := ⟨"cn.constitution.art81.agreement"⟩ =>
                    { explanation := "受重要性限定的协定。" }
      , { description := "常委会的决定限及分号后两组活动。"
          formalization := fun node => model basis : ObjectId := decide => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialForeignPowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«081-PresidentialForeignPowers»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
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
private def openEvidence := fun (_ _ : ObjectId) (_ : (ClauseKey `qualifier)) => FactStatus.established
#guard (foreign.modelAt .amended2018).any fun model =>
  let (_, _, _, _, exercise) := model.expected
  let missing := fun _ _ _ _ _ _ => FactStatus.undetermined
  exercise ⟨⟨"cn.office.president"⟩⟩ ⟨"cn.constitution.art81.receive"⟩ (.inr ⟨"cn.constitution.art81.envoy"⟩)
    person stage decision .unidentified openEvidence missing == .established &&
  states.all fun status =>
    let evidence := fun issuer record event act target kind =>
      if (issuer,record,event,act,target,kind) ==
        (standing.committee,decision,stage,dispatch,person,⟨⟨"cn.qualifier.plenipotentiaryRepresentativeAbroad"⟩⟩)
      then status else .undetermined
    exercise ⟨⟨"cn.office.president"⟩⟩ dispatch (.inr representative) person stage decision standing.committee
      openEvidence evidence == status &&
    exercise ⟨⟨"cn.office.president"⟩⟩ dispatch (.inr treaty) person stage decision standing.committee
      openEvidence evidence == .negated &&
    exercise ⟨⟨"cn.office.president"⟩⟩ ratify (.inr representative) person stage decision standing.committee
      openEvidence evidence == .negated &&
    exercise ⟨⟨"cn.office.president"⟩⟩ dispatch (.inr representative) person stage decision powerOrgans.npc
      openEvidence evidence == .negated
#guard ([.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018] :
    List Edition).all fun edition =>
  (foreign.modelAt edition).any fun model =>
    let (_,direct,_,_,_) := model.expected
    direct == [(⟨"cn.constitution.art81.represent"⟩, .inl ⟨"cn-prc"⟩),
      (⟨"cn.constitution.art81.receive"⟩, .inr ⟨"cn.constitution.art81.envoy"⟩)] ++
      (if edition == .amended2004 || edition == .amended2018 then
        [(⟨"cn.constitution.art81.conduct"⟩, .inr ⟨"cn.constitution.art81.affairs"⟩)] else [])

CNLAW-END-TESTS -/
