import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

/-!
# 主席、副主席继续行权的终点

按所查职位核对下一届大会选出及同一继任者已就职两个事实。仅有选举事实不使该继任事件成立。
-/

namespace CnLaw.Semantics.Constitution.PresidentialContinuance
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)

formalized_article article83
  retained_from .enacted1982
  where
  | S continuance source 83 "1"
    -- AI 层级原文：句子｜中华人民共和国主席、副主席行使职权到下届全国人民代表大会选出的主席、副主席就职为止。
    | NOUN .nsubj
      | PROPN .adjunction .nmod
        , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
        | PROPN "中华人民共和国" => use_term stateNature.prcTerm as incumbentsState =>
            { explanation := "限定中华人民共和国。" }
      | NOUN
        | NOUN "主席" => model incumbentsPresident := election.electPresident =>
            { explanation := "沿用第七十九条的国家职务。" }
        | PUNCT "、"
        | NOUN "副主席" .conj => model incumbentsVice := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。" }
    | VERB as continuanceFrame
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm as exercise =>
            { explanation := "表示继续行使本职权能。" }
      | NOUN "职权" .obj =>
          model powers : ObjectId := ⟨"cn.constitution.art83.powers"⟩ =>
            { explanation := "指当前职务的权能。" }
      | S .advcl model endpoint : PredicativeNominalContent := .untilEvent
        | ADP "到" .mark, { explanation := "引入实际终点。" }
        | NOUN .nsubj
          | VERB .adjunction .acl
            , { description := "选出关系分别限定实际就职的两个职位。", adjunctDistribution := .distributive }
            | VERB
              | NOUN .nsubj
                | DET "下届" .det => model nextTerm : ObjectId := ⟨"cn.constitution.art83.nextTerm"⟩ =>
                    { explanation := "须为下届全国人大。" }
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as elector =>
                    { explanation := "沿用第二条的全国人民代表大会。" }
              | VERB "选出" => model elected := election.electAction =>
                  { explanation := "选出实际就职的同一位继任者。" }
            | PART "的" .mark
          | NOUN
            | NOUN "主席" => model successorsPresident := election.electPresident =>
                { explanation := "沿用第七十九条的国家职务。" }
            | PUNCT "、"
            | NOUN "副主席" .conj => model successorsVice := election.electVicePresident =>
                { explanation := "沿用第七十九条的国家职务。" }
        | VERB "就职" => model inaugurate : ObjectId := ⟨"cn.constitution.art83.inaugurate"⟩ =>
            { explanation := "实际就职为该职务此前继续行权的终点。" }
        | ADP "为止" .mark, { explanation := "以该次实际就职为终点。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialContinuance

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«083-PresidentialContinuance»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.PresidentialContinuance
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article83.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_171.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def session : ObjectId := ⟨"transition"⟩
private def oldHolder : ObjectId := ⟨"outgoing"⟩
private def chosen : ObjectId := ⟨"chosen"⟩
private def other : ObjectId := ⟨"other"⟩
private def continuity83 (edition : Edition) (office outgoing transition : ObjectId)
    (asOf : Int) (holding : ObjectId → ObjectId → Int → FactStatus)
    (candidates : List ObjectId) (complete : FactStatus)
    (chosen : ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (entered : ObjectId → ObjectId → ObjectId → Int → ObjectId → FactStatus) : FactStatus := Id.run do
  let [source] := article83.nativeSourcesAt edition | return .undetermined
  let some [frame] := source.predicateFrames? | return .undetermined
  let some offices := frame.membersAt? .nsubj | return .undetermined
  if !offices.contains office then return .negated
  let some [premise] := source.tree.temporalNominalPremises? frame | return .undetermined
  unless premise.source.value == .untilEvent do return .undetermined
  let [arrival] := premise.contents | return .undetermined
  let some action := arrival.predicate | return .undetermined
  let some subjects := arrival.argumentAt? .nsubj | return .undetermined
  let members := subjects.nominalStructure.filter (fun m => m.headBinding.any (·.value == some office))
  let [member] := members | return if members.isEmpty then .negated else .undetermined
  let some head := member.headBinding | return .undetermined
  let [edge] := member.attachments.filter (·.role == .acl) | return .undetermined
  let some selected := source.tree.nominalPredicateGroup? head edge.role edge.attachment | return .undetermined
  let [elected] := selected.predicates | return .undetermined
  let some electionAct := elected.predicate | return .undetermined
  let some elector := elected.argumentAt? .nsubj | return .undetermined
  let [actual] := elector.nominalStructure | return .undetermined
  let some body := actual.headBinding.bind SourceBinding.reference? | return .undetermined
  let some next := (actual.ownerAlong? [.det]).bind (·.value) | return .undetermined
  let ended := CnLaw.LegalModel.ScopeQuantifier.existential.observe candidates (complete == .established)
    (fun candidate => chosen body next transition candidate office electionAct)
    (fun candidate => entered transition candidate office asOf action)
  return (holding outgoing office asOf).and ended.not

#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (article83.nativeSourcesAt edition).any fun source =>
    (source.predicateFrames?).any fun frames =>
      match frames with
      | [frame] => frame.membersAt? .nsubj == some [continuance.incumbentsPresident,continuance.incumbentsVice] &&
          (source.tree.temporalNominalPremises? frame).any fun premises =>
            match premises with
            | [premise] => premise.source.value == .untilEvent &&
              premise.contents.any (fun arrival => arrival.predicate == some continuance.inaugurate &&
                arrival.membersAt? .nsubj == some [continuance.successorsPresident,continuance.successorsVice] &&
                (arrival.argumentAt? .nsubj).any fun argument =>
                  argument.nominalStructure.all fun member =>
                    member.attachments.any (·.role == .acl))
            | _ => false
      | _ => false

#guard states.all fun result =>
  let holding := fun _ _ _ => .established
  let elected := fun body term event person office action => FactStatus.ofBool
    ((body,term,event,person,office,action) ==
      (powerOrgans.npc,⟨"cn.constitution.art83.nextTerm"⟩,session,chosen,⟨"cn.office.vicePresident"⟩,⟨"cn.action.elect"⟩))
  let entered := fun event person office day _ =>
    if (event,person,office,day) == (session,chosen,⟨"cn.office.vicePresident"⟩,1) then result
    else if person == other then .established else .negated
  let evaluate := fun day candidates complete =>
    continuity83 .amended2018 ⟨"cn.office.vicePresident"⟩ oldHolder session day holding candidates complete elected entered
  evaluate 1 [chosen,other] .established == result.not &&
  evaluate 0 [chosen,other] .established == .established &&
  evaluate 1 [other] .undetermined == .undetermined &&
  continuity83 .amended2018 ⟨"cn.office.premier"⟩ oldHolder session 1 holding [chosen] .established elected entered == .negated &&
  continuity83 .amended2018 ⟨"cn.office.vicePresident"⟩ oldHolder ⟨"wrong.transition"⟩ 1 holding [chosen] .undetermined elected entered == .undetermined

CNLAW-END-TESTS -/
