import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 主席、副主席继续行权的终点

按所查职位核对下一届大会选出及同一继任者已就职两个事实。仅有选举事实不使该继任事件成立。
-/

namespace CnLaw.Semantics.Constitution.PresidentialContinuance
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article83
  retained_from .enacted1982
  where
  | S continuance source 83 "1"
    | NOUN .nsubj
      | PROPN .adjunction .nmod
        , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
        | PROPN "中华人民共和国" => use_term stateNature.prcTerm as incumbentsState
      | NOUN
        | NOUN "主席" => model incumbentsPresident := election.electPresident
        | PUNCT "、"
        | NOUN "副主席" .conj => model incumbentsVice := election.electVicePresident
    | VERB as continuanceFrame
      | VERB "行使" =>
          use_term CnLaw.Semantics.Constitution.StateInstitution.powers.exerciseAuthorityTerm as exercise =>
            { explanation := "表示继续行使本职权能。" }
      | NOUN "职权" .obj =>
          model powers : ObjectId := ⟨"cn.constitution.art83.powers"⟩ =>
            { explanation := "指当前职务的权能。" }
      | S .adjunction .advcl model endpoint : PredicativeNominalContent := .untilEvent
        | ADP "到" .mark, { explanation := "引入实际终点。" }
        | NOUN .nsubj
          | VERB .adjunction .acl
            , { description := "选出关系分别限定实际就职的两个职位。", adjunctDistribution := .distributive }
            | VERB
              | NOUN .nsubj
                | DET "下届" .det => model nextTerm : ObjectId := ⟨"cn.constitution.art83.nextTerm"⟩ =>
                    { explanation := "须为下届全国人大。" }
                | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as elector
              | VERB "选出" => model elected := election.electAction =>
                  { explanation := "选出实际就职的同一位继任者。" }
            | PART "的" .mark
          | NOUN
            | NOUN "主席" => model successorsPresident := election.electPresident
            | PUNCT "、"
            | NOUN "副主席" .conj => model successorsVice := election.electVicePresident
        | VERB "就职" => model inaugurate : ObjectId := ⟨"cn.constitution.art83.inaugurate"⟩ =>
            { explanation := "实际就职为该职务此前继续行权的终点。" }
        | ADP "为止" .mark, { explanation := "以该次实际就职为终点。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialContinuance

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«083-PresidentialContinuance»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace DelegationTest83
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence PresidentialContinuance
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  RuleOfLaw.article5,
  CongressStatus.article57,
  StateInstitution.article62,
  PresidentialElection.article79,
  PresidentialContinuance.article83]
private def registry := (HistoricalCorpus.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article83] article83).getD []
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

private def transfer (e : Edition) :
    Option (List ObjectId × ObjectRef × ObjectId × ObjectId × ObjectId) := do
  let s ← ((← registry).atEdition (article83.key `continuance) e).toOption
  let subject ← (← loc s `continuance).role .nsubj
  let offices ← (pieces subject).mapM idAt
  let frame ← loc s `continuance.continuanceFrame
  let exercise ← loc s `continuance.exercise
  let content ← (exercise.predicateContentFor none).toOption
  let [boundary] ← content.eventBoundaries.toOption | none
  let [successorEvent] := boundary.predicates | none
  let endpoint := boundary.scope
  let next ← successorEvent.subject
  let relative ← next.role .acl
  let chosen ← loc s `continuance.elected
  let electorate ← (← chosen.parent?).role .nsubj
  let inauguration ← loc s `continuance.inaugurate
  guard (endpoint.id == (← loc s `continuance.endpoint).id &&
    boundary.marker.id == endpoint.id && boundary.reference.id == endpoint.id &&
    boundary.content == .untilEvent && boundary.delimiters.length == 2 &&
    successorEvent.predicate.id == inauguration.id && successorEvent.object.isNone &&
    (← inauguration.parent?).id == endpoint.id &&
    relative.node.row.grammar.distribution == .distributive && relative.node.row.grammar.adjunction && relative.node.start <= electorate.node.start &&
    chosen.id < relative.id && offices.eraseDups == offices &&
    (← (pieces next).mapM idAt) == offices &&
    idAt (← frame.role .obj) == some ⟨"cn.constitution.art83.powers"⟩)
  return (offices, ← refAt electorate, ← idAt (← electorate.role .det), ← idAt chosen, ← idAt inauguration)

private def continuity83 (edition : Edition) (office outgoing transition : ObjectId)
    (asOf : Int) (holding : ObjectId → ObjectId → Int → FactStatus)
    (candidates : List ObjectId) (complete : FactStatus)
    (chosen : ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (entered : ObjectId → ObjectId → ObjectId → Int → ObjectId → FactStatus) : FactStatus := Id.run do
  let some (offices,body,next,electionAct,action) := transfer edition | return .undetermined
  if !offices.contains office then return .negated
  let ended := CnLaw.LegalModel.ScopeQuantifier.existential.observe candidates (complete == .established)
    (fun candidate => chosen body next transition candidate office electionAct)
    (fun candidate => entered transition candidate office asOf action)
  return (holding outgoing office asOf).and ended.not

#guard HistoricalCorpus.supportedEditions.all fun edition =>
  transfer edition == some ([⟨"cn.office.president"⟩,⟨"cn.office.vicePresident"⟩],npc,
    ⟨"cn.constitution.art83.nextTerm"⟩,⟨"cn.action.elect"⟩,⟨"cn.constitution.art83.inaugurate"⟩)

#guard states.all fun result =>
  let holding := fun _ _ _ => .established
  let elected := fun body term event person office action => FactStatus.ofBool
    ((body,term,event,person,office,action) ==
      (npc,⟨"cn.constitution.art83.nextTerm"⟩,session,chosen,⟨"cn.office.vicePresident"⟩,⟨"cn.action.elect"⟩))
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

-- Missing actual attachment cannot supply an until-event boundary.
#guard (do
  let db ← registry
  let selected ← (db.atEdition (article83.key `continuance) .amended2018).toOption
  let endpoint ← loc selected `continuance.endpoint
  changedLabel endpoint (fun label => {label with adjunction := false})
    (fun altered => do
      let exercise ← loc altered `continuance.exercise
      let frame ← (exercise.predicateContentFor none).toOption
      let [boundary] ← frame.eventBoundaries.toOption | none
      return boundary.content == .untilEvent)) == some true

end DelegationTest83
CNLAW-END-TESTS -/
