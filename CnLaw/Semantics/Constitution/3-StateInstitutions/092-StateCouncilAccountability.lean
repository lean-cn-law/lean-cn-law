import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«070-SpecialCommittees»

/-!
# 国务院负责与报告工作

分号前指全国人大。分号后只有全国人大闭会期间适用，接收机关为全国人大常委会。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilAccountability
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)

formalized_article article92
  retained_from .enacted1982
  where
  | S accountability source 92 "1"
    -- AI 层级原文：句子｜国务院对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作。
    | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
    | VERB
      -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作；在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作
      | VERB model regularDuty : NKind := .duty  -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会
          , { description := "负责与报告共用这一实际受领机关。", adjunctDistribution := .distributive }
          | ADP "对", { explanation := "负责与报告均面向这个机关。" }
          | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as recipient =>
              { explanation := "沿用第二条的全国人民代表大会。" }
        | VERB  -- AI 层级原文：动词短语｜负责并报告工作
          | VERB "负责" =>
              model responsibility := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
                { explanation := "负责与实际报告是不同义务。" }
          | CCONJ "并", { explanation := "负责与报告两者并列。" }
          | VERB .conj  -- AI 层级原文：动词短语｜报告工作
            | VERB "报告" =>
                model report := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report =>
                  { explanation := "报告指定机关。" }
            | NOUN "工作" .obj =>
                model work : ObjectId := ⟨"cn.constitution.art92.work"⟩ =>
                  { explanation := "报告国务院的工作。" }

      | PUNCT "；"
      | VERB .conj model recessDuty : NKind := .duty  -- AI 层级原文：动词短语｜在全国人民代表大会闭会期间，对全国人民代表大会常务委员会负责并报告工作
        | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
          , { description := "该时间条件只共同限定闭会分句内的两项义务。", adjunctDistribution := .distributive }
          | ADP "在", { explanation := "仅本分句有时间条件。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会闭会期间
            | VERB .adjunction .acl
              | PROPN "全国人民代表大会" .nsubj => use_term powerOrgans.npcTerm as recessOf =>
                  { explanation := "沿用第二条的全国人民代表大会。" }
              | VERB "闭会" =>
                  model recess : ObjectId := ⟨"cn.constitution.art92.recess"⟩ =>
                    { explanation := "形成本分句的全国人大闭会条件。" }
            | NOUN "期间" =>
                model timing : PredicativeNominalContent := .duringEvent =>
                  { explanation := "当次事项处在该机关闭会期间。" }
        | PUNCT "，"
        | VERB  -- AI 层级原文：动词短语｜对全国人民代表大会常务委员会负责并报告工作
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会常务委员会
            , { description := "负责与报告共用这一实际受领机关。", adjunctDistribution := .distributive }
            | ADP "对", { explanation := "负责与报告均面向这个机关。" }
            | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as recipient2 =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
          | VERB  -- AI 层级原文：动词短语｜负责并报告工作
            | VERB "负责" =>
                model responsibility2 := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.responsibility =>
                  { explanation := "负责与实际报告是不同义务。" }
            | CCONJ "并", { explanation := "负责与报告两者并列。" }
            | VERB .conj  -- AI 层级原文：动词短语｜报告工作
              | VERB "报告" =>
                  model report2 := CnLaw.Semantics.Constitution.StandingCommitteeAccountability.accountability.report =>
                    { explanation := "报告指定机关。" }
              | NOUN "工作" .obj => model work2 := accountability.work => { explanation := "报告国务院的工作。" }


    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«092-StateCouncilAccountability»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilAccountability
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article92.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_196.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def council : ObjectId := ⟨"cn-state-council"⟩
private def first : ObjectId := ⟨"session-one"⟩
private def other : ObjectId := ⟨"session-two"⟩
private def actualSource? (edition : CnLaw.Semantics.Constitution.Edition) : Option NativeSentenceSource := do
  let [source] := article92.nativeSourcesAt edition | none
  return source

private def selectDuty? (source : NativeSentenceSource) (actor : ObjectId)
    (recipient : ObjectRef) (action : ObjectId) : Option SourcePredicateFrame := do
  let frames ← source.predicateFrames?
  let [frame] := frames.filter (fun frame =>
    (frame.scopedModalities.map (·.value)).eraseDups == [.duty] &&
      frame.subjectBinding?.bind SourceBinding.reference? == some (.object actor) &&
      (frame.singleBindingAt? .obl).bind SourceBinding.reference? == some recipient &&
      frame.predicate == some action) | none
  return frame

private def dutyAt (actor : ObjectId) (recipient : ObjectRef) (event action : ObjectId)
    (isInRecess : ObjectRef → ObjectId → FactStatus) : FactStatus :=
  Id.run do
    let some source := actualSource? .amended2018 | return .undetermined
    let some frame := selectDuty? source actor recipient action | return .negated
    let some premises := source.tree.temporalNominalPremises? frame | return .undetermined
    match premises with
    | [] => return .established
    | [premise] =>
      let [content] := premise.contents | return .undetermined
      let some organ := content.subjectBinding?.bind SourceBinding.reference? | return .undetermined
      unless content.predicate == some accountability.recess do return .undetermined
      return isInRecess organ event
    | _ => return .undetermined

private def performanceAt (actor : ObjectId) (recipient : ObjectRef) (event action : ObjectId)
    (isInRecess : ObjectRef → ObjectId → FactStatus)
    (observed : ObjectId → ObjectRef → ObjectId → ObjectId → Option ObjectId → FactStatus) : FactStatus :=
  Id.run do
    let some source := actualSource? .amended2018 | return .undetermined
    let some frame := selectDuty? source actor recipient action | return .negated
    let target := (frame.singleBindingAt? .obj).bind (·.value)
    return (dutyAt actor recipient event action isInRecess).and
      (observed actor recipient event action target)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition => Id.run do
  let some source := actualSource? edition | return false
  let some frames := source.predicateFrames? | return false
  let some regularResponsibility := selectDuty? source council powerOrgans.npc accountability.responsibility | return false
  let some regularReport := selectDuty? source council powerOrgans.npc accountability.report | return false
  let some recessResponsibility := selectDuty? source council standing.committee accountability.responsibility2 | return false
  let some recessReport := selectDuty? source council standing.committee accountability.report2 | return false
  return frames.length == 4 &&
    [regularResponsibility,recessResponsibility].all (fun frame => (frame.argumentAt? .obj).isNone) &&
    [regularReport,recessReport].all (fun frame => frame.membersAt? .obj == some [accountability.work]) &&
    [regularResponsibility,regularReport].all (fun frame =>
      (source.tree.temporalNominalPremises? frame).any List.isEmpty) &&
    [recessResponsibility,recessReport].all (fun frame =>
      (source.tree.temporalNominalPremises? frame).any fun premises =>
        match premises with
        | [premise] => match premise.contents with
          | [content] => content.predicate == some accountability.recess &&
            content.subjectBinding?.bind SourceBinding.reference? == some powerOrgans.npc
          | _ => false
        | _ => false)
#guard states.all fun state =>
  let recess := fun organ event =>
    if (organ,event) == (powerOrgans.npc,first) then state
    else if (organ,event) == (standing.committee,first) then .established else .undetermined
  [accountability.responsibility,accountability.report].all fun act =>
    dutyAt council powerOrgans.npc first act recess == .established &&
    dutyAt council standing.committee first act recess == state &&
    dutyAt council standing.committee other act recess == .undetermined &&
    dutyAt ⟨"another-organ"⟩ standing.committee first act recess == .negated

#guard states.all fun state =>
  let recess := fun organ event => FactStatus.ofBool ((organ,event) == (powerOrgans.npc,first))
  let observed := fun actor recipient event action scope =>
    if (actor,recipient,event,action,scope) ==
      (council,standing.committee,first,accountability.report2,some accountability.work2)
    then state else .undetermined
  performanceAt council standing.committee first accountability.report2 recess observed == state &&
  performanceAt council standing.committee first accountability.responsibility2 recess observed ==
    .undetermined &&
  performanceAt council powerOrgans.npc first accountability.report recess observed == .undetermined

-- 同一事项、同一接收机关，只改变证据中的宾语。
#guard [powerOrgans.npc, standing.committee].all fun target =>
  let query := fun action =>
    performanceAt council target first action (fun _ _ => .established)
      (fun _ _ _ _ object => if object == some accountability.work then .established
        else if object == none then .negated else .undetermined)
  query accountability.responsibility == .negated && query accountability.report == .established

CNLAW-END-TESTS -/
