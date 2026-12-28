import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»

/-!
# 国家副主席协助工作与受委托代行

协助工作与代理执行部分职权分别取证。具体代行须有来自主席并及于该职权的委托。
-/

namespace CnLaw.Semantics.Constitution.VicePresidentialDuties
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)

formalized_article article82
  retained_from .enacted1982
  where
  | S assistance source 82 "1"  -- AI 层级原文：句子｜中华人民共和国副主席协助主席工作。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国副主席
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as viceState =>
          { explanation := "限定中华人民共和国。" }
      | NOUN "副主席" =>
          model vice := election.electVicePresident.id =>
            { explanation := "沿用第七十九条的国家职务。" }
    | VERB model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜协助主席工作
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art82.assist"⟩ =>
            { explanation := "副主席具有协助主席工作的职责。" }
      | S .ccomp  -- AI 层级原文：动词短语｜主席工作
        | NOUN "主席" .nsubj =>
            model principal := election.electPresident.id =>
              { explanation := "沿用第七十九条的国家职务。" }
        | VERB "工作" =>
            model work : ObjectId := ⟨"cn.constitution.art82.work"⟩ =>
              { explanation := "协助指向主席的工作。" }

    | PUNCT "。"
  | S delegation source 82 "2"  -- AI 层级原文：句子｜中华人民共和国副主席受主席的委托，可以代行主席的部分职权。
    | NOUN  -- AI 层级原文：名词短语｜中华人民共和国副主席
      | PROPN "中华人民共和国" => use_term stateNature.prcTerm as viceState =>
          { explanation := "限定中华人民共和国。" }
      | NOUN "副主席" =>
          model vice := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。" }
    | VERB  -- AI 层级原文：动词短语｜受主席的委托，可以代行主席的部分职权
      | VERB  -- AI 层级原文：动词短语｜受主席的委托
        | VERB "受", { explanation := "主体须真实收到主席的授权。", value := .term delegation.entrust }
        | NOUN  -- AI 层级原文：名词短语｜主席的委托
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜主席的
            | NOUN "主席" =>
                model principal := election.electPresident =>
                  { explanation := "沿用第七十九条的国家职务。" }
            | PART "的", { explanation := "限定委托者为主席。", value := .term delegation.principal }
          | NOUN "委托" =>
              model entrust : ObjectId := ⟨"cn.constitution.art82.entrust"⟩ =>
                { explanation := "须有针对本次代行的委托。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜可以代行主席的部分职权
        | AUX "可以" => model permissionKind : NKind := .permission => { explanation := "经委托才有本项代行许可。" }
        | VERB "代行" =>
            model perform : ObjectId := ⟨"cn.constitution.art82.perform"⟩ =>
              { explanation := "代行不同于协助或承继职位。" }
        | NOUN  -- AI 层级原文：名词短语｜主席的部分职权
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜主席的
            | NOUN "主席" =>
                model powerOwner := election.electPresident =>
                  { explanation := "沿用第七十九条的国家职务。" }
            | PART "的", { explanation := "限定为主席的职权。", value := .term delegation.powerOwner }
          | DET "部分" =>
              model partialExtent : ObjectId := ⟨"cn.constitution.art82.partial"⟩ =>
                { explanation := "只允许代行委托覆盖的部分职权。" }
          | NOUN "职权" =>
              model power : ObjectId := ⟨"cn.constitution.art82.power"⟩ =>
                { explanation := "须核具体职权在此次委托范围内。" }
      , { formalization := fun node =>
          model permission :
            (NKind × (ClauseKey `office) × (ClauseKey `office) × ObjectId × ObjectId × ObjectId) :=
            (delegation.permissionKind, delegation.vice, delegation.principal, delegation.entrust,
              delegation.perform, delegation.partialExtent) =>
          model delegationAt :=
            (fun (holder principal : (ClauseKey `office)) (person event r delegatedPower : ObjectId)
                (entrusted : (ClauseKey `office) → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
                (within : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
              let (_, vice, delegator, entrust, _, extent) := delegation.permission
              FactStatus.all [.ofBool (holder == vice && principal == delegator &&
                principal == delegation.powerOwner),
                entrusted principal person event r entrust,
                within r event delegatedPower delegation.power extent]) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.VicePresidentialDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«082-VicePresidentialDuties»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.VicePresidentialDuties
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article82.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_169.rules ++ CnLawNational.N.Constitution.S001.i_170.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .permission]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def sourceFor? (edition : CnLaw.Semantics.Constitution.Edition) (paragraph : String) :
    Option NativeSentenceSource := do
  let [source] := (article82.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == paragraph) | none
  return source

private def assistanceGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectId × ObjectId × ObjectId × ObjectId) := do
  let some source := sourceFor? edition "1" | none
  let some [frame] := source.predicateFrames? | none
  guard ((frame.scopedModalities.map (·.value)).eraseDups == [.duty])
  let vice ← frame.subjectBinding?.bind (·.value)
  let action ← frame.predicate
  let path ← frame.clauseAt? .ccomp
  let content ← source.tree.predicateFrameAt? path
  let principal ← content.subjectBinding?.bind (·.value)
  let work ← content.predicate
  return (vice,principal,action,work)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    assistanceGeometry? edition == some (assistance.vice,assistance.principal,assistance.assist,assistance.work)

private def assistanceAt (holder principal person occasion : ObjectId)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  match assistanceGeometry? .amended2018 with
  | some (vice,chair,assist,work) =>
      (FactStatus.ofBool (holder == vice && principal == chair)).and (observed person occasion assist work)
  | none => .undetermined

private def who : ObjectId := ⟨"vice"⟩
private def caseId : ObjectId := ⟨"case"⟩
private def commission : ObjectId := ⟨"commission"⟩
private def power : ObjectId := ⟨"power"⟩
#guard assistanceAt ⟨"cn.office.vicePresident"⟩ ⟨"cn.office.president"⟩ who caseId (fun _ _ _ _ => .established) == .established
#guard states.all fun received => states.all fun covered =>
  let entrusted := fun issuer person event mandate _ =>
    if (issuer,person,event,mandate) == (⟨⟨"cn.office.president"⟩⟩,who,caseId,commission) then received else .undetermined
  let within := fun mandate event p _ _ =>
    if (mandate,event,p) == (commission,caseId,power) then covered else .undetermined
  delegation.delegationAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.president"⟩⟩ who caseId commission power entrusted within ==
    received.and covered &&
  delegation.delegationAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.vicePresident"⟩⟩ who caseId commission power entrusted within ==
    .negated &&
  delegation.delegationAt ⟨⟨"cn.office.vicePresident"⟩⟩ ⟨⟨"cn.office.president"⟩⟩ who caseId commission ⟨"other"⟩ entrusted within ==
    received.and .undetermined

CNLAW-END-TESTS -/
