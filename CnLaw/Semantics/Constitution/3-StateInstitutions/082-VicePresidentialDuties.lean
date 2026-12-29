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
          model vice := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。" }
    | VERB model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜协助主席工作
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art82.assist"⟩ =>
            { explanation := "副主席具有协助主席工作的职责。" }
      | S .ccomp  -- AI 层级原文：动词短语｜主席工作
        | NOUN "主席" .nsubj =>
            model principal := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
        | VERB "工作" =>
            model work : ObjectId := ⟨"cn.constitution.art82.work"⟩ =>
              { explanation := "协助指向主席的工作。" }

    | PUNCT "。"
  | S delegation source 82 "2"
    -- AI 层级原文：句子｜中华人民共和国副主席受主席的委托，可以代行主席的部分职权。
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as viceState =>
          { explanation := "限定中华人民共和国。" }
      | NOUN "副主席" => model vice := election.electVicePresident =>
          { explanation := "沿用第七十九条的国家职务。" }
    | VERB as delegationFrame
      | VERB .adjunction .advcl
        , { description := "实际接受委托是代行的前提；受委托者为本句副主席。", controlledSubject := true }
        | VERB "受" =>
            model receiveMandate : ObjectId := ⟨"cn.constitution.art82.receiveMandate"⟩ =>
              { explanation := "接受委托与代行行为各自核实。" }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN "主席" => model principal := election.electPresident =>
                { explanation := "沿用第七十九条的国家职务。" }
            | PART "的" .case
          | NOUN "委托" => model entrust : ObjectId := ⟨"cn.constitution.art82.entrust"⟩ =>
              { explanation := "须有针对本次代行的委托。" }
      | PUNCT "，"
      | AUX "可以" .aux => model permissionKind : NKind := .permission =>
          { explanation := "经委托才有本项代行许可。" }
      | VERB "代行" => model perform : ObjectId := ⟨"cn.constitution.art82.perform"⟩ =>
          { explanation := "代行不同于协助或承继职位。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "主席" => model powerOwner := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
          | PART "的" .case
        | DET "部分" .det => model partialExtent : ObjectId := ⟨"cn.constitution.art82.partial"⟩ =>
            { explanation := "仅限此次委托所覆盖的部分，不预设范围。" }
        | NOUN "职权" => model power : ObjectId := ⟨"cn.constitution.art82.power"⟩ =>
            { explanation := "核具体职权是否在此次委托范围内。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.VicePresidentialDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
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

private def delegationAt82 (edition : CnLaw.Semantics.Constitution.Edition)
    (holder principal person event mandate delegatedPower : ObjectId)
    (entrusted : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (within : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := Id.run do
  let some source := sourceFor? edition "2" | return .undetermined
  let some frame := source.nativeFrameFor? ``delegation.perform | return .undetermined
  unless frame.modality? == some .permission do return .undetermined
  let some vice := frame.subjectBinding?.bind (·.value) | return .undetermined
  let some context := frame.argumentAt? .advcl | return .undetermined
  let some [receipt] := source.tree.predicateExtentFrames? context.source false | return .undetermined
  let some receivedSubject := receipt.subjectBinding? | return .undetermined
  unless receivedSubject.value == some vice && receipt.subjectBinding? == frame.subjectBinding? do
    return .undetermined
  let some received := receipt.argumentAt? .obj | return .undetermined
  let [commission] := received.nominalStructure | return .undetermined
  let some issuer := (commission.ownerAlong? [.nmod]).bind (·.value) | return .undetermined
  let some commissionKind := commission.headBinding.bind (·.value) | return .undetermined
  let some content := frame.argumentAt? .obj | return .undetermined
  let [power] := content.nominalStructure | return .undetermined
  let some owner := (power.ownerAlong? [.nmod]).bind (·.value) | return .undetermined
  let some target := power.headBinding.bind (·.value) | return .undetermined
  let some extent := (power.ownerAlong? [.det]).bind (·.value) | return .undetermined
  return FactStatus.all [.ofBool (holder == vice && principal == issuer && principal == owner),
    entrusted issuer person event mandate commissionKind,
    within mandate event delegatedPower target extent]

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    (sourceFor? edition "2").any fun source =>
      (source.nativeFrameFor? ``delegation.perform).any fun frame =>
        frame.modality? == some .permission &&
        frame.subjectBinding?.bind (·.value) == some delegation.vice &&
        (frame.argumentAt? .advcl).any (fun arg =>
          (source.tree.predicateExtentFrames? arg.source false).any fun frames =>
            frames.any fun receipt =>
              receipt.predicate == some delegation.receiveMandate && receipt.subjectBinding? == frame.subjectBinding? &&
              (receipt.argumentAt? .obj).any fun object =>
                object.nominalStructure.any fun member =>
                  member.headBinding.bind (·.value) == some delegation.entrust &&
                  (member.ownerAlong? [.nmod]).bind (·.value) == some delegation.principal)

private def who : ObjectId := ⟨"vice"⟩
private def caseId : ObjectId := ⟨"case"⟩
private def commission : ObjectId := ⟨"commission"⟩
private def power : ObjectId := ⟨"power"⟩
#guard assistanceAt ⟨"cn.office.vicePresident"⟩ ⟨"cn.office.president"⟩ who caseId (fun _ _ _ _ => .established) == .established
#guard states.all fun received => states.all fun covered =>
  let entrusted := fun issuer person event mandate _ =>
    if (issuer,person,event,mandate) == (⟨"cn.office.president"⟩,who,caseId,commission) then received else .undetermined
  let within := fun mandate event p _ _ =>
    if (mandate,event,p) == (commission,caseId,power) then covered else .undetermined
  delegationAt82 .amended2018 ⟨"cn.office.vicePresident"⟩ ⟨"cn.office.president"⟩ who caseId commission power entrusted within ==
    received.and covered &&
  delegationAt82 .amended2018 ⟨"cn.office.vicePresident"⟩ ⟨"cn.office.vicePresident"⟩ who caseId commission power entrusted within ==
    .negated &&
  delegationAt82 .amended2018 ⟨"cn.office.vicePresident"⟩ ⟨"cn.office.president"⟩ who caseId commission ⟨"other"⟩ entrusted within ==
    received.and .undetermined

CNLAW-END-TESTS -/
