import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«068-StandingCommitteeLeadership»

/-!
# 全国人大常委会向全国人大负责并报告工作

两个谓语共用常委会主语和「对全国人民代表大会」介词短语。
是否履行分别按事项和证据判断。
-/

namespace CnLaw.Semantics.Constitution.StandingCommitteeAccountability
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.StandingCommitteeLeadership (leadership)

formalized_article article69
  retained_from .enacted1982
  where
  | S accountability source 69 "1"  -- AI 层级原文：句子｜全国人民代表大会常务委员会对全国人民代表大会负责并报告工作。
    | PROPN "全国人民代表大会常务委员会" .nsubj => use_term standing.npcscTerm as actor =>
        { explanation := "沿用第五十七条的全国人大常委会。" }
    | VERB as duties model dutyKind : NKind := .duty  -- AI 层级原文：动词短语｜对全国人民代表大会负责并报告工作
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对全国人民代表大会
        , { description := "同一受领机关分配至两项义务。", adjunctDistribution := .distributive }
        | ADP "对", { explanation := "引出负责和报告所指向的同一个机关。" }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as recipient =>
            { explanation := "沿用第二条的全国人民代表大会。" }
      | VERB  -- AI 层级原文：动词短语｜负责并报告工作
        | VERB "负责" =>
            model responsibility : ObjectId := ⟨"cn.constitution.art69.responsibility"⟩ =>
              { explanation := "负责义务与报告工作分别履行。" }
        | CCONJ "并", { explanation := "并列两项义务，共用主体和相对机关。" }
        | VERB .conj  -- AI 层级原文：动词短语｜报告工作
          | VERB "报告" =>
              model report : ObjectId := ⟨"cn.constitution.art69.report"⟩ =>
                { explanation := "向同一相对机关报告工作。" }
          | NOUN "工作" .obj => model work := leadership.work => { explanation := "限定报告的内容。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StandingCommitteeAccountability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«069-StandingCommitteeAccountability»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StandingCommitteeAccountability
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article69.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_151.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard (rows.map (·.source.quotation)).eraseDups == reference.map (·.quote)
#guard reference.map (·.kind) == [.duty]
#guard
  let editions := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  editions.all fun edition => Id.run do
    let [source] := article69.nativeSourcesAt edition | return false
    let some [responsibility, report] := source.predicateFrames? | return false
    return [responsibility,report].all (fun frame =>
      (frame.scopedModalities.map (·.value)).eraseDups == [.duty] &&
      (frame.subjectBinding?.bind SourceBinding.reference?) == some standing.committee &&
      (frame.singleBindingAt? .obl).bind SourceBinding.reference? == some powerOrgans.npc) &&
      responsibility.predicate == some accountability.responsibility &&
      report.predicate == some accountability.report &&
      (responsibility.argumentAt? .obj).isNone &&
      report.membersAt? .obj == some [accountability.work] &&
      accountability.work == ⟨"cn.constitution.art68.committeeWork"⟩ &&
      (responsibility.argumentAt? .obl).map (·.source) == (report.argumentAt? .obl).map (·.source)

private def firstMatter : ObjectId := ⟨"first"⟩
private def secondMatter : ObjectId := ⟨"second"⟩
private def states : List FactStatus := [.established, .negated, .undetermined]
private def claim (matter action : ObjectId) (target : Option ObjectId) (state : FactStatus) :
    List (RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText) :=
  match state with
  | .undetermined => []
  | value =>
    let roles : List (ObjectId × ObjectId) :=
      [(⟨"role.actor"⟩,CnLaw.Semantics.OrganizationAuthority.npcscOrgId),(⟨"role.recipient"⟩,CnLaw.Semantics.OrganizationAuthority.npcOrgId),
        (⟨"role.matter"⟩,matter)] ++ target.toList.map (fun object => (⟨"role.object"⟩,object))
    [⟨fun role => roles.lookup role,
      ⟨matter, [], [⟨matter, action, value == .established, ⟨fun d => d == 20201201⟩,
        .recorded accountability.model.reading.source⟩]⟩⟩]

private def perform (claims : List (RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText))
    (recipient matter action : ObjectId) (target : Bool) :
    Option Bool :=
  accountability.duties.query.evaluate ({
    evidence := ⟨20201201, [⟨action,[accountability.model.reading],[]⟩],claims,fun _ _ => true⟩
    sourceRoles := [⟨⟨"role.actor"⟩,[.subject],.identity⟩,
      ⟨⟨"role.recipient"⟩,[.argumentMember .obl (.object recipient) []],.identity⟩] ++
        (if target then [⟨⟨"role.object"⟩,[.argument .obj []],.identity⟩] else [])
    observedRoles := [(⟨"role.matter"⟩,matter)]
    predicate := some action } : PredicateEventCase Nat)

private def status (result : Option Bool) : FactStatus :=
  result.elim .undetermined FactStatus.ofBool

#guard states.all fun responsible => states.all fun reported =>
  let evidence := claim firstMatter accountability.responsibility none responsible ++
    claim firstMatter accountability.report (some accountability.work) reported
  let npc := CnLaw.Semantics.OrganizationAuthority.npcOrgId
  status (perform evidence npc firstMatter accountability.responsibility false) == responsible &&
  status (perform evidence npc firstMatter accountability.report true) == reported &&
  status (perform evidence npc secondMatter accountability.report true) == .undetermined &&
  -- Another institution is not a recipient of this source: no case may select it.
  (perform evidence CnLaw.Semantics.OrganizationAuthority.npcscOrgId firstMatter accountability.report true).isNone
CNLAW-END-TESTS -/
