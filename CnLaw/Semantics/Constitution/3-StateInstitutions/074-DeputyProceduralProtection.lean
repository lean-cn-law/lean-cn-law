import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大代表的逮捕与刑事审判保障

闭会许可是会议主席团许可路径的特别情形。依法核验会期、代表、措施和本次许可，结果只表示本条保障是否成立。
-/

namespace CnLaw.Semantics.Constitution.DeputyProceduralProtection
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article74
  retained_from .enacted1982
  where
  | S protection source 74 "1"
    -- AI 层级原文：句子｜全国人民代表大会代表，非经全国人民代表大会会议主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。
    | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as deputyBody =>
          { explanation := "沿用第二条的全国人民代表大会。" }
      | NOUN "代表" => use_term composition.deputyTerm as deputy => { explanation := "沿用第五十九条的全国人大代表。" }
    | PUNCT "，"
    | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜非经全国人民代表大会会议主席团许可
      | ADP "非经" =>
          model withoutPermission : SourceOperation := .negation =>
            { explanation := "无适格许可时本条保障成立，许可缺证保持待定。" }
      | VERB  -- AI 层级原文：动词短语｜全国人民代表大会会议主席团许可
        | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会会议主席团
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全国人民代表大会会议
            | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as sittingBody =>
                { explanation := "沿用第二条的全国人民代表大会。" }
            | NOUN "会议" => use_term annual.meetingTerm as meeting => { explanation := "指该次全国人大会议。" }
          | NOUN "主席团" =>
              use_term chairing.presidiumTerm as presidium =>
                { explanation := "沿用第六十一条该次会议选出的主席团类别。" }
        | VERB "许可" =>
            model sittingPermission : ObjectId := ⟨"cn.constitution.art74.sittingPermission"⟩ =>
              { explanation := "必须是该次会议主席团对该代表本项措施的许可。" }
    | PUNCT "，"
    | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在全国人民代表大会闭会期间
      | ADP "在", { explanation := "引出全国人大闭会特别情形。", value := .term protection.recess }
      | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会闭会期间
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜全国人民代表大会闭会
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as recessBody =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | VERB "闭会" =>
              model recess : ObjectId := ⟨"cn.constitution.art74.recess"⟩ =>
                { explanation := "指全国人大闭会。" }
        | NOUN "期间", { explanation := "界定适用常委会许可的闭会期间。", value := .term protection.recess }
    | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜非经全国人民代表大会常务委员会许可
      | ADP "非经" =>
          model withoutRecessPermission := protection.withoutPermission =>
            { explanation := "闭会路径沿用同一许可取反关系。" }
      | VERB  -- AI 层级原文：动词短语｜全国人民代表大会常务委员会许可
        | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as standingCommittee =>
            { explanation := "沿用第五十七条的全国人大常委会。" }
        | VERB "许可" =>
            model recessPermission := protection.sittingPermission =>
              { explanation := "本次措施的许可由常委会作出。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜不受逮捕或者刑事审判
      | ADV "不" =>
          model exemptionKind : NKind := .exemption =>
            { explanation := "规定非经适格许可时的人身措施程序保障。" }
      | VERB "受", { explanation := "谓语所支配的是后列两类措施。", value := .term protection.exemptionKind }
      | VERB as measures  -- AI 层级原文：动词短语｜逮捕或者刑事审判
        | VERB "逮捕" =>
            model arrest : ObjectId := ⟨"cn.constitution.art74.arrest"⟩ =>
              { explanation := "第一种明确列举的措施。" }
        | CCONJ "或者", { explanation := "两项措施分别适用。", value := .term protection.measures }
        | NOUN "刑事审判" .conj =>
            model trial : ObjectId := ⟨"cn.constitution.art74.trial"⟩ =>
              { explanation := "第二种明确列举的措施。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputyProceduralProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«061-CongressSessions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«074-DeputyProceduralProtection»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace DelegationTest74
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence DeputyProceduralProtection
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  CongressSessions.article61,
  DeputyProceduralProtection.article74]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def committee : ObjectRef := .object ⟨"cn-npcsc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article74] article74).getD []
private def reference := CnLawNational.N.Constitution.S001.i_158.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.exemption]
private def states : List FactStatus := [.established, .negated, .undetermined]
private def deputy : ObjectId := ⟨"deputy"⟩
private def period : ObjectId := ⟨"period"⟩
private def event : ObjectId := ⟨"event"⟩
private def another : ObjectId := ⟨"another"⟩
private def chamber : CnLaw.Objects.ObjectRef := .category ⟨"cn.classification.npc-session-body"⟩ ⟨"prc.npc.session_presidium"⟩

private def authoritiesFor (e : Edition) : Option (ObjectRef × ObjectRef) := do
  let s ← ((← registry).atEdition (article74.key `protection) e).toOption
  guard (refAt (← loc s `protection.sittingBody) == some npc &&
    refAt (← loc s `protection.recessBody) == some npc &&
    idAt (← loc s `protection.meeting) == some ⟨"cn.constitution.art61.meeting"⟩)
  return (← refAt (← loc s `protection.presidium), ← refAt (← loc s `protection.standingCommittee))

#guard History.supportedEditions.all fun e => authoritiesFor e == some (chamber,committee)
-- Keep the candidate, time and class fixed while varying only the system or the effective period.
open CnLaw.LegalModel CnLaw.Objects.RelationClaims in
#guard
  let candidate : ObjectId := ⟨"fixture.presidium"⟩
  let basis : PropertyBasis String := .recorded "meeting evidence"
  let life : PropertyPeriod Nat := ⟨fun _ => true⟩
  let query (system : ObjectId) (untilDay : Nat) :=
    (authoritiesFor .amended2018).bind fun pair =>
      pair.1.matchesAt candidate
        [existenceRecord ⟨"fixture.life"⟩ candidate life basis true,
         classificationRecord ⟨"fixture.class"⟩ system candidate ⟨"prc.npc.session_presidium"⟩
           ⟨fun day => day < untilDay⟩ basis true] (fun _ _ => false) 2
  query ⟨"cn.classification.npc-session-body"⟩ 3 == some true &&
    query ⟨"cn.classification.state-organ"⟩ 3 == none &&
    query ⟨"cn.classification.npc-session-body"⟩ 2 == none

private def measuresFor (e : Edition) : Option (List ObjectId) := do
  let s ← ((← registry).atEdition (article74.key `protection) e).toOption
  let [first,link,second] ← (← loc s `protection.measures).children | none
  guard (link.node.row.grammar.category == .lex .CCONJ && second.node.row.grammar.dependency == some .conj)
  return [← idAt first, ← idAt second]

#guard History.supportedEditions.all fun e => measuresFor e ==
  some [⟨"cn.constitution.art74.arrest"⟩,⟨"cn.constitution.art74.trial"⟩]
#guard History.supportedEditions.all fun e => (show Option NKind from do
  let s ← ((← registry).atEdition (article74.key `protection) e).toOption
  (← loc s `protection.exemptionKind).modality) == some .exemption
-- #2154 N1. i_158 preserves the quotation but its condition field has the opposite polarity.
#guard reference.map (·.cond) == [[
  "经全国人民代表大会会议主席团许可（开会期间）", "经全国人民代表大会常务委员会许可（闭会期间）"]]

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article74.key `protection) e).toOption
  let (sitting,recess) ← authoritiesFor e
  let measures ← measuresFor e
  let [arrest,trial] := measures | none
  let body ← refAt (← loc s `protection.deputyBody)
  let role ← idAt (← loc s `protection.deputy)
  let phaseBody ← refAt (← loc s `protection.recessBody)
  let phaseKey ← idAt (← loc s `protection.recess)
  let sitPermit ← idAt (← loc s `protection.sittingPermission)
  let breakPermit ← idAt (← loc s `protection.recessPermission)
  guard ((← loc s `protection.withoutPermission).operation.toOption == some .negation &&
    (← loc s `protection.withoutRecessPermission).operation.toOption == some .negation)
  return states.all fun sittingPermit => states.all fun recessPermit =>
   measures.all fun measure =>
    let holding := fun who body role =>
      FactStatus.ofBool (who == deputy && body == npc && role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId))
    let phase := fun status body when key =>
      if (body, when, key) == (npc, period, ⟨"cn.constitution.art74.recess"⟩)
      then status else .undetermined
    let permit := fun issuer when who actual action permission =>
      if (when, who, actual, action, permission) !=
          (period, deputy, event, measure, ⟨"cn.constitution.art74.sittingPermission"⟩)
      then .undetermined
      else if issuer == chamber then sittingPermit
      else if issuer == committee then recessPermit else .undetermined
    let test (person actual act : ObjectId) (status : FactStatus) :=
      let prohibited := match phase status phaseBody period phaseKey with
        | .established => (permit recess period person actual act breakPermit).not
        | .negated => (permit sitting period person actual act sitPermit).not
        | .undetermined => FactStatus.undetermined
      FactStatus.all [.ofBool (measures.contains act), holding person body role, prohibited]
    let query := test deputy event measure
    let wrongMeasure := if measure == arrest then trial else arrest
    query .negated == sittingPermit.not && query .established == recessPermit.not && query .undetermined == .undetermined &&
      test deputy event wrongMeasure .negated == .undetermined &&
      test deputy another measure .negated == .undetermined &&
      test another event measure .negated == .negated) == some true

end DelegationTest74
CNLAW-END-TESTS -/
