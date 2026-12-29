import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大和常委会的组织、工作程序由法律规定

两机关共用组织和工作程序两类法律保留。核对法律依据是否确实规定所查询的机关与事项。
-/

namespace CnLaw.Semantics.Constitution.CongressLegislativeReservation
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article78
  retained_from .enacted1982
  where
  | S reservation source 78 "1"
    -- AI 层级原文：句子｜全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序由法律规定。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜全国人民代表大会和全国人民代表大会常务委员会的
        , { description := "两机关的共同所属分别作用于组织与工作程序。", adjunctDistribution := .distributive }
        | NOUN as bodies  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
          | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | CCONJ "和", { explanation := "两个并列机关共用法律保留。" }
          | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as standingCommittee =>
              { explanation := "沿用第五十七条的全国人大常委会。" }
        | PART "的" .case, { explanation := "确定组织和工作程序所归属的机关。" }
      | NOUN as subjects  -- AI 层级原文：名词短语｜组织和工作程序
        | NOUN "组织" =>
            model organization : ObjectId := ⟨"cn.constitution.art78.organization"⟩ =>
              { explanation := "机关的组织由法律规定。" }
        | CCONJ "和", { explanation := "组织和工作程序两类事项。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜工作程序
          | NOUN "工作" .compound, { explanation := "限定为机关工作程序。" }
          | NOUN "程序" =>
              model procedure : ObjectId := ⟨"cn.constitution.art78.procedure"⟩ =>
                { explanation := "机关工作程序由法律规定。" }
    | VERB  -- AI 层级原文：动词短语｜由法律规定
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由法律
        | ADP "由", { explanation := "指明作出规定的规范形式。" }
        | NOUN "法律" .obl =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "沿用第五条的法律类别。" }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art78.prescribe"⟩ =>
            { explanation := "组织和工作程序的法律保留。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressLegislativeReservation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

namespace CheckScope78
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence CongressLegislativeReservation
private def registry78 := (History.registryFor [GeneralPrinciple.article2,RuleOfLaw.article5,CongressStatus.article57,CongressLegislativeReservation.article78]).toOption
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article78] article78).getD []
private def reference := CnLawNational.N.Constitution.S001.i_163.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def legalSource : ObjectId := ⟨"legal-source"⟩

private structure Reservation where
  owners : List ObjectRef
  matters : List ObjectId
  statute : ObjectId
  action : ObjectId

private def actualReservation (r : Reservation) (body : ObjectRef) (matter : ObjectId) :
    Option (ObjectId × ObjectId) := do
  guard (r.owners.contains body && r.matters.contains matter)
  return (r.statute,r.action)

private def selected? (e : Edition) : Option Reservation := do
  let db ← registry78
  let s ← (db.atEdition (article78.key `reservation) e).toOption
  let action ← loc s `reservation.prescribe
  let subject ← action.conditionSubject.toOption
  let group ← subject.projectedGroup
  let [shared] := group.modifiers | none
  for item in group.members do
    guard (((← group.modifiersFor item).map (·.id)) == [shared.id])
  let owners ← (← shared.projectedGroup).members.mapM refAt
  let matters ← group.members.mapM idAt
  guard (owners.length == 2 && matters.length == 2)
  let (_,law) ← (← (← action.parent?).role .obl).adposition .obl
  return ⟨owners,matters,← idAt law,← idAt action⟩

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
  (selected? edition).any fun source =>
    [(ObjectRef.object ⟨"cn-npc"⟩), (ObjectRef.object ⟨"cn-npcsc"⟩)].all fun body =>
      [(⟨"cn.constitution.art78.organization"⟩ : ObjectId),(⟨"cn.constitution.art78.procedure"⟩ : ObjectId)].all fun matter =>
        actualReservation source body matter == some ((⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId),(⟨"cn.constitution.art78.prescribe"⟩ : ObjectId))

#guard (selected? .amended2018).any fun source =>
  actualReservation source (.object ⟨"unlisted"⟩) (⟨"cn.constitution.art78.organization"⟩ : ObjectId) == none &&
  actualReservation source (ObjectRef.object ⟨"cn-npc"⟩) ⟨"unlisted"⟩ == none &&
  [(ObjectRef.object ⟨"cn-npc"⟩), (ObjectRef.object ⟨"cn-npcsc"⟩)].all fun body =>
    [(⟨"cn.constitution.art78.organization"⟩ : ObjectId),(⟨"cn.constitution.art78.procedure"⟩ : ObjectId)].all fun subject =>
      states.all fun result =>
        let sourceIs := fun ref kind => FactStatus.ofBool (ref == legalSource && kind == (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId))
        let governs := fun ref actor matter action =>
          if (ref,actor,matter,action) == (legalSource,body,subject,(⟨"cn.constitution.art78.prescribe"⟩ : ObjectId))
          then result else .undetermined
        let other := if subject == (⟨"cn.constitution.art78.organization"⟩ : ObjectId) then (⟨"cn.constitution.art78.procedure"⟩ : ObjectId) else (⟨"cn.constitution.art78.organization"⟩ : ObjectId)
        let assess := fun matter provision =>
          match actualReservation source body matter with
          | some (kind,action) => FactStatus.all [sourceIs provision kind, governs provision body matter action]
          | none => .negated
        assess subject legalSource == result &&
        assess other legalSource == .undetermined &&
        assess subject ⟨"lower-level-source"⟩ == .negated
end CheckScope78
CNLAW-END-TESTS -/
