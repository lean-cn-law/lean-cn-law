import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

/-!
# 全国人大和常委会的组织、工作程序由法律规定

两机关共用组织和工作程序两类法律保留。核对法律依据是否确实规定所查询的机关与事项。
-/

namespace CnLaw.Semantics.Constitution.CongressLegislativeReservation
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.RuleOfLaw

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
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.CongressLegislativeReservation
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article78.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_163.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def legalSource : ObjectId := ⟨"legal-source"⟩

-- Owners and matters are read from one actual nominal geometry, not
-- from a hand paired or cartesian author list. The owner's source is retained.
private def actualReservation (source : NativeSentenceSource) (body : ObjectRef)
    (matter : ObjectId) : Option (ObjectId × ObjectId) := do
  let some [frame] := source.predicateFrames? | none
  let arg ← frame.argumentAt? .nsubj
  let [selected] := arg.nominalStructure.filter (fun member =>
    member.headBinding.any (fun binding => binding.value == some matter)) | none
  let head ← selected.headBinding
  let owners ← (selected.ownersAtChecked head .nmod).toOption
  guard (owners.any (fun owner => owner.reference? == some body))
  let statute ← (frame.singleBindingAt? .obl).bind (·.value)
  let action ← frame.predicate
  return (statute,action)

private def selected? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option NativeSentenceSource := do
  let [source] := article78.nativeSourcesAt edition | none
  return source

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
  (selected? edition).any fun source =>
    [powerOrgans.npc, standing.committee].all fun body =>
      [reservation.organization,reservation.procedure].all fun matter =>
        actualReservation source body matter == some (reservation.statute,reservation.prescribe)

#guard (selected? .amended2018).any fun source =>
  actualReservation source (.object ⟨"unlisted"⟩) reservation.organization == none &&
  actualReservation source powerOrgans.npc ⟨"unlisted"⟩ == none &&
  [powerOrgans.npc, standing.committee].all fun body =>
    [reservation.organization,reservation.procedure].all fun subject =>
      states.all fun result =>
        let sourceIs := fun ref kind => FactStatus.ofBool (ref == legalSource && kind == reservation.statute)
        let governs := fun ref actor matter action =>
          if (ref,actor,matter,action) == (legalSource,body,subject,reservation.prescribe)
          then result else .undetermined
        let other := if subject == reservation.organization then reservation.procedure else reservation.organization
        let assess := fun matter provision =>
          match actualReservation source body matter with
          | some (kind,action) => FactStatus.all [sourceIs provision kind, governs provision body matter action]
          | none => .negated
        assess subject legalSource == result &&
        assess other legalSource == .undetermined &&
        assess subject ⟨"lower-level-source"⟩ == .negated
CNLAW-END-TESTS -/
