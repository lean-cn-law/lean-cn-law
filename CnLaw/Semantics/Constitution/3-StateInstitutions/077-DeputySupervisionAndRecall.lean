import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»

/-!
# 原选举单位的监督和罢免

监督关系取决于选出该代表的单位。罢免还须依照法律程序，须单独核定本次事件。
-/

namespace CnLaw.Semantics.Constitution.DeputySupervisionAndRecall
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution.CongressComposition
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.DeputyDuties (publicContact)

formalized_article article77
  retained_from .enacted1982
  where
  | S supervision source 77 "1"  -- AI 层级原文：句子｜全国人民代表大会代表受原选举单位的监督。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会代表
      | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as statusCongress =>
          { explanation := "沿用第二条的全国人民代表大会。" }
      | NOUN "代表" =>
          use_term composition.deputyTerm as statusDeputy =>
            { explanation := "沿用第五十九条的全国人大代表。" }
    | VERB model supervisionDuty : NKind := .duty  -- AI 层级原文：动词短语｜受原选举单位的监督
      | VERB "受", { explanation := "确立代表与原选举单位的监督关系。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜原选举单位的监督
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜原选举单位的
          | NOUN "原选举单位" =>
              use_term publicContact.electingUnitTerm as originalUnit =>
                { explanation := "复用代表联系的原选举单位。" }
          | PART "的" .case, { explanation := "监督来自该代表的原选举单位。" }
        | VERB "监督" =>
            model inspect : ObjectId := ⟨"cn.constitution.art77.inspect"⟩ =>
              { explanation := "监督为关系，须核本代表和原单位。" }

    | PUNCT "。"
  | S recallPower source 77 "1"  -- AI 层级原文：句子｜原选举单位有权依照法律规定的程序罢免本单位选出的代表。
    | NOUN "原选举单位" .nsubj => use_term publicContact.electingUnitTerm as elector => { explanation := "同一选举单位关系。" }
    | VERB  -- AI 层级原文：动词短语｜有权依照法律规定的程序罢免本单位选出的代表
      | VERB "有" .compound, { explanation := "引出有条件的法定权限。" }
      | NOUN "权" .aux => model powerKind : NKind := .power => { explanation := "法定罢免职权。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜依照法律规定的程序
        | ADP "依照", { explanation := "引出本次罢免程序的法律依据。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律规定的程序
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜法律规定的
            | NOUN "法律" .nsubj =>
                use_term constitutionalSupremacy.nationalLawTerm as statute =>
                  { explanation := "沿用第五条的法律类别。" }
            | VERB "规定" =>
                model prescribe : ObjectId := ⟨"cn.constitution.art77.prescribe"⟩ =>
                  { explanation := "罢免程序由法律规定。" }
            | PART "的" .case, { explanation := "限定程序的规范来源。" }
          | NOUN "程序" =>
              model procedure : ObjectId := ⟨"cn.constitution.art77.procedure"⟩ =>
                { explanation := "针对本罢免事件核验程序。" }
      | VERB "罢免" =>
          model remove : ObjectId := ⟨"cn.constitution.art77.remove"⟩ =>
            { explanation := "罢免行为独立于监督。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜本单位选出的代表
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜本单位选出的
          | NOUN "本单位" .nsubj => model thisUnit := recallPower.elector => { explanation := "回指提出罢免的原选举单位。" }
          | VERB "选出" =>
              model elect : ObjectId := ⟨"cn.constitution.art77.elect"⟩ =>
                { explanation := "须为该单位选出的代表。" }
          | PART "的" .case, { explanation := "限定罢免所针对的代表。" }
        | NOUN "代表" => use_term composition.deputyTerm as deputy => { explanation := "同一代表身份。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.DeputySupervisionAndRecall

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«077-DeputySupervisionAndRecall»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.DeputySupervisionAndRecall
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article77.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_162.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def sourceFor? (edition : CnLaw.Semantics.Constitution.Edition) (key : Lean.Name) :
    Option NativeSentenceSource := do
  let [source] := (article77.nativeSourcesAt edition).filter (fun source =>
    (source.tree.fieldOccurrence? key).isSome) | none
  return source

private def supervisionGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId) := do
  let some source := sourceFor? edition ``supervision.inspect | none
  let some [frame] := source.predicateFrames? | none
  guard ((frame.scopedModalities.map (·.value)).eraseDups == [.duty])
  let subject ← frame.argumentAt? .nsubj
  let object ← frame.argumentAt? .obj
  let [deputy] := subject.nominalStructure | none
  let [inspection] := object.nominalStructure | none
  let congress ← (deputy.ownerAlong? [.nmod]).bind SourceBinding.reference?
  let role ← deputy.headBinding.bind (·.value)
  let unit ← (inspection.ownerAlong? [.nmod]).bind (·.value)
  let relation ← inspection.headBinding.bind (·.value)
  return (congress,role,unit,relation)

private def recallGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectId × ObjectId × ObjectId × ObjectId × ObjectId) := do
  let some source := sourceFor? edition ``recallPower.remove | none
  let frame ← source.nativeFrameFor? ``recallPower.remove
  guard (frame.modality? == some .power)
  let action ← frame.predicate
  let elector ← frame.subjectBinding?.bind (·.value)
  let [deputy] ← frame.membersAt? .obj | none
  let procedure ← (frame.singleBindingAt? .obl).bind (·.value)
  let relative ← source.tree.qualifyingPredications? frame []
  let [election] := relative.filter (fun item => item.predicate.predicate == some recallPower.elect) | none
  let [prescription] := relative.filter (fun item => item.predicate.predicate == some recallPower.prescribe) | none
  let unit ← election.predicate.subjectBinding?.bind (·.value)
  guard (unit == elector && election.target.value == some deputy)
  let statute ← prescription.predicate.subjectBinding?.bind (·.value)
  guard (prescription.target.value == some procedure)
  return (action,deputy,unit,statute,procedure)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    supervisionGeometry? edition == some (powerOrgans.npc,supervision.statusDeputy,supervision.originalUnit,supervision.inspect) &&
    recallGeometry? edition == some (recallPower.remove,recallPower.deputy,recallPower.thisUnit,recallPower.statute,recallPower.procedure)

private def appliesAt (person mandate : ObjectId) (supervisor : ObjectRef)
    (holding : ObjectId → ObjectId → ObjectRef → ObjectId → FactStatus)
    (returned : ObjectId → ObjectId → ObjectRef → ObjectId → FactStatus) : FactStatus :=
  match supervisionGeometry? .amended2018 with
  | some (congress,deputy,unit,_) => (holding person mandate congress deputy).and
      (returned person mandate supervisor unit)
  | none => .undetermined

private def authorizedAt (person mandate event : ObjectId) (unit : ObjectRef)
    (holding : ObjectId → ObjectId → ObjectRef → ObjectId → FactStatus)
    (returned : ObjectId → ObjectId → ObjectRef → ObjectId → FactStatus)
    (followed : ObjectId → ObjectId → ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus) :
    FactStatus :=
  match supervisionGeometry? .amended2018, recallGeometry? .amended2018 with
  | some (congress,_,_,_), some (_,deputy,elector,statute,procedure) =>
      FactStatus.all [holding person mandate congress deputy,returned person mandate unit elector,
        followed person mandate unit event statute procedure]
  | _, _ => .undetermined

private def member : ObjectId := ⟨"member"⟩
private def seat : ObjectId := ⟨"seat"⟩
private def ballot : ObjectId := ⟨"ballot"⟩
private def unit : CnLaw.Objects.ObjectRef := .object ⟨"electing-unit"⟩
private def otherUnit : CnLaw.Objects.ObjectRef := .object ⟨"other-unit"⟩
#guard states.all fun result =>
  let holding := fun p m body _ => FactStatus.ofBool (p == member && m == seat && body == powerOrgans.npc)
  let returned := fun p m u _ => FactStatus.ofBool ((p,m,u) == (member,seat,unit))
  let followed := fun p m u e _ _ => if (p,m,u,e) == (member,seat,unit,ballot) then result else .undetermined
  appliesAt member seat unit holding returned == .established &&
  appliesAt member seat otherUnit holding returned == .negated &&
  authorizedAt member seat ballot unit holding returned followed == result &&
  authorizedAt member seat ⟨"other-event"⟩ unit holding returned followed == .undetermined &&
  authorizedAt member seat ballot otherUnit holding returned followed == .negated

CNLAW-END-TESTS -/
