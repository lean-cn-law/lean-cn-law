import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 原选举单位的监督和罢免

监督关系取决于选出该代表的单位。罢免还须依照法律程序，须单独核定本次事件。
-/

namespace CnLaw.Semantics.Constitution.DeputySupervisionAndRecall
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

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
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«076-DeputyDuties»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«077-DeputySupervisionAndRecall»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Qualification

namespace DelegationTest77
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence DeputySupervisionAndRecall
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  DeputyDuties.article76,
  DeputySupervisionAndRecall.article77]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article77] article77).getD []
private def reference := CnLawNational.N.Constitution.S001.i_162.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def supervisionGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId) := do
  let s ← ((← registry).atEdition (article77.key `supervision) edition).toOption
  let subject ← (← loc s `supervision).role .nsubj
  let vp ← loc s `supervision.supervisionDuty
  let target ← vp.role .obj
  guard (vp.modality == some .duty && (← target.nominalHead.toOption).id == (← loc s `supervision.inspect).id)
  return (← refAt (← subject.role .nmod), ← idAt subject, ← idAt (← target.role .nmod), ← idAt target)

private def recallGeometry? (edition : CnLaw.Semantics.Constitution.Edition) :
    Option (ObjectId × ObjectId × ObjectId × ObjectId × ObjectId) := do
  let s ← ((← registry).atEdition (article77.key `recallPower) edition).toOption
  let verb ← loc s `recallPower.remove
  let content ← (verb.predicateContentFor none).toOption
  let subject ← content.subject
  let target ← content.object
  let [basis] := content.obliques | none
  let (_,process) ← basis.adposition .obl
  let (chosen,elector) ← ((← target.role .acl).relativeRelation .nsubj).toOption
  let (prescribed,statute) ← ((← process.role .acl).relativeRelation .nsubj).toOption
  guard (content.modal.bind Cursor.modality == some .power &&
    idAt chosen == some ⟨"cn.constitution.art77.elect"⟩ &&
    idAt prescribed == some ⟨"cn.constitution.art77.prescribe"⟩ &&
    idAt subject == idAt elector && (← loc s `recallPower.deputy).id == (← target.nominalHead.toOption).id)
  return (← idAt verb, ← idAt target, ← idAt elector, ← idAt statute, ← idAt process)
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    supervisionGeometry? edition == some (npc,(⟨"cn.constitution.art59.deputy"⟩ : ObjectId),(⟨"cn.constitution.art76.electingUnit"⟩ : ObjectId),(⟨"cn.constitution.art77.inspect"⟩ : ObjectId)) &&
    recallGeometry? edition == some ((⟨"cn.constitution.art77.remove"⟩ : ObjectId),(⟨"cn.constitution.art59.deputy"⟩ : ObjectId),(⟨"cn.constitution.art76.electingUnit"⟩ : ObjectId),(⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId),(⟨"cn.constitution.art77.procedure"⟩ : ObjectId))

private def member : ObjectId := ⟨"member"⟩
private def seat : ObjectId := ⟨"seat"⟩
private def ballot : ObjectId := ⟨"ballot"⟩
private def unit : ObjectId := ⟨"electing-unit"⟩
private def otherUnit : ObjectId := ⟨"other-unit"⟩

/-- The two clauses refer to the same mandate. The procedure also records the particular act. -/
private def evidence77 (edition : CnLaw.Semantics.Constitution.Edition) : Option Bool := do
  let db ← registry
  let a ← (db.atEdition (article77.key `supervision) edition).toOption
  let b ← (db.atEdition (article77.key `recallPower) edition).toOption
  let (.object congress,role,body,_) ← supervisionGeometry? edition | none
  let (action,deputy,elector,statute,procedure) ← recallGeometry? edition
  guard (role == deputy && body == elector)
  let deputyToken ← loc a `supervision.statusDeputy
  let original ← loc a `supervision.originalUnit
  let chosen ← loc b `recallPower.elect
  let process ← loc b `recallPower.procedure
  let modal ← loc b `recallPower.powerKind
  guard (← changedLabel modal (fun g => {g with dependency := some .compound}) fun edited => do
    let v ← loc edited `recallPower.remove
    return (← (v.predicateContentFor none).toOption).modal.any (·.modality == some .power))
  let holding : FactKey ObjectId :=
    ⟨a.record.site,deputyToken.id,seat,.membership member congress role⟩
  let supervision (u : ObjectId) : FactKey ObjectId :=
    ⟨a.record.site,original.id,seat,.association member body u⟩
  let selection ← idAt chosen
  let election (u : ObjectId) : FactKey ObjectId :=
    ⟨b.record.site,chosen.id,seat,.qualifiedRelation u selection elector member⟩
  let prescribed (e u : ObjectId) : FactKey (ObjectId × ObjectId) :=
    ⟨b.record.site,process.id,(seat,e),.action u action member statute procedure⟩
  let facts : Observations ObjectId := [(holding,.established),(supervision unit,.established),
    (supervision otherUnit,.negated),(election unit,.established),(election otherUnit,.negated)]
  let supervisionResult := fun u => FactStatus.all ([holding,supervision u].map (·.read facts))
  guard (supervisionResult unit == .established && supervisionResult otherUnit == .negated)
  guard (({holding with instanceId := ⟨"other-seat"⟩} : FactKey ObjectId).read facts == .undetermined &&
    ({holding with role := .membership ⟨"other-member"⟩ congress role} : FactKey ObjectId).read facts == .undetermined)
  return states.all fun result =>
    let evidence := [(prescribed ballot unit,result)]
    let assess := fun e u => FactStatus.all [holding.read facts,(election u).read facts,
      (prescribed e u).read evidence]
    assess ballot unit == result &&
    assess ⟨"other-event"⟩ unit == .undetermined &&
    assess ballot otherUnit == .negated &&
    (prescribed ballot unit).read (evidence ++ evidence) == .undetermined &&
    (prescribed ballot unit).read [({prescribed ballot unit with
      role := .action unit action member statute ⟨"other-procedure"⟩},result)] == .undetermined

#guard History.supportedEditions.all fun e => evidence77 e == some true

end DelegationTest77
CNLAW-END-TESTS -/
