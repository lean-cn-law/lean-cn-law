import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 国家立法权的行使机关

并列主语共用一个谓语。两机关都列名，未要求每一行为由二者联署，也未说明二者
可以在同一范围内互相替代。具体行为的适用依据、程序和发生事实分别核对。
-/

namespace CnLaw.Semantics.Constitution.LegislativePower
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article58
  retained_from .enacted1982
  where
  | S legislation source 58 "1"
    | NOUN .nsubj as actors
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
          { explanation := "全国人大，不扩至地方各级人大。" }
      | CCONJ "和", { explanation := "两个并列主语共用行使国家立法权这一谓语。" }
      | PROPN "全国人民代表大会常务委员会" .conj => use_term standing.npcscTerm as committee
    | VERB model powerKind : NKind := .power
      | VERB "行使" =>
          model exercise : ObjectId := ⟨"cn.constitution.art58.exerciseLegislativePower"⟩ =>
            { explanation := "按本句宾语限定为行使立法权，不断定某次立法已经发生。" }
      | NOUN .obj export_term stateLegislationTerm
        | NOUN "国家" .nmod => model country := stateNature.subject => { explanation := "限定立法权的层级。" }
        | NOUN "立法权" =>
            model legislative : ObjectId := ⟨"cn.constitution.art58.legislativePower"⟩ =>
              { explanation := "本句限定的权力，不泛指全部国家权力。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.LegislativePower

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckOrg58
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence LegislativePower

private def registry58 := (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,GeneralPrinciple.article1,GeneralPrinciple.article2,CongressStatus.article57,LegislativePower.article58]).toOption
open CnLaw.Semantics.OrganizationAuthority
private def rows58 := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article58] article58).getD []
private def norms58 := CnLawNational.N.Constitution.S001.i_126.rules
#guard rows58.length == 6 && (rows58.map (·.source.provision.edition)).eraseDups.length == 6
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article58] article58 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    let src := site.source.provision
    src.paragraph == "1" &&
      parts.contains ["全国人民代表大会和全国人民代表大会常务委员会","行使国家立法权","。"] &&
      parts.contains ["全国人民代表大会","和","全国人民代表大会常务委员会"] &&
      parts.contains ["行使","国家立法权"] && parts.contains ["国家","立法权"]
)).isSome
private def offices58 : List CnLaw.Objects.ObjectRef := [.object npcOrgId,.object npcscOrgId]
private def action58 : ObjectId := ⟨"cn.constitution.art58.exerciseLegislativePower"⟩
private def target58 : PropertyAttribution ObjectId ObjectId :=
  ⟨⟨"cn-prc"⟩, ⟨"cn.constitution.art58.legislativePower"⟩⟩
private def actualLegislative? (edition : Edition) :
    Option (NKind × List ObjectRef × ObjectId × PropertyAttribution ObjectId ObjectId) := do

  let db ← registry58
  let s ← (db.atEdition (article58.key `legislation) edition).toOption
  let f ← (← loc s `legislation.exercise).predication.toOption
  let holders ← (pieces f.subject).mapM refAt
  let country ← qualifier f.object .nmod
  return (← f.modality,holders,← idAt f.predicate,⟨← idAt country,← idAt f.object⟩)
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  actualLegislative? edition == some (.power,offices58,action58,target58)
#guard (actualLegislative? .amended2018).any fun (_,actors,_,_) => actors == offices58
#guard (rows58.map (·.source.quotation)).eraseDups == norms58.map (·.quote)
#guard norms58.length == 1 && norms58.all fun r =>
  (actualLegislative? .amended2018).any fun (kind,holders,action,target) =>
    r.kind == kind && target == target58 &&
    (legislativePowerActorsProjection.decode r.who).map (·.map CnLaw.Objects.ObjectRef.object) ==
      some holders && legislativePowerActionProjection.decode r.what == some legislativePowerAction.expected &&
      action == action58 && r.what == "行使国家立法权"
#guard legislativePowerActors.expected.map CnLaw.Objects.ObjectRef.object == offices58
#guard legislativePowerAction.expected.length == 1
private def event58 : ObjectId := ⟨"event"⟩
private def ref58 : ObjectId := ⟨"provision"⟩
private def other58 : ObjectId := ⟨"other"⟩
private def states58 : List FactStatus := [.established,.negated,.undetermined]
private def evidence58 (a : CnLaw.Objects.ObjectRef) (e r : ObjectId) (act : ObjectId)
    (t : PropertyAttribution ObjectId ObjectId) (s : FactStatus)
    (actor : CnLaw.Objects.ObjectRef) (event ref : ObjectId) (step : ObjectId) (target : PropertyAttribution ObjectId ObjectId) :=
  if (a,e,r,act,t) == (actor,event,ref,step,target) then s else .undetermined
private def right58 (a : CnLaw.Objects.ObjectRef) := evidence58 a event58 ref58 action58 target58

-- Evidence providers remain independent: the actual listed subject,
-- applicable basis, procedure and occurrence are all separate observations.
private def exerciseAt (scope : FactStatus) (actor : ObjectRef) (event provision : ObjectId)
    (applicable procedure observed : ObjectRef → ObjectId → ObjectId → ObjectId →
      PropertyAttribution ObjectId ObjectId → FactStatus) :
    NKind × FactStatus × FactStatus × FactStatus × FactStatus :=
  match actualLegislative? .amended2018 with
  | some (kind,holders,action,target) =>
    let listed := scope.and (if actor == .unidentified then .undetermined
      else FactStatus.ofBool (holders.contains actor))
    let evidence := fun check => check actor event provision action target
    let competent := listed.and (evidence applicable)
    let occurred := evidence observed
    (kind,listed,competent,occurred,(competent.and (evidence procedure)).and occurred)
  | none => (.power,.undetermined,.undetermined,.undetermined,.undetermined)

#guard offices58.all fun actor =>
  let query := exerciseAt .established actor event58 ref58
  let proof := right58 actor
  states58.all fun basis => states58.all fun procedure => states58.all fun actual =>
    query (proof basis) (proof procedure) (proof actual) ==
      (.power,.established,basis,actual,(basis.and procedure).and actual)
#guard offices58.all fun actor =>
  let query := exerciseAt .established actor event58 ref58
  let proof := evidence58 actor event58 ref58
  let right := right58 actor .established
  let wrongs := [right58 (if actor == .object npcOrgId then .object npcscOrgId
      else .object npcOrgId), right58 (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef),
    evidence58 actor other58 ref58 action58 target58,
    evidence58 actor event58 other58 action58 target58,
    proof ⟨"cn.constitution.art2.exerciseStatePower"⟩ target58,
    proof action58 { target58 with subject := npcOrgId },
    proof action58 { target58 with property := ⟨"cn.constitution.statePower"⟩ }]
  wrongs.all fun bad =>
    let wrong := bad .established
    query wrong right right == (.power,.established,.undetermined,.established,.undetermined) &&
    query right wrong right == (.power,.established,.established,.established,.undetermined) &&
    query right right wrong == (.power,.established,.established,.undetermined,.undetermined)
#guard [(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩ : ObjectRef), .object stateCouncilOrgId].all fun actor =>
  let claim := right58 actor .established
  exerciseAt .established actor event58 ref58 claim claim claim ==
    (.power,.negated,.negated,.established,.negated)
#guard offices58.all fun actor =>
  let claim := right58 actor .established
  exerciseAt .undetermined actor event58 ref58 claim claim claim ==
    (.power,.undetermined,.undetermined,.established,.undetermined)
#guard
  let claim := right58 .unidentified .established
  exerciseAt .established .unidentified event58 ref58 claim claim claim ==
    (.power,.undetermined,.undetermined,.established,.undetermined)
#guard legislativePowerActorsProjection.decode "全国人民代表大会和国务院" == none
#guard legislativePowerActionProjection.decode "行使国家权力" == none
example : ¬ exercisesStateLegislativePower stateCouncilOrgId := by
  rw [stateLegislativePower_iff]
  decide
end CheckOrg58
CNLAW-END-TESTS -/
