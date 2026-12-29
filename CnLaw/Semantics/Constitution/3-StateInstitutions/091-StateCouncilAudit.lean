import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 审计机关的对象、领导与独立监督

财政收支及财务收支分别对应各自对象。总理领导不取消依法独立行使审计监督权；三个外部干涉主体分别受限制。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilAudit
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article91
  retained_from .enacted1982
  where
  | S audit source 91 "1"
    -- AI 层级原文：句子｜国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。
    | S as auditFrames
      -- AI 层级原文：从句｜国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督
      | S  -- AI 层级原文：从句｜国务院设立审计机关
        | PROPN "国务院" .nsubj => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
        | VERB  -- AI 层级原文：动词短语｜设立审计机关
          | VERB "设立" =>
              model establish : ObjectId := ⟨"cn.constitution.art91.establish"⟩ =>
                { explanation := "国务院设立审计机关。" }
          | NOUN "审计机关" .obj export_term auditAgencyTerm =>
              model agency : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.central_audit_organ"⟩) =>
                { explanation := "从事本条审计监督的机关类别。" }
      | PUNCT "，"
      | S .conj  -- AI 层级原文：从句｜对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督
        | VERB
          -- AI 层级原文：动词短语｜对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对国务院各部门和地方各级政府的财政收支
            | ADP "对", { explanation := "引出审计的财政收支分支。", value := .term audit.fiscal }
            | NOUN .obl  -- AI 层级原文：名词短语｜国务院各部门和地方各级政府的财政收支
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院各部门和地方各级政府的
                | NOUN  -- AI 层级原文：名词短语｜国务院各部门和地方各级政府
                  | NOUN  -- AI 层级原文：名词短语｜国务院各部门
                    | PROPN "国务院" .nmod =>
                        use_term identity.cabinetTerm as departmentOwner =>
                          { explanation := "指第八十五条规定的国务院。" }
                    | NOUN "各部门" =>
                        model departments : ObjectId := ⟨"cn.constitution.art91.departments"⟩ =>
                          { explanation := "国务院各部门。" }
                  | CCONJ "和", { explanation := "并列两类财政收支主体。", value := .term audit.fiscal }
                  | NOUN "地方各级政府" .conj =>
                      model localGovernments : ObjectId := ⟨"cn.constitution.art91.localGovernments"⟩ =>
                        { explanation := "地方各级政府。" }
                | PART "的" .case, { explanation := "限定两个主体的财政收支。", value := .term audit.fiscal }
              | NOUN "财政收支" =>
                  model fiscal : ObjectId := ⟨"cn.constitution.art91.fiscal"⟩ =>
                    { explanation := "不同于第二支财务收支。" }
          | PUNCT "，"
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜对国家的财政金融机构和企业事业组织的财务收支
            | ADP "对", { explanation := "引出财务收支分支。", value := .term audit.financial }
            | NOUN .obl  -- AI 层级原文：名词短语｜国家的财政金融机构和企业事业组织的财务收支
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的财政金融机构和企业事业组织的
                | NOUN  -- AI 层级原文：名词短语｜国家的财政金融机构和企业事业组织
                  | NOUN  -- AI 层级原文：名词短语｜国家的财政金融机构
                    | NOUN "国家" .nmod =>
                        model state : ObjectId := ⟨"cn.constitution.art91.state"⟩ =>
                          { explanation := "限定财政金融机构。" }
                    | PART "的" .case, { explanation := "国家的财政金融机构。", value := .term audit.state }
                    | NOUN "财政金融机构" =>
                        model fiscalInstitutions : ObjectId := ⟨"cn.constitution.art91.fiscalInstitutions"⟩ =>
                          { explanation := "财务审计对象之一。" }
                  | CCONJ "和", { explanation := "另一主体是企业事业组织。", value := .term audit.financial }
                  | NOUN "企业事业组织" .conj =>
                      model enterprises : ObjectId := ⟨"cn.constitution.art91.enterprises"⟩ =>
                        { explanation := "财务审计另一主体。" }
                | PART "的" .case, { explanation := "财务收支共同适用于两主体。", value := .term audit.financial }
              | NOUN "财务收支" =>
                  model financial : ObjectId := ⟨"cn.constitution.art91.financial"⟩ =>
                    { explanation := "有别于第一支财政收支。" }
          | PUNCT "，"
          | VERB "进行" =>
              model conduct : ObjectId := ⟨"cn.constitution.art91.conduct"⟩ =>
                { explanation := "审计机关进行所列审计。" }
          | NOUN "审计监督" .obj =>
              model oversight : ObjectId := ⟨"cn.constitution.art91.oversight"⟩ =>
                { explanation := "两个对象分支共用此行为。" }
      , { description := "两分句分别保留设立主体及审计机关范畴；后分句省略主体，不将前分句国务院误继承为审计实施者。财政与财务收支按各自对象。" }
    | PUNCT "。"
  | S independence source 91 "2"
    -- AI 层级原文：句子｜审计机关在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉。
    | NOUN "审计机关" .nsubj => use_term audit.auditAgencyTerm as agency => { explanation := "继续指该审计机关。" }
    | VERB as independenceFrames
      -- AI 层级原文：动词短语｜在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉
      | VERB  -- AI 层级原文：动词短语｜在国务院总理领导下，依照法律规定独立行使审计监督权
        | ADP .adjunction .advcl  -- AI 层级原文：介词短语·修饰｜在国务院总理领导下
          | ADP "在", { explanation := "引出领导关系。", value := .term independence.premier }
          | S .xcomp  -- AI 层级原文：从句｜国务院总理领导
            | NOUN .nsubj  -- AI 层级原文：名词短语｜国务院总理
              | PROPN "国务院" .nmod =>
                  use_term identity.cabinetTerm as cabinet =>
                    { explanation := "指第八十五条规定的国务院。" }
              | NOUN "总理" =>
                  model premier := councilResponsibility.head =>
                    { explanation := "领导主体为国务院总理。" }
            | VERB "领导" =>
                model lead : ObjectId := ⟨"cn.constitution.art91.lead"⟩ =>
                  { explanation := "依法独立审计仍有总理领导关系。" }
          | ADP "下" .case, { explanation := "前述领导是本关系的条件。", value := .term independence.lead }
        | PUNCT "，"
        | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP "依照" => model legalBasis : NormativeBasis := .sourceRequired =>
              { explanation := "引出行使依据；核对适用于本次审计的法律规定。" }
          | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
            | NOUN "法律" .nmod =>
                use_term constitutionalSupremacy.nationalLawTerm as statute =>
                  { explanation := "法律层级。" }
            | VERB "规定" =>
                model prescribe : ObjectId := ⟨"cn.constitution.art91.prescribe"⟩ =>
                  { explanation := "依照法律规定。" }
        | ADV "独立" .advmod =>
            model independent : ObjectId := ⟨"cn.constitution.art91.independent"⟩ =>
              { explanation := "独立限定行使审计监督权。" }
        | VERB "行使" =>
            model exercise : ObjectId := ⟨"cn.constitution.art91.exercise"⟩ =>
              { explanation := "依法行使权力。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜审计监督权
          | NOUN "审计监督" .compound => model auditObject := audit.oversight => { explanation := "同一审计监督行为。" }
          | NOUN "权" => model authority : NKind := .power => { explanation := "审计监督权。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜不受其他行政机关、社会团体和个人的干涉
        | ADV "不" .advmod => model prohibition : NKind := .prohibition => { explanation := "禁止所列外部干涉。" }
        | VERB "受" =>
            model affected : ObjectId := ⟨"cn.constitution.art91.affected"⟩ =>
              { explanation := "审计机关不受干涉。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜其他行政机关、社会团体和个人的干涉
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜其他行政机关、社会团体和个人的
            | NOUN  -- AI 层级原文：名词短语｜其他行政机关、社会团体和个人
              | NOUN  -- AI 层级原文：名词短语｜其他行政机关
                | DET "其他" .det,
                    { explanation := "其他限定行政机关，不能覆盖总理领导。",
                      value := .term independence.administrativeOrgan }
                | NOUN "行政机关" =>
                    model administrativeOrgan : ObjectId := ⟨"cn.constitution.art91.otherAdministrativeOrgan"⟩ =>
                      { explanation := "其他行政机关是第一种外部主体。" }
              | PUNCT "、", { explanation := "列举外部主体。", value := .term independence.interference }
              | NOUN "社会团体" .conj =>
                  model association : ObjectId := ⟨"cn.constitution.art91.association"⟩ =>
                    { explanation := "第二种外部主体。" }
              | CCONJ "和", { explanation := "列举第三种外部主体。", value := .term independence.interference }
              | NOUN "个人" .conj =>
                  model individual : ObjectId := ⟨"cn.constitution.art91.individual"⟩ =>
                    { explanation := "第三种外部主体。" }
            | PART "的" .case, { explanation := "将各主体与干涉行为联系。", value := .term independence.interference }
          | NOUN "干涉" =>
              model interference : ObjectId := ⟨"cn.constitution.art91.interference"⟩ =>
                { explanation := "禁止的是干涉。" }
      , { description := "依法独立行使与禁止外部干涉是两项不同的法律关系；总理领导并不等同外部干涉。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilAudit

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«091-StateCouncilAudit»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace VerifiedScope91
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence StateCouncilAudit
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  PrivateProperty.article13,
  StateInstitution.article62,
  PresidentialElection.article79,
  StateCouncilIdentity.article85,
  StateCouncilOrganization.article86,
  StateCouncilAudit.article91]
private def registry := (History.registryFor inputs).toOption
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article91] article91).getD []
private def reference := CnLawNational.N.Constitution.S001.i_194.rules ++ CnLawNational.N.Constitution.S001.i_195.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def auditType : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.central_audit_organ"⟩)
private def organ : CnLaw.Objects.ObjectRef := .object ⟨"audit-office"⟩

-- These possessive case markers have their own explicit term link. Check
-- it against the actual local head before reading the coordinated owners.
private def markedOwners {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (target : Cursor s) : Option (Group s) := do
  let [owners,marker] ← (← target.role .nmod).children | none
  guard (marker.node.row.grammar.dependency == some .case &&
    marker.node.row.grammar.category == .lex .PART && marker.node.children.isEmpty)
  let [.term written] := marker.node.row.grammar.references | none
  guard ((← loc s written).id == (← target.nominalHead.toOption).id)
  owners.coordination

private def branches (edition : Edition) : Option (ObjectRef × List (List ObjectId × ObjectId)) := do
  let db ← registry
  let s ← (db.atEdition (article91.key `audit) edition).toOption
  guard (s.record.site.source.provision.paragraph == "1")
  let [establish,_,oversight] ← (← loc s `audit.auditFrames).children | none
  let [_,vp] ← establish.children | none
  let [auditVerb] ← oversight.children | none
  guard (idAt (← establish.role .nsubj) == some ⟨"cn-state-council"⟩ &&
    (← (← loc s `audit.establish).parent?).id == vp.id &&
    (← (← loc s `audit.conduct).parent?).id == auditVerb.id &&
    (← auditVerb.role .obj).id == (← loc s `audit.oversight).id &&
    (oversight.role .nsubj).isNone)
  let agency ← refAt (← vp.role .obj)
  let scopes := (← auditVerb.children).filter (·.node.row.grammar.dependency == some .obl)
  guard (scopes.length == 2)
  let pairs ← scopes.mapM fun clause => do
    let (_,receipts) ← clause.adposition .obl
    let group ← markedOwners receipts
    return (← group.members.mapM idAt,← idAt receipts)
  return (agency,pairs)

private def covers (e : Edition) (kind : ObjectRef) (subject receipts : ObjectId) :=
  (branches e).any fun (agency,pairs) =>
    agency == kind && pairs.any fun (owners,target) => target == receipts && owners.contains subject

private def scope91 := covers .amended2018

private def exerciseGeometry91 (e : Edition) :
    Option (ObjectRef × ObjectId × ObjectId × ObjectId × ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article91.key `independence) e).toOption
  guard (s.record.site.source.provision.paragraph == "2")
  let group ← loc s `independence.independenceFrames
  let [vp,_,_] ← group.children | none
  let agency ← refAt (← (← loc s `independence).role .nsubj)
  let authority ← vp.role .obj
  let head ← authority.nominalHead.toOption
  guard ((← head.binding).meaning == some (.modality .power) &&
    (← (← loc s `independence.exercise).parent?).id == vp.id)
  let (_,leading) ← (← vp.role .advcl).adposition .xcomp
  guard ((← (← loc s `independence.lead).parent?).id == leading.id)
  let premier ← leading.role .nsubj
  let [basis,manner] := (← vp.children).filter (·.node.row.grammar.dependency == some .advmod) | none
  let (marker,law) ← basis.adposition .obl
  guard ((← marker.binding).meaning == some (.legalBasis .sourceRequired) &&
    (← law.nominalHead.toOption).id == (← loc s `independence.prescribe).id &&
    manner.id == (← loc s `independence.independent).id)
  return (agency,← idAt (← premier.role .nmod),← idAt premier,
    ← idAt (← authority.role .compound),← idAt (← law.role .nmod))

private def exerciseAt91 (organ kind : ObjectRef) (authority leadership event : ObjectId)
    (classified : ObjectRef → ObjectId → ObjectRef → FactStatus)
    (evidence : ObjectRef → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  ((do
    let (agency,cabinet,premier,actualAuthority,statute) ←
      exerciseGeometry91 .amended2018
    return FactStatus.all [.ofBool ((kind,authority,leadership) == (agency,actualAuthority,premier)),
      .ofBool (organ != .object cabinet),classified organ cabinet kind,
      evidence organ event authority leadership statute]) : Option FactStatus).getD .undetermined


private def interferenceGeometry91 (e : Edition) : Option (List ObjectId × ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article91.key `independence) e).toOption
  let [_,_,bar] ← (← loc s `independence.independenceFrames).children | none
  guard ((← (← bar.role .advmod).binding).meaning == some (.modality .prohibition) &&
    (← (← loc s `independence.affected).parent?).id == bar.id)
  let target ← bar.role .obj
  let group ← markedOwners target
  return (← group.members.mapM idAt,← idAt target)

private def interferenceBar91 (subject behavior : ObjectId) : Bool :=
  (interferenceGeometry91 .amended2018).any fun (subjects,actualBehavior) =>
    subjects.contains subject && actualBehavior == behavior

#guard exerciseGeometry91 .amended2018 ==
  some (auditType,(⟨"cn-state-council"⟩ : ObjectId),(⟨"cn.office.premier"⟩ : ObjectId),(⟨"cn.constitution.art91.oversight"⟩ : ObjectId),(⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId))

#guard History.supportedEditions.all fun edition =>
  exerciseGeometry91 edition ==
    some (auditType,(⟨"cn-state-council"⟩ : ObjectId),(⟨"cn.office.premier"⟩ : ObjectId),(⟨"cn.constitution.art91.oversight"⟩ : ObjectId),(⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId)) &&
  interferenceGeometry91 edition ==
    some ([(⟨"cn.constitution.art91.otherAdministrativeOrgan"⟩ : ObjectId),(⟨"cn.constitution.art91.association"⟩ : ObjectId),(⟨"cn.constitution.art91.individual"⟩ : ObjectId)],
      (⟨"cn.constitution.art91.interference"⟩ : ObjectId))
#guard History.supportedEditions.all fun edition =>
        covers edition auditType (⟨"cn.constitution.art91.departments"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId) &&
        covers edition auditType (⟨"cn.constitution.art91.localGovernments"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId) &&
        covers edition auditType (⟨"cn.constitution.art91.fiscalInstitutions"⟩ : ObjectId) (⟨"cn.constitution.art91.financial"⟩ : ObjectId) &&
        covers edition auditType (⟨"cn.constitution.art91.enterprises"⟩ : ObjectId) (⟨"cn.constitution.art91.financial"⟩ : ObjectId) &&
        !covers edition auditType (⟨"cn.constitution.art91.departments"⟩ : ObjectId) (⟨"cn.constitution.art91.financial"⟩ : ObjectId) &&
        !covers edition auditType (⟨"cn.constitution.art91.fiscalInstitutions"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId) &&
        !covers edition (.object (⟨"cn-state-council"⟩ : ObjectId)) (⟨"cn.constitution.art91.departments"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId)
#guard scope91 auditType (⟨"cn.constitution.art91.departments"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId) &&
  scope91 auditType (⟨"cn.constitution.art91.localGovernments"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId) &&
  scope91 auditType (⟨"cn.constitution.art91.fiscalInstitutions"⟩ : ObjectId) (⟨"cn.constitution.art91.financial"⟩ : ObjectId) &&
  scope91 auditType (⟨"cn.constitution.art91.enterprises"⟩ : ObjectId) (⟨"cn.constitution.art91.financial"⟩ : ObjectId)
#guard !scope91 auditType (⟨"cn.constitution.art91.departments"⟩ : ObjectId) (⟨"cn.constitution.art91.financial"⟩ : ObjectId) &&
  !scope91 auditType (⟨"cn.constitution.art91.fiscalInstitutions"⟩ : ObjectId) (⟨"cn.constitution.art91.fiscal"⟩ : ObjectId)
#guard interferenceBar91 (⟨"cn.constitution.art91.otherAdministrativeOrgan"⟩ : ObjectId) (⟨"cn.constitution.art91.interference"⟩ : ObjectId) &&
  interferenceBar91 (⟨"cn.constitution.art91.association"⟩ : ObjectId) (⟨"cn.constitution.art91.interference"⟩ : ObjectId) &&
  interferenceBar91 (⟨"cn.constitution.art91.individual"⟩ : ObjectId) (⟨"cn.constitution.art91.interference"⟩ : ObjectId) &&
  !interferenceBar91 (⟨"cn.constitution.art91.otherAdministrativeOrgan"⟩ : ObjectId) (⟨"cn.constitution.art91.lead"⟩ : ObjectId)
#guard states.all fun state =>
  let event : ObjectId := ⟨"audit-one"⟩
  let proof := fun actor occurrence authority office statute =>
    if (actor,occurrence,authority,office,statute) ==
      (organ,event,(⟨"cn.constitution.art91.oversight"⟩ : ObjectId),(⟨"cn.office.premier"⟩ : ObjectId),(⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId))
    then state else .undetermined
  let classified := fun actor council kind =>
    if (actor,council,kind) == (organ,⟨"cn-state-council"⟩,auditType) then .established else .undetermined
  exerciseAt91 organ auditType (⟨"cn.constitution.art91.oversight"⟩ : ObjectId) ⟨"cn.office.premier"⟩ event classified proof == state &&
  exerciseAt91 organ auditType (⟨"cn.constitution.art91.oversight"⟩ : ObjectId) ⟨"cn.office.minister"⟩ event classified proof == .negated &&
  exerciseAt91 organ auditType (⟨"cn.constitution.art91.oversight"⟩ : ObjectId) ⟨"cn.office.premier"⟩ ⟨"audit-two"⟩ classified proof == .undetermined &&
  exerciseAt91 (.object ⟨"cn-state-council"⟩) auditType (⟨"cn.constitution.art91.oversight"⟩ : ObjectId) ⟨"cn.office.premier"⟩ event
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .established) == .negated &&
  exerciseAt91 organ auditType (⟨"cn.constitution.art91.oversight"⟩ : ObjectId) ⟨"cn.office.premier"⟩ event
    (fun _ _ _ => .undetermined) (fun _ _ _ _ _ => .established) == .undetermined

end VerifiedScope91
CNLAW-END-TESTS -/
