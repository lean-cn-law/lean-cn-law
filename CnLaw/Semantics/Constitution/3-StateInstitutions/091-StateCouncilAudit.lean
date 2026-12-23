import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»

/-!
# 审计机关的对象、领导与独立监督

财政收支及财务收支分别对应各自对象。总理领导不取消依法独立行使审计监督权；三个外部干涉主体分别受限制。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilAudit
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (departmentResponsibility councilResponsibility)
open CnLaw.Semantics.Constitution.RuleOfLaw

formalized_article article91
  retained_from .enacted1982
  where
  | S audit source 91 "1"
    -- AI 层级原文：句子｜国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。
    | PROPN "国务院" => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
    | VERB
      -- AI 层级原文：动词短语｜设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督
      | VERB  -- AI 层级原文：动词短语｜设立审计机关
        | VERB "设立" =>
            model establish : ObjectId := ⟨"cn.constitution.art91.establish"⟩ =>
              { explanation := "国务院设立审计机关。" }
        | NOUN "审计机关" export_term auditAgencyTerm =>
            model agency : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.central_audit_organ"⟩) =>
              { explanation := "从事本条审计监督的机关类别。" }
      | PUNCT "，"
      | VERB .conj
        -- AI 层级原文：动词短语｜对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对国务院各部门和地方各级政府的财政收支
          | ADP "对", { explanation := "引出审计的财政收支分支。", value := .term audit.fiscal }
          | NOUN  -- AI 层级原文：名词短语｜国务院各部门和地方各级政府的财政收支
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国务院各部门和地方各级政府的
              | NOUN  -- AI 层级原文：名词短语｜国务院各部门和地方各级政府
                | NOUN  -- AI 层级原文：名词短语｜国务院各部门
                  | PROPN "国务院" =>
                      use_term identity.cabinetTerm as departmentOwner =>
                        { explanation := "指第八十五条规定的国务院。" }
                  | NOUN "各部门" =>
                      model departments : ObjectId := ⟨"cn.constitution.art91.departments"⟩ =>
                        { explanation := "国务院各部门。" }
                | CCONJ "和", { explanation := "并列两类财政收支主体。", value := .term audit.fiscal }
                | NOUN "地方各级政府" .conj =>
                    model localGovernments : ObjectId := ⟨"cn.constitution.art91.localGovernments"⟩ =>
                      { explanation := "地方各级政府。" }
              | PART "的", { explanation := "限定两个主体的财政收支。", value := .term audit.fiscal }
            | NOUN "财政收支" =>
                model fiscal : ObjectId := ⟨"cn.constitution.art91.fiscal"⟩ =>
                  { explanation := "不同于第二支财务收支。" }
        | PUNCT "，"
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜对国家的财政金融机构和企业事业组织的财务收支
          | ADP "对", { explanation := "引出财务收支分支。", value := .term audit.financial }
          | NOUN  -- AI 层级原文：名词短语｜国家的财政金融机构和企业事业组织的财务收支
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜国家的财政金融机构和企业事业组织的
              | NOUN  -- AI 层级原文：名词短语｜国家的财政金融机构和企业事业组织
                | NOUN  -- AI 层级原文：名词短语｜国家的财政金融机构
                  | NOUN "国家" =>
                      model state : ObjectId := ⟨"cn.constitution.art91.state"⟩ =>
                        { explanation := "限定财政金融机构。" }
                  | PART "的", { explanation := "国家的财政金融机构。", value := .term audit.state }
                  | NOUN "财政金融机构" =>
                      model fiscalInstitutions : ObjectId := ⟨"cn.constitution.art91.fiscalInstitutions"⟩ =>
                        { explanation := "财务审计对象之一。" }
                | CCONJ "和", { explanation := "另一主体是企业事业组织。", value := .term audit.financial }
                | NOUN "企业事业组织" .conj =>
                    model enterprises : ObjectId := ⟨"cn.constitution.art91.enterprises"⟩ =>
                      { explanation := "财务审计另一主体。" }
              | PART "的", { explanation := "财务收支共同适用于两主体。", value := .term audit.financial }
            | NOUN "财务收支" =>
                model financial : ObjectId := ⟨"cn.constitution.art91.financial"⟩ =>
                  { explanation := "有别于第一支财政收支。" }
        | PUNCT "，"
        | VERB "进行" =>
            model conduct : ObjectId := ⟨"cn.constitution.art91.conduct"⟩ =>
              { explanation := "审计机关进行所列审计。" }
        | NOUN "审计监督" =>
            model oversight : ObjectId := ⟨"cn.constitution.art91.oversight"⟩ =>
              { explanation := "两个对象分支共用此行为。" }
      , { formalization := fun node =>
          model rule :
            (ObjectId × CnLaw.Objects.ObjectRef × ObjectId × ObjectId × List (ObjectId × ObjectId × ObjectId)) :=
            (audit.cabinet, audit.agency, audit.establish, audit.oversight,
              [(audit.departments, audit.localGovernments, audit.fiscal),
                (audit.fiscalInstitutions, audit.enterprises, audit.financial)]) =>
          model scopeAt :=
            (fun (kind : CnLaw.Objects.ObjectRef) (subject receipts : ObjectId) =>
              kind == audit.agency &&
                rule.2.2.2.2.any (fun (first, second, category) =>
                  (subject == first || subject == second) && receipts == category)) => node }
    | PUNCT "。"
  | S independence source 91 "2"
    -- AI 层级原文：句子｜审计机关在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉。
    | NOUN "审计机关" => use_term audit.auditAgencyTerm as agency => { explanation := "继续指该审计机关。" }
    | VERB
      -- AI 层级原文：动词短语｜在国务院总理领导下，依照法律规定独立行使审计监督权，不受其他行政机关、社会团体和个人的干涉
      | VERB  -- AI 层级原文：动词短语｜在国务院总理领导下，依照法律规定独立行使审计监督权
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在国务院总理领导下
          | ADP "在", { explanation := "引出领导关系。", value := .term independence.premier }
          | NOUN  -- AI 层级原文：名词短语｜国务院总理
            | PROPN "国务院" =>
                use_term identity.cabinetTerm as cabinet =>
                  { explanation := "指第八十五条规定的国务院。" }
            | NOUN "总理" =>
                model premier := councilResponsibility.head =>
                  { explanation := "领导主体为国务院总理。" }
          | VERB "领导" =>
              model lead : ObjectId := ⟨"cn.constitution.art91.lead"⟩ =>
                { explanation := "依法独立审计仍有总理领导关系。" }
          | ADP "下", { explanation := "前述领导是本关系的条件。", value := .term independence.lead }
        | PUNCT "，"
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定
          | ADP "依照", { explanation := "引出行使依据。", value := .term independence.statute }
          | NOUN "法律" =>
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
        | NOUN  -- AI 层级原文：名词短语｜审计监督权
          | NOUN "审计监督" => model auditObject := audit.oversight => { explanation := "同一审计监督行为。" }
          | NOUN "权" => model authority : NKind := .power => { explanation := "审计监督权。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜不受其他行政机关、社会团体和个人的干涉
        | ADV "不" .advmod => model prohibition : NKind := .prohibition => { explanation := "禁止所列外部干涉。" }
        | VERB "受" =>
            model affected : ObjectId := ⟨"cn.constitution.art91.affected"⟩ =>
              { explanation := "审计机关不受干涉。" }
        | NOUN  -- AI 层级原文：名词短语｜其他行政机关、社会团体和个人的干涉
          | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜其他行政机关、社会团体和个人的
            | NOUN collect outsiders  -- AI 层级原文：名词短语｜其他行政机关、社会团体和个人
              | NOUN  -- AI 层级原文：名词短语｜其他行政机关
                | DET "其他",
                    { explanation := "其他限定行政机关，不能覆盖总理领导。",
                      value := .term independence.administrativeOrgan }
                | NOUN "行政机关" =>
                    model administrativeOrgan : ObjectId := ⟨"cn.constitution.art91.otherAdministrativeOrgan"⟩ =>
                      { explanation := "其他行政机关是第一种外部主体。" }
              | PUNCT "、", { explanation := "列举外部主体。", value := .term independence.outsiders }
              | NOUN "社会团体" .conj =>
                  model association : ObjectId := ⟨"cn.constitution.art91.association"⟩ =>
                    { explanation := "第二种外部主体。" }
              | CCONJ "和", { explanation := "列举第三种外部主体。", value := .term independence.outsiders }
              | NOUN "个人" .conj =>
                  model individual : ObjectId := ⟨"cn.constitution.art91.individual"⟩ =>
                    { explanation := "第三种外部主体。" }
            | PART "的", { explanation := "将各主体与干涉行为联系。", value := .term independence.outsiders }
          | NOUN "干涉" =>
              model interference : ObjectId := ⟨"cn.constitution.art91.interference"⟩ =>
                { explanation := "禁止的是干涉。" }
      , { formalization := fun node =>
          model rule :
             (CnLaw.Objects.ObjectRef × ObjectId × (ClauseKey `office) × ObjectId × ObjectId × ObjectId × NKind × ObjectId) :=
            (independence.agency, independence.cabinet, independence.premier, independence.statute,
              independence.independent, independence.auditObject, independence.prohibition, independence.interference) =>
          model exerciseAt :=
            (fun (organ : CnLaw.Objects.ObjectRef) (kind : CnLaw.Objects.ObjectRef) (authority : ObjectId) (leadership : (ClauseKey `office))
                (event : ObjectId)
                (classified : CnLaw.Objects.ObjectRef → ObjectId → CnLaw.Objects.ObjectRef → FactStatus)
                (evidence : CnLaw.Objects.ObjectRef → ObjectId → ObjectId → (ClauseKey `office) → ObjectId → FactStatus) =>
              let (agency, cabinet, premier, statute, _, audit, _, _) := independence.rule
              FactStatus.all [.ofBool ((kind,authority,leadership) ==
                (agency, audit, premier)),
                .ofBool (organ != CnLaw.Objects.ObjectRef.object cabinet),
                classified organ cabinet kind,
                evidence organ event authority leadership statute]) =>
          model interferenceBar :=
            (fun (subject behavior : ObjectId) =>
              let (_, _, _, _, _, _, _, interference) := independence.rule
              independence.outsiders.contains subject &&
                behavior == interference) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilAudit

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«091-StateCouncilAudit»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilAudit
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article91.reviewProjection.sentences
private def reference := CnLawNational.N.Constitution.S001.i_194.rules ++ CnLawNational.N.Constitution.S001.i_195.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def auditType : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.central_audit_organ"⟩)
private def organ : CnLaw.Objects.ObjectRef := .object ⟨"audit-office"⟩
#guard audit.scopeAt auditType audit.departments audit.fiscal &&
  audit.scopeAt auditType audit.localGovernments audit.fiscal &&
  audit.scopeAt auditType audit.fiscalInstitutions audit.financial &&
  audit.scopeAt auditType audit.enterprises audit.financial
#guard !audit.scopeAt auditType audit.departments audit.financial &&
  !audit.scopeAt auditType audit.fiscalInstitutions audit.fiscal
#guard independence.interferenceBar independence.administrativeOrgan independence.interference &&
  independence.interferenceBar independence.association independence.interference &&
  independence.interferenceBar independence.individual independence.interference &&
  !independence.interferenceBar independence.administrativeOrgan independence.lead
#guard states.all fun state =>
  let event : ObjectId := ⟨"audit-one"⟩
  let proof := fun actor occurrence authority office statute =>
    if (actor,occurrence,authority,office,statute) ==
      (organ,event,audit.oversight,(⟨⟨"cn.office.premier"⟩⟩ : (ClauseKey `office)),independence.statute)
    then state else .undetermined
  let classified := fun actor council kind =>
    if (actor,council,kind) == (organ,⟨"cn-state-council"⟩,auditType) then .established else .undetermined
  independence.exerciseAt organ auditType audit.oversight ⟨⟨"cn.office.premier"⟩⟩ event classified proof == state &&
  independence.exerciseAt organ auditType audit.oversight ⟨⟨"cn.office.minister"⟩⟩ event classified proof == .negated &&
  independence.exerciseAt organ auditType audit.oversight ⟨⟨"cn.office.premier"⟩⟩ ⟨"audit-two"⟩ classified proof == .undetermined &&
  independence.exerciseAt (.object ⟨"cn-state-council"⟩) auditType audit.oversight ⟨⟨"cn.office.premier"⟩⟩ event
    (fun _ _ _ => .established) (fun _ _ _ _ _ => .established) == .negated &&
  independence.exerciseAt organ auditType audit.oversight ⟨⟨"cn.office.premier"⟩⟩ event
    (fun _ _ _ => .undetermined) (fun _ _ _ _ _ => .established) == .undetermined

CNLAW-END-TESTS -/
