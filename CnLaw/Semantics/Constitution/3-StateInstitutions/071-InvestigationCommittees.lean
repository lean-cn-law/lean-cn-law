import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 特定问题调查、决议和材料

组织调查委员会、依据其报告作出相应决议与调查中的材料义务，分别核验其事实条件。
-/

namespace CnLaw.Semantics.Constitution.InvestigationCommittees
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article71
  retained_from .enacted1982
  where
  | S inquiry source 71 "1"
    -- AI 层级原文：句子｜全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议。
    | NOUN as authorities  -- AI 层级原文：名词短语｜全国人民代表大会和全国人民代表大会常务委员会
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
          { explanation := "沿用第二条的全国人民代表大会。" }
      | CCONJ "和", { explanation := "明列两个机关。", value := .term inquiry.authorities }
      | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as standingCommittee =>
          { explanation := "沿用第五十七条的全国人大常委会。" }
    | VERB
      -- AI 层级原文：动词短语｜认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜认为必要的时候
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜认为必要的
          | VERB "认为" =>
              model assessment : ObjectId := ⟨"cn.constitution.art71.assessment"⟩ =>
                { explanation := "必要性是该机关的判断。" }
          | ADJ "必要" =>
              model organizationNecessity : ObjectId := ⟨"cn.constitution.art71.organizationNecessity"⟩ =>
                { explanation := "须就该问题核验必要性。" }
          | PART "的", { explanation := "将判断作为行使权能的前提。", value := .term inquiry.assessment }
        | NOUN "时候", { explanation := "标记作出必要判断的情形。", value := .term inquiry.organizationNecessity }
      | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜可以组织关于特定问题的调查委员会
        | AUX "可以" => model authorization : NKind := .power => { explanation := "规定组织调查的权限。" }
        | VERB "组织" =>
            model organize : ObjectId := ⟨"cn.constitution.art71.organize"⟩ =>
              { explanation := "组织特定问题的调查委员会。" }
        | NOUN  -- AI 层级原文：名词短语｜关于特定问题的调查委员会
          | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜关于特定问题的
            | ADP "关于", { explanation := "引入调查对象。", value := .term inquiry.question }
            | NOUN  -- AI 层级原文：名词短语｜特定问题
              | ADJ "特定" .amod =>
                  model specific : ObjectId := ⟨"cn.constitution.art71.specific"⟩ =>
                    { explanation := "限定调查问题为特定问题。" }
              | NOUN "问题" =>
                  model question : ObjectId := ⟨"cn.constitution.art71.question"⟩ =>
                    { explanation := "具体问题由个案证据识别。" }
            | PART "的", { explanation := "调查委员会针对所限定的问题。", value := .term inquiry.specific }
          | NOUN "调查委员会" export_term investigationCommitteeTerm =>
              model commission : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.investigation-body"⟩ ⟨"prc.npc.investigation_committee"⟩) =>
                { explanation := "委员会类别，各次调查依具体机关识别。" }
      | PUNCT "，"
      | CCONJ "并且", { explanation := "连接组织和依报告作决议两个职权。", value := .term inquiry.decide }
      | VERB .conj  -- AI 层级原文：动词短语｜根据调查委员会的报告，作出相应的决议
        | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜根据调查委员会的报告
          | ADP "根据", { explanation := "引入本项调查报告，限于决议分句。", value := .term inquiry.report }
          | NOUN  -- AI 层级原文：名词短语｜调查委员会的报告
            | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜调查委员会的
              | NOUN "调查委员会" =>
                  model reportOwner := inquiry.commission =>
                    { explanation := "回指同一句前面的调查委员会。" }
              | PART "的", { explanation := "限定报告来源。", value := .term inquiry.reportOwner }
            | NOUN "报告" =>
                model report : ObjectId := ⟨"cn.constitution.art71.report"⟩ =>
                  { explanation := "报告必须来自本次调查委员会。" }
        | PUNCT "，"
        | VERB "作出" =>
            model decide : ObjectId := ⟨"cn.constitution.art71.decide"⟩ =>
              { explanation := "依本次报告作出决议。" }
        | NOUN  -- AI 层级原文：名词短语｜相应的决议
          | ADJ "相应" .amod =>
              model correspondence : ObjectId := ⟨"cn.constitution.art71.correspondence"⟩ =>
                { explanation := "要求决议与报告相应。" }
          | PART "的", { explanation := "相应性限定决议。", value := .term inquiry.correspondence }
          | NOUN "决议" =>
              model resolution : ObjectId := ⟨"cn.constitution.art71.resolution"⟩ =>
                { explanation := "决议与组织调查是不同动作。" }

    | PUNCT "。"
  | S materials source 71 "2"
    -- AI 层级原文：句子｜调查委员会进行调查的时候，一切有关的国家机关、社会团体和公民都有义务向它提供必要的材料。
    | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜调查委员会进行调查的时候
      | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜调查委员会进行调查的
        | NOUN "调查委员会" =>
            use_term inquiry.investigationCommitteeTerm as commission =>
              { explanation := "承接第一款的调查委员会。" }
        | VERB "进行", { explanation := "时间条件为正在实施本项调查。", value := .term materials.investigate }
        | VERB "调查" =>
            model investigate : ObjectId := ⟨"cn.constitution.art71.investigate"⟩ =>
              { explanation := "调查事实应对应本委员会和本事项。" }
        | PART "的", { explanation := "将调查作为时间条件。", value := .term materials.investigate }
      | NOUN "时候", { explanation := "调查进行期间适用。", value := .term materials.investigate }
    | PUNCT "，"
    | NOUN  -- AI 层级原文：名词短语｜一切有关的国家机关、社会团体和公民
      | DET "一切" =>
          model allSuppliers : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "三类相关主体均在范围内。" }
      | ADJ .adjunction  -- AI 层级原文：形容词短语·修饰｜有关的
        | ADJ "有关" =>
            model relation : ObjectId := ⟨"cn.constitution.art71.relation"⟩ =>
              { explanation := "须与本次调查有联系。" }
        | PART "的", { explanation := "相关性限定后列三类主体。", value := .term materials.relation }
      | NOUN as suppliers  -- AI 层级原文：名词短语｜国家机关、社会团体和公民
        | NOUN "国家机关" =>
            use_term complianceDuty.stateAuthorityTerm =>
              model stateOrgan := complianceDuty.stateOrgans =>
                { explanation := "复用第五条的国家机关类别。" }
        | PUNCT "、", { explanation := "并列国家机关和社会团体。", value := .term materials.suppliers }
        | NOUN "社会团体" =>
            use_term complianceDuty.socialAssociationsTerm as socialGroup =>
              { explanation := "复用第五条的社会团体类别。" }
        | CCONJ "和", { explanation := "接入公民这一并列类别。", value := .term materials.suppliers }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizen := protectListedOwnership.citizen =>
                { explanation := "第三类潜在材料提供者。" }
    | VERB  -- AI 层级原文：动词短语｜都有义务向它提供必要的材料
      | ADV "都", { explanation := "三类相关主体共同承担。", value := .term materials.allSuppliers }
      | VERB "有", { explanation := "表明存在法定义务。", value := .term materials.materialDuty }
      | NOUN "义务" => model materialDuty : NKind := .duty => { explanation := "提供材料是义务。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜向它
        | ADP "向", { explanation := "引出接收材料的机关。", value := .term materials.receiver }
        | PRON "它" => model receiver := materials.commission => { explanation := "回指正在调查的委员会。" }
      | VERB "提供" =>
          model provide : ObjectId := ⟨"cn.constitution.art71.provide"⟩ =>
            { explanation := "向本次调查委员会提供。" }
      | NOUN  -- AI 层级原文：名词短语｜必要的材料
        | ADJ "必要" .amod =>
            model materialNecessity : ObjectId := ⟨"cn.constitution.art71.materialNecessity"⟩ =>
              { explanation := "材料须对本次调查必要。" }
        | PART "的", { explanation := "必要性限定材料。", value := .term materials.materialNecessity }
        | NOUN "材料" =>
            model material : ObjectId := ⟨"cn.constitution.art71.material"⟩ =>
              { explanation := "具体材料须按本次调查核验。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.InvestigationCommittees

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«071-InvestigationCommittees»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitutional.Organization.Authority

namespace VerifiedScope71
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence InvestigationCommittees
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  PrivateProperty.article13,
  CongressStatus.article57,
  InvestigationCommittees.article71]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def committee : ObjectRef := .object ⟨"cn-npcsc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article71] article71).getD []
private def reference := CnLawNational.N.Constitution.S001.i_154.rules ++ CnLawNational.N.Constitution.S001.i_155.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.power, .duty]
private def states : List FactStatus := [.established, .negated, .undetermined]

private def issue : ObjectId := ⟨"issue"⟩
private def inquiryId : ObjectId := ⟨"inquiry"⟩
private def otherId : ObjectId := ⟨"other"⟩
private def board : CnLaw.Objects.ObjectRef := .object ⟨"investigation-board"⟩
private def anotherBoard : CnLaw.Objects.ObjectRef := .object ⟨"another-board"⟩
private def report : ObjectId := ⟨"report"⟩
private def resolution : ObjectId := ⟨"resolution"⟩
private def material : ObjectId := ⟨"record"⟩

private def exported (article : Article Edition Label Bindings) (owner key : Lean.Name)
    (e : Edition) : Option ObjectRef := do
  let db ← (History.registryFor [article]).toOption
  let s ← (db.atEdition (article.key owner) e).toOption
  refAt (← (s.term key).toOption).origin

private def congressAt := exported GeneralPrinciple.article2 `powerOrgans `powerOrgans.npcTerm
private def standingAt := exported CongressStatus.article57 `standing `standing.npcscTerm

example : (congressAt .amended2018 == some
    (.object CnLaw.Semantics.OrganizationAuthority.npcOrgId)) = true := by decide +kernel
example : (standingAt .amended2018 == some
    (.object CnLaw.Semantics.OrganizationAuthority.npcscOrgId)) = true := by decide +kernel

private def inquiries (e : Edition) :
    Option (List ObjectRef × ObjectRef × ObjectId × ObjectId × ObjectId × ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article71.key `inquiry) e).toOption
  let group ← loc s `inquiry.authorities
  let [first,_,second] ← group.children | none
  let bodies ← [first,second].mapM refAt
  guard ((← (← loc s `inquiry.authorization).binding).meaning == some (.modality .power))
  let commission ← refAt (← loc s `inquiry.commission)
  guard (refAt (← loc s `inquiry.reportOwner) == some commission)
  let qualified ← loc s `inquiry.specific
  guard ((← qualified.parent?).id == (← (← loc s `inquiry.question).parent?).id)
  let key := fun k => (loc s k).bind idAt
  return (bodies,commission,← key `inquiry.organizationNecessity,← key `inquiry.specific,
    ← key `inquiry.report,← key `inquiry.correspondence)

#guard History.supportedEditions.all fun e =>
  (inquiries e).any (fun x => x.1 == [npc,committee]) && congressAt e == some npc && standingAt e == some committee

#guard History.supportedEditions.all fun e => (inquiries e).any fun (bodies,_,condition,detail,_,_) =>
  states.all fun necessity =>
    let assessed := fun body caseId question kind =>
      if body == npc && caseId == inquiryId && question == issue &&
          kind == ⟨"cn.constitution.art71.organizationNecessity"⟩ then necessity else .undetermined
    let specific := fun (_ _ : ObjectId) (k : ObjectId) =>
      FactStatus.ofBool (k == ⟨"cn.constitution.art71.specific"⟩)
    let status := fun body caseId => FactStatus.all [FactStatus.ofBool (bodies.contains body),
      assessed body caseId issue condition,specific caseId issue detail]
    status npc inquiryId == necessity && status npc otherId == .undetermined &&
      status board inquiryId == .negated

#guard History.supportedEditions.all fun e => (inquiries e).any fun (bodies,kind,_,_,property,correspondence) =>
  states.all fun reportStatus =>
    let received := fun actor source kind caseId document property =>
      if actor == npc && source == board && kind == (.category ⟨"cn.classification.investigation-body"⟩ ⟨"prc.npc.investigation_committee"⟩) &&
          caseId == inquiryId && document == report && property == ⟨"cn.constitution.art71.report"⟩
      then reportStatus else .undetermined

    let corresponds := fun (_ _ _ : ObjectId) (k : ObjectId) =>
      FactStatus.ofBool (k == ⟨"cn.constitution.art71.correspondence"⟩)
    let status := fun source record => FactStatus.all [FactStatus.ofBool (bodies.contains npc),
      received npc source kind inquiryId record property,
      corresponds inquiryId record resolution correspondence]
    status board report == reportStatus && status anotherBoard report == .undetermined &&
      status board otherId == .undetermined

private def suppliers (e : Edition) : Option (List ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article71.key `materials) e).toOption
  let group ← loc s `materials.suppliers
  let [a,_,b,_,c] ← group.children | none
  guard ((← (← loc s `materials.allSuppliers).binding).meaning == some (.quantifier .universal))
  [a,b,c].mapM idAt

-- The selected roster is independent of an investigation instance.
private def roster : Option (List Nat) := do
  let db ← (History.registryFor [article71]).toOption
  let s ← (db.atEdition (article71.key `materials) .amended2018).toOption
  let [a,_,b,_,c] ← (← loc s `materials.suppliers).children | none
  let named ← [`materials.stateOrgan,`materials.socialGroup,`materials.citizen].mapM (loc s)
  guard ([a.id,b.id,c.id] == named.map (·.id))
  return named.map (·.id)

example : roster.isSome = true := by decide +kernel
#guard History.supportedEditions.all fun e => (suppliers e).any fun xs =>
  xs.length == 3 && xs.eraseDups.length == 3 && xs == [⟨"cn.constitution.art5.stateOrgans"⟩,
    ⟨"cn.constitution.art5.socialAssociations"⟩,⟨"cn.constitution.citizen"⟩]

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article71.key `materials) e).toOption
  let source ← refAt (← loc s `materials.commission)
  let receiver ← refAt (← loc s `materials.receiver)
  let types ← suppliers e
  guard ((← loc s `materials.provide).parent?.map (·.id) == (← loc s `materials.materialDuty).parent?.map (·.id))
  let op ← idAt (← loc s `materials.investigate)
  let relation ← idAt (← loc s `materials.relation)
  let required ← loc s `materials.materialNecessity
  guard ((← (← loc s `materials.materialDuty).binding).meaning == some (.modality .duty) &&
    source == receiver && (← required.parent?).id == (← (← loc s `materials.material).parent?).id)
  let condition ← idAt required
  return states.all fun activeStatus =>
    let category := fun actor kind => FactStatus.ofBool
      (actor == issue && kind == ⟨"cn.constitution.art5.stateOrgans"⟩)
    let active := fun source kind caseId operation =>
      if source == board && kind == (.category ⟨"cn.classification.investigation-body"⟩ ⟨"prc.npc.investigation_committee"⟩) &&
          caseId == inquiryId && operation == ⟨"cn.constitution.art71.investigate"⟩
      then activeStatus else .undetermined
    let necessary := fun record source caseId condition =>
      if (record, source, caseId, condition) ==
          (material, board, inquiryId, ⟨"cn.constitution.art71.materialNecessity"⟩)
      then .established else .undetermined

    let related := fun (_ : ObjectId) (_ : ObjectRef) (_ : ObjectId) (k : ObjectId) =>
      FactStatus.ofBool (k == ⟨"cn.constitution.art71.relation"⟩)
    let status := fun recipient caseId => FactStatus.all [FactStatus.any (types.map (category issue)),
      active board receiver caseId op,related issue board caseId relation,
      FactStatus.ofBool (recipient == board),necessary material board caseId condition]
    status board inquiryId == activeStatus && status anotherBoard inquiryId == .negated &&
      status board otherId == .undetermined) == some true

end VerifiedScope71
CNLAW-END-TESTS -/
