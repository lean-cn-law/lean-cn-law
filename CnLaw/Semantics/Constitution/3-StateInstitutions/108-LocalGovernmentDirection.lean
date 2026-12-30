import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方政府的工作领导与不适当决定的处理 -/
namespace CnLaw.Semantics.Constitution.LocalGovernmentDirection
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article108
  retained_from .enacted1982
  source 108
  where

  | S governmentDirection source "1"
    -- AI 层级原文：句子｜县级以上的地方各级人民政府领导所属各工作部门和下级人民政府的工作，有权改变或者撤销所属各工作部门和下级人民政府的不适当的决定。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民政府
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as rank => { explanation := "政府层级门槛。" }
        | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "含县级。" }
        | PART "的", { explanation := "限制两组职权主体。", value := .term governmentDirection.rank }
      | NOUN "地方各级人民政府" =>
          use_term localOrganization.localGovernmentTerm as actor =>
            { explanation := "不以人大替代。" }
    | VERB
      | VERB as direction  -- AI 层级原文：动词短语｜领导所属各工作部门和下级人民政府的工作
        | VERB "领导" =>
            model lead := StateCouncilPowers.powers.leadBinding35 =>
              { explanation := "对工作行使领导职能。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府的工作
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜所属各工作部门和下级人民政府的
            | NOUN  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府
              | NOUN  -- AI 层级原文：名词短语｜所属各工作部门
                | VERB .adjunction .acl
                  | VERB "所属" =>
                      model attached : ObjectId := ⟨"cn.relation.attachedTo"⟩ =>
                        { explanation := "工作部门须属于该政府。" }
                | NOUN "各工作部门" =>
                    model department : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"cn.organ.governmentDepartment"⟩) =>
                      { explanation := "所属各部门。" }
              | CCONJ "和", { explanation := "两类工作的领导关系。", value := .term governmentDirection.lead }
              | NOUN .conj  -- AI 层级原文：名词短语｜下级人民政府
                | NOUN "下级" .nmod =>
                    model lower : ObjectId := ⟨"cn.relation.subordinateLevel"⟩ =>
                      { explanation := "不擅自收窄成下一级。" }
                | NOUN "人民政府" =>
                    use_term ordinaryLocal.governmentTerm as subordinate =>
                      { explanation := "不是同级政府。" }
            | PART "的" .case, { explanation := "工作归属两类机关。" }
          | NOUN "工作" =>
              model work : ObjectId := ⟨"cn.subject.agencyWork"⟩ =>
                { explanation := "不以领导关系证明已有决定。" }
      | PUNCT "，"
      | VERB .conj as remedyFrames  -- AI 层级原文：动词短语｜有权改变或者撤销所属各工作部门和下级人民政府的不适当的决定
        | AUX "有权" .aux => model mode := (.power : NKind) => { explanation := "职权不等于行使。" }
        | VERB  -- AI 层级原文：动词短语｜改变或者撤销
          | VERB "改变" => model change := countyOversight.change => { explanation := "可改变。" }
          | CCONJ "或者", { explanation := "两种处理方式分别判断。", value := .term countyOversight.choice }
          | VERB "撤销" .conj => model revoke := countyOversight.revoke => { explanation := "可撤销。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府的不适当的决定
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜所属各工作部门和下级人民政府的
            | NOUN  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府
              | NOUN  -- AI 层级原文：名词短语｜所属各工作部门
                | VERB .adjunction .acl
                  | VERB "所属" =>
                      model affiliation := governmentDirection.attached =>
                        { explanation := "决定机关须有所属关系。" }
                | NOUN "各工作部门" =>
                    model unit := governmentDirection.department =>
                      { explanation := "限定决定作出机关。" }
              | CCONJ "和", { explanation := "不适当限定两类机关的决定。", value := .term governmentDirection.mode }
              | NOUN .conj  -- AI 层级原文：名词短语｜下级人民政府
                | NOUN "下级" .nmod =>
                    model subordination := governmentDirection.lower =>
                      { explanation := "不能换成本级。" }
                | NOUN "人民政府" => use_term ordinaryLocal.governmentTerm as government =>
                    { explanation := "下级政府决定。" }
            | PART "的" .case, { explanation := "限定决定的来源。" }
          | ADJ "不适当的" .amod => model defect := countyOversight.defect => { explanation := "不是仅审查抵触。" }
          | NOUN "决定" =>
              model decision := StateCouncilPowers.powers.decisionBinding10 =>
                { explanation := "本句未列命令。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalGovernmentDirection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.QualifiedOwner
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«108-LocalGovernmentDirection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLawNational.N.Constitution.S001.Part002
namespace CheckSelected108
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open LocalGovernmentDirection Tests.InstitutionEvidence CnLawNational.N.Constitution.S001
private def registry108 := (History.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,StateInstitution.article62,StateCouncilPowers.article89,
  LocalInstitutions.article95,LocalCongressStatus.article96,LocalCongressPowers.article99,article108,StateInstitution.article112]).toOption
private def government108 : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
private def department108 : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"cn.organ.governmentDepartment"⟩
private def links108 : List (ObjectRef × ObjectId) :=
  [(department108,⟨"cn.relation.attachedTo"⟩),(government108,⟨"cn.relation.subordinateLevel"⟩)]
private def remedies108 : List Lean.Name := [`governmentDirection.change,`governmentDirection.revoke]
private def ids108 : List ObjectId := [⟨"cn.action.change"⟩,⟨"cn.action.revoke"⟩]
private def lead108 : ObjectId := ⟨"cn.action.lead"⟩
private def form108 : ObjectId := ⟨"cn.qualifier.decision"⟩

#guard Id.run do
  let some rows := Tests.Sources.HistoricalCorpus.checkedSites [article108] article108 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all fun r => r.source.quotation == String.join (i_232.rules.map (·.quote))

private def checkGeometry108 (e : Edition) : Option Bool := do
  let db ← registry108
  let s ← (db.atEdition (article108.key `governmentDirection) e).toOption
  let lead ← loc s `governmentDirection.lead
  let heading ← lead.qualifiedOwnerAction.toOption
  let plans ← remedies108.mapM fun name => do let verb ← loc s name; verb.qualifiedOwnerAction.toOption
  let rank ← loc s `governmentDirection.rank
  let inclusive ← loc s `governmentDirection.inclusive
  let check := fun p : QualifiedOwnerAction s =>
    p.actor.identity == government108 &&
    p.rank.occurrence == rank.id && p.rankRelation.occurrence == inclusive.id &&
    p.owners.map (fun o => (o.issuer.identity,o.relation.identity)) == links108 &&
    p.owners.map (·.role) == [.acl,.nmod]
  guard (check heading && heading.predicate.objectId.toOption == some lead108 && heading.modality.isNone &&
    plans.all (fun p => check p && p.modality == some .power && p.object.identity == .object form108 &&
      p.qualification.any (·.identity == ⟨"cn.qualifier.inappropriate"⟩)) &&
    plans.map (fun p => p.predicate.objectId.toOption) == ids108.map some)
  return s.record.site.source.provision.article == .ordinary 108

#guard History.supportedEditions.all fun e => checkGeometry108 e == some true

-- Same printed source, actual bound postposition now appears on a wrong
-- modifier edge. No selected qualified owner action may inherit that scope.
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry108
  let s ← (db.atEdition (article108.key `governmentDirection) e).toOption
  let inclusive ← loc s `governmentDirection.inclusive
  changedLabel inclusive (fun grammar => {grammar with dependency := some .amod}) fun altered => do
    let action ← loc altered `governmentDirection.change
    return action.qualifiedOwnerAction.toOption.isSome).getD false

#guard Id.run do
  let some db := registry108 | return false
  let .ok s := db.atEdition (article108.key `governmentDirection) .amended2018 | return false
  let some plans := remedies108.mapM (fun name => do let verb ← loc s name; verb.qualifiedOwnerAction.toOption) | return false
  let actor : ObjectId := ⟨"test.government"⟩
  let unit : ObjectId := ⟨"test.department"⟩
  let doc : ObjectId := ⟨"test.doc"⟩
  let defect : ObjectId := ⟨"cn.qualifier.inappropriate"⟩
  let link : ObjectId := ⟨"cn.relation.attachedTo"⟩
  let reading := stated s
  let record := fun key (roles : List (ObjectId × ObjectId)) =>
    (⟨fun role => roles.lookup role, ⟨doc, [], [⟨doc, key, true, ⟨fun d => d == 20201201⟩,
      .recorded reading.source⟩]⟩⟩ : RelationClaims.DatedClaim Nat LawSource.SourceText)
  let rows := [record defect [(⟨"role.decision"⟩,doc),(⟨"role.objectKind"⟩,form108),(⟨"role.issuer"⟩,unit)],
    record link [(⟨"role.superior"⟩,actor),(⟨"role.issuer"⟩,unit),(⟨"role.issuerSystem"⟩,⟨"cn.classification.state-organ"⟩),(⟨"role.kind"⟩,⟨"cn.organ.governmentDepartment"⟩)]]
  let evidence : RelationClaims.EvidenceAt Nat := ⟨20201201,[⟨defect,[reading],[]⟩,⟨link,[reading],[]⟩],rows,fun _ _ => true⟩
  let roles : OwnerEvidenceRoles := {
    actor := ⟨"role.body"⟩, actorSystem := ⟨"role.organSystem"⟩, actorKind := ⟨"role.organKind"⟩,
    rank := ⟨"role.rank"⟩, superior := ⟨"role.superior"⟩, issuer := ⟨"role.issuer"⟩,
    issuerSystem := ⟨"role.issuerSystem"⟩, issuerKind := ⟨"role.kind"⟩,
    document := ⟨"role.decision"⟩, objectKind := ⟨"role.objectKind"⟩ }
  let test (kind : ObjectRef) (document instrument act : ObjectId) :
      Option (NKind × Option Bool × Option Bool × Option Bool) := do
    let [plan] := plans.filter (fun p => p.predicate.objectId.toOption == some act) | none
    let mode ← plan.modality
    let report ← plan.observe ⟨actor,unit,kind,document,instrument,link,roles⟩ evidence
    -- Independent relation and defect records do not establish rank or
    -- either actor's category, so they cannot independently grant power.
    guard (report.applicable == .undetermined)
    return (mode,report.rank,report.relation,report.qualification)
  return test department108 doc form108 ⟨"cn.action.change"⟩ == some (.power,none,some true,some true) &&
    test department108 actor form108 ⟨"cn.action.revoke"⟩ == some (.power,none,some true,none) &&
    test department108 doc ⟨"cn.qualifier.order"⟩ ⟨"cn.action.revoke"⟩ == none &&
    test government108 doc form108 ⟨"cn.action.revoke"⟩ == none

end CheckSelected108
CNLAW-END-TESTS -/
