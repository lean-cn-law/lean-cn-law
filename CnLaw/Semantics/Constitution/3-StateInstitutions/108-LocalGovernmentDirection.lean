import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»

/-! # 地方政府的工作领导与不适当决定的处理 -/
namespace CnLaw.Semantics.Constitution.LocalGovernmentDirection
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.LocalCongressPowers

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
            | PART "的", { explanation := "工作归属两类机关。", value := .term governmentDirection.lead }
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
            | PART "的", { explanation := "限定决定的来源。", value := .term governmentDirection.decision }
          | ADJ "不适当的" .amod => model defect := countyOversight.defect => { explanation := "不是仅审查抵触。" }
          | NOUN "决定" =>
              model decision := StateCouncilPowers.powers.decisionBinding10 =>
                { explanation := "本句未列命令。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalGovernmentDirection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.BranchEvents
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«108-LocalGovernmentDirection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalGovernmentDirection
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article108.reviewProjection.get.sentences
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all fun r => String.join r.tree.tokens == String.join (i_232.rules.map (·.quote))
private def referenceOf (binding : SourceBinding (Option ObjectId)) : Option ObjectRef :=
  binding.referent.orElse (fun _ => binding.value.map ObjectRef.object)

#guard
  let system : ObjectId := ⟨"cn.classification.state-organ"⟩
  let expected : List (ObjectRef × ObjectId) :=
    [(.category system ⟨"cn.organ.governmentDepartment"⟩,⟨"cn.relation.attachedTo"⟩),
     (.category system ⟨"prc.local_people_government"⟩,⟨"cn.relation.subordinateLevel"⟩)]
  let actor : ObjectRef := .category system ⟨"prc.local_people_government"⟩
  let rolesValid := fun frame : SourcePredicateFrame =>
    frame.subjectBinding?.bind referenceOf == some actor &&
      (frame.argumentAt? .obj).any (fun arg =>
        match arg.nominalStructure with
        | [geometry] => geometry.headBinding.any (fun head =>
          (governmentDirection.syntax.qualifiedAlternatives? arg head .nmod).any (fun members =>
            members.length == expected.length &&
              (members.zip expected).all (fun (member, owner, link) =>
                member.headBinding.bind referenceOf == some owner &&
                  member.attachments.any (fun edge =>
                    (match edge.facet with | some (.bound binding) => binding.value == some link | _ => false)))))
        | _ => false)
  governmentDirection.direction.predicate == some ⟨"cn.action.lead"⟩ &&
    rolesValid governmentDirection.direction &&
    governmentDirection.remedyFrames.map (·.predicate) ==
      [some ⟨"cn.action.change"⟩,some ⟨"cn.action.revoke"⟩] &&
    governmentDirection.remedyFrames.all (fun f =>
      rolesValid f && f.modality? == some .power &&
      f.membersAt? .obj == some [⟨"cn.qualifier.decision"⟩]) &&
    governmentDirection.model.reading.source.provision.article == .ordinary 108

#guard
  let actor : ObjectId := ⟨"test.government"⟩
  let unit : ObjectId := ⟨"test.department"⟩
  let doc : ObjectId := ⟨"test.doc"⟩
  let form : ObjectId := ⟨"cn.qualifier.decision"⟩
  let defect : ObjectId := ⟨"cn.qualifier.inappropriate"⟩
  let link : ObjectId := ⟨"cn.relation.attachedTo"⟩
  let department : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"cn.organ.governmentDepartment"⟩)
  let reading := governmentDirection.model.reading
  let record := fun key (roles : List (ObjectId × ObjectId)) =>
    (⟨fun role => roles.lookup role, ⟨doc, [], [⟨doc, key, true, ⟨fun d => d == 20201201⟩,
      .recorded reading.source⟩]⟩⟩ : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText)
  let rows := [record defect [(⟨"role.decision"⟩, doc), (⟨"role.objectKind"⟩, form), (⟨"role.issuer"⟩, unit)],
    record link [(⟨"role.superior"⟩, actor), (⟨"role.issuer"⟩, unit), (⟨"role.issuerSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.kind"⟩, ⟨"cn.organ.governmentDepartment"⟩)]]
  let evidence : RelationClaims.EvidenceAt Nat := ⟨20201201,[⟨defect,[reading],[]⟩,⟨link,[reading],[]⟩],rows,fun _ _ => true⟩
  let test (kind : ObjectRef) (document instrument act : ObjectId) :
      Option (NKind × Option Bool × Option Bool × Option Bool) := do
    let query := governmentDirection.remedyFrames.query
    let selection : QualifiedPredicateBranchCase :=
      { argumentRole := .obj, qualificationRole := .nmod,
        qualification :=
          { candidate := unit,
            member := fun binding _ => FactStatus.ofBool (referenceOf binding == some kind),
            modifier := fun _ binding _ => FactStatus.ofBool (binding.value == some link),
            predicate := fun _ frame _ => FactStatus.ofBool (frame.predicate == some link) } }
    let actual ← selection.select query (some act)
    let modality ← actual.frame.modality?
    guard (actual.frame.membersAt? .obj == some [instrument])
    let rank := query.evaluate ({
      evidence := evidence
      sourceRoles := [
        ⟨⟨"role.organSystem"⟩,[.subject],.system⟩,
        ⟨⟨"role.organKind"⟩,[.subject],.kind⟩,
        ⟨⟨"role.rank"⟩,[.argument .nsubj [.nmod]],.identity⟩]
      observedRoles := [(⟨"role.body"⟩,actor)]
      predicate := some act
      premise := some (.argument .nsubj [.nmod,.nmod]) } : PredicateEventCase Nat)
    let relation := query.evaluate ({
      selection := selection, evidence := evidence
      sourceRoles := [
        ⟨⟨"role.issuerSystem"⟩,[.qualifiedMember],.system⟩,
        ⟨⟨"role.kind"⟩,[.qualifiedMember],.kind⟩]
      observedRoles := [(⟨"role.superior"⟩,actor),(⟨"role.issuer"⟩,unit)]
      predicate := some act
      premise := some (.qualifiedMemberOwner [.acl]) } : QualifiedBranchEventCase Nat)
    let unsuitable := query.evaluate ({
      evidence := evidence
      sourceRoles := [⟨⟨"role.objectKind"⟩,[.argument .obj],.identity⟩]
      observedRoles := [(⟨"role.decision"⟩,document),(⟨"role.issuer"⟩,unit)]
      predicate := some act
      premise := some (.argument .obj [.amod]) } : PredicateEventCase Nat)
    return (modality,rank,relation,unsuitable)
  test department doc form ⟨"cn.action.change"⟩ == some (.power, none, some true, some true) &&
    test department actor form ⟨"cn.action.revoke"⟩ == some (.power, none, some true, none) &&
    test department doc ⟨"cn.qualifier.order"⟩ ⟨"cn.action.revoke"⟩ == none &&
    test (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩) doc form ⟨"cn.action.revoke"⟩ == none
CNLAW-END-TESTS -/
