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
    | NOUN  -- AI 层级原文：名词短语｜县级以上的地方各级人民政府
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as rank => { explanation := "政府层级门槛。" }
        | ADP "以上" => model inclusive := localStanding.inclusive => { explanation := "含县级。" }
        | PART "的", { explanation := "限制两组职权主体。", value := .term governmentDirection.rank }
      | NOUN "地方各级人民政府" =>
          use_term localOrganization.localGovernmentTerm as actor =>
            { explanation := "不以人大替代。" }
    | VERB  -- AI 层级原文：动词短语｜领导所属各工作部门和下级人民政府的工作
      | VERB "领导" =>
          model lead := StateCouncilPowers.powers.leadBinding35 =>
            { explanation := "对工作行使领导职能。" }
      | NOUN  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府的工作
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜所属各工作部门和下级人民政府的
          | NOUN as agencies  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府
            | NOUN  -- AI 层级原文：名词短语｜所属各工作部门
              | VERB "所属" .acl =>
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
      , { formalization := fun node =>
          model direction :=
            (governmentDirection.inclusive, governmentDirection.rank, governmentDirection.actor,
              governmentDirection.lead, governmentDirection.agencies, governmentDirection.work) => node }
    | PUNCT "，"
    | VERB .conj  -- AI 层级原文：动词短语｜有权改变或者撤销所属各工作部门和下级人民政府的不适当的决定
      | AUX "有权" => model mode := (.power : NKind) => { explanation := "职权不等于行使。" }
      | VERB as remedies  -- AI 层级原文：动词短语｜改变或者撤销
        | VERB "改变" => model change := countyOversight.change => { explanation := "可改变。" }
        | CCONJ "或者", { explanation := "两种处理方式分别判断。", value := .term countyOversight.choice }
        | VERB "撤销" .conj => model revoke := countyOversight.revoke => { explanation := "可撤销。" }
      | NOUN  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府的不适当的决定
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜所属各工作部门和下级人民政府的
          | NOUN as issuers  -- AI 层级原文：名词短语｜所属各工作部门和下级人民政府
            | NOUN  -- AI 层级原文：名词短语｜所属各工作部门
              | VERB "所属" .acl =>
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
      , { formalization := fun node =>
          model competenceAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) actor issuer link (kind : ObjectRef) document form act => do
              let .category sys cat := governmentDirection.actor | none
              let .category issuerSystem issuerKind := kind | none
              if governmentDirection.issuers.contains (link, kind) && governmentDirection.remedies.contains act &&
                form == governmentDirection.decision then
                some (governmentDirection.mode,
                  facts.answer governmentDirection.inclusive [(⟨"role.body"⟩, actor),
                    (⟨"role.organSystem"⟩, sys), (⟨"role.organKind"⟩, cat),
                    (⟨"role.rank"⟩, governmentDirection.rank)],
                  facts.answer link [(⟨"role.superior"⟩, actor), (⟨"role.issuer"⟩, issuer), (⟨"role.issuerSystem"⟩, issuerSystem), (⟨"role.kind"⟩, issuerKind)],
                  facts.answer governmentDirection.defect [(⟨"role.decision"⟩, document),
                    (⟨"role.objectKind"⟩, form), (⟨"role.issuer"⟩, issuer)])
              else none) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalGovernmentDirection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«108-LocalGovernmentDirection»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalGovernmentDirection
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article108.reviewProjection.sentences
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all fun r => String.join r.tree.tokens == String.join (i_232.rules.map (·.quote))
#guard
  let expected : List (ObjectId × ObjectRef) :=
    [(⟨"cn.relation.attachedTo"⟩, .category ⟨"cn.classification.state-organ"⟩ ⟨"cn.organ.governmentDepartment"⟩),
     (⟨"cn.relation.subordinateLevel"⟩, .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩)]
  governmentDirection.issuers == expected && governmentDirection.agencies == expected &&
    governmentDirection.actor == .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩ &&
    governmentDirection.lead == ⟨"cn.action.lead"⟩ &&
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
  let test := governmentDirection.competenceAt ⟨20201201, [⟨defect, [reading], []⟩,
    ⟨link, [reading], []⟩], rows, fun _ _ => true⟩ actor unit link
  test department doc form ⟨"cn.action.change"⟩ == some (.power, none, some true, some true) &&
    test department actor form ⟨"cn.action.revoke"⟩ == some (.power, none, some true, none) &&
    test department doc ⟨"cn.qualifier.order"⟩ ⟨"cn.action.revoke"⟩ == none &&
    test (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩) doc form ⟨"cn.action.revoke"⟩ == none
CNLAW-END-TESTS -/
