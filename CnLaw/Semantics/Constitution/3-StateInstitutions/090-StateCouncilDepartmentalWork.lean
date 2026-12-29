import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 部委负责人及部门发文职权

第一款是负责人对本部门工作的职责。第二款的发文权由各部委在本部门权限内依法行使。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article90
  retained_from .enacted1982
  where
  | S departments source 90 "1"
    -- AI 层级原文：句子｜国务院各部部长、各委员会主任负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国务院各部部长、各委员会主任
      | NOUN .adjunction .nmod
        , { description := "国务院分别限定所列部门负责人的所属。", adjunctDistribution := .distributive }
        | PROPN "国务院" => use_term identity.cabinetTerm as cabinet => { explanation := "指第八十五条规定的国务院。" }
      | NOUN  -- AI 层级原文：名词短语｜各部部长、各委员会主任
        | NOUN  -- AI 层级原文：名词短语｜各部部长
          , { description := "负责本部的部长。", syntaxRef := some `ministryHead }
          | NOUN "各部" .nmod =>
              use_term departmentResponsibility.ministryTerm as ministry =>
                { explanation := "国务院各部。" }
          | NOUN "部长" =>
              model minister := departmentResponsibility.ministerOffice =>
                { explanation := "负责本部工作的首长。" }
        | PUNCT "、", { explanation := "按部门类别配对各自负责人。" }
        | NOUN .conj  -- AI 层级原文：名词短语｜各委员会主任
          , { description := "负责本委员会的主任。", syntaxRef := some `commissionHead }
          | NOUN "各委员会" .nmod =>
              use_term departmentResponsibility.commissionTerm as commission =>
                { explanation := "国务院各委员会。" }
          | NOUN "主任" =>
              model director := departmentResponsibility.directorOffice =>
                { explanation := "负责本委员会工作的首长。" }
    | VERB model dutyKind : NKind := .duty
      -- AI 层级原文：动词短语｜负责本部门的工作；召集和主持部务会议或者委员会会议、委务会议，讨论决定本部门工作的重大问题
      | VERB  -- AI 层级原文：动词短语｜负责本部门的工作
        | VERB "负责" =>
            model direct : ObjectId := ⟨"cn.constitution.art90.direct"⟩ =>
              { explanation := "首长负责自己的部门。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本部门的工作
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本部门的
            | DET "本" .det =>
                model own : ObjectId := ⟨"cn.constitution.art90.own"⟩ =>
                  { explanation := "本部门与首长职务实际归属一致。" }
            | NOUN "部门" =>
                model department : ObjectId := ⟨"cn.constitution.art90.department"⟩ =>
                  { explanation := "首长所属部门。" }
            | PART "的", { explanation := "限定工作范围。" }
          | NOUN "工作" => model work : ObjectId := ⟨"cn.constitution.art90.work"⟩ => { explanation := "部门工作。" }
      | PUNCT "；"
      | VERB .conj  -- AI 层级原文：动词短语｜召集和主持部务会议或者委员会会议、委务会议
        | VERB  -- AI 层级原文：动词短语｜召集和主持
          | VERB "召集" =>
              model convene : ObjectId := ⟨"cn.constitution.art90.convene"⟩ =>
                { explanation := "首长召集对应部门会议。" }
          | CCONJ "和", { explanation := "召集、主持都有相同的部门范围。" }
          | VERB "主持" .conj =>
              model chair : ObjectId := ⟨"cn.constitution.art90.chair"⟩ =>
                { explanation := "首长主持对应部门会议。" }
        | NOUN .obj
          | NOUN
            , { description := "部务会议对应本部部长。", pairedWith := some `ministryHead }
            | NOUN "部务会议" =>
                model ministryMeeting : ObjectId := ⟨"cn.constitution.art90.ministryMeeting"⟩ =>
                  { explanation := "各部首长对应的会议。" }
          | CCONJ "或者", { explanation := "与各委员会采用的会议形式相区别。" }
          | NOUN .conj
            | NOUN
              , { description := "委员会会议对应本委员会主任。", pairedWith := some `commissionHead }
              | NOUN "委员会会议" =>
                  model commissionMeeting : ObjectId := ⟨"cn.constitution.art90.commissionMeeting"⟩ =>
                    { explanation := "委员会的会议。" }
            | PUNCT "、", { explanation := "并列两种委员会会议称谓。" }
            | NOUN .conj
              , { description := "委务会议对应本委员会主任。", pairedWith := some `commissionHead }
              | NOUN "委务会议" =>
                  model commissionWorkMeeting : ObjectId := ⟨"cn.constitution.art90.commissionWorkMeeting"⟩ =>
                    { explanation := "委员会工作会议。" }
      | PUNCT "，"
      | VERB .conj  -- AI 层级原文：动词短语｜讨论决定本部门工作的重大问题
        | VERB  -- AI 层级原文：动词短语｜讨论决定
          | VERB "讨论" =>
              model discuss : ObjectId := ⟨"cn.constitution.art90.discuss"⟩ =>
                { explanation := "讨论本部门重大问题。" }
          | VERB "决定" .conj =>
              model decide : ObjectId := ⟨"cn.constitution.art90.decide"⟩ =>
                { explanation := "决定该重大问题。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本部门工作的重大问题
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本部门工作的
            | NOUN .nmod
              | DET "本" .det, { explanation := "重大问题仍限本部门。", value := .term departments.own }
              | NOUN "部门", { explanation := "属于各自部门。", value := .term departments.department }
            | NOUN "工作", { explanation := "工作范围。", value := .term departments.work }
            | PART "的", { explanation := "把重大问题限定在本部门工作内。" }
          | ADJ "重大" .amod =>
              model major : ObjectId := ⟨"cn.constitution.art90.major"⟩ =>
                { explanation := "重大限定问题。" }
          | NOUN "问题" =>
              model issue : ObjectId := ⟨"cn.constitution.art90.issue"⟩ =>
                { explanation := "讨论决定的对象。" }
    | PUNCT "。"
  | S publication source 90 "2"
    -- AI 层级原文：句子｜各部、各委员会根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜各部、各委员会
      | NOUN "各部" => use_term departmentResponsibility.ministryTerm as ministry => { explanation := "国务院各部。" }
      | PUNCT "、", { explanation := "发文主体为两个部门类别。" }
      | NOUN "各委员会" .conj =>
          use_term departmentResponsibility.commissionTerm as commission =>
            { explanation := "国务院各委员会。" }
    | VERB model powerKind : NKind := .power
      -- AI 层级原文：动词短语｜根据法律和国务院的行政法规、决定、命令，在本部门的权限内，发布命令、指示和规章
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜根据法律和国务院的行政法规、决定、命令
        | ADP "根据", { explanation := "引出制定依据。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律和国务院的行政法规、决定、命令
          | NOUN "法律" =>
              use_term constitutionalSupremacy.nationalLawTerm as statute =>
                { explanation := "法律层级。" }
          | CCONJ "和", { explanation := "法律与国务院文书共同处于依据范围。" }
          | NOUN .conj  -- AI 层级原文：名词短语｜国务院的行政法规、决定、命令
            | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国务院的
              , { description := "国务院分别限定后三类文书。", adjunctDistribution := .distributive }
              | PROPN "国务院" =>
                  use_term identity.cabinetTerm as cabinet =>
                    { explanation := "指第八十五条规定的国务院。" }
              | PART "的", { explanation := "后三类文书由国务院制定或发布。" }
            | NOUN "行政法规" =>
                model regulationBasis : ObjectId := ⟨"cn.constitution.art90.regulationBasis"⟩ =>
                  { explanation := "国务院行政法规作为发文依据。" }
            | PUNCT "、", { explanation := "区分三种依据文书。" }
            | NOUN "决定" .conj =>
                model decisionBasis : ObjectId := ⟨"cn.constitution.art90.decisionBasis"⟩ =>
                  { explanation := "国务院决定作为发文依据。" }
            | PUNCT "、", { explanation := "列举第三种依据文书。" }
            | NOUN "命令" .conj =>
                model orderBasis : ObjectId := ⟨"cn.constitution.art90.orderBasis"⟩ =>
                  { explanation := "国务院命令作为发文依据。" }
      | PUNCT "，"
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在本部门的权限内
        | ADP "在", { explanation := "适用范围限定为本部门权限。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜本部门的权限
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本部门的
            | DET "本" .det, { explanation := "只有当前发文主体。" }
            | NOUN "部门" => model department := departments.department =>
                { explanation := "当前发文部门；不预断实际部门身份。" }
            | PART "的", { explanation := "该权限属于发文部门。" }
          | NOUN "权限" =>
              model scope : ObjectId := ⟨"cn.constitution.art90.scope"⟩ =>
                { explanation := "发文要在自身权限内。" }
        | ADP "内" .case, { explanation := "限制权限范围。" }
      | PUNCT "，"
      | VERB "发布" =>
          model issue : ObjectId := ⟨"cn.constitution.art90.issue"⟩ =>
            { explanation := "部门依法发布所列文书。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜命令、指示和规章
        | NOUN "命令" =>
            model order : ObjectId := ⟨"cn.constitution.art90.order"⟩ =>
              { explanation := "部委发布的命令。" }
        | PUNCT "、", { explanation := "列举三种发文类型。" }
        | NOUN "指示" .conj =>
            model instruction : ObjectId := ⟨"cn.constitution.art90.instruction"⟩ =>
              { explanation := "部委发布的指示。" }
        | CCONJ "和", { explanation := "最后一项同属可发布的文种。" }
        | NOUN "规章" .conj =>
            model departmentalRule : ObjectId := ⟨"cn.constitution.art90.rule"⟩ =>
              { explanation := "部委发布的规章。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«090-StateCouncilDepartmentalWork»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»

namespace CheckScope90
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence StateCouncilDepartmentalWork
private def registry90 := (History.registryFor [RuleOfLaw.article5,StateInstitution.article62,StateCouncilIdentity.article85,StateCouncilOrganization.article86,StateCouncilDepartmentalWork.article90]).toOption
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article90] article90).getD []
private def reference := CnLawNational.N.Constitution.S001.i_192.rules ++ CnLawNational.N.Constitution.S001.i_193.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .power]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def ministry : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_ministry"⟩)
private def commission : CnLaw.Objects.ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.sc_commission"⟩)
private def body : CnLaw.Objects.ObjectRef := .object ⟨"a-ministry"⟩
private def first : ObjectId := ⟨"publication-one"⟩
private def other : ObjectId := ⟨"publication-two"⟩

private structure Meeting where
  heads : List (ObjectRef × ObjectId)
  action : ObjectId
  assignments : List (ObjectId × ObjectId)

private def meeting (e : Edition) (key : Lean.Name) : Option Meeting := do
  let db ← registry90
  let s ← (db.atEdition (article90.key `departments) e).toOption
  let f ← (← loc s key).predication.toOption
  guard (f.modality == some .duty)
  let group ← f.subject.projectedGroup
  let heads ← group.members.mapM fun member => do
    let [owner] ← group.modifiersFor member | none
    guard (idAt owner == some ⟨"cn-state-council"⟩)
    return (← refAt (← qualifier member .nmod),← idAt member)
  let mut assignments := []
  if [`departments.convene,`departments.chair].contains key then
    let groups ← f.object.coordination
    for alternative in groups.members do
      for target in pieces alternative do
        let name ← target.node.row.grammar.details.pairedWith
        let head ← (s.syntaxEndpoint name).toOption
        guard (group.members.any fun m => m.id == head.id)
        assignments := assignments ++ [(← idAt head,← idAt target)]
    guard (assignments.length == 3 && assignments.eraseDups == assignments)
  return ⟨heads,← idAt f.predicate,assignments⟩

#guard (meeting .amended2018 `departments.convene).map (·.heads) ==
  some [(ministry,⟨"cn.office.minister"⟩),(commission,⟨"cn.office.commissionDirector"⟩)]
private def allowed90 (key : Lean.Name) (kind : ObjectRef) (office act target : ObjectId) : Bool :=
  (meeting .amended2018 key).any fun result =>
    result.action == act && result.heads.contains (kind,office) && result.assignments.contains (office,target)
#guard allowed90 `departments.convene ministry ⟨"cn.office.minister"⟩ (⟨"cn.constitution.art90.convene"⟩ : ObjectId) (⟨"cn.constitution.art90.ministryMeeting"⟩ : ObjectId)

#guard (meeting .amended2018 `departments.chair).map (fun f =>
  (f.assignments.filter (·.1 == ⟨"cn.office.commissionDirector"⟩)).map (·.2)) ==
  some [⟨"cn.constitution.art90.commissionMeeting"⟩,⟨"cn.constitution.art90.commissionWorkMeeting"⟩]
#guard allowed90 `departments.chair commission ⟨"cn.office.commissionDirector"⟩ (⟨"cn.constitution.art90.chair"⟩ : ObjectId) (⟨"cn.constitution.art90.commissionMeeting"⟩ : ObjectId)
#guard !allowed90 `departments.chair commission ⟨"cn.office.commissionDirector"⟩ (⟨"cn.constitution.art90.chair"⟩ : ObjectId) (⟨"cn.constitution.art90.ministryMeeting"⟩ : ObjectId)
#guard allowed90 `departments.chair commission ⟨"cn.office.commissionDirector"⟩ (⟨"cn.constitution.art90.chair"⟩ : ObjectId) (⟨"cn.constitution.art90.commissionWorkMeeting"⟩ : ObjectId)
#guard !allowed90 `departments.convene ministry ⟨"cn.office.minister"⟩ (⟨"cn.constitution.art90.convene"⟩ : ObjectId) (⟨"cn.constitution.art90.commissionMeeting"⟩ : ObjectId)
#guard !allowed90 `departments.convene ministry ⟨"cn.office.commissionDirector"⟩ (⟨"cn.constitution.art90.convene"⟩ : ObjectId) (⟨"cn.constitution.art90.ministryMeeting"⟩ : ObjectId)

#guard History.supportedEditions.all fun e =>
  [`departments.direct,`departments.convene,`departments.chair,`departments.discuss,`departments.decide].all fun key =>
    (meeting e key).any fun f =>
      f.heads == [(ministry,⟨"cn.office.minister"⟩),(commission,⟨"cn.office.commissionDirector"⟩)] &&
      (![`departments.convene,`departments.chair].contains key || f.assignments.length == 3)

private def publicationGeometry90? (e : Edition) :
    Option (List ObjectRef × ObjectId × ObjectId × List ObjectId × ObjectId × List ObjectId) := do
  let db ← registry90
  let s ← (db.atEdition (article90.key `publication) e).toOption
  let frame ← (← loc s `publication.issue).predication.toOption
  guard (frame.modality == some .power && idAt frame.predicate == some ⟨"cn.constitution.art90.issue"⟩)
  let kinds ← (pieces frame.subject).mapM refAt
  let forms ← (pieces frame.object).mapM idAt
  let parts ← (← frame.predicate.parent?).children
  let [basis,scope] := parts.filter (·.node.row.grammar.dependency == some .advmod) | none
  guard (basis.id != scope.id)
  let [law,otherActs] := (← (← basis.role .obl).coordination).members | none
  let acts ← otherActs.coordination
  let [owner] := acts.modifiers | none
  guard ((law.role .nmod).isNone && acts.members.length == 3)
  for item in acts.members do
    guard ((← acts.modifiersFor item).map (·.id) == [owner.id])
  let limit ← scope.role .obl
  guard (idAt (← qualifier limit .nmod) == some ⟨"cn.constitution.art90.department"⟩)
  return (kinds,← idAt owner,← idAt law,← acts.members.mapM idAt,← idAt limit,forms)

private def actualPublication90? := publicationGeometry90? .amended2018
#guard actualPublication90? == some
  ([ministry,commission], ⟨"cn-state-council"⟩, (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId),
    [(⟨"cn.constitution.art90.regulationBasis"⟩ : ObjectId), (⟨"cn.constitution.art90.decisionBasis"⟩ : ObjectId), (⟨"cn.constitution.art90.orderBasis"⟩ : ObjectId)],
    (⟨"cn.constitution.art90.scope"⟩ : ObjectId), [(⟨"cn.constitution.art90.order"⟩ : ObjectId),(⟨"cn.constitution.art90.instruction"⟩ : ObjectId),(⟨"cn.constitution.art90.rule"⟩ : ObjectId)]) &&
  (⟨"cn.constitution.art90.order"⟩ : ObjectId) != (⟨"cn.constitution.art90.orderBasis"⟩ : ObjectId)
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018].all fun edition =>
  publicationGeometry90? edition == actualPublication90?

-- The observations remain independent case evidence. The legal inputs
-- above are taken exclusively from the selected source frame.
private def applies90 (publisher kind : ObjectRef) (event form : ObjectId)
    (belongs : ObjectRef → ObjectId → ObjectRef → FactStatus)
    (within : ObjectRef → ObjectId → ObjectId → ObjectId → FactStatus)
    (basedOn : ObjectRef → ObjectId → ObjectId → ObjectId → List ObjectId → FactStatus) :
    FactStatus :=
  match actualPublication90? with
  | none => .undetermined
  | some (kinds,cabinet,statute,acts,scope,forms) =>
    FactStatus.all [.ofBool (kinds.contains kind && forms.contains form),
      belongs publisher cabinet kind, within publisher event scope form,
      basedOn publisher event statute cabinet acts]
#guard states.all fun state =>
  let belongs := fun actor council kind =>
    FactStatus.ofBool ((actor,council,kind) == (body,⟨"cn-state-council"⟩,ministry))
  let within := fun actor event scope form =>
    if (actor,event,scope,form) == (body,first,(⟨"cn.constitution.art90.scope"⟩ : ObjectId),(⟨"cn.constitution.art90.instruction"⟩ : ObjectId)) then state else .undetermined
  let basedOn := fun actor event statute council forms =>
    if (actor,event,statute,council,forms) ==
      (body,first,(⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId),⟨"cn-state-council"⟩,
        [(⟨"cn.constitution.art90.regulationBasis"⟩ : ObjectId),(⟨"cn.constitution.art90.decisionBasis"⟩ : ObjectId),(⟨"cn.constitution.art90.orderBasis"⟩ : ObjectId)])
    then .established else .undetermined
  applies90 body ministry first (⟨"cn.constitution.art90.instruction"⟩ : ObjectId) belongs within basedOn == state &&
  applies90 body ministry other (⟨"cn.constitution.art90.instruction"⟩ : ObjectId) belongs within basedOn == .undetermined &&
  applies90 body commission first (⟨"cn.constitution.art90.instruction"⟩ : ObjectId) belongs within basedOn == .negated &&
  applies90 body ministry first (⟨"cn.constitution.art90.orderBasis"⟩ : ObjectId) belongs within basedOn == .negated
end CheckScope90
CNLAW-END-TESTS -/
