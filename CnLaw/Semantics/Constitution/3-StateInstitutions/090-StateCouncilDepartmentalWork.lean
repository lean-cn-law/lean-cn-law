import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»

/-!
# 部委负责人及部门发文职权

第一款是负责人对本部门工作的职责。第二款的发文权由各部委在本部门权限内依法行使。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateCouncilIdentity (identity)
open CnLaw.Semantics.Constitution.StateCouncilOrganization (departmentResponsibility councilResponsibility)
open CnLaw.Semantics.Constitution.RuleOfLaw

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
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«090-StateCouncilDepartmentalWork»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.StateCouncilDepartmentalWork
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article90.reviewProjection.get.sentences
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
private def selected90? (edition : CnLaw.Semantics.Constitution.Edition) (key : Lean.Name) :
    Option NativeSentenceSource := do
  let [source] := (article90.nativeSourcesAt edition).filter
    (fun source => (source.tree.fieldOccurrence? key).isSome) | none
  if source.hasSelectedProvision && source.tree.matchesReading source.reading then some source else none

private def heads90? (source : NativeSentenceSource) (key : Lean.Name) :
    Option (List (ObjectRef × ObjectId)) := do
  let frame ← source.nativeFrameFor? key
  let subject ← frame.argumentAt? .nsubj
  subject.nominalStructure.mapM fun member => do
    let head ← member.headBinding
    let [owner] := member.attachments.filterMap (fun edge => do
      guard (edge.governedSource == head.source && edge.role == .nmod)
      let some (.bound binding) := edge.facet | none
      let some (.category system category) := binding.reference? | none
      return ObjectRef.category system category) | none
    return (owner, ← head.value)

private def canLead90 (source : NativeSentenceSource) (key : Lean.Name)
    (kind : ObjectRef) (office act meeting : ObjectId) : Bool :=
  ((do
    let frame ← source.nativeFrameFor? key
    let heads ← heads90? source key
    let linked ← source.associatedNominalMembers? key .nsubj .obj
    return frame.predicate == some act && heads.contains (kind, office) &&
      linked.any (fun pair => pair.left.value == some office && pair.right.value == some meeting)
    : Option Bool).getD false)

private def meeting90? : Option NativeSentenceSource := selected90? .amended2018 ``departments.convene
#guard (meeting90?.bind (fun source => heads90? source ``departments.convene)) ==
  some [(ministry,⟨"cn.office.minister"⟩),(commission,⟨"cn.office.commissionDirector"⟩)]
private def allowed90 (key : Lean.Name) (kind : ObjectRef) (office act meeting : ObjectId) : Bool :=
  meeting90?.any (fun source => canLead90 source key kind office act meeting)
#guard allowed90 ``departments.convene ministry ⟨"cn.office.minister"⟩ departments.convene departments.ministryMeeting
#guard (meeting90?.bind (fun source => do
  let pairs ← source.associatedNominalMembers? ``departments.chair .nsubj .obj
  (pairs.filter (fun pair => pair.left.value == some departments.director)).mapM (·.right.value))) ==
  some [departments.commissionMeeting, departments.commissionWorkMeeting]
#guard allowed90 ``departments.chair commission ⟨"cn.office.commissionDirector"⟩ departments.chair departments.commissionMeeting
#guard !allowed90 ``departments.chair commission ⟨"cn.office.commissionDirector"⟩ departments.chair departments.ministryMeeting
#guard allowed90 ``departments.chair commission ⟨"cn.office.commissionDirector"⟩ departments.chair departments.commissionWorkMeeting
#guard !allowed90 ``departments.convene ministry ⟨"cn.office.minister"⟩ departments.convene departments.commissionMeeting
#guard !allowed90 ``departments.convene ministry ⟨"cn.office.commissionDirector"⟩ departments.convene departments.ministryMeeting
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (selected90? edition ``departments.direct).any fun source =>
    ([``departments.direct, ``departments.convene, ``departments.chair,
      ``departments.discuss, ``departments.decide].all fun key =>
      heads90? source key == some [(ministry, departments.minister), (commission, departments.director)]) &&
    (source.associatedNominalMembers? ``departments.convene .nsubj .obj).any (fun pairs => pairs.length == 3) &&
    (source.associatedNominalMembers? ``departments.chair .nsubj .obj).any (fun pairs => pairs.length == 3)
private def publicationGeometry90? (source : NativeSentenceSource) :
    Option (List ObjectRef × ObjectId × ObjectId × List ObjectId × ObjectId × List ObjectId) := do
  let frame ← source.nativeFrameFor? ``publication.issue
  guard (frame.predicate == some publication.issue &&
    (frame.scopedModalities.map (·.value)).eraseDups == [.power])
  let publishers ← frame.memberBindingsAt? .nsubj
  let kinds ← publishers.mapM (·.reference?)
  let forms ← frame.membersAt? .obj
  let modifiers := frame.arguments.filter (·.role == .advmod)
  let [basis] := modifiers.filter (fun arg =>
    arg.nominalStructure.any (fun member => member.headBinding.any (·.value == some publication.statute))) | none
  let [scope] := modifiers.filter (fun arg =>
    arg.nominalStructure.any (fun member => member.headBinding.any (·.value == some publication.scope))) | none
  guard (basis.source != scope.source && modifiers.length == 2)
  let [law, regulation, decision, order] := basis.nominalStructure | none
  let statute ← law.headBinding.bind (·.value)
  let acts ← [regulation, decision, order].mapM (fun member => member.headBinding.bind (·.value))
  let owners : List (SourceBinding (Option ObjectId)) ←
    [regulation, decision, order].mapM (fun member => member.ownerAlong? [.nmod])
  let [cabinet] := owners.eraseDups | none
  let cabinetId ← cabinet.value
  guard ((law.ownerAlong? [.nmod]).isNone)
  let [scopeMember] := scope.nominalStructure | none
  let scopeId ← scopeMember.headBinding.bind (·.value)
  guard ((scopeMember.ownerAlong? [.nmod]).any (·.value == some publication.department))
  return (kinds,cabinetId,statute,acts,scopeId,forms)

private def publication90? : Option NativeSentenceSource := selected90? .amended2018 ``publication.issue
private def actualPublication90? := publication90?.bind publicationGeometry90?
#guard actualPublication90? == some
  ([ministry,commission], ⟨"cn-state-council"⟩, publication.statute,
    [publication.regulationBasis, publication.decisionBasis, publication.orderBasis],
    publication.scope, [publication.order,publication.instruction,publication.departmentalRule]) &&
  publication.order != publication.orderBasis
#guard [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018].all fun edition =>
  (selected90? edition ``publication.issue).bind publicationGeometry90? == actualPublication90?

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
    if (actor,event,scope,form) == (body,first,publication.scope,publication.instruction) then state else .undetermined
  let basedOn := fun actor event statute council forms =>
    if (actor,event,statute,council,forms) ==
      (body,first,publication.statute,⟨"cn-state-council"⟩,
        [publication.regulationBasis,publication.decisionBasis,publication.orderBasis])
    then .established else .undetermined
  applies90 body ministry first publication.instruction belongs within basedOn == state &&
  applies90 body ministry other publication.instruction belongs within basedOn == .undetermined &&
  applies90 body commission first publication.instruction belongs within basedOn == .negated &&
  applies90 body ministry first publication.orderBasis belongs within basedOn == .negated

CNLAW-END-TESTS -/
