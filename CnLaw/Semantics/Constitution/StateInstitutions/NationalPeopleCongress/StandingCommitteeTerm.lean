import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.TermComparison
import CnLaw.Semantics.Constitution.EditionRegistry
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 旧入口保留范围：中华人民共和国宪法第65条第二至七款（2018年文本）
- 第65条第二至五款：常委会职务类别（已有真实对照的类型模型）；第六、七款：少数民族适当名额、全国人大选举及罢免权限。
- 第66条改由 StandingCommitteeDuration.article66 的原生句法树及通用内核派生；本入口不再提供重复规则。
配套第60条非常情况延任规则；适当性、具体选举事实及连续任职届数另核。

## 组成、任期与个人任职期限
第65条四类组成职务来自明列原文，不根据类别列表推定实际人数；少数民族适当名额是外部认定的开放条件。
全国人大选举并有权罢免常委会组成人员，不向常委会自身转移该权限。
第66条每届任期与全国人大相同，上一届继续履职至下届选出新常委会；
委员长、副委员长的连续任职不得超过两届与普通委员不同。普通委员不适用本条明确两届上限，不意味其他法律无任何限制。
第66条的独立数值及未知事实对照保留于测试夹具。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.LawSource (SourceText)

/-! ## 第65条第二至五款：常委会组成人员的职务类别 -/


def committeeOfficeReading : CnLaw.Interpretation.Reading SourceText where
  source := (constitutionFamily.source .amended2018 65 "2" "委员长，")
  methods := [.literal,.systematic]
  conclusion := "委员长、副委员长、秘书长、委员为常委会所列职务类别；若干人未指定数值。"
  scopeNote := "将明列职务表示为四个类型构造子，不据此推定任职人数或人员身份。"
  supporting := [⟨(constitutionFamily.source .amended2018 65 "3" "副委员长若干人，"),.relatedProvision,"副委员长若干人。"⟩,
    ⟨(constitutionFamily.source .amended2018 65 "4" "秘书长，"),.relatedProvision,"秘书长。"⟩,
    ⟨(constitutionFamily.source .amended2018 65 "5" "委员若干人。"),.relatedProvision,"委员若干人。"⟩]
  assumptions := ["模型用构造子表示职务类别，不将每个构造子当作一个人员。"]
  externalFacts := ["具体人员的实际职务、身份与人数。"]

/-- 第65条所列常委会组成职务类别，与具体机构人员数量和任职资格区分。 -/
@[legal_model, legal_non_action] inductive Office where
  | chair | viceChair | secretaryGeneral | member
  deriving DecidableEq, Repr

/-- 直接绑定四款职务名单并保留逐款来源，使四类职务完整性可以独立核对；不能把四个类别当作四名实际组成人员。 -/
@[legal_model] def committeeOfficeTypeModel : CnLaw.LegalModel (List Office) :=
  ⟨committeeOfficeReading, [.chair,.viceChair,.secretaryGeneral,.member]⟩

@[legal_model] def committeeOfficeTypeMapping : CnLaw.LegalModel.EnumerationMapping committeeOfficeTypeModel :=
  { entries := [("委员长，",[.chair]), ("副委员长若干人",[.viceChair]),
      ("秘书长",[.secretaryGeneral]), ("委员若干人",[.member])] }

/-! ### 模型回归 -/
-- 四款明列职务类型的数量为四，不是人员实有总数。
example : committeeOfficeTypeModel.expected.length = 4 := rfl

/-! ## 第65条第六款：少数民族名额 -/


def committeeMinorityReading : CnLaw.Interpretation.Reading SourceText where
  source := (constitutionFamily.source .amended2018 65 "6" "全国人民代表大会常务委员会组成人员中，应当有适当名额的少数民族代表。")
  methods := [.literal]
  conclusion := "常委会组成人员中应有适当名额的少数民族代表，条文未指定数值。"
  scopeNote := "该常委会的代表名额，不直接沿用全国人大代表最低名额。"
  externalFacts := ["常委会实际组成及名额是否适当的核定。"]

/-- 第65条的少数民族代表名额须结合实际分配认定是否适当，条文未给出固定下限或公式。
只消费已核定的适当性认定，不凭人数或部门最低线自行确定适当。 -/
@[legal_model] def minorityAllocationCompliance (assessment : CnLaw.Organization.FactStatus) :=
  assessment

@[legal_model] def committeeMinorityModelBinding : CnLaw.LegalModel (FactStatus → FactStatus) :=
  ⟨committeeMinorityReading, minorityAllocationCompliance⟩

/-! ### 模型回归 -/
-- 少数民族适当性未认定，不自动确立满足法定适当名额。
example : minorityAllocationCompliance .undetermined = .undetermined := by decide

/-! ## 第65条第七款：选举及罢免常委会组成人员 -/


def committeeElectionReading : CnLaw.Interpretation.Reading SourceText where
  source := (constitutionFamily.source .amended2018 65 "7" "全国人民代表大会选举并有权罢免全国人民代表大会常务委员会的组成人员。")
  methods := [.literal]
  conclusion := "全国人大选举并有权罢免常委会组成人员。"
  scopeNote := "机关与人员关系，不确认个人资格、投票或个案罢免是否有效。"
  externalFacts := ["选举机关、目标及实际行为。"]

/-- 第65条规定全国人大选举常委会组成人员并有权罢免。此处核对机关关系，投票结果另查。
第65条第七款限定全国人大对其常委会成员的选举及罢免关系，不由常委会自身作相同决定。 -/
@[legal_model] def electsOrMayRemoveMembers (elector target : CnLaw.Organization.OrgId) : Bool :=
  elector == CnLaw.Semantics.OrganizationAuthority.npcOrgId &&
    target == CnLaw.Semantics.OrganizationAuthority.npcscOrgId

@[legal_model] def committeeElectionModelBinding : CnLaw.LegalModel (OrgId → OrgId → Bool) :=
  ⟨committeeElectionReading, electsOrMayRemoveMembers⟩

/-! ### 模型回归 -/
-- 全国人大与其常委会符合选举罢免的相对机关关系。
example : electsOrMayRemoveMembers npcOrgId npcscOrgId = true := by decide
-- 将选举罢免者替换为常委会自身不符合本款的机关关系。
example : electsOrMayRemoveMembers npcscOrgId npcscOrgId = false := by decide

/-! ## 第65条各款的实际记录：组成机关、职务数量、适当名额与选举资格
各职务及数量按实际所在款绑定。“若干人”不确定具体人数，单数职务
依此处的文义作一个席位理解，但不保证该职务实际有人任职。 -/

open CnLaw.LegalModel
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model] def committeeComposition : CnLaw.LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 65 "1" "全国人民代表大会常务委员会由下列人员组成："
     methods := [.literal], conclusion := "下列各款规定常委会的组成人员。"
     scopeNote := "统领句只确定组成机关；职务和人数见各款。" },[npcscOrgId]⟩

@[legal_model] def committeeCompositionMapping : EnumerationMapping committeeComposition :=
  { entries := [("全国人民代表大会常务委员会由下列人员组成",[npcscOrgId])] }

@[legal_model, legal_organization_use] def committeeCompositionRefs : OrganizationReferences committeeCompositionMapping :=
  ⟨fun org => some (.organization org)⟩

@[norm_projection] def committeeCompositionProjection : EnumerationProjection committeeComposition :=
  { relation := .composition,actor := "全国人民代表大会常务委员会",prerequisites := []
    decode := fun text => committeeCompositionMapping.decode ("全国人民代表大会常务委员会" ++ text) }

/-- 各类职务的法源数量：some 1 为单数席位读法，none 为明文“若干”
未确定数量；并非缺失核验结果。 -/
@[legal_model] def seatCount : Office → Option Nat
  | .chair | .secretaryGeneral => some 1
  | .viceChair | .member => none

@[legal_model] def seatCountBinding : CnLaw.LegalModel (Office → Option Nat) :=
  ⟨committeeOfficeTypeModel.reading,seatCount⟩

@[legal_model] def chairSeat : CnLaw.LegalModel (List (Office × Option Nat)) :=
  ⟨{ source := constitutionFamily.source .amended2018 65 "2" "委员长，"
     methods := [.literal], conclusion := "本款明列职务及其数量表达。"
     scopeNote := "单数或若干人并非实际任职人数。" },[(.chair,seatCount .chair)]⟩

@[legal_model] def chairSeatMapping : EnumerationMapping chairSeat :=
  { entries := [("委员长",[(.chair,some 1)])] }

@[norm_projection] def chairSeatProjection : EnumerationProjection chairSeat :=
  { relation := .composition, actor := "全国人民代表大会常务委员会", prerequisites := []
    decode := fun text => do
      let office ← text.dropPrefix? "组成人员包括"
      chairSeatMapping.decode office.toString }

@[legal_model] def viceChairSeat : CnLaw.LegalModel (List (Office × Option Nat)) :=
  ⟨{ source := constitutionFamily.source .amended2018 65 "3" "副委员长若干人，"
     methods := [.literal], conclusion := "本款明列职务及其数量表达。"
     scopeNote := "单数或若干人并非实际任职人数。" },[(.viceChair,seatCount .viceChair)]⟩

@[legal_model] def viceChairSeatMapping : EnumerationMapping viceChairSeat :=
  { entries := [("副委员长若干人",[(.viceChair,none)])] }

@[norm_projection] def viceChairSeatProjection : EnumerationProjection viceChairSeat :=
  { relation := .composition, actor := "全国人民代表大会常务委员会", prerequisites := []
    decode := fun text => do
      let office ← text.dropPrefix? "组成人员包括"
      viceChairSeatMapping.decode office.toString }

@[legal_model] def secretaryGeneralSeat : CnLaw.LegalModel (List (Office × Option Nat)) :=
  ⟨{ source := constitutionFamily.source .amended2018 65 "4" "秘书长，"
     methods := [.literal], conclusion := "本款明列职务及其数量表达。"
     scopeNote := "单数或若干人并非实际任职人数。" },[(.secretaryGeneral,seatCount .secretaryGeneral)]⟩

@[legal_model] def secretaryGeneralSeatMapping : EnumerationMapping secretaryGeneralSeat :=
  { entries := [("秘书长",[(.secretaryGeneral,some 1)])] }

@[norm_projection] def secretaryGeneralSeatProjection : EnumerationProjection secretaryGeneralSeat :=
  { relation := .composition, actor := "全国人民代表大会常务委员会", prerequisites := []
    decode := fun text => do
      let office ← text.dropPrefix? "组成人员包括"
      secretaryGeneralSeatMapping.decode office.toString }

@[legal_model] def memberSeat : CnLaw.LegalModel (List (Office × Option Nat)) :=
  ⟨{ source := constitutionFamily.source .amended2018 65 "5" "委员若干人。"
     methods := [.literal], conclusion := "本款明列职务及其数量表达。"
     scopeNote := "单数或若干人并非实际任职人数。" },[(.member,seatCount .member)]⟩

@[legal_model] def memberSeatMapping : EnumerationMapping memberSeat :=
  { entries := [("委员若干人",[(.member,none)])] }

@[norm_projection] def memberSeatProjection : EnumerationProjection memberSeat :=
  { relation := .composition, actor := "全国人民代表大会常务委员会", prerequisites := []
    decode := fun text => do
      let office ← text.dropPrefix? "组成人员包括"
      memberSeatMapping.decode office.toString }

/-- 适当名额要求的主体及法律效果明确，适当程度留给外部认定。 -/
@[legal_model] def minorityRepresentation : CnLaw.LegalModel (List (OrgId × Congress.RepresentationStandard)) :=
  ⟨committeeMinorityModelBinding.reading,[(npcscOrgId,.appropriateness)]⟩

@[legal_model] def minorityRepresentationMapping : EnumerationMapping minorityRepresentation :=
  { entries := [("全国人民代表大会常务委员会组成人员中，应当有适当名额的少数民族代表",[(npcscOrgId,.appropriateness)])] }

@[legal_model, legal_organization_use] def minorityRepresentationRefs : OrganizationReferences minorityRepresentationMapping :=
  ⟨fun (org,_) => some (.organization org)⟩

@[norm_projection] def minorityRepresentationProjection : EnumerationProjection minorityRepresentation :=
  { relation := .duty, actor := "全国人民代表大会常务委员会", prerequisites := []
    quantityConstraint := some "适当名额"
    decode := fun text => do
      guard (text == "组成人员中应当有适当名额的少数民族代表")
      minorityRepresentationMapping.decode "全国人民代表大会常务委员会组成人员中，应当有适当名额的少数民族代表" }

@[legal_model] def committeeElectionRelation : CnLaw.LegalModel (List (OrgId × Action × OrgId)) :=
  ⟨committeeElectionModelBinding.reading,[(npcOrgId,.elect,npcscOrgId),(npcOrgId,.remove,npcscOrgId)]⟩

@[legal_model] def committeeElectionRelationMapping : EnumerationMapping committeeElectionRelation :=
  { entries := [("全国人民代表大会选举并有权罢免全国人民代表大会常务委员会的组成人员",
     [(npcOrgId,.elect,npcscOrgId),(npcOrgId,.remove,npcscOrgId)])] }

@[legal_model, legal_organization_use] def committeeElectionRelationRefs : OrganizationReferences committeeElectionRelationMapping :=
  ⟨fun (_,_,org) => some (.organization org)⟩

@[norm_projection] def committeeElectionRelationProjection : EnumerationProjection committeeElectionRelation :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := fun text => committeeElectionRelationMapping.decode ("全国人民代表大会" ++ text) }

end CnLaw.Semantics.Constitution.StandingCommitteeTerm
