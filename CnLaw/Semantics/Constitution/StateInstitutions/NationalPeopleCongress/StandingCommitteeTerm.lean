import CnLaw.Kernel.LawSource.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 2018年修正宪法第65、66条。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.StandingCommitteeTerm

/-! ## 已核对法源 -/

@[legal_source] def source2018Art65p6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"6"⟩
  quotation := "全国人民代表大会常务委员会组成人员中，应当有适当名额的少数民族代表。"

@[legal_source] def source2018Art65p7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨65,0⟩,"7"⟩
  quotation := "全国人民代表大会选举并有权罢免全国人民代表大会常务委员会的组成人员。"

@[legal_source] def source2018Art66p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨66,0⟩,"1"⟩
  quotation := "全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。"

@[legal_source] def source2018Art66p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨66,0⟩,"2"⟩
  quotation := "委员长、副委员长连续任职不得超过两届。"


inductive Office where
  | chair | viceChair | secretaryGeneral | member
  deriving DecidableEq, Repr

/-- 第65条的少数民族代表名额须结合实际分配认定是否适当，条文未给出固定下限或公式。 -/
@[legal_model] def minorityAllocationCompliance (assessment : CnLaw.Organization.FactStatus) :=
  assessment

/-- 第65条规定全国人大选举常委会组成人员并有权罢免。此处核对机关关系，投票结果另查。 -/
@[legal_model] def electsOrMayRemoveMembers (elector target : CnLaw.Organization.OrgId) : Bool :=
  elector == CnLaw.Semantics.OrganizationAuthority.npcOrgId &&
    target == CnLaw.Semantics.OrganizationAuthority.npcscOrgId

/-- 第66条第一款以相应全国人大的届期为输入；届期可能依第60条延长。 -/
@[legal_model] def sameTerm (committeeTerm congressTerm : Nat) : Bool := committeeTerm == congressTerm

/-- 上一届常委会行使职权至下届全国人大选出新的常委会为止；证据须对应该次选举。 -/
@[legal_model] def outgoingContinues (nextCongressElectedNewCommittee : CnLaw.Organization.FactStatus) :=
  nextCongressElectedNewCommittee.not

/-- 第66条第二款的连续任职限制适用于委员长、副委员长。 -/
@[legal_model] def withinConsecutiveLimit (office : Office) (terms : Nat) : Option Bool :=
  match office with
  | .chair | .viceChair => some (terms ≤ 2)
  | .secretaryGeneral | .member => none


/-! ## 法源与实质模型绑定 -/

@[law_binding] def committeeMinorityModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art65p6 (minorityAllocationCompliance)

@[law_binding] def committeeElectionModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art65p7 (electsOrMayRemoveMembers)

@[law_binding] def committeeTermModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art66p1 ((sameTerm, outgoingContinues))

@[law_binding] def committeeTermLimitModelBinding :=
  CnLaw.LawSource.ValueBinding.ofSource source2018Art66p2 (withinConsecutiveLimit)

end CnLaw.Semantics.Constitution.StandingCommitteeTerm
