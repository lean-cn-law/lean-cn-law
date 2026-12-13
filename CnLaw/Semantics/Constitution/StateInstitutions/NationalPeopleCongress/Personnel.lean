import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 1982年宪法2018年修正本，第62条第四至九项与第63条第一至六项。
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.Personnel

/-! ## 已核对法源 -/

@[legal_source] def source2018Art62p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（四）选举中华人民共和国主席、副主席；"

@[legal_source] def source2018Art62p1Item5 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"

@[legal_source] def source2018Art62p1Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"

@[legal_source] def source2018Art62p1Item7 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（七）选举国家监察委员会主任；"

@[legal_source] def source2018Art62p1Item8 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（八）选举最高人民法院院长；"

@[legal_source] def source2018Art62p1Item9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（九）选举最高人民检察院检察长；"

@[legal_source] def source2018Art63p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（一）中华人民共和国主席、副主席；"

@[legal_source] def source2018Art63p1Item2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"

@[legal_source] def source2018Art63p1Item3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（三）中央军事委员会主席和中央军事委员会其他组成人员；"

@[legal_source] def source2018Art63p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（四）国家监察委员会主任；"

@[legal_source] def source2018Art63p1Item5 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（五）最高人民法院院长；"

@[legal_source] def source2018Art63p1Item6 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨63,0⟩,"1"⟩
  quotation := "（六）最高人民检察院检察长。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_model] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

@[legal_model] inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

@[legal_model] inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。 -/
@[legal_model] structure Power where
  actor : OrgId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

@[legal_model] def selection (office : Office) : Power :=
  match office with
  | .premier => ⟨npcOrgId, .decideNominee, office, some .president⟩
  | .vicePremier | .stateCouncillor | .minister | .commissionDirector | .auditorGeneral | .secretaryGeneral =>
    ⟨npcOrgId, .decideNominee, office, some .premier⟩
  | .militaryMember => ⟨npcOrgId, .decideNominee, office, some .militaryChair⟩
  | .president | .vicePresident | .militaryChair | .courtPresident | .procuratorGeneral =>
    ⟨npcOrgId, .elect, office, none⟩
  | .supervisionDirector => ⟨Congress.Function.electSupervisionDirector.holder, .elect, office, none⟩

@[legal_model] def removal (office : Office) : Power := ⟨npcOrgId, .remove, office, none⟩

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。 -/
@[legal_model] def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment


/-! ## 法源与实质模型绑定 -/

@[law_binding] def selectionRouteModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art62p1Item4 [source2018Art62p1Item5, source2018Art62p1Item6, source2018Art62p1Item7, source2018Art62p1Item8, source2018Art62p1Item9] ((selection, Power.nominationEvidence))

@[law_binding] def removalRouteModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art63p1Item1 [source2018Art63p1Item2, source2018Art63p1Item3, source2018Art63p1Item4, source2018Art63p1Item5, source2018Art63p1Item6] (removal)

end CnLaw.Semantics.Constitution.Personnel
