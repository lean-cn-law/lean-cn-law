import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-! 2018年第67条第9至13项。法院、检察院人事条款在2004年为第11、12项。此处核验明列职权，具体任免结果另查。 -/
namespace CnLaw.Semantics.Constitution.CommitteePersonnel

/-! ## 已核对法源 -/

@[legal_source] def source2018Art67p1Item10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"

@[legal_source] def source2018Art67p1Item11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；"

@[legal_source] def source2018Art67p1Item12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十二）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"

@[legal_source] def source2018Art67p1Item13 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十三）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"

@[legal_source] def source2004Art67p1Item9 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨67,0⟩,"1"⟩
  quotation := "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"

@[legal_source] def source2004Art67p1Item10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨67,0⟩,"1"⟩
  quotation := "（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"

@[legal_source] def source2004Art67p1Item11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨67,0⟩,"1"⟩
  quotation := "（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"

@[legal_source] def source2004Art67p1Item12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨67,0⟩,"1"⟩
  quotation := "（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 法源声明 -/

@[legal_source] def cabinetRouteSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"

/-! ## 形式化模型 -/

@[legal_model] inductive Office where
  | cabinet (office : Personnel.Office) | militaryOtherMember
  | supervisionDeputy | supervisionMember | courtDeputy | judge | judicialCommittee | militaryCourtHead
  | procuratorDeputy | procurator | procuratorialCommittee | militaryProcuratorHead | provincialProcuratorHead
  deriving DecidableEq, Repr

@[legal_model] inductive Basis where
  | nomination (byWhom : Personnel.Nominator)
  | submission (byWhom : Personnel.Office)
  | provincialAppointmentOrRemoval
  deriving DecidableEq, Repr

@[legal_model] inductive Action where | decideCandidate | appointOrRemove | approveAppointmentOrRemoval
  deriving DecidableEq, Repr

@[legal_model] structure Route where
  item : Nat
  action : Action
  basis : Basis
  recessRequired : Bool
  deriving DecidableEq, Repr

@[legal_model] def route (edition : CommitteeLists.Edition) : Office → Option Route
  | .cabinet o =>
    if [Personnel.Office.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    then some ⟨9,.decideCandidate,.nomination .premier,true⟩ else none
  | .militaryOtherMember => some ⟨10,.decideCandidate,.nomination .militaryChair,true⟩
  | .supervisionDeputy | .supervisionMember =>
    if edition == .amended2018 then some ⟨11,.appointOrRemove,.submission .supervisionDirector,false⟩ else none
  | .courtDeputy | .judge | .judicialCommittee | .militaryCourtHead =>
    some ⟨if edition == .amended2018 then 12 else 11,.appointOrRemove,.submission .courtPresident,false⟩
  | .procuratorDeputy | .procurator | .procuratorialCommittee | .militaryProcuratorHead =>
    some ⟨if edition == .amended2018 then 13 else 12,.appointOrRemove,.submission .procuratorGeneral,false⟩
  | .provincialProcuratorHead =>
    some ⟨if edition == .amended2018 then 13 else 12,.approveAppointmentOrRemoval,.provincialAppointmentOrRemoval,false⟩

/-- 依据须对应本次人事事项和职务。省级检察长的批准任免须有待批准的任免事项；其他报请程序与个人资格另查法源。 -/
@[legal_model] def supported (edition : CommitteeLists.Edition) (actor : OrgId) (office : Office)
    (requested : Action) (recess : FactStatus) (evidence : Basis → FactStatus) : Option FactStatus := do
  let r ← route edition office
  return FactStatus.all [.ofBool (actor == npcscOrgId && requested == r.action),
    if r.recessRequired then recess else .established, evidence r.basis]

/-! ## 原文及模型期望 -/

@[law_binding] def cabinetRouteBinding : CnLaw.LegalModel.ValueBinding (Office → Option Route) :=
  .ofSource cabinetRouteSource (route .amended2018)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def remainingAppointmentRoutesModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art67p1Item10 [source2018Art67p1Item11, source2018Art67p1Item12, source2018Art67p1Item13] ((route, supported))

@[law_binding] def historicAppointmentsBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2004Art67p1Item9 [source2004Art67p1Item10, source2004Art67p1Item11, source2004Art67p1Item12] (route .amended2004)

end CnLaw.Semantics.Constitution.CommitteePersonnel
