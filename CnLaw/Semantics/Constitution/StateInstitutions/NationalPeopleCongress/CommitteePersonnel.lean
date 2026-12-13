import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-!
# 形式化范围：宪法第67条第9至13项（2018年），2004年对应第9、10、11、12项。人事路线与外部提名、提请及待批准事实。
-/
namespace CnLaw.Semantics.Constitution.CommitteePersonnel

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第9至13项共用人事路线
2004/2018共用表示与程序模型；项号、适用人员、依据及闭会条件各版分别核对。 -/

@[legal_model] inductive Office where
  | cabinet (office : Personnel.Office) | militaryOtherMember
  | supervisionDeputy | supervisionMember | courtDeputy | judge | judicialCommittee | militaryCourtHead
  | procuratorDeputy | procurator | procuratorialCommittee | militaryProcuratorHead | provincialProcuratorHead
  deriving DecidableEq, Repr

/-- 区分提名、提请与待批准人事事项；具体凭据须与本次职务匹配。 -/
@[legal_model] inductive Basis where
  | nomination (byWhom : Personnel.Nominator)
  | submission (byWhom : Personnel.Office)
  | provincialAppointmentOrRemoval
  deriving DecidableEq, Repr

/-- 决定人选、任免及批准任免是不同动作，不以同一人事事项混同三者。 -/
@[legal_model] inductive Action where | decideCandidate | appointOrRemove | approveAppointmentOrRemoval
  deriving DecidableEq, Repr

/-- 记录版别对应项号、行为、依据及是否附闭会条件；不是个案事实。 -/
@[legal_model] structure Route where
  item : Nat
  action : Action
  basis : Basis
  recessRequired : Bool
  deriving DecidableEq, Repr

/-- 按各版明列职务确定人事依据和闭会要求，2004年不会产生国家监察委员会路线。 -/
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

/-! ## 第9项：闭会期间决定国务院有关人选 -/


@[legal_source] def cabinetRouteSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"

@[legal_model] def cabinetRouteBinding : LegalModel (Office → Option Route) :=
  ⟨{ source := cabinetRouteSource, methods := [.literal]
     conclusion := "闭会期间按国务院总理提名决定部长、委员会主任、审计长、秘书长人选。"
     scopeNote := "仅2018第9项列举的人选；共用route不把其他职务纳入本项。"
     externalFacts := ["闭会及本次人选的总理提名证据。"] }, (route .amended2018)⟩

example : supported .amended2018 npcscOrgId (.cabinet .minister) .decideCandidate .established (fun _ => .undetermined) = some .undetermined := by decide

/-! ## 第10至13项：其他具体人事路线及历史版 -/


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

@[legal_model] def remainingAppointmentRoutesModelBinding : LegalModel ((CommitteeLists.Edition → Office → Option Route) × (CommitteeLists.Edition → OrgId → Office → Action → FactStatus → (Basis → FactStatus) → Option FactStatus)) :=
  ⟨{ source := source2018Art67p1Item10, methods := [.literal]
     conclusion := "第10项闭会提名，第11、12、13项依提请任免；第13项另有省级检察长任免批准权。"
     scopeNote := "只核对2018年第10至13项各自路线；批准与直接任免不能混同。"
     supporting := [⟨source2018Art67p1Item11,.relatedProvision,"监察委员会人事。"⟩,
       ⟨source2018Art67p1Item12,.relatedProvision,"法院人事。"⟩,
       ⟨source2018Art67p1Item13,.relatedProvision,"检察机关及批准省级检察长。"⟩]
     externalFacts := ["提名、提请、待批准事项及需要闭会的具体路线。"] }, (route, supported)⟩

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

@[legal_model] def historicAppointmentsBinding : LegalModel (Office → Option Route) :=
  ⟨{ source := source2004Art67p1Item9, methods := [.literal,.historical]
     conclusion := "2004年第9、10项的提名路线及原第11、12项法院、检察院人事，未明列监察委员会路线。"
     scopeNote := "2004版同一模型与现行版项号不同；无历史结构化Norm时只能核对真实正文。"
     supporting := [⟨source2004Art67p1Item10,.relatedProvision,"军委人事。"⟩,⟨source2004Art67p1Item11,.relatedProvision,"法院人事。"⟩,
       ⟨source2004Art67p1Item12,.relatedProvision,"检察机关人事。"⟩] }, (route .amended2004)⟩

example : route .amended2004 .supervisionDeputy = none := by decide
example : (route .amended2004 .provincialProcuratorHead).map Route.item = some 12 := by decide
example : (route .amended2018 .provincialProcuratorHead).map Route.item = some 13 := by decide

end CnLaw.Semantics.Constitution.CommitteePersonnel
