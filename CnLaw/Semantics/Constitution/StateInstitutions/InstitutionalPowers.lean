import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration

/-! 《中华人民共和国宪法》（1982年12月4日通过，本文取2018年3月11日修正文本）
第67条第1、4项与第89条第18项。仅建模所列职权的归属与个案授权证据。
https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution

/-! ## 已核对法源 -/

@[legal_source] def source2018Art57p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨57,0⟩,"1"⟩
  quotation := "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"

@[legal_source] def source2018Art58p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨58,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。"

@[legal_source] def source2018Art67p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（一）解释宪法，监督宪法的实施；"

@[legal_source] def source2018Art67p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（四）解释法律；"

@[legal_source] def source2018Art89p1Item18 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。"


open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 2018年修正文本第57条的两个组织定位，复用立法机关与组织标识的既有映射。 -/
@[legal_model] def highestOrganOfStatePower (actor : OrgId) : Prop := some actor = orgIdOfBody .npc

@[legal_model] def isStandingOrganOf (standing principal : OrgId) : Prop :=
  some standing = orgIdOfBody .standingCommittee ∧ highestOrganOfStatePower principal

/-- 第58条列明国家立法权的两个行使机关；具体法律的制定、修改程序另行判断。 -/
@[legal_model] def exercisesStateLegislativePower (actor : OrgId) : Prop :=
  highestOrganOfStatePower actor ∨ some actor = orgIdOfBody .standingCommittee

theorem stateLegislativePower_iff (actor : OrgId) :
    exercisesStateLegislativePower actor ↔ actor = npcOrgId ∨ actor = npcscOrgId := by
  simp [exercisesStateLegislativePower, highestOrganOfStatePower, orgIdOfBody]

/-- 第67条第1项包含两项职能，第4项单列解释法律。 -/
@[legal_model] inductive StandingCommitteeFunction where
  | interpretConstitution | superviseImplementation | interpretStatute
  deriving DecidableEq, Repr

def StandingCommitteeFunction.item : StandingCommitteeFunction → Nat
  | .interpretConstitution | .superviseImplementation => 1
  | .interpretStatute => 4

/-- 本条所列职权的行使机关。具体解释文件的通过、公布和效力另行核验。 -/
@[legal_model] def holdsArt67Function (actor : OrgId) (_ : StandingCommitteeFunction) : Prop :=
  some actor = orgIdOfBody .standingCommittee

theorem holdsArt67Function_iff (actor : OrgId) (f : StandingCommitteeFunction) :
    holdsArt67Function actor f ↔ actor = npcscOrgId := by simp [holdsArt67Function, orgIdOfBody]

@[legal_model] def StandingCommitteeFunction.interpretiveMatter :
    StandingCommitteeFunction → Option InterpretiveAuthority.InterpretiveMatter
  | .interpretStatute => some .statuteMeaning
  | _ => none

theorem statutoryInterpretation_iff (f : StandingCommitteeFunction) :
    f.interpretiveMatter = some .statuteMeaning ↔ f.item = 4 := by cases f <;> decide

theorem statutoryInterpretation_competent (a : InterpretiveAuthority.InterpretiveAuthorization) :
    StandingCommitteeFunction.interpretStatute.interpretiveMatter.map (fun m =>
      InterpretiveAuthority.competentOn { a with issuer := .npcStanding, matter := m }) =
      some .established := rfl

/-- 第89条第18项：就一份具名授权决定核验国务院自身的行权请求。档案的来源真实性、
地域归属与个案条件由调用者查证。缺失、重号或当事机关不符时，该凭据不能证明此项职权。
`some` 内保留内核对该决定的完整结论，包括不在事项范围、逾期、冲突与待认定。 -/
@[legal_model] def assessArt89Grant (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (grantId : String) (request : AuthorityRequest) : Option AuthorityDecision :=
  if request.actor ≠ stateCouncilOrgId then none else do
    let grant ← resolveGrantById archive grantId
    guard (grant.grantor == some npcOrgId || grant.grantor == some npcscOrgId)
    guard (grant.grantee == stateCouncilOrgId)
    return evaluateAuthority orgs grant request

theorem art89Grant_missing (orgs : List OrgRecord) (id : String) (request : AuthorityRequest) :
    assessArt89Grant [] orgs id request = none := by
  unfold assessArt89Grant
  split <;> rfl

theorem art89Grant_wrongActor (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) (h : request.actor ≠ stateCouncilOrgId) :
    assessArt89Grant archive orgs id request = none := by
  simp [assessArt89Grant, h]

/-- 第89条第18项的一条实证路径：将既有内核对特定条款、事项、日期与地域的临时调整或
暂停适用结果接入兜底项。其余结果不能证明此项授权；其他授权路径仍须另行提供证据。 -/
@[legal_model] def art89AdjustmentEvidence : CaseApplicability → FactStatus
  | .temporarilyAdjusted adj _ | .temporarilySuspended adj _ =>
    if (adj.grantor == npcOrgId || adj.grantor == npcscOrgId) && adj.grantee == stateCouncilOrgId
    then .established else .undetermined
  | _ => .undetermined

/-- 调用方提供经核定的其他职权授予证据。缺少认定保留为待定。 -/
@[legal_model] def art89OtherPower (assessment : Option FactStatus) : FactStatus :=
  let residual : ComparisonConditions.Residual (Option FactStatus) :=
    .explicit (fun e => e.getD .undetermined)
  residual.assess .negated assessment

theorem art89OtherPower_established_iff (e : Option FactStatus) :
    art89OtherPower e = .established ↔ e = some .established := by
  cases e with
  | none => decide
  | some s => cases s <;> decide


/-! ## 法源与实质模型绑定 -/

@[law_binding] def statePowerStatusModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art57p1 ((highestOrganOfStatePower, isStandingOrganOf))

@[law_binding] def legislativePowerModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art58p1 (exercisesStateLegislativePower)

@[law_binding] def standingFunctionsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art67p1Item1 [source2018Art67p1Item4] ((holdsArt67Function, StandingCommitteeFunction.interpretiveMatter))

@[law_binding] def councilOtherPowerModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art89p1Item18 ((assessArt89Grant, art89AdjustmentEvidence, art89OtherPower))

end CnLaw.Semantics.Constitution
