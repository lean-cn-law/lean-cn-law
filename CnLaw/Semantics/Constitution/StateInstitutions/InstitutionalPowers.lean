import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration

/-!
# 形式化范围：中华人民共和国宪法第57、58条、第67条第一、四项及第89条第18项（2018年文本）
机关性质、国家立法权、宪法解释与实施监督及法律解释，以及国务院另行授予的职权。
有权解释的程序、生效与具体授权另查；不把明列职权当作个案事实。
法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm
-/
namespace CnLaw.Semantics.Constitution

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第57条：最高权力机关及其常设机关 -/


/-- 2018年修正文本第57条的两个组织定位，复用立法机关与组织标识的既有映射。 -/
@[legal_model] def highestOrganOfStatePower (actor : OrgId) : Prop := some actor = orgIdOfBody .npc

/-- 第57条所定常设关系，区分全国人大与其常委会；不从常设地位推导全部职权。 -/
@[legal_model] def isStandingOrganOf (standing principal : OrgId) : Prop :=
  some standing = orgIdOfBody .standingCommittee ∧ highestOrganOfStatePower principal

@[legal_source] def source2018Art57p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨57,0⟩,"1"⟩
  quotation := "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"

@[legal_model] def statePowerStatusModelBinding : LegalModel ((OrgId → Prop) × (OrgId → OrgId → Prop)) :=
  ⟨{ source := source2018Art57p1, methods := [.literal]
     conclusion := "全国人大是最高国家权力机关，常委会是其常设机关。"
     scopeNote := "机关性质与常设关系，不由此推定每项法律的具体职权或行权。" },
   (highestOrganOfStatePower, isStandingOrganOf)⟩

/-! ## 第58条：国家立法权机关 -/


/-- 第58条列明国家立法权的两个行使机关；具体法律的制定、修改程序另行判断。 -/
@[legal_model] def exercisesStateLegislativePower (actor : OrgId) : Prop :=
  highestOrganOfStatePower actor ∨ some actor = orgIdOfBody .standingCommittee

@[legal_source] def source2018Art58p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨58,0⟩,"1"⟩
  quotation := "全国人民代表大会和全国人民代表大会常务委员会行使国家立法权。"

@[legal_model] def legislativePowerModelBinding : LegalModel (OrgId → Prop) :=
  ⟨{ source := source2018Art58p1, methods := [.literal]
     conclusion := "全国人大与常委会均行使国家立法权。"
     scopeNote := "机关归属；制定修改具体法律的范围及程序由相关法源另行判断。" }, exercisesStateLegislativePower⟩

theorem stateLegislativePower_iff (actor : OrgId) :
    exercisesStateLegislativePower actor ↔ actor = npcOrgId ∨ actor = npcscOrgId := by
  simp [exercisesStateLegislativePower, highestOrganOfStatePower, orgIdOfBody]

/-! ## 第67条第一、四项：共同机关，三项明列职能 -/


/-- 第67条第1项包含两项职能，第4项单列解释法律。 -/
@[legal_model] inductive StandingCommitteeFunction where
  | interpretConstitution | superviseImplementation | interpretStatute
  deriving DecidableEq, Repr

/-- 第67条第一项含宪法解释和实施监督两项职能，第四项另列法律解释。 -/
@[legal_model] def StandingCommitteeFunction.item : StandingCommitteeFunction → Nat
  | .interpretConstitution | .superviseImplementation => 1
  | .interpretStatute => 4

/-- 本条所列职权的行使机关。具体解释文件的通过、公布和效力另行核验。 -/
@[legal_model] def holdsArt67Function (actor : OrgId) (_ : StandingCommitteeFunction) : Prop :=
  some actor = orgIdOfBody .standingCommittee

/-- 将法律解释接入既有有权解释事项类型；其他两个职能不据此转化为法律解释。 -/
@[legal_model] def StandingCommitteeFunction.interpretiveMatter :
    StandingCommitteeFunction → Option InterpretiveAuthority.InterpretiveMatter
  | .interpretStatute => some .statuteMeaning
  | _ => none

@[legal_source] def source2018Art67p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（一）解释宪法，监督宪法的实施；"

@[legal_source] def source2018Art67p1Item4 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（四）解释法律；"

@[legal_model] def standingFunctionsModelBinding : LegalModel
    ((OrgId → StandingCommitteeFunction → Prop) × (StandingCommitteeFunction → Option InterpretiveAuthority.InterpretiveMatter)) :=
  ⟨{ source := source2018Art67p1Item1, methods := [.literal,.systematic]
     conclusion := "常委会解释宪法、监督宪法实施以及解释法律；三项权力同属该机关，但解释对象与监督行为不同。"
     scopeNote := "第一项有两项职能，第四项法律解释单列；不自动认定具体解释文件有效。"
     supporting := [⟨source2018Art67p1Item4,.relatedProvision,"解释法律的独立依据。"⟩] },
   (holdsArt67Function, StandingCommitteeFunction.interpretiveMatter)⟩

@[legal_model] def standingItem1Binding : LegalModel (List StandingCommitteeFunction) :=
  ⟨{ source := source2018Art67p1Item1, methods := [.literal]
     conclusion := "第一项同时包括解释宪法和监督宪法实施，不能漏掉其一。"
     scopeNote := "本项所列二项职能，不包含第四项解释法律。" },
   ([.interpretConstitution,.superviseImplementation,.interpretStatute] : List StandingCommitteeFunction).filter
     (fun f => f.item == 1)⟩

@[legal_model] def standingItem4Binding : LegalModel (List StandingCommitteeFunction) :=
  ⟨{ source := source2018Art67p1Item4, methods := [.literal]
     conclusion := "第四项单列解释法律；不与解释宪法或监督宪法实施混同。"
     scopeNote := "仅核对该项明列职能。" },
   ([.interpretConstitution,.superviseImplementation,.interpretStatute] : List StandingCommitteeFunction).filter
     (fun f => f.item == 4)⟩

theorem holdsArt67Function_iff (actor : OrgId) (f : StandingCommitteeFunction) :
    holdsArt67Function actor f ↔ actor = npcscOrgId := by simp [holdsArt67Function, orgIdOfBody]

theorem statutoryInterpretation_iff (f : StandingCommitteeFunction) :
    f.interpretiveMatter = some .statuteMeaning ↔ f.item = 4 := by cases f <;> decide

theorem statutoryInterpretation_competent (a : InterpretiveAuthority.InterpretiveAuthorization) :
    StandingCommitteeFunction.interpretStatute.interpretiveMatter.map (fun m =>
      InterpretiveAuthority.competentOn { a with issuer := .npcStanding, matter := m }) =
      some .established := rfl

/-! ## 第89条第18项：国务院另外获授的职权 -/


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

@[legal_source] def source2018Art89p1Item18 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。"

@[legal_model] def councilOtherPowerModelBinding : LegalModel
    ((List AuthorityGrant → List OrgRecord → String → AuthorityRequest → Option AuthorityDecision) ×
      (CaseApplicability → FactStatus) × (Option FactStatus → FactStatus)) :=
  ⟨{ source := source2018Art89p1Item18, methods := [.literal]
     conclusion := "国务院其他职权须全国人大或常委会另行授予，不能由兜底自行取得。"
     scopeNote := "具名授权及范围、期限、地域等条件由原权力内核审查，不自动确认实际授权。"
     externalFacts := ["具体授权档案及外部事实依据。"] },
   (assessArt89Grant, art89AdjustmentEvidence, art89OtherPower)⟩

theorem art89Grant_missing (orgs : List OrgRecord) (id : String) (request : AuthorityRequest) :
    assessArt89Grant [] orgs id request = none := by
  unfold assessArt89Grant
  split <;> rfl

theorem art89Grant_wrongActor (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) (h : request.actor ≠ stateCouncilOrgId) :
    assessArt89Grant archive orgs id request = none := by
  simp [assessArt89Grant, h]

theorem art89OtherPower_established_iff (e : Option FactStatus) :
    art89OtherPower e = .established ↔ e = some .established := by
  cases e with
  | none => decide
  | some s => cases s <;> decide

end CnLaw.Semantics.Constitution
