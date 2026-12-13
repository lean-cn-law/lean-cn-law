import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年宪法第67条第18至22项对应2004年第17至21项。本模块核验全国人大常委会就所列事项作出决定的职权。 -/
namespace CnLaw.Semantics.Constitution.CommitteeDecisions

/-! ## 已核对法源 -/

@[legal_source] def source2018Art67p1Item18 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十八）决定特赦；"

@[legal_source] def source2018Art67p1Item20 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二十）决定全国总动员或者局部动员；"

@[legal_source] def source2018Art67p1Item21 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二十一）决定全国或者个别省、自治区、直辖市进入紧急状态；"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 法源声明 -/

@[legal_source] def warDecisionSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十九）在全国人民代表大会闭会期间，如果遇到国家遭受武装侵犯或者必须履行国际间共同防止侵略的条约的情况，决定战争状态的宣布；"

@[legal_source] def otherPowerSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二十二）全国人民代表大会授予的其他职权。"

/-! ## 形式化模型 -/

@[legal_model] inductive Area where
  | nationwide | individualProvince | individualAutonomousRegion | individualMunicipality | subprovincial
  deriving DecidableEq, Repr

@[legal_model] inductive Decision where
  | specialPardon | generalMobilization | partialMobilization | emergency (area : Area)
  | declarationOfWarState
  deriving DecidableEq, Repr

/-- 条约条件由外部证据确定，须核实为履行国际间共同防止侵略的特定条约所必需。 -/
@[legal_model] def authority (actor : OrgId) (d : Decision) (recess armedInfringement treatyNecessity : FactStatus) :=
  if actor != npcscOrgId then .negated else
  match d with
  | .declarationOfWarState => recess.and (armedInfringement.or treatyNecessity)
  | .emergency .subprovincial => .negated
  | _ => .established

/-- 其他职权须有全国人大另行授予的依据。授权档案缺失或不匹配时结论待定；匹配后由内核核验时间、事项、地域和条件。 -/
@[legal_model] def assessOtherPower (archive : List AuthorityGrant) (orgs : List OrgRecord)
    (id : String) (request : AuthorityRequest) : Option AuthorityDecision := do
  let g ← resolveGrantById archive id
  guard (request.actor == npcscOrgId && g.grantee == npcscOrgId && g.grantor == some npcOrgId)
  return evaluateAuthority orgs g request

/-! ## 原文及模型期望 -/

@[law_binding] def warDecisionBinding : CnLaw.LegalModel.ValueBinding (OrgId → Decision → FactStatus → FactStatus → FactStatus → FactStatus) :=
  .ofSource warDecisionSource authority

@[law_binding] def otherPowerBinding : CnLaw.LegalModel.ValueBinding (List AuthorityGrant → List OrgRecord → String → AuthorityRequest → Option AuthorityDecision) :=
  .ofSource otherPowerSource assessOtherPower


/-! ## 法源与实质模型绑定 -/

@[law_binding] def otherListedDecisionsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art67p1Item18 [source2018Art67p1Item20, source2018Art67p1Item21] (authority)

end CnLaw.Semantics.Constitution.CommitteeDecisions
