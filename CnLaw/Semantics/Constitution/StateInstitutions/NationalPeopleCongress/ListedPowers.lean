import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 2018年修正宪法第62条第10至16项。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.ListedPowers

/-! ## 已核对法源 -/

@[legal_source] def source2018Art62p1Item10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；"

@[legal_source] def source2018Art62p1Item11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十一）审查和批准国家的预算和预算执行情况的报告；"

@[legal_source] def source2018Art62p1Item12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；"

@[legal_source] def source2018Art62p1Item13 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十三）批准省、自治区和直辖市的建置；"

@[legal_source] def source2018Art62p1Item14 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十四）决定特别行政区的设立及其制度；"

@[legal_source] def source2018Art62p1Item15 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十五）决定战争和和平的问题；"

@[legal_source] def source2018Art62p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十六）应当由最高国家权力机关行使的其他职权。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_model] inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

@[legal_model] inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- 第10至15项明列职权。第12项要求对象确为常委会的决定，其是否不适当另行认定。 -/
@[legal_model] def listed (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus :=
  if some actor != orgIdOfBody .npc then .negated else
  match subject with
  | .developmentPlan | .planExecutionReport | .stateBudget | .budgetExecutionReport =>
    FactStatus.ofBool (action == .examine || action == .approve)
  | .standingCommitteeDecision =>
    (FactStatus.ofBool (action == .change || action == .revoke)).and impropriety
  | .provinceEstablishment | .autonomousRegionEstablishment | .municipalityEstablishment =>
    FactStatus.ofBool (action == .approve)
  | .sarEstablishment | .sarSystem | .warAndPeace => FactStatus.ofBool (action == .decide)

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。 -/
@[legal_model] def otherPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  (FactStatus.ofBool (some actor == orgIdOfBody .npc)).and (other.assess .negated matter)


/-! ## 法源与实质模型绑定 -/

@[law_binding] def listedFunctionsModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSources source2018Art62p1Item10 [source2018Art62p1Item11, source2018Art62p1Item12, source2018Art62p1Item13, source2018Art62p1Item14, source2018Art62p1Item15] (listed)

@[law_binding] def residualPowerModelBinding :=
  CnLaw.LegalModel.ValueBinding.ofSource source2018Art62p1Item16 ((fun actor matter basis => otherPower (Matter := _root_.Unit) actor matter basis))

end CnLaw.Semantics.Constitution.ListedPowers
