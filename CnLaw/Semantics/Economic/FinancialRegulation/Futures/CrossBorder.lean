import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》跨境交易与监管协作

本文件核验第 118、120、121、122、124 条：

* 第 118 条：境外期货交易场所向境内提供直接接入交易系统服务的申请注册义务；
* 第 120 条第 1 款：境内主体从事境外期货交易应委托具有境外期货经纪业务资格的境内期货经营机构；
* 第 120 条第 2 款：境内期货经营机构转委托境外期货经营机构的，该境外机构应向证监会申请注册；
* 第 121 条：境外期货交易场所在境内设立代表机构应备案，代表机构及工作人员不得从事或变相从事经营活动；
* 第 122 条：境外机构在境内、境内机构为境外机构在境内从事市场营销、推介及招揽活动须经批准；
* 第 124 条：境外监管机构不得在境内直接调查取证；向境外监管机构提供期货业务文件资料须经同意。

“另有规定”“国务院另有规定”“经批准/同意”等作为外部事实输入。
-/

namespace CnLaw.Semantics.FuturesDerivatives.CrossBorder

open CnLaw

@[legal_source] def art118 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 118, "1"⟩
  quotation := "境外期货交易场所向境内单位或者个人提供直接接入该交易场所交易系统进行交易服务的，应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外。"

/-- 同一次申请的办理事实。已获注册包含提出申请的记录；待审时仅 `applied` 为真。 -/
@[legal_model] structure RegistrationFacts where
  applied : Bool
  registered : Bool
  registeredAfterApplication : registered = true → applied = true
  deriving DecidableEq

@[legal_model] structure OverseasAccess where
  directAccessService : Bool
  registration : RegistrationFacts
  csrcOtherwise : Bool
  deriving DecidableEq

/-- 真表示未违反本条的申请义务，包括义务未触发和例外情形。 -/
@[legal_model] def moduleJudgments (a : OverseasAccess) : Bool :=
  !a.directAccessService || a.registration.applied || a.csrcOtherwise

@[legal_model] def statuteModel : LegalModel (OverseasAccess → Bool) :=
  ⟨{ source := art118, methods := [.literal],
     conclusion := "境外期货交易场所向境内提供直接接入交易系统服务的，应当向证监会申请注册；证监会另有规定的除外。",
     scopeNote := "仅核验申请注册义务与例外；已申请待审不属于未申请。输出不判定已获准开展业务或已履行接受监督管理义务。",
     externalFacts := ["是否向境内单位或个人提供直接接入服务、注册状态（未申请、已申请未获注册、已注册）、是否存在证监会另有规定。"] },
   moduleJudgments⟩

theorem access_application_violation_iff (a : OverseasAccess) :
    statuteModel.expected a = false ↔
      a.directAccessService = true ∧ a.registration.applied = false ∧ a.csrcOtherwise = false := by
  simp [statuteModel, moduleJudgments]
  grind

theorem registered_access_application_met (a : OverseasAccess) (h : a.registration.registered = true) :
    statuteModel.expected a = true := by
  simp [statuteModel, moduleJudgments, a.registration.registeredAfterApplication h]

theorem no_direct_access_no_application_duty (a : OverseasAccess) (h : a.directAccessService = false) :
    statuteModel.expected a = true := by
  simp [statuteModel, moduleJudgments, h]

theorem unapplied_access_violation (a : OverseasAccess)
    (hd : a.directAccessService = true) (hr : a.registration.applied = false)
    (ho : a.csrcOtherwise = false) : statuteModel.expected a = false := by
  simp [statuteModel, moduleJudgments, hd, hr, ho]

@[legal_source] def art120p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 120, "1"⟩
  quotation := "境内单位或者个人从事境外期货交易，应当委托具有境外期货经纪业务资格的境内期货经营机构进行，国务院另有规定的除外。"

@[legal_source] def art120p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 120, "2"⟩
  quotation := "境内期货经营机构转委托境外期货经营机构从事境外期货交易的，该境外期货经营机构应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外。"

@[legal_model] structure CrossBorderTrading where
  tradesOverseas : Bool
  entrustedQualifiedDomestic : Bool
  stateCouncilOtherwise : Bool
  entrustsOverseas : Bool
  overseasRegistration : RegistrationFacts
  csrcOtherwise : Bool
  deriving DecidableEq

/-- 返回（境内主体境外交易委托合规，境外机构未违反转委托中的申请注册义务）。 -/
@[legal_model] def tradingJudgments (t : CrossBorderTrading) : Bool × Bool :=
  (!t.tradesOverseas || t.entrustedQualifiedDomestic || t.stateCouncilOtherwise,
   !t.entrustsOverseas || t.overseasRegistration.applied || t.csrcOtherwise)

@[legal_model] def tradingModel : LegalModel (CrossBorderTrading → Bool × Bool) :=
  ⟨{ source := art120p1, methods := [.literal],
     supporting := [⟨art120p2, .relatedProvision, "第二款规定境内期货经营机构转委托境外机构的，该境外机构应向证监会申请注册。"⟩],
     conclusion := "境内主体从事境外期货交易应委托具有境外期货经纪业务资格的境内期货经营机构，国务院另有规定的除外；境内机构转委托境外机构的，该境外机构应向证监会申请注册，证监会另有规定的除外。",
     scopeNote := "仅核验委托对象资格、转委托中的申请注册义务和各自例外；第二项不判定已获准开展业务或已履行接受监督管理义务。",
     externalFacts := ["是否从事境外期货交易、受托机构是否有境外期货经纪业务资格、是否转委托境外机构、境外机构注册状态（未申请、已申请未获注册、已注册）、国务院或证监会是否各有例外规定。"] },
   tradingJudgments⟩

theorem domestic_entrust_iff (t : CrossBorderTrading) :
    (tradingModel.expected t).1 = false ↔
      t.tradesOverseas = true ∧ t.entrustedQualifiedDomestic = false ∧
        t.stateCouncilOtherwise = false := by
  simp [tradingModel, tradingJudgments]
  grind

theorem qualified_domestic_ok (t : CrossBorderTrading)
    (h : t.entrustedQualifiedDomestic = true) : (tradingModel.expected t).1 = true := by
  simp [tradingModel, tradingJudgments, h]

theorem sub_entrust_application_violation_iff (t : CrossBorderTrading) :
    (tradingModel.expected t).2 = false ↔
      t.entrustsOverseas = true ∧ t.overseasRegistration.applied = false ∧ t.csrcOtherwise = false := by
  simp [tradingModel, tradingJudgments]
  grind

theorem registered_overseas_application_met (t : CrossBorderTrading)
    (h : t.overseasRegistration.registered = true) :
    (tradingModel.expected t).2 = true := by
  simp [tradingModel, tradingJudgments, t.overseasRegistration.registeredAfterApplication h]

theorem no_overseas_entrust_no_application_duty (t : CrossBorderTrading)
    (h : t.entrustsOverseas = false) : (tradingModel.expected t).2 = true := by
  simp [tradingModel, tradingJudgments, h]

/-- 两条路径都可在尚未获准注册时满足申请义务。 -/
theorem application_without_registration (a : OverseasAccess) (t : CrossBorderTrading) :
    let pending : RegistrationFacts := ⟨true, false, by decide⟩
    let direct := { a with registration := pending }
    let sub := { t with overseasRegistration := pending }
    statuteModel.expected direct = true ∧ direct.registration.registered = false ∧
    (tradingModel.expected sub).2 = true ∧ sub.overseasRegistration.registered = false := by
  simp [statuteModel, moduleJudgments, tradingModel, tradingJudgments]

theorem csrc_application_exceptions (a : OverseasAccess) (t : CrossBorderTrading) :
    statuteModel.expected { a with csrcOtherwise := true } = true ∧
    (tradingModel.expected { t with csrcOtherwise := true }).2 = true := by
  simp [statuteModel, moduleJudgments, tradingModel, tradingJudgments]

theorem state_council_exception_ok (t : CrossBorderTrading)
    (h : t.stateCouncilOtherwise = true) : (tradingModel.expected t).1 = true := by
  simp [tradingModel, tradingJudgments, h]

@[legal_source] def art121 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 121, "0"⟩
  quotation := "境外期货交易场所在境内设立代表机构的，应当向国务院期货监督管理机构备案。\n境外期货交易场所代表机构及其工作人员，不得从事或者变相从事任何经营活动。"

@[legal_model] structure RepresentativeOffice where
  establishedInChina : Bool
  filed : Bool
  officeEngagesBusiness : Bool
  staffEngagesBusiness : Bool
  deriving DecidableEq

/-- 返回（设立代表机构已备案，从事或者变相从事经营活动的违规）。 -/
@[legal_model] def representativeJudgments (r : RepresentativeOffice) : Bool × Bool :=
  (!r.establishedInChina || r.filed, r.officeEngagesBusiness || r.staffEngagesBusiness)

@[legal_model] def representativeModel : LegalModel (RepresentativeOffice → Bool × Bool) :=
  ⟨{ source := art121, methods := [.literal],
     conclusion := "境外期货交易场所在境内设立代表机构的应当向证监会备案；代表机构及其工作人员不得从事或者变相从事任何经营活动。",
     scopeNote := "只核验备案与经营活动禁止，不判断代表机构是否依法设立及“变相从事经营”的具体表现。",
     externalFacts := ["是否在境内设立代表机构、是否备案、代表机构或其工作人员是否从事经营活动。"] },
   representativeJudgments⟩

theorem filing_required_iff (r : RepresentativeOffice) :
    (representativeModel.expected r).1 = false ↔
      r.establishedInChina = true ∧ r.filed = false := by
  simp [representativeModel, representativeJudgments]

theorem filed_office_ok (r : RepresentativeOffice) (h : r.filed = true) :
    (representativeModel.expected r).1 = true := by
  simp [representativeModel, representativeJudgments, h]

theorem office_business_violation_iff (r : RepresentativeOffice) :
    (representativeModel.expected r).2 = true ↔
      r.officeEngagesBusiness = true ∨ r.staffEngagesBusiness = true := by
  simp [representativeModel, representativeJudgments]

theorem staff_business_violates (r : RepresentativeOffice) (h : r.staffEngagesBusiness = true) :
    (representativeModel.expected r).2 = true := by
  simp [representativeModel, representativeJudgments, h]

theorem no_business_no_violation (r : RepresentativeOffice)
    (h1 : r.officeEngagesBusiness = false) (h2 : r.staffEngagesBusiness = false) :
    (representativeModel.expected r).2 = false := by
  simp [representativeModel, representativeJudgments, h1, h2]

@[legal_source] def art122 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 122, "0"⟩
  quotation := "境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准，适用本法的相关规定。\n境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准。\n任何单位或者个人不得从事违反前两款规定的期货市场营销、推介及招揽活动。"

@[legal_model] structure MarketingFacts where
  overseasMarketingInChina : Bool
  domesticForOverseasInChina : Bool
  csrcApproved : Bool
  deriving DecidableEq

@[legal_model] def marketingJudgments (m : MarketingFacts) : Bool :=
  !(m.overseasMarketingInChina || m.domesticForOverseasInChina) || m.csrcApproved

@[legal_model] def marketingModel : LegalModel (MarketingFacts → Bool) :=
  ⟨{ source := art122, methods := [.literal],
     conclusion := "境外机构在境内或者境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经证监会批准；未批准的不得从事。",
     scopeNote := "只核验证监会批准这一要件，不判断活动是否属于市场营销、推介或招揽。",
     externalFacts := ["是否在境内从事相关营销活动、主体是境外机构还是境内机构、是否经证监会批准。"] },
   marketingJudgments⟩

theorem marketing_approved_iff (m : MarketingFacts) :
    marketingModel.expected m = true ↔
      m.overseasMarketingInChina = false ∧ m.domesticForOverseasInChina = false ∨
        m.csrcApproved = true := by
  simp [marketingModel, marketingJudgments]

theorem approved_marketing_ok (m : MarketingFacts) (h : m.csrcApproved = true) :
    marketingModel.expected m = true := by
  simp [marketingModel, marketingJudgments, h]

theorem unapproved_marketing_violation (m : MarketingFacts)
    (h : m.overseasMarketingInChina = true) (ha : m.csrcApproved = false) :
    marketingModel.expected m = false := by
  simp [marketingModel, marketingJudgments, h, ha]

theorem no_marketing_no_approval (m : MarketingFacts)
    (h1 : m.overseasMarketingInChina = false) (h2 : m.domesticForOverseasInChina = false) :
    marketingModel.expected m = true := by
  simp [marketingModel, marketingJudgments, h1, h2]

@[legal_source] def art124p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 124, "1"⟩
  quotation := "国务院期货监督管理机构可以按照与境外期货监督管理机构达成的监管合作安排，接受境外期货监督管理机构的请求，依照本法规定的职责和程序为其进行调查取证。境外期货监督管理机构应当提供有关案件材料，并说明其正在就被调查当事人涉嫌违反请求方当地期货法律法规的行为进行调查。境外期货监督管理机构不得在中华人民共和国境内直接进行调查取证等活动。"

@[legal_source] def art124p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 124, "2"⟩
  quotation := "未经国务院期货监督管理机构和国务院有关主管部门同意，任何单位和个人不得擅自向境外监督管理机构提供与期货业务活动有关的文件和资料。"

@[legal_model] structure OverseasInvestigation where
  directInvestigationInChina : Bool
  deriving DecidableEq

@[legal_model] def investigationJudgments (i : OverseasInvestigation) : Bool :=
  i.directInvestigationInChina

@[legal_model] def investigationModel : LegalModel (OverseasInvestigation → Bool) :=
  ⟨{ source := art124p1, methods := [.literal],
     conclusion := "境外期货监督管理机构不得在中华人民共和国境内直接进行调查取证等活动；应在监管合作安排下通过证监会协助进行。",
     scopeNote := "只判断境外监管机构直接在境内调查取证这一禁止，不判断监管合作安排与协助程序。",
     externalFacts := ["境外监管机构是否在境内直接进行调查取证。"] },
   investigationJudgments⟩

theorem direct_investigation_violation_iff (i : OverseasInvestigation) :
    investigationModel.expected i = true ↔ i.directInvestigationInChina = true := by
  simp [investigationModel, investigationJudgments]

@[legal_model] structure DocumentProvision where
  providesDocuments : Bool
  csrcConsent : Bool
  departmentConsent : Bool
  deriving DecidableEq

@[legal_model] def documentJudgments (d : DocumentProvision) : Bool :=
  !d.providesDocuments || (d.csrcConsent && d.departmentConsent)

@[legal_model] def documentModel : LegalModel (DocumentProvision → Bool) :=
  ⟨{ source := art124p2, methods := [.literal],
     conclusion := "向境外监督管理机构提供与期货业务活动有关的文件和资料，须经证监会和国务院有关主管部门同意，任何单位和个人不得擅自提供。",
     scopeNote := "只核验提供文件资料的双重同意要件，不判断文件资料是否属于与期货业务活动有关。",
     externalFacts := ["是否向境外监管机构提供文件资料、是否经证监会及国务院有关主管部门同意。"] },
   documentJudgments⟩

theorem document_provision_iff (d : DocumentProvision) :
    documentModel.expected d = false ↔
      d.providesDocuments = true ∧ (d.csrcConsent = false ∨ d.departmentConsent = false) := by
  simp [documentModel, documentJudgments]
  grind

theorem both_consents_ok (d : DocumentProvision) (h1 : d.csrcConsent = true)
    (h2 : d.departmentConsent = true) : documentModel.expected d = true := by
  simp [documentModel, documentJudgments, h1, h2]

theorem no_csrc_consent_violation (d : DocumentProvision) (h : d.csrcConsent = false) :
    documentModel.expected { d with providesDocuments := true } = false := by
  simp [documentModel, documentJudgments, h]

end CnLaw.Semantics.FuturesDerivatives.CrossBorder
