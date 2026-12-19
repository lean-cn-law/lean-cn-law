import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第72、75、93、95、96、98条：重整期间、担保权暂停与重整转和解

2006年8月27日通过，2007年6月1日起施行（全国骨架
`CnLawNational.S.CivilCommercial.S020`，`cn_03_020`，版本 `2007-06-01`）。
公开官方文本：
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html

既有 `ReorganizationTermination.lean` 处理第78条终止重整并宣告破产，
`ReorganizationManagement.lean` 处理第72至74条财产与营业管理，
`Meeting.lean` 处理第62、63条会议召集。本模块核验第72条重整期间、
第75条担保权暂停及例外与续营借款担保、第93条重整计划执行终止、
第95条和解申请、第96条和解裁定与担保权恢复行使、第98条和解程序终止，
重点核验待复核线索 `5c3c72a129e1`：重整期间申请和解并获法院裁定和解时，
第75条暂停行使与第96条“自裁定和解之日起可以行使权利”的衔接空白。

日期用同一日序自然数表示（场景中第1日为1月1日，第32日为2月1日）。
模型不判断重整计划、和解协议的实体合法性或法院裁量；多条解释候选并列保存
为待法学复核假设，不认定立法缺陷。第75条第2款仅核验为继续营业借款设定担保
的许可条件；第93条第2至4款、第98条第2句的管理人移交与报告履行结果未建模。
-/

namespace CnLaw.Semantics.Bankruptcy.ReorgToSettlement

open CnLaw CnLaw.Organization

/-! ## 第72条：重整期间的起止 -/

@[legal_source] def art72 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 72, "1"⟩
  quotation := "自人民法院裁定债务人重整之日起至重整程序终止，为重整期间。"

@[legal_model] structure ReorgPeriodFacts where
  /-- 人民法院裁定债务人重整之日；尚未裁定为 none。 -/
  reorgRulingDay : Option Nat
  /-- 重整程序已经终止。 -/
  procedureTerminated : FactStatus

/-- 已裁定重整且尚未终止重整程序时为重整期间；未裁定重整即不在期间内。 -/
@[legal_model] def inReorgPeriod (f : ReorgPeriodFacts) : FactStatus :=
  match f.reorgRulingDay with
  | none => .negated
  | some _ => f.procedureTerminated.not

@[legal_model] def reorgPeriodBinding : LegalModel (ReorgPeriodFacts → FactStatus) :=
  ⟨{ source := art72, methods := [.literal]
     conclusion := "重整期间始于法院裁定重整之日，终于重整程序终止；未裁定重整不进入期间，终止状态未查明保留未定。"
     scopeNote := "仅核验期间状态，不判断重整申请是否符合条件、重整计划执行或和解程序。"
     assumptions := ["日期以同一日序表示；仅比较是否已开始和是否终止。"]
     externalFacts := ["法院裁定重整之日、重整程序是否已终止及其日期。"] },
   inReorgPeriod⟩

@[legal_auxiliary "三值否定的 established 等价条件，供本模块期间与暂停证明复用。"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取的 established 等价条件，供本模块借款主体选择证明复用。"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "强 Kleene 合取左侧为否定时恒为否定，供解除暂停与修法对照证明复用。"]
private theorem and_negated (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "强 Kleene 合取右侧为否定时恒为否定，供解除暂停与修法对照证明复用。"]
private theorem negated_and (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

theorem inReorgPeriod_iff (f : ReorgPeriodFacts) :
    inReorgPeriod f = .established ↔
      (∃ d, f.reorgRulingDay = some d) ∧ f.procedureTerminated = .negated := by
  rcases f with ⟨r, t⟩
  cases r with
  | none => simp [inReorgPeriod]
  | some d =>
      cases t <;> simp [inReorgPeriod, FactStatus.not]

/-! ## 第75条：担保权暂停、恢复请求与续营借款担保 -/

@[legal_source] def art75p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 75, "1"⟩
  quotation := "在重整期间，对债务人的特定财产享有的担保权暂停行使。但是，担保物有损坏或者价值明显减少的可能，足以危害担保权人权利的，担保权人可以向人民法院请求恢复行使担保权。"

@[legal_source] def art75p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 75, "2"⟩
  quotation := "在重整期间，债务人或者管理人为继续营业而借款的，可以为该借款设定担保。"

@[legal_model] structure CollateralFacts where
  period : ReorgPeriodFacts
  /-- 对债务人的特定财产享有担保权。 -/
  specificPropertySecurity : FactStatus
  /-- 担保物有损坏或者价值明显减少的可能。 -/
  damageOrValueDecreaseRisk : FactStatus
  /-- 该可能足以危害担保权人权利。 -/
  sufficientToHarm : FactStatus
  /-- 人民法院已裁定恢复行使担保权。 -/
  courtRestored : FactStatus

/-- 第75条第1款主句：重整期间内对特定财产担保权暂停行使；法院恢复裁定成立时解除。 -/
@[legal_model] def stayApplies (f : CollateralFacts) : FactStatus :=
  FactStatus.all [inReorgPeriod f.period, f.specificPropertySecurity, f.courtRestored.not]

/-- 第75条第1款但书：具备担保物损坏/贬值风险且足以危害权利时，可请求法院恢复行使。 -/
@[legal_model] def mayRequestRestoration (f : CollateralFacts) : FactStatus :=
  FactStatus.all [inReorgPeriod f.period, f.specificPropertySecurity,
    f.damageOrValueDecreaseRisk, f.sufficientToHarm]

@[legal_model] def collateralBinding :
    LegalModel ((CollateralFacts → FactStatus) × (CollateralFacts → FactStatus)) :=
  ⟨{ source := art75p1, methods := [.literal]
     conclusion := "重整期间对特定财产担保权暂停行使；担保物有损坏或明显贬值可能且足以危害权利时，担保权人可请求法院恢复行使；法院恢复裁定成立则暂停不再适用。"
     scopeNote := "仅核验第1款暂停、恢复请求条件与已获恢复裁定后的状态，不判断法院是否准许恢复或担保物估值。"
     assumptions := ["暂停与恢复均以同一重整期间事实判断。"]
     externalFacts := ["重整期间状态、特定财产担保权、担保物损坏或贬值可能及其危害程度、法院恢复裁定。"] },
   (stayApplies, mayRequestRestoration)⟩

theorem stayApplies_iff (f : CollateralFacts) :
    stayApplies f = .established ↔
      inReorgPeriod f.period = .established ∧
        f.specificPropertySecurity = .established ∧ f.courtRestored = .negated := by
  unfold stayApplies
  rw [FactStatus.all_eq_established_iff]
  simp [not_established_iff]

theorem mayRequestRestoration_iff (f : CollateralFacts) :
    mayRequestRestoration f = .established ↔
      inReorgPeriod f.period = .established ∧
        f.specificPropertySecurity = .established ∧
        f.damageOrValueDecreaseRisk = .established ∧
        f.sufficientToHarm = .established := by
  unfold mayRequestRestoration
  rw [FactStatus.all_eq_established_iff]
  simp

theorem restoration_lifts_stay (f : CollateralFacts)
    (hRestored : f.courtRestored = .established) :
    stayApplies f = .negated := by
  unfold stayApplies
  rw [hRestored]
  have hn : FactStatus.not .established = .negated := rfl
  rw [hn]
  simp [FactStatus.all, and_negated, negated_and]

/-- 第75条第2款：重整期间债务人或管理人为继续营业借款，可为该借款设定担保。 -/
@[legal_model] structure LoanSecurityFacts where
  inReorg : FactStatus
  debtorBorrower : FactStatus
  administratorBorrower : FactStatus
  forContinuingBusiness : FactStatus

@[legal_model] def mayGrantLoanSecurity (f : LoanSecurityFacts) : FactStatus :=
  FactStatus.all [f.inReorg, f.debtorBorrower.or f.administratorBorrower,
    f.forContinuingBusiness]

@[legal_model] def loanSecurityBinding : LegalModel (LoanSecurityFacts → FactStatus) :=
  ⟨{ source := art75p2, methods := [.literal]
     conclusion := "重整期间内，债务人或管理人因继续营业借款的，可以为该借款设定担保；两项主体任一即可。"
     scopeNote := "仅核验许可条件，不判断借款或担保合同效力、担保物范围及是否属于继续营业所必需。"
     externalFacts := ["重整期间、借款主体身份、借款用于继续营业及贷款事实。"] },
   mayGrantLoanSecurity⟩

theorem mayGrantLoanSecurity_iff (f : LoanSecurityFacts) :
    mayGrantLoanSecurity f = .established ↔
      f.inReorg = .established ∧
        (f.debtorBorrower = .established ∨ f.administratorBorrower = .established) ∧
        f.forContinuingBusiness = .established := by
  unfold mayGrantLoanSecurity
  rw [FactStatus.all_eq_established_iff]
  simp [or_established_iff]

/-! ## 第93条与第98条：终止计划执行、终止和解程序的必要衔接 -/

@[legal_source] def art93p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 93, "1"⟩
  quotation := "债务人不能执行或者不执行重整计划的，人民法院经管理人或者利害关系人请求，应当裁定终止重整计划的执行，并宣告债务人破产。"

@[legal_model] structure PlanExecutionFailureFacts where
  /-- 债务人不能执行或者不执行重整计划。 -/
  cannotOrDoesNotExecute : FactStatus
  /-- 管理人或者利害关系人提出请求。 -/
  requestedByManagerOrInterested : FactStatus

@[legal_model] def planExecutionTerminationDuty (f : PlanExecutionFailureFacts) : FactStatus :=
  FactStatus.all [f.cannotOrDoesNotExecute, f.requestedByManagerOrInterested]

@[legal_model] def planExecutionBinding : LegalModel (PlanExecutionFailureFacts → FactStatus) :=
  ⟨{ source := art93p1, methods := [.literal]
     conclusion := "债务人有不能执行或不执行重整计划的事由，且经管理人或利害关系人请求时，法院应裁定终止重整计划执行并宣告破产。"
     scopeNote := "仅核验第93条第1款两项裁判义务的触发条件；不判断第2至4款清偿承诺失效、所受清偿效力、同顺位继续分配及计划执行担保继续有效，也不将本条直接等同于第72条重整程序终止以外的其他程序效果。"
     externalFacts := ["重整计划执行情况、请求主体身份及请求事实。"] },
   planExecutionTerminationDuty⟩

theorem planExecutionTerminationDuty_iff (f : PlanExecutionFailureFacts) :
    planExecutionTerminationDuty f = .established ↔
      f.cannotOrDoesNotExecute = .established ∧
        f.requestedByManagerOrInterested = .established := by
  simp [planExecutionTerminationDuty, FactStatus.all_eq_established_iff]

@[legal_source] def art98p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 98, "1"⟩
  quotation := "债权人会议通过和解协议的，由人民法院裁定认可，终止和解程序，并予以公告。管理人应当向债务人移交财产和营业事务，并向人民法院提交执行职务的报告。"

@[legal_model] structure SettlementClosureFacts where
  /-- 债权人会议通过和解协议。 -/
  agreementPassed : FactStatus

/-- 和解协议经会议通过后，法院认可、终止和解程序并公告的触发状态；
管理人移交与报告义务同条并列表述，本模型不判断其实际履行。 -/
@[legal_model] def settlementClosureDuty (f : SettlementClosureFacts) : FactStatus :=
  f.agreementPassed

@[legal_model] def settlementClosureBinding : LegalModel (SettlementClosureFacts → FactStatus) :=
  ⟨{ source := art98p1, methods := [.literal]
     conclusion := "债权人会议通过和解协议即触发法院裁定认可、终止和解程序并公告；同条另列管理人移交财产营业事务和报告义务。"
     scopeNote := "仅核验第98条和解程序终止的触发条件，不判断协议内容合法性、认可裁定内容或管理人是否实际移交、提交报告。"
     externalFacts := ["债权人会议是否通过和解协议及协议通过事实。"] },
   settlementClosureDuty⟩

theorem settlementClosureDuty_iff (f : SettlementClosureFacts) :
    settlementClosureDuty f = .established ↔ f.agreementPassed = .established := by
  rfl

/-! ## 第95条：和解申请及重整期间的适用争议 -/

@[legal_source] def art95p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 95, "1"⟩
  quotation := "债务人可以依照本法规定，直接向人民法院申请和解；也可以在人民法院受理破产申请后、宣告债务人破产前，向人民法院申请和解。"

@[legal_source] def art95p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 95, "2"⟩
  quotation := "债务人申请和解，应当提出和解协议草案。"

@[legal_model] structure SettlementApplicationFacts where
  applicantIsDebtor : FactStatus
  /-- 法院已受理破产申请。 -/
  acceptedBankruptcy : FactStatus
  /-- 法院已宣告债务人破产。 -/
  bankruptcyDeclared : FactStatus
  /-- true 为第95条第1款前段直接申请；false 为受理后、宣告破产前申请。 -/
  directRoute : Bool
  /-- 债务人已提出和解协议草案。 -/
  draftSubmitted : FactStatus
  /-- 是否处于第72条重整期间。 -/
  reorgPeriodActive : FactStatus

/-- 第95条第1款的时间路径条件：直接申请以尚未受理破产申请、尚未宣告破产为前提；
受理后路径要求在受理后且宣告破产前。日期状态矛盾时按三值合取保留未定或否定，
不把已宣告破产的事实放行到任一路径。 -/
@[legal_model] def settlementWindow (f : SettlementApplicationFacts) : FactStatus :=
  if f.directRoute then
    FactStatus.all [f.acceptedBankruptcy.not, f.bankruptcyDeclared.not]
  else
    FactStatus.all [f.acceptedBankruptcy, f.bankruptcyDeclared.not]

/-- 第95条文义资格：债务人提出草案，且满足直接申请（尚未受理、尚未宣告破产）
或受理后宣告前窗口；字面未额外排除重整期间。 -/
@[legal_model] def eligibleSettlementLiteral (f : SettlementApplicationFacts) : FactStatus :=
  FactStatus.all [f.applicantIsDebtor, settlementWindow f, f.draftSubmitted]

/-- 候选限缩读法：认为重整期间与和解程序互斥，故在重整期间内不符合第95条资格。 -/
@[legal_model] def eligibleSettlementNoReorg (f : SettlementApplicationFacts) : FactStatus :=
  (eligibleSettlementLiteral f).and f.reorgPeriodActive.not

@[legal_model] def settlementApplicationBinding :
    LegalModel ((SettlementApplicationFacts → FactStatus) ×
      (SettlementApplicationFacts → FactStatus) ×
      (SettlementApplicationFacts → FactStatus)) :=
  ⟨{ source := art95p1, methods := [.literal, .systematic]
     supporting := [⟨art95p2, .relatedProvision, "债务人申请和解应当提出和解协议草案。"⟩]
     conclusion := "债务人为申请人且提出草案；直接申请或受理后、宣告破产前均可。条文字面未排除重整期间，另列互斥候选限缩读法供复核。"
     scopeNote := "仅核验第95条申请资格与时间窗口；是否受理和解申请、法院审查标准及程序转换由第96条及个案判断。互斥读法为待复核候选，不是现行明文。"
     externalFacts := ["债务人身份、是否提交草案、法院受理与宣告破产事实、是否处于重整期间。"] },
   (settlementWindow, eligibleSettlementLiteral, eligibleSettlementNoReorg)⟩

theorem settlementWindow_iff (f : SettlementApplicationFacts) :
    settlementWindow f = .established ↔
      (f.directRoute = true ∧ f.acceptedBankruptcy = .negated ∧
        f.bankruptcyDeclared = .negated) ∨
      (f.directRoute = false ∧ f.acceptedBankruptcy = .established ∧
        f.bankruptcyDeclared = .negated) := by
  unfold settlementWindow
  by_cases h : f.directRoute = true
  · simp [h, FactStatus.all_eq_established_iff, not_established_iff]
  · have hfalse : f.directRoute = false := by
      cases hb : f.directRoute <;> simp_all
    simp [hfalse, FactStatus.all_eq_established_iff, not_established_iff]

theorem eligibleSettlementLiteral_iff (f : SettlementApplicationFacts) :
    eligibleSettlementLiteral f = .established ↔
      f.applicantIsDebtor = .established ∧
        (((f.directRoute = true ∧ f.acceptedBankruptcy = .negated ∧
            f.bankruptcyDeclared = .negated) ∨
          (f.directRoute = false ∧ f.acceptedBankruptcy = .established ∧
            f.bankruptcyDeclared = .negated)) ∧
          f.draftSubmitted = .established) := by
  unfold eligibleSettlementLiteral
  rw [FactStatus.all_eq_established_iff]
  simp [settlementWindow_iff]

/-- 直接申请路径的失序输入回归：法院已受理或已宣告破产时，不得借直接申请
绕过第95条第1款前段的时间限制，窗口与资格均返回否定。 -/
theorem settlement_direct_route_fail_closed :
    let f : SettlementApplicationFacts :=
      { applicantIsDebtor := .established, acceptedBankruptcy := .established,
        bankruptcyDeclared := .established, directRoute := true,
        draftSubmitted := .established, reorgPeriodActive := .negated }
    settlementWindow f = .negated ∧
    eligibleSettlementLiteral f = .negated ∧
    eligibleSettlementNoReorg f = .negated := by
  decide

/-- 重整期间内按第95条文义仍可申请和解，但互斥候选读法否定该资格，二者并列待核。 -/
theorem settlement_exclusion_difference (f : SettlementApplicationFacts)
    (hLit : eligibleSettlementLiteral f = .established)
    (hReorg : f.reorgPeriodActive = .established) :
    eligibleSettlementLiteral f = .established ∧ eligibleSettlementNoReorg f = .negated := by
  constructor
  · exact hLit
  · simp [eligibleSettlementNoReorg, hLit, hReorg, FactStatus.not, FactStatus.and]

/-! ## 第96条：和解裁定与担保权自裁定之日起可以行使 -/

@[legal_source] def art96p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 96, "1"⟩
  quotation := "人民法院经审查认为和解申请符合本法规定的，应当裁定和解，予以公告，并召集债权人会议讨论和解协议草案。"

@[legal_source] def art96p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 96, "2"⟩
  quotation := "对债务人的特定财产享有担保权的权利人，自人民法院裁定和解之日起可以行使权利。"

@[legal_model] structure SettlementRulingFacts where
  /-- 法院经审查认为和解申请符合本法规定。 -/
  reviewedAsConforming : FactStatus
  /-- 法院裁定和解之日；尚未裁定为 none。 -/
  settlementRulingDay : Option Nat
  /-- 申请人对债务人特定财产享有担保权。 -/
  specificPropertySecurity : FactStatus
  /-- 担保权人请求行使权利的日期；未请求为 none。 -/
  exerciseDay : Option Nat

/-- 第96条第1款：经审查认为符合本法规定即应裁定和解、公告并召集债权人会议。 -/
@[legal_model] def settlementRulingDuty (f : SettlementRulingFacts) : FactStatus :=
  f.reviewedAsConforming

/-- 第96条第2款：自裁定和解之日起，特定财产担保权人可以行使权利。
法院审查否定和解申请的，不得进入裁定和解后的行使权；审查结论未定时保留未定。 -/
@[legal_model] def mayExerciseFromSettlement (f : SettlementRulingFacts) : FactStatus :=
  FactStatus.all [f.reviewedAsConforming, f.specificPropertySecurity,
    (match f.settlementRulingDay, f.exerciseDay with
     | some r, some q => FactStatus.ofBool (decide (r ≤ q))
     | _, _ => .undetermined)]

@[legal_model] def settlementRulingBinding :
    LegalModel ((SettlementRulingFacts → FactStatus) × (SettlementRulingFacts → FactStatus)) :=
  ⟨{ source := art96p2, methods := [.literal, .systematic]
     supporting := [⟨art96p1, .relatedProvision, "第1款审查符合本法规定的和解申请应裁定和解并公告、召集会议；第2款担保权自裁定和解之日起可行使。"⟩]
     conclusion := "审查认为和解申请符合本法即触发法院裁定和解等程序义务；对特定财产享有担保权的权利人自裁定和解之日起可以行使权利。"
     scopeNote := "仅核验第96条审查符合后的裁定义务与担保权行使起始日；不判断和解申请是否实质合法、裁定是否当然终止重整程序或通知送达。"
     assumptions := ["日期以同一日序表示；裁定和解之日当日及以后视为可以行使。"]
     externalFacts := ["审查结论、裁定和解日期、担保权人身份及请求行使日期。"] },
   (settlementRulingDuty, mayExerciseFromSettlement)⟩

theorem settlementRulingDuty_iff (f : SettlementRulingFacts) :
    settlementRulingDuty f = .established ↔ f.reviewedAsConforming = .established := by
  rfl

theorem mayExerciseFromSettlement_iff (f : SettlementRulingFacts) (r q : Nat)
    (hr : f.settlementRulingDay = some r) (hq : f.exerciseDay = some q) :
    mayExerciseFromSettlement f = .established ↔
      f.reviewedAsConforming = .established ∧
        f.specificPropertySecurity = .established ∧ r ≤ q := by
  unfold mayExerciseFromSettlement
  rw [FactStatus.all_eq_established_iff]
  rw [hr, hq]
  by_cases h : r ≤ q <;> simp [h, FactStatus.ofBool]

/-! ## 第75条与第96条在同一重整转和解事实下的冲突与解释候选 -/

@[legal_model] structure ConversionFacts where
  /-- 重整期间及终止状态；procedureTerminated 未因和解裁定自动置为终止。 -/
  reorg : ReorgPeriodFacts
  /-- 对债务人特定财产享有担保权。 -/
  specificPropertySecurity : FactStatus
  /-- 法院已裁定恢复行使担保权（第75条但书）。 -/
  courtRestored : FactStatus
  /-- 法院裁定和解之日；尚未裁定为 none。 -/
  settlementRulingDay : Option Nat
  /-- 担保权人请求行使权利之日；未请求为 none。 -/
  exerciseDay : Option Nat

/-- 重整裁定日、和解裁定日与请求行使日的先后校验：重整裁定不得晚于和解裁定，
和解裁定不得晚于请求行使日。未裁定重整时返回否定；日期组合不完整或倒序时保留未定，
不让矛盾日序支撑暂停或行使权结论。 -/
@[legal_model] def conversionOrder (f : ConversionFacts) : FactStatus :=
  match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
  | some r, some s, some q =>
      if r ≤ s ∧ s ≤ q then .established else .undetermined
  | some r, some s, none =>
      if r ≤ s then .established else .undetermined
  | some _, none, _ => .established
  | none, _, _ => .negated

/-- 按字面第72、75条：只要重整程序未终止，重整期间继续，担保权仍暂停行使；
和解裁定早于重整裁定等倒序日期不能支撑暂停结论。 -/
@[legal_model] def conversionStay (f : ConversionFacts) : FactStatus :=
  FactStatus.all [inReorgPeriod f.reorg, f.specificPropertySecurity, f.courtRestored.not,
    conversionOrder f]

/-- 按字面第96条第2款：裁定和解之日起担保权人可以行使权利，且须满足重整裁定、
和解裁定与请求行使日的先后顺序。 -/
@[legal_model] def conversionExerciseRight (f : ConversionFacts) : FactStatus :=
  f.specificPropertySecurity.and
    (match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
     | some r, some s, some q =>
         if r ≤ s ∧ s ≤ q then .established else .undetermined
     | _, _, _ => .undetermined)

/-- 候选解释：将法院裁定和解视为程序转换，从而终止重整期间、解除第75条暂停。
请求行使日早于和解裁定日等矛盾日序保留未定，不误称暂停已解除。 -/
@[legal_model] def conversionStayConversion (f : ConversionFacts) : FactStatus :=
  match f.settlementRulingDay with
  | none => conversionStay f
  | some s =>
      match f.reorg.reorgRulingDay with
      | none => .undetermined
      | some r =>
          if r ≤ s then
            match f.exerciseDay with
            | some q => if s ≤ q then .negated else .undetermined
            | none => .negated
          else .undetermined

@[legal_model] def conversionBinding :
    LegalModel ((ConversionFacts → FactStatus) ×
      (ConversionFacts → FactStatus) × (ConversionFacts → FactStatus)) :=
  ⟨{ source := art75p1, methods := [.literal, .systematic]
     supporting :=
       [⟨art72, .relatedProvision, "重整期间至重整程序终止；条文未明示和解裁定终止重整程序。"⟩,
        ⟨art96p2, .relatedProvision, "担保权人自法院裁定和解之日起可以行使权利；与仍在存续的重整期间暂停行使并存。"⟩]
     conclusion := "同一事实下若重整程序未因和解裁定终止，第72条重整期间继续存在，第75条暂停行使与第96条第2款可行使权利同时成立，形成规范衔接冲突；该冲突如实保留待法学复核，不擅自选择其一。"
     scopeNote := "仅核验重整期间未终止时两项规范效果并存；不判断第95条是否应受理、第96条裁定是否当然终止重整程序或担保权行使的具体程序；日序倒序时保留未定。"
     externalFacts := ["重整裁定日、重整程序是否终止、和解裁定日、特定财产担保权、请求行使日及法院恢复裁定。"] },
   (conversionStay, conversionExerciseRight, conversionStayConversion)⟩

theorem conversionStay_iff (f : ConversionFacts) :
    conversionStay f = .established ↔
      inReorgPeriod f.reorg = .established ∧
        f.specificPropertySecurity = .established ∧ f.courtRestored = .negated ∧
        conversionOrder f = .established := by
  unfold conversionStay
  rw [FactStatus.all_eq_established_iff]
  simp [not_established_iff]

/-- 同一重整转和解事实下，第75条暂停与第96条可行使同时被证成，如实暴露冲突；
相关日期须满足重整裁定日不晚于和解裁定日、和解裁定日不晚于请求行使日。 -/
theorem literal_conflict_on_conversion (f : ConversionFacts)
    (hActive : inReorgPeriod f.reorg = .established)
    (hSec : f.specificPropertySecurity = .established)
    (hNoRestore : f.courtRestored = .negated)
    (r s q : Nat) (hReorg : f.reorg.reorgRulingDay = some r)
    (hRuling : f.settlementRulingDay = some s)
    (hExercise : f.exerciseDay = some q) (hOrder₁ : r ≤ s) (hOrder₂ : s ≤ q) :
    conversionStay f = .established ∧ conversionExerciseRight f = .established := by
  have hOrder : conversionOrder f = .established := by
    simp [conversionOrder, hReorg, hRuling, hExercise, hOrder₁, hOrder₂]
  constructor
  · exact (conversionStay_iff f).2 ⟨hActive, hSec, hNoRestore, hOrder⟩
  · unfold conversionExerciseRight
    rw [FactStatus.and_eq_established_iff]
    simp [hReorg, hRuling, hExercise, hOrder₁, hOrder₂, hSec]

@[legal_auxiliary "第75条与第96条字面并存解释的开放候选元数据，待法学复核。"]
def literalConversionReading : Interpretation.Candidate ConversionFacts where
  id := "enterprise-bankruptcy-75-96-literal-continuation"
  provisionId := "cn_03_020#art75"
  methods := [.literal]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《企业破产法》第72、75、96条字面并存候选"
      effectiveDate := some 20070601
      scopeNote := "重整程序未明示终止时，第75条暂停继续与第96条行使权并存；待法学复核。" }
  status := .unverified
  applies := fun f =>
    inReorgPeriod f.reorg = .established ∧
      f.specificPropertySecurity = .established ∧
      (∃ d, f.settlementRulingDay = some d)
  holds := fun f => conversionStay f = .established

@[legal_auxiliary "和解裁定终止重整期间的开放候选元数据，待法学复核。"]
def conversionReading : Interpretation.Candidate ConversionFacts where
  id := "enterprise-bankruptcy-75-96-conversion-ends-reorg"
  provisionId := "cn_03_020#art96"
  methods := [.systematic, .purposive]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《企业破产法》第72、95、96条程序转换候选"
      effectiveDate := some 20070601
      scopeNote := "主张法院裁定和解即终止重整期间，第75条暂停不再适用而由第96条行使权支配；待法学复核。" }
  status := .unverified
  applies := fun f =>
    inReorgPeriod f.reorg = .established ∧
      f.specificPropertySecurity = .established ∧
      (∃ d, f.settlementRulingDay = some d)
  holds := fun f => conversionStayConversion f = .established

theorem conversion_candidates_diverge (f : ConversionFacts)
    (hActive : inReorgPeriod f.reorg = .established)
    (hSec : f.specificPropertySecurity = .established)
    (hNoRestore : f.courtRestored = .negated)
    (r d : Nat) (hReorg : f.reorg.reorgRulingDay = some r)
    (hRuling : f.settlementRulingDay = some d) (hOrder : r ≤ d)
    (hExercise : f.exerciseDay = none ∨ ∃ q, f.exerciseDay = some q ∧ d ≤ q) :
    conversionStay f = .established ∧ conversionStayConversion f = .negated := by
  rcases hExercise with hNone | ⟨q, hq, hdq⟩
  · have hOrderStatus : conversionOrder f = .established := by
      simp [conversionOrder, hReorg, hRuling, hOrder, hNone]
    constructor
    · exact (conversionStay_iff f).2 ⟨hActive, hSec, hNoRestore, hOrderStatus⟩
    · simp [conversionStayConversion, hRuling, hReorg, hOrder, hNone]
  · have hOrderStatus : conversionOrder f = .established := by
      simp [conversionOrder, hReorg, hRuling, hOrder, hq, hdq]
    constructor
    · exact (conversionStay_iff f).2 ⟨hActive, hSec, hNoRestore, hOrderStatus⟩
    · simp [conversionStayConversion, hRuling, hReorg, hOrder, hq, hdq]

theorem conversion_candidate_disagreement :
    Interpretation.DisagreeOn
      literalConversionReading.applies literalConversionReading.holds
      conversionReading.holds := by
  let witness : ConversionFacts :=
    { reorg := { reorgRulingDay := some 1, procedureTerminated := .negated },
      specificPropertySecurity := .established, courtRestored := .negated,
      settlementRulingDay := some 33, exerciseDay := some 41 }
  refine ⟨witness, ?_, ?_⟩
  · refine ⟨?_, rfl, ⟨33, rfl⟩⟩
    simp [inReorgPeriod, witness]
  · left
    constructor
    · simp [literalConversionReading, conversionStay, conversionOrder, inReorgPeriod, witness]
    · simp [conversionReading, conversionStayConversion, witness]

theorem conversion_candidate_status (f : ConversionFacts) :
    literalConversionReading.isCurrent = false ∧ conversionReading.isCurrent = false ∧
    (literalConversionReading.holds f ↔ conversionStay f = .established) ∧
    (conversionReading.holds f ↔ conversionStayConversion f = .established) := by
  simp [literalConversionReading, conversionReading, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 修法对照（非现行明文）：假设法院裁定和解时重整程序明确终止，则第75条暂停不再适用。
和解裁定日早于重整裁定日的矛盾日序不触发终止，保留原重整期间状态。 -/
@[legal_auxiliary "修法对照：假设和解裁定明确终止重整程序，非现行明文。"]
def patchedTerminateReorg (f : ConversionFacts) : ReorgPeriodFacts :=
  match f.settlementRulingDay, f.reorg.reorgRulingDay with
  | some s, some r => if r ≤ s then { f.reorg with procedureTerminated := .established } else f.reorg
  | _, _ => f.reorg

theorem patched_conversion_removes_stay (f : ConversionFacts) (r d : Nat)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hRuling : f.settlementRulingDay = some d) (hOrder : r ≤ d) :
    conversionStay { f with reorg := patchedTerminateReorg f } = .negated := by
  have hR : patchedTerminateReorg f = { f.reorg with procedureTerminated := .established } := by
    simp [patchedTerminateReorg, hRuling, hReorg, hOrder]
  rw [hR]
  unfold conversionStay
  have hPeriod :
      inReorgPeriod { f.reorg with procedureTerminated := .established } = .negated := by
    rcases f.reorg with ⟨r, t⟩
    cases r <;> rfl
  rw [hPeriod]
  simp [FactStatus.all, negated_and]

/-- 倒序日期的失序输入回归：请求行使早于和解裁定、和解裁定早于重整裁定或
尚未裁定重整时，暂停、行使权与程序转换候选均不得返回肯定或解除结论。 -/
theorem conversion_dates_fail_closed :
    let earlyExercise : ConversionFacts :=
      { reorg := { reorgRulingDay := some 1, procedureTerminated := .negated },
        specificPropertySecurity := .established, courtRestored := .negated,
        settlementRulingDay := some 33, exerciseDay := some 10 }
    let lateReorg : ConversionFacts :=
      { reorg := { reorgRulingDay := some 100, procedureTerminated := .negated },
        specificPropertySecurity := .established, courtRestored := .negated,
        settlementRulingDay := some 33, exerciseDay := some 41 }
    conversionStayConversion earlyExercise = .undetermined ∧
    conversionStay lateReorg = .undetermined ∧
    conversionExerciseRight lateReorg = .undetermined := by
  decide

/-- 合成场景：第1日（1月1日）裁定重整，第32日（2月1日）申请和解，
第33日（2月2日）裁定和解，第41日（2月10日）请求行使担保权；重整程序未终止时
第75条暂停与第96条可行使同时成立，且第95条互斥候选与字面候选给出相反资格。 -/
theorem reorg_to_settlement_scenario :
    let reorg : ReorgPeriodFacts :=
      { reorgRulingDay := some 1, procedureTerminated := .negated }
    let application : SettlementApplicationFacts :=
      { applicantIsDebtor := .established, acceptedBankruptcy := .established,
        bankruptcyDeclared := .negated, directRoute := false,
        draftSubmitted := .established, reorgPeriodActive := inReorgPeriod reorg }
    let conversion : ConversionFacts :=
      { reorg := reorg, specificPropertySecurity := .established,
        courtRestored := .negated, settlementRulingDay := some 33,
        exerciseDay := some 41 }
    inReorgPeriod reorg = .established ∧
    eligibleSettlementLiteral application = .established ∧
    eligibleSettlementNoReorg application = .negated ∧
    conversionStay conversion = .established ∧
    conversionExerciseRight conversion = .established := by
  decide

end CnLaw.Semantics.Bankruptcy.ReorgToSettlement
