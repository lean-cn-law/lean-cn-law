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

@[legal_auxiliary "强 Kleene 合取三态等价，供本模块各输出分量排错证明复用。"]
private theorem and_three_state (a b : FactStatus) :
    (a.and b = .established ↔ a = .established ∧ b = .established) ∧
    (a.and b = .negated ↔ a = .negated ∨ b = .negated) ∧
    (a.and b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined)) := by
  cases a <;> cases b <;> simp [FactStatus.and] <;> decide

@[legal_auxiliary "强 Kleene 析取三态等价，供本模块析取分量排错证明复用。"]
private theorem or_three_state (a b : FactStatus) :
    (a.or b = .established ↔ a = .established ∨ b = .established) ∧
    (a.or b = .negated ↔ a = .negated ∧ b = .negated) ∧
    (a.or b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined)) := by
  cases a <;> cases b <;> simp [FactStatus.or] <;> decide

@[legal_auxiliary "三值否定的三态等价，供本模块否定分量排错证明复用。"]
private theorem not_three_state (a : FactStatus) :
    (a.not = .established ↔ a = .negated) ∧
    (a.not = .negated ↔ a = .established) ∧
    (a.not = .undetermined ↔ a = .undetermined) := by
  cases a <;> simp [FactStatus.not]

@[legal_auxiliary "三元素强 Kleene 合取三态等价，供本模块三要素输出证明复用。"]
private theorem all3_three_state (a b c : FactStatus) :
    (FactStatus.all [a, b, c] = .established ↔
      a = .established ∧ b = .established ∧ c = .established) ∧
    (FactStatus.all [a, b, c] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated) ∧
    (FactStatus.all [a, b, c] = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined)) := by
  cases a <;> cases b <;> cases c <;>
    simp [FactStatus.all, FactStatus.and] <;> decide

@[legal_auxiliary "四元素强 Kleene 合取三态等价，供暂停等四条件输出证明复用。"]
private theorem all4_three_state (a b c d : FactStatus) :
    (FactStatus.all [a, b, c, d] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established) ∧
    (FactStatus.all [a, b, c, d] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated) ∧
    (FactStatus.all [a, b, c, d] = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated ∧ d ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined ∨
          d = .undetermined)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [FactStatus.all, FactStatus.and] <;> decide

theorem inReorgPeriod_iff (f : ReorgPeriodFacts) :
    inReorgPeriod f = .established ↔
      (∃ d, f.reorgRulingDay = some d) ∧ f.procedureTerminated = .negated := by
  rcases f with ⟨r, t⟩
  cases r with
  | none => simp [inReorgPeriod]
  | some d =>
      cases t <;> simp [inReorgPeriod, FactStatus.not]

/-- 第72条重整期间的完整三态刻画：未裁定重整为否定，已裁定且终止未查明为未定。 -/
theorem inReorgPeriod_three_state (f : ReorgPeriodFacts) :
    (inReorgPeriod f = .established ↔
      (∃ d, f.reorgRulingDay = some d) ∧ f.procedureTerminated = .negated) ∧
    (inReorgPeriod f = .negated ↔
      f.reorgRulingDay = none ∨ f.procedureTerminated = .established) ∧
    (inReorgPeriod f = .undetermined ↔
      (∃ d, f.reorgRulingDay = some d) ∧ f.procedureTerminated = .undetermined) := by
  rcases f with ⟨r, t⟩
  cases r with
  | none => simp [inReorgPeriod]
  | some d => cases t <;> simp [inReorgPeriod, FactStatus.not]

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

/-- 第75条第1款暂停的完整三态刻画：恢复裁定成立或任一前提否定即否定。 -/
theorem stayApplies_three_state (f : CollateralFacts) :
    (stayApplies f = .established ↔
      inReorgPeriod f.period = .established ∧
        f.specificPropertySecurity = .established ∧ f.courtRestored = .negated) ∧
    (stayApplies f = .negated ↔
      inReorgPeriod f.period = .negated ∨
        f.specificPropertySecurity = .negated ∨ f.courtRestored = .established) ∧
    (stayApplies f = .undetermined ↔
      inReorgPeriod f.period ≠ .negated ∧
        f.specificPropertySecurity ≠ .negated ∧ f.courtRestored ≠ .established ∧
        (inReorgPeriod f.period = .undetermined ∨
          f.specificPropertySecurity = .undetermined ∨
          f.courtRestored = .undetermined)) := by
  unfold stayApplies
  have hstay := all3_three_state (inReorgPeriod f.period) f.specificPropertySecurity
    f.courtRestored.not
  have hnot := not_three_state f.courtRestored
  refine ⟨?_, ?_, ?_⟩
  · rw [hstay.1]
    simp [hnot.1]
  · rw [hstay.2.1]
    simp [hnot.2.1]
  · rw [hstay.2.2]
    simp [hnot.2.1, hnot.2.2]

/-- 第75条第1款恢复请求的完整三态刻画：四项前提缺任一项即不成立，未定不被折为否定。 -/
theorem mayRequestRestoration_three_state (f : CollateralFacts) :
    (mayRequestRestoration f = .established ↔
      inReorgPeriod f.period = .established ∧
        f.specificPropertySecurity = .established ∧
        f.damageOrValueDecreaseRisk = .established ∧
        f.sufficientToHarm = .established) ∧
    (mayRequestRestoration f = .negated ↔
      inReorgPeriod f.period = .negated ∨
        f.specificPropertySecurity = .negated ∨
        f.damageOrValueDecreaseRisk = .negated ∨
        f.sufficientToHarm = .negated) ∧
    (mayRequestRestoration f = .undetermined ↔
      inReorgPeriod f.period ≠ .negated ∧
        f.specificPropertySecurity ≠ .negated ∧
        f.damageOrValueDecreaseRisk ≠ .negated ∧
        f.sufficientToHarm ≠ .negated ∧
        (inReorgPeriod f.period = .undetermined ∨
          f.specificPropertySecurity = .undetermined ∨
          f.damageOrValueDecreaseRisk = .undetermined ∨
          f.sufficientToHarm = .undetermined)) := by
  unfold mayRequestRestoration
  have hreq := all4_three_state (inReorgPeriod f.period) f.specificPropertySecurity
    f.damageOrValueDecreaseRisk f.sufficientToHarm
  refine ⟨hreq.1, hreq.2.1, hreq.2.2⟩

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

/-- 第75条第2款续营借款担保许可的完整三态刻画。 -/
theorem mayGrantLoanSecurity_three_state (f : LoanSecurityFacts) :
    (mayGrantLoanSecurity f = .established ↔
      f.inReorg = .established ∧
        (f.debtorBorrower = .established ∨ f.administratorBorrower = .established) ∧
        f.forContinuingBusiness = .established) ∧
    (mayGrantLoanSecurity f = .negated ↔
      f.inReorg = .negated ∨
        (f.debtorBorrower = .negated ∧ f.administratorBorrower = .negated) ∨
        f.forContinuingBusiness = .negated) ∧
    (mayGrantLoanSecurity f = .undetermined ↔
      f.inReorg ≠ .negated ∧
        ¬ (f.debtorBorrower = .negated ∧ f.administratorBorrower = .negated) ∧
        f.forContinuingBusiness ≠ .negated ∧
        (f.inReorg = .undetermined ∨
          (f.debtorBorrower ≠ .established ∧ f.administratorBorrower ≠ .established ∧
            (f.debtorBorrower = .undetermined ∨
              f.administratorBorrower = .undetermined)) ∨
          f.forContinuingBusiness = .undetermined)) := by
  unfold mayGrantLoanSecurity
  have h := all3_three_state f.inReorg
    (f.debtorBorrower.or f.administratorBorrower) f.forContinuingBusiness
  have hor := or_three_state f.debtorBorrower f.administratorBorrower
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp [hor.1]
  · rw [h.2.1]
    simp [hor.2.1]
  · rw [h.2.2]
    simp [hor.2.1, hor.2.2]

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

/-- 第93条第1款终止计划执行触发条件的完整三态刻画。 -/
theorem planExecutionTerminationDuty_three_state (f : PlanExecutionFailureFacts) :
    (planExecutionTerminationDuty f = .established ↔
      f.cannotOrDoesNotExecute = .established ∧
        f.requestedByManagerOrInterested = .established) ∧
    (planExecutionTerminationDuty f = .negated ↔
      f.cannotOrDoesNotExecute = .negated ∨
        f.requestedByManagerOrInterested = .negated) ∧
    (planExecutionTerminationDuty f = .undetermined ↔
      f.cannotOrDoesNotExecute ≠ .negated ∧
        f.requestedByManagerOrInterested ≠ .negated ∧
        (f.cannotOrDoesNotExecute = .undetermined ∨
          f.requestedByManagerOrInterested = .undetermined)) := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [planExecutionTerminationDuty, FactStatus.all, FactStatus.and] <;> decide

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

/-- 第98条和解协议通过后的程序终止触发三态刻画（模块内背景）。 -/
theorem settlementClosureDuty_three_state (f : SettlementClosureFacts) :
    (settlementClosureDuty f = .established ↔ f.agreementPassed = .established) ∧
    (settlementClosureDuty f = .negated ↔ f.agreementPassed = .negated) ∧
    (settlementClosureDuty f = .undetermined ↔ f.agreementPassed = .undetermined) := by
  rcases f with ⟨a⟩
  cases a <;> simp [settlementClosureDuty]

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

/-- 第95条申请窗口的完整三态刻画：日期未核定为未定，不误折为否定。 -/
theorem settlementWindow_three_state (f : SettlementApplicationFacts) :
    (settlementWindow f = .established ↔
      (f.directRoute = true ∧ f.acceptedBankruptcy = .negated ∧
        f.bankruptcyDeclared = .negated) ∨
      (f.directRoute = false ∧ f.acceptedBankruptcy = .established ∧
        f.bankruptcyDeclared = .negated)) ∧
    (settlementWindow f = .negated ↔
      (f.directRoute = true ∧
        (f.acceptedBankruptcy = .established ∨ f.bankruptcyDeclared = .established)) ∨
      (f.directRoute = false ∧
        (f.acceptedBankruptcy = .negated ∨ f.bankruptcyDeclared = .established))) ∧
    (settlementWindow f = .undetermined ↔
      (f.directRoute = true ∧ f.acceptedBankruptcy ≠ .established ∧
        f.bankruptcyDeclared ≠ .established ∧
        (f.acceptedBankruptcy = .undetermined ∨
          f.bankruptcyDeclared = .undetermined)) ∨
      (f.directRoute = false ∧ f.acceptedBankruptcy ≠ .negated ∧
        f.bankruptcyDeclared ≠ .established ∧
        (f.acceptedBankruptcy = .undetermined ∨
          f.bankruptcyDeclared = .undetermined))) := by
  rcases f with ⟨debtor, acc, decl, direct, draft, reorg⟩
  cases direct <;> cases acc <;> cases decl <;>
    simp [settlementWindow, FactStatus.all, FactStatus.and, FactStatus.not] <;> decide

/-- 第95条文义申请资格的完整三态刻画，保留重整期间字面可申请的候选结论。 -/
theorem eligibleSettlementLiteral_three_state (f : SettlementApplicationFacts) :
    (eligibleSettlementLiteral f = .established ↔
      f.applicantIsDebtor = .established ∧ settlementWindow f = .established ∧
        f.draftSubmitted = .established) ∧
    (eligibleSettlementLiteral f = .negated ↔
      f.applicantIsDebtor = .negated ∨ settlementWindow f = .negated ∨
        f.draftSubmitted = .negated) ∧
    (eligibleSettlementLiteral f = .undetermined ↔
      f.applicantIsDebtor ≠ .negated ∧ settlementWindow f ≠ .negated ∧
        f.draftSubmitted ≠ .negated ∧
        (f.applicantIsDebtor = .undetermined ∨
          settlementWindow f = .undetermined ∨
          f.draftSubmitted = .undetermined)) := by
  unfold eligibleSettlementLiteral
  have h := all3_three_state f.applicantIsDebtor (settlementWindow f)
    f.draftSubmitted
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- 第95条互斥候选资格的完整三态刻画。 -/
theorem eligibleSettlementNoReorg_three_state (f : SettlementApplicationFacts) :
    (eligibleSettlementNoReorg f = .established ↔
      eligibleSettlementLiteral f = .established ∧
        f.reorgPeriodActive = .negated) ∧
    (eligibleSettlementNoReorg f = .negated ↔
      eligibleSettlementLiteral f = .negated ∨
        f.reorgPeriodActive = .established) ∧
    (eligibleSettlementNoReorg f = .undetermined ↔
      eligibleSettlementLiteral f ≠ .negated ∧
        f.reorgPeriodActive ≠ .established ∧
        (eligibleSettlementLiteral f = .undetermined ∨
          f.reorgPeriodActive = .undetermined)) := by
  unfold eligibleSettlementNoReorg
  have h := and_three_state (eligibleSettlementLiteral f) f.reorgPeriodActive.not
  have hn := not_three_state f.reorgPeriodActive
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp [hn.1]
  · rw [h.2.1]
    simp [hn.2.1]
  · rw [h.2.2]
    simp [hn.2.1, hn.2.2]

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

/-- 第96条第1款审查符合触发裁定义务的完整三态刻画。 -/
theorem settlementRulingDuty_three_state (f : SettlementRulingFacts) :
    (settlementRulingDuty f = .established ↔ f.reviewedAsConforming = .established) ∧
    (settlementRulingDuty f = .negated ↔ f.reviewedAsConforming = .negated) ∧
    (settlementRulingDuty f = .undetermined ↔ f.reviewedAsConforming = .undetermined) := by
  rcases f with ⟨rev, day, sec, ex⟩
  cases rev <;> simp [settlementRulingDuty]

theorem mayExerciseFromSettlement_iff (f : SettlementRulingFacts) (r q : Nat)
    (hr : f.settlementRulingDay = some r) (hq : f.exerciseDay = some q) :
    mayExerciseFromSettlement f = .established ↔
      f.reviewedAsConforming = .established ∧
        f.specificPropertySecurity = .established ∧ r ≤ q := by
  unfold mayExerciseFromSettlement
  rw [FactStatus.all_eq_established_iff]
  rw [hr, hq]
  by_cases h : r ≤ q <;> simp [h, FactStatus.ofBool]

@[legal_auxiliary "第96条行使权日期窗口的完整三态刻画，供独立入口与组合入口复用。"]
private theorem settlementExerciseTiming_three_state (rulingDay exerciseDay : Option Nat) :
    ((match rulingDay, exerciseDay with
      | some r, some q => FactStatus.ofBool (decide (r ≤ q))
      | _, _ => .undetermined) = .established ↔
      ∃ r q, rulingDay = some r ∧ exerciseDay = some q ∧ r ≤ q) ∧
    ((match rulingDay, exerciseDay with
      | some r, some q => FactStatus.ofBool (decide (r ≤ q))
      | _, _ => .undetermined) = .negated ↔
      ∃ r q, rulingDay = some r ∧ exerciseDay = some q ∧ q < r) ∧
    ((match rulingDay, exerciseDay with
      | some r, some q => FactStatus.ofBool (decide (r ≤ q))
      | _, _ => .undetermined) = .undetermined ↔
      rulingDay = none ∨ exerciseDay = none) := by
  cases rulingDay with
  | none =>
      cases exerciseDay <;> simp
  | some r =>
      cases exerciseDay with
      | none => simp
      | some q =>
          by_cases h : r ≤ q
          · have hn : ¬ q < r := by omega
            simp [h, hn, FactStatus.ofBool]
          · have hlt : q < r := by omega
            simp [h, hlt, FactStatus.ofBool]

/-- 第96条第2款独立行使权入口的完整三态刻画：审查符合、担保权与日期窗口任一未定即未定。 -/
theorem mayExerciseFromSettlement_three_state (f : SettlementRulingFacts) :
    (mayExerciseFromSettlement f = .established ↔
      f.reviewedAsConforming = .established ∧
        f.specificPropertySecurity = .established ∧
        ∃ r q, f.settlementRulingDay = some r ∧ f.exerciseDay = some q ∧ r ≤ q) ∧
    (mayExerciseFromSettlement f = .negated ↔
      f.reviewedAsConforming = .negated ∨
        f.specificPropertySecurity = .negated ∨
        ∃ r q, f.settlementRulingDay = some r ∧ f.exerciseDay = some q ∧ q < r) ∧
    (mayExerciseFromSettlement f = .undetermined ↔
      f.reviewedAsConforming ≠ .negated ∧
        f.specificPropertySecurity ≠ .negated ∧
        ¬ (∃ r q, f.settlementRulingDay = some r ∧ f.exerciseDay = some q ∧ q < r) ∧
        (f.reviewedAsConforming = .undetermined ∨
          f.specificPropertySecurity = .undetermined ∨
          f.settlementRulingDay = none ∨ f.exerciseDay = none)) := by
  unfold mayExerciseFromSettlement
  have h := all3_three_state f.reviewedAsConforming f.specificPropertySecurity
    (match f.settlementRulingDay, f.exerciseDay with
     | some r, some q => FactStatus.ofBool (decide (r ≤ q))
     | _, _ => .undetermined)
  have ht := settlementExerciseTiming_three_state f.settlementRulingDay f.exerciseDay
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp [ht.1]
  · rw [h.2.1]
    simp [ht.2.1]
  · rw [h.2.2]
    simp [ht.2.1, ht.2.2]

/-! ## 第75条与第96条在同一重整转和解事实下的冲突与解释候选 -/

@[legal_model] structure ConversionFacts where
  /-- 重整期间及终止状态；procedureTerminated 未因和解裁定自动置为终止。 -/
  reorg : ReorgPeriodFacts
  /-- 对债务人特定财产享有担保权。 -/
  specificPropertySecurity : FactStatus
  /-- 法院已裁定恢复行使担保权（第75条但书）。 -/
  courtRestored : FactStatus
  /-- 法院已审查认为和解申请符合本法规定（有效和解裁定的证据前提）；
  仅存在裁定日不蕴含本前提，未核实时相关结论保留未定。 -/
  reviewedAsConforming : FactStatus
  /-- 法院裁定和解之日；尚未裁定为 none。 -/
  settlementRulingDay : Option Nat
  /-- 担保权人请求行使权利之日；未请求为 none。 -/
  exerciseDay : Option Nat

/-- 重整裁定日、和解裁定日与请求行使日的先后校验：重整裁定不得晚于和解裁定，
和解裁定不得晚于请求行使日；尚未和解但已有请求行使日时，同样比较请求日与重整裁定日，
请求早于重整裁定（期间尚未开始）保留未定，同日及以后可达。未裁定重整时返回否定；
日期组合不完整或倒序时保留未定，不让矛盾日序支撑暂停或行使权结论。评价时点为请求
行使日（若有），未请求时以和解裁定日或裁定重整后的当前评估点为限。 -/
@[legal_model] def conversionOrder (f : ConversionFacts) : FactStatus :=
  match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
  | some r, some s, some q =>
      if r ≤ s ∧ s ≤ q then .established else .undetermined
  | some r, some s, none =>
      if r ≤ s then .established else .undetermined
  | some r, none, some q =>
      if r ≤ q then .established else .undetermined
  | some _, none, none => .established
  | none, _, _ => .negated

/-- 按字面第72、75条：只要重整程序未终止，重整期间继续，担保权仍暂停行使；
和解裁定早于重整裁定等倒序日期不能支撑暂停结论。请求日早于重整裁定日时
第72条期间尚未开始，依倒序策略返回未定。 -/
@[legal_model] def conversionStay (f : ConversionFacts) : FactStatus :=
  FactStatus.all [inReorgPeriod f.reorg, f.specificPropertySecurity, f.courtRestored.not,
    conversionOrder f]

/-- 按字面第96条第2款：裁定和解之日起担保权人可以行使权利，且须满足法院审查符合
（有效和解裁定的证据前提）、特定财产担保权，以及重整裁定日、和解裁定日与请求行使日
的先后顺序。 -/
@[legal_model] def conversionExerciseRight (f : ConversionFacts) : FactStatus :=
  FactStatus.all [f.reviewedAsConforming, f.specificPropertySecurity,
    (match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
     | some r, some s, some q =>
         if r ≤ s ∧ s ≤ q then .established else .undetermined
     | _, _, _ => .undetermined)]

/-- 候选解释：将法院裁定和解视为程序转换，从而终止重整期间、解除第75条暂停。
仅在法院审查符合（有效裁定证据前提成立）时评价；请求行使日早于和解裁定日等矛盾日序
保留未定，不误称暂停已解除。 -/
@[legal_model] def conversionStayConversion (f : ConversionFacts) : FactStatus :=
  if f.reviewedAsConforming = .established then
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
  else .undetermined

@[legal_model] def conversionBinding :
    LegalModel ((ConversionFacts → FactStatus) ×
      (ConversionFacts → FactStatus) × (ConversionFacts → FactStatus)) :=
  ⟨{ source := art75p1, methods := [.literal, .systematic]
     supporting :=
       [⟨art72, .relatedProvision, "重整期间至重整程序终止；条文未明示和解裁定终止重整程序。"⟩,
        ⟨art96p2, .relatedProvision, "担保权人自法院裁定和解之日起可以行使权利；与仍在存续的重整期间暂停行使并存。"⟩]
     conclusion := "在假设重整程序未因和解裁定终止的模型前提下，第72条重整期间继续存在，第75条暂停行使与第96条第2款可行使权利同时成立，形成模型内规范衔接冲突；该冲突仅在假设程序并存时成立，如实保留待法学复核，不擅自选择其一。"
     scopeNote := "仅核验假设程序并存时的模型结果，不判断第95条是否应受理、第96条裁定是否当然终止重整程序或担保权行使的具体程序；第96条可行使结论以法院审查符合为证据前提；日序倒序或请求早于重整裁定时保留未定。"
     assumptions := ["日期以同一日序表示；评价时点为请求行使日（若有），未请求时为和解裁定日或裁定重整后的当前评估点。"]
     externalFacts := ["重整裁定日、重整程序是否终止、和解裁定日、法院审查是否符合本法规定、特定财产担保权、请求行使日及法院恢复裁定。"] },
   (conversionStay, conversionExerciseRight, conversionStayConversion)⟩

theorem conversionStay_iff (f : ConversionFacts) :
    conversionStay f = .established ↔
      inReorgPeriod f.reorg = .established ∧
        f.specificPropertySecurity = .established ∧ f.courtRestored = .negated ∧
        conversionOrder f = .established := by
  unfold conversionStay
  rw [FactStatus.all_eq_established_iff]
  simp [not_established_iff]

/-- 重整转和解日期顺序的完整三态刻画：未裁定重整为否定，已裁定重整但
日期倒序或请求早于重整裁定为未定。 -/
theorem conversionOrder_three_state (f : ConversionFacts) :
    (conversionOrder f = .established ↔
      ∃ r, f.reorg.reorgRulingDay = some r ∧
        (match f.settlementRulingDay, f.exerciseDay with
         | none, none => True
         | some s, none => r ≤ s
         | none, some q => r ≤ q
         | some s, some q => r ≤ s ∧ s ≤ q)) ∧
    (conversionOrder f = .negated ↔ f.reorg.reorgRulingDay = none) ∧
    (conversionOrder f = .undetermined ↔
      ∃ r, f.reorg.reorgRulingDay = some r ∧
        ¬ (match f.settlementRulingDay, f.exerciseDay with
           | none, none => True
           | some s, none => r ≤ s
           | none, some q => r ≤ q
           | some s, some q => r ≤ s ∧ s ≤ q)) := by
  rcases f with ⟨⟨rd, term⟩, sec, rest, review, sd, ed⟩
  cases rd with
  | none => simp [conversionOrder]
  | some r =>
      cases sd with
      | none =>
          cases ed with
          | none => simp [conversionOrder]
          | some q =>
              by_cases h : r ≤ q
              · simp [conversionOrder, h]
              · have hlt : q < r := by omega
                simp [conversionOrder, h, hlt]
      | some s =>
          cases ed with
          | none =>
              by_cases h : r ≤ s
              · simp [conversionOrder, h]
              · have hlt : s < r := by omega
                simp [conversionOrder, h, hlt]
          | some q =>
              by_cases h : r ≤ s ∧ s ≤ q
              · simp [conversionOrder, h]
              · simp [conversionOrder, h]
                intro hrs
                have hnotsq : ¬ s ≤ q := by
                  intro hsq
                  exact h ⟨hrs, hsq⟩
                omega

/-- 第75条暂停的完整三态刻画：任一前提否定或日期倒序否定即否定，未定不被折为否定。 -/
theorem conversionStay_three_state (f : ConversionFacts) :
    (conversionStay f = .established ↔
      inReorgPeriod f.reorg = .established ∧
        f.specificPropertySecurity = .established ∧ f.courtRestored = .negated ∧
        conversionOrder f = .established) ∧
    (conversionStay f = .negated ↔
      inReorgPeriod f.reorg = .negated ∨
        f.specificPropertySecurity = .negated ∨
        f.courtRestored = .established ∨ conversionOrder f = .negated) ∧
    (conversionStay f = .undetermined ↔
      inReorgPeriod f.reorg ≠ .negated ∧
        f.specificPropertySecurity ≠ .negated ∧ f.courtRestored ≠ .established ∧
        conversionOrder f ≠ .negated ∧
        (inReorgPeriod f.reorg = .undetermined ∨
          f.specificPropertySecurity = .undetermined ∨
          f.courtRestored = .undetermined ∨ conversionOrder f = .undetermined)) := by
  unfold conversionStay
  have h := all4_three_state (inReorgPeriod f.reorg) f.specificPropertySecurity
    f.courtRestored.not (conversionOrder f)
  have hn := not_three_state f.courtRestored
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp [hn.1]
  · rw [h.2.1]
    simp [hn.2.1]
  · rw [h.2.2]
    simp [hn.2.1, hn.2.2]

@[legal_auxiliary "组合行使权入口日期顺序的三态等价，供第96条三态证明复用。"]
private theorem conversionExerciseTiming_three_state (rd sd ed : Option Nat) :
    ((match rd, sd, ed with
      | some r, some s, some q =>
          if r ≤ s ∧ s ≤ q then FactStatus.established else FactStatus.undetermined
      | _, _, _ => FactStatus.undetermined) = .established ↔
      (match rd, sd, ed with
       | some r, some s, some q => r ≤ s ∧ s ≤ q
       | _, _, _ => False)) ∧
    ((match rd, sd, ed with
      | some r, some s, some q =>
          if r ≤ s ∧ s ≤ q then FactStatus.established else FactStatus.undetermined
      | _, _, _ => FactStatus.undetermined) = .undetermined ↔
      ¬ (match rd, sd, ed with
         | some r, some s, some q => r ≤ s ∧ s ≤ q
         | _, _, _ => False)) ∧
    ((match rd, sd, ed with
      | some r, some s, some q =>
          if r ≤ s ∧ s ≤ q then FactStatus.established else FactStatus.undetermined
      | _, _, _ => FactStatus.undetermined) = .negated ↔ False) := by
  cases rd with
  | none => cases sd <;> cases ed <;> simp
  | some r =>
      cases sd with
      | none => cases ed <;> simp
      | some s =>
          cases ed with
          | none => simp
          | some q => by_cases h : r ≤ s ∧ s ≤ q <;> simp [h]

/-- 第96条可行使组合入口的完整三态刻画：审查符合与担保权为证据前提，
任一否定即否定；日期未满足顺序或存在未定前提均为未定。 -/
theorem conversionExerciseRight_three_state (f : ConversionFacts) :
    (conversionExerciseRight f = .established ↔
      f.reviewedAsConforming = .established ∧
        f.specificPropertySecurity = .established ∧
        (match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
         | some r, some s, some q => r ≤ s ∧ s ≤ q
         | _, _, _ => False)) ∧
    (conversionExerciseRight f = .negated ↔
      f.reviewedAsConforming = .negated ∨ f.specificPropertySecurity = .negated) ∧
    (conversionExerciseRight f = .undetermined ↔
      f.reviewedAsConforming ≠ .negated ∧ f.specificPropertySecurity ≠ .negated ∧
        (f.reviewedAsConforming = .undetermined ∨
          f.specificPropertySecurity = .undetermined ∨
          ¬ (match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
             | some r, some s, some q => r ≤ s ∧ s ≤ q
             | _, _, _ => False))) := by
  unfold conversionExerciseRight
  have h := all3_three_state f.reviewedAsConforming f.specificPropertySecurity
    (match f.reorg.reorgRulingDay, f.settlementRulingDay, f.exerciseDay with
     | some r, some s, some q =>
         if r ≤ s ∧ s ≤ q then .established else .undetermined
     | _, _, _ => .undetermined)
  have ht := conversionExerciseTiming_three_state f.reorg.reorgRulingDay
    f.settlementRulingDay f.exerciseDay
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    simp [ht.1]
  · rw [h.2.1]
    simp [ht.2.2]
  · rw [h.2.2]
    simp [ht.2.1, ht.2.2]

/-- 程序转换候选的完整三态刻画：审查符合是证据前提；和解裁定缺失时回到
字面暂停结果，日期倒序或无审查前提时保留未定。 -/
theorem conversionStayConversion_three_state (f : ConversionFacts) :
    (conversionStayConversion f = .established ↔
      f.reviewedAsConforming = .established ∧
        f.settlementRulingDay = none ∧ conversionStay f = .established) ∧
    (conversionStayConversion f = .negated ↔
      f.reviewedAsConforming = .established ∧
        ((f.settlementRulingDay = none ∧ conversionStay f = .negated) ∨
          (∃ s, f.settlementRulingDay = some s ∧
            ∃ r, f.reorg.reorgRulingDay = some r ∧ r ≤ s ∧
              (f.exerciseDay = none ∨
                ∃ q, f.exerciseDay = some q ∧ s ≤ q)))) ∧
    (conversionStayConversion f = .undetermined ↔
      f.reviewedAsConforming ≠ .established ∨
        (f.reviewedAsConforming = .established ∧
          ((f.settlementRulingDay = none ∧ conversionStay f = .undetermined) ∨
            (∃ s, f.settlementRulingDay = some s ∧
              (f.reorg.reorgRulingDay = none ∨
                (∃ r, f.reorg.reorgRulingDay = some r ∧ ¬ (r ≤ s)) ∨
                (∃ r q, f.reorg.reorgRulingDay = some r ∧ r ≤ s ∧
                  f.exerciseDay = some q ∧ ¬ (s ≤ q))))))) := by
  by_cases hrev : f.reviewedAsConforming = .established
  · have hconv : conversionStayConversion f =
        (match f.settlementRulingDay with
         | none => conversionStay f
         | some s =>
             match f.reorg.reorgRulingDay with
             | none => .undetermined
             | some r =>
                 if r ≤ s then
                   match f.exerciseDay with
                   | some q => if s ≤ q then .negated else .undetermined
                   | none => .negated
                 else .undetermined) := by
      simp [conversionStayConversion, hrev]
    rw [hconv]
    cases hsd : f.settlementRulingDay with
    | none =>
        cases hcs : conversionStay f <;> simp [hrev]
    | some s =>
        cases hrd : f.reorg.reorgRulingDay with
        | none => simp [hrev]
        | some r =>
            by_cases hle : r ≤ s
            · cases hed : f.exerciseDay with
              | none => simp [hrev, hle]
              | some q =>
                  by_cases hq : s ≤ q
                  · simp [hrev, hle, hq]
                  · have hqlt : q < s := by omega
                    simp [hrev, hle, hq, hqlt]
            · have hlt : s < r := by omega
              simp [hrev, hle, hlt]
  · have hconv : conversionStayConversion f = .undetermined := by
      simp [conversionStayConversion, hrev]
    rw [hconv]
    simp [hrev]

@[legal_auxiliary "从重整转和解组合事实提取第96条独立入口事实，用于证据前提与共同域相容性证明。"]
def conversionToSettlementFacts (f : ConversionFacts) : SettlementRulingFacts where
  reviewedAsConforming := f.reviewedAsConforming
  settlementRulingDay := f.settlementRulingDay
  specificPropertySecurity := f.specificPropertySecurity
  exerciseDay := f.exerciseDay

/-- 在日期有序（重整裁定日 ≤ 和解裁定日 ≤ 请求行使日）的共同域上，
第96条独立行使权入口与组合入口对同一事实给出相同三态结果（含证据前提）。 -/
theorem conversionExerciseRight_compatible (f : ConversionFacts) (r s q : Nat)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hRuling : f.settlementRulingDay = some s)
    (hExercise : f.exerciseDay = some q)
    (hrs : r ≤ s) (hsq : s ≤ q) :
    conversionExerciseRight f = mayExerciseFromSettlement (conversionToSettlementFacts f) := by
  simp [conversionExerciseRight, mayExerciseFromSettlement, conversionToSettlementFacts,
    hReorg, hRuling, hExercise, hrs, hsq, FactStatus.ofBool]

/-- 第96条证据前提对照：日期均有序且担保成立，审查符合未定时两个入口均为未定，
审查符合成立时两个入口均成立。 -/
theorem conversion_evidence_gate_scenario :
    let pending : ConversionFacts :=
      { reorg := { reorgRulingDay := some 1, procedureTerminated := .negated },
        specificPropertySecurity := .established, courtRestored := .negated,
        reviewedAsConforming := .undetermined,
        settlementRulingDay := some 33, exerciseDay := some 41 }
    let conforming : ConversionFacts :=
      { pending with reviewedAsConforming := .established }
    conversionExerciseRight pending = .undetermined ∧
    mayExerciseFromSettlement (conversionToSettlementFacts pending) = .undetermined ∧
    conversionStayConversion pending = .undetermined ∧
    conversionExerciseRight conforming = .established ∧
    mayExerciseFromSettlement (conversionToSettlementFacts conforming) = .established := by
  decide

/-- 未和解但已有请求行使日时的日期评价式：请求早于重整裁定为未定，同日及以后为成立。 -/
theorem conversion_no_settlement_timing_branch (f : ConversionFacts) (r q : Nat)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hSettlement : f.settlementRulingDay = none)
    (hExercise : f.exerciseDay = some q) :
    conversionOrder f = (if r ≤ q then .established else .undetermined) := by
  simp [conversionOrder, hReorg, hSettlement, hExercise]

theorem conversion_no_settlement_pre_ruling (f : ConversionFacts) (r q : Nat)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hSettlement : f.settlementRulingDay = none)
    (hExercise : f.exerciseDay = some q) (hPre : q < r) :
    conversionOrder f = .undetermined := by
  have hnr : ¬ r ≤ q := by omega
  simp [conversionOrder, hReorg, hSettlement, hExercise, hnr]

theorem conversion_no_settlement_same_day (f : ConversionFacts) (r q : Nat)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hSettlement : f.settlementRulingDay = none)
    (hExercise : f.exerciseDay = some q) (hSame : q = r) :
    conversionOrder f = .established := by
  subst hSame
  simp [conversionOrder, hReorg, hSettlement, hExercise]

theorem conversion_no_settlement_pre_ruling_stay_undetermined (f : ConversionFacts) (r q : Nat)
    (hActive : inReorgPeriod f.reorg = .established)
    (hSec : f.specificPropertySecurity = .established)
    (hNoRestore : f.courtRestored = .negated)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hSettlement : f.settlementRulingDay = none)
    (hExercise : f.exerciseDay = some q) (hPre : q < r) :
    conversionStay f = .undetermined := by
  have hOrder : conversionOrder f = .undetermined :=
    conversion_no_settlement_pre_ruling f r q hReorg hSettlement hExercise hPre
  unfold conversionStay
  rw [hActive, hSec, hNoRestore, hOrder]
  simp [FactStatus.not, FactStatus.all, FactStatus.and]

theorem conversion_no_settlement_same_day_stay_established (f : ConversionFacts) (r q : Nat)
    (hActive : inReorgPeriod f.reorg = .established)
    (hSec : f.specificPropertySecurity = .established)
    (hNoRestore : f.courtRestored = .negated)
    (hReorg : f.reorg.reorgRulingDay = some r)
    (hSettlement : f.settlementRulingDay = none)
    (hExercise : f.exerciseDay = some q) (hSame : q = r) :
    conversionStay f = .established := by
  have hOrder : conversionOrder f = .established :=
    conversion_no_settlement_same_day f r q hReorg hSettlement hExercise hSame
  exact (conversionStay_iff f).2 ⟨hActive, hSec, hNoRestore, hOrder⟩

/-- 同一重整转和解事实下，第75条暂停与第96条可行使同时被证成，如实暴露冲突；
相关日期须满足重整裁定日不晚于和解裁定日、和解裁定日不晚于请求行使日。 -/
theorem literal_conflict_on_conversion (f : ConversionFacts)
    (hActive : inReorgPeriod f.reorg = .established)
    (hSec : f.specificPropertySecurity = .established)
    (hReview : f.reviewedAsConforming = .established)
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
    rw [FactStatus.all_eq_established_iff]
    simp [hReview, hSec, hReorg, hRuling, hExercise, hOrder₁, hOrder₂]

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
      f.reviewedAsConforming = .established ∧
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
      f.reviewedAsConforming = .established ∧
      (∃ d, f.settlementRulingDay = some d)
  holds := fun f => conversionStayConversion f = .established

theorem conversion_candidates_diverge (f : ConversionFacts)
    (hActive : inReorgPeriod f.reorg = .established)
    (hSec : f.specificPropertySecurity = .established)
    (hReview : f.reviewedAsConforming = .established)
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
    · simp [conversionStayConversion, hReview, hRuling, hReorg, hOrder, hNone]
  · have hOrderStatus : conversionOrder f = .established := by
      simp [conversionOrder, hReorg, hRuling, hOrder, hq, hdq]
    constructor
    · exact (conversionStay_iff f).2 ⟨hActive, hSec, hNoRestore, hOrderStatus⟩
    · simp [conversionStayConversion, hReview, hRuling, hReorg, hOrder, hq, hdq]

theorem conversion_candidate_disagreement :
    Interpretation.DisagreeOn
      literalConversionReading.applies literalConversionReading.holds
      conversionReading.holds := by
  let witness : ConversionFacts :=
    { reorg := { reorgRulingDay := some 1, procedureTerminated := .negated },
      specificPropertySecurity := .established, courtRestored := .negated,
      reviewedAsConforming := .established,
      settlementRulingDay := some 33, exerciseDay := some 41 }
  refine ⟨witness, ?_, ?_⟩
  · simp [literalConversionReading, inReorgPeriod, FactStatus.not, witness]
  · left
    constructor
    · simp [literalConversionReading, conversionStay, conversionOrder, inReorgPeriod,
        FactStatus.not, FactStatus.all, FactStatus.and, witness]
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
        reviewedAsConforming := .established,
        settlementRulingDay := some 33, exerciseDay := some 10 }
    let lateReorg : ConversionFacts :=
      { reorg := { reorgRulingDay := some 100, procedureTerminated := .negated },
        specificPropertySecurity := .established, courtRestored := .negated,
        reviewedAsConforming := .established,
        settlementRulingDay := some 33, exerciseDay := some 41 }
    let beforeRuling : ConversionFacts :=
      { reorg := { reorgRulingDay := some 10, procedureTerminated := .negated },
        specificPropertySecurity := .established, courtRestored := .negated,
        reviewedAsConforming := .established,
        settlementRulingDay := none, exerciseDay := some 9 }
    let sameDay : ConversionFacts := { beforeRuling with exerciseDay := some 10 }
    conversionStayConversion earlyExercise = .undetermined ∧
    conversionStay lateReorg = .undetermined ∧
    conversionExerciseRight lateReorg = .undetermined ∧
    conversionOrder beforeRuling = .undetermined ∧
    conversionStay beforeRuling = .undetermined ∧
    conversionOrder sameDay = .established ∧
    conversionStay sameDay = .established := by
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
        courtRestored := .negated, reviewedAsConforming := .established,
        settlementRulingDay := some 33, exerciseDay := some 41 }
    inReorgPeriod reorg = .established ∧
    eligibleSettlementLiteral application = .established ∧
    eligibleSettlementNoReorg application = .negated ∧
    conversionStay conversion = .established ∧
    conversionExerciseRight conversion = .established := by
  decide

end CnLaw.Semantics.Bankruptcy.ReorgToSettlement
