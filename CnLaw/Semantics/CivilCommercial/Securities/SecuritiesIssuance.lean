import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》证券发行：注册、条件、承销与发行失败

2019 年 12 月 28 日第二次修订，2020 年 3 月 1 日施行。原文取自 `corpus/securities_law.md`。
覆盖第 9 至 34 条：公开发行的注册与 200 人标准、保荐、首次公开发行与公司债券发行条件、
募集资金用途、注册期限与撤销、承销方式与 90 日期限、70% 发行失败。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅标准逻辑公理。
-/

namespace CnLaw.Semantics.SecuritiesIssuance

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art9p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 9, "1"⟩
  quotation := "公开发行证券，必须符合法律、行政法规规定的条件，并依法报经国务院证券监督管理机构或者国务院授权的部门注册。未经依法注册，任何单位和个人不得公开发行证券。证券发行注册制的具体范围、实施步骤，由国务院规定。"

@[legal_source] def art9p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 9, "2"⟩
  quotation := "有下列情形之一的，为公开发行：\n（一）向不特定对象发行证券；\n（二）向特定对象发行证券累计超过二百人，但依法实施员工持股计划的员工人数不计算在内；\n（三）法律、行政法规规定的其他发行行为。"

@[legal_source] def art9p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 9, "3"⟩
  quotation := "非公开发行证券，不得采用广告、公开劝诱和变相公开方式。"

@[legal_source] def art10p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 10, "1"⟩
  quotation := "发行人申请公开发行股票、可转换为股票的公司债券，依法采取承销方式的，或者公开发行法律、行政法规规定实行保荐制度的其他证券的，应当聘请证券公司担任保荐人。"

@[legal_source] def art11p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 11, "1"⟩
  quotation := "设立股份有限公司公开发行股票，应当符合《中华人民共和国公司法》规定的条件和经国务院批准的国务院证券监督管理机构规定的其他条件，向国务院证券监督管理机构报送募股申请和下列文件：\n（一）公司章程；\n（二）发起人协议；\n（三）发起人姓名或者名称，发起人认购的股份数、出资种类及验资证明；\n（四）招股说明书；\n（五）代收股款银行的名称及地址；\n（六）承销机构名称及有关的协议。"

@[legal_source] def art12p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 12, "1"⟩
  quotation := "公司首次公开发行新股，应当符合下列条件：\n（一）具备健全且运行良好的组织机构；\n（二）具有持续经营能力；\n（三）最近三年财务会计报告被出具无保留意见审计报告；\n（四）发行人及其控股股东、实际控制人最近三年不存在贪污、贿赂、侵占财产、挪用财产或者破坏社会主义市场经济秩序的刑事犯罪；\n（五）经国务院批准的国务院证券监督管理机构规定的其他条件。"

@[legal_source] def art12p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 12, "2"⟩
  quotation := "上市公司发行新股，应当符合经国务院批准的国务院证券监督管理机构规定的条件，具体管理办法由国务院证券监督管理机构规定。"

@[legal_source] def art12p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 12, "3"⟩
  quotation := "公开发行存托凭证的，应当符合首次公开发行新股的条件以及国务院证券监督管理机构规定的其他条件。"

@[legal_source] def art14 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 14, "1"⟩
  quotation := "公司对公开发行股票所募集资金，必须按照招股说明书或者其他公开发行募集文件所列资金用途使用；改变资金用途，必须经股东大会作出决议。擅自改变用途，未作纠正的，或者未经股东大会认可的，不得公开发行新股。"

@[legal_source] def art15p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 15, "1"⟩
  quotation := "公开发行公司债券，应当符合下列条件：\n（一）具备健全且运行良好的组织机构；\n（二）最近三年平均可分配利润足以支付公司债券一年的利息；\n（三）国务院规定的其他条件。"

@[legal_source] def art15p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 15, "2"⟩
  quotation := "公开发行公司债券筹集的资金，必须按照公司债券募集办法所列资金用途使用；改变资金用途，必须经债券持有人会议作出决议。公开发行公司债券筹集的资金，不得用于弥补亏损和非生产性支出。"

@[legal_source] def art16p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 16, "1"⟩
  quotation := "申请公开发行公司债券，应当向国务院授权的部门或者国务院证券监督管理机构报送下列文件：\n（一）公司营业执照；\n（二）公司章程；\n（三）公司债券募集办法；\n（四）国务院授权的部门或者国务院证券监督管理机构规定的其他文件。"

@[legal_source] def art17 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 17, "1"⟩
  quotation := "有下列情形之一的，不得再次公开发行公司债券：\n（一）对已公开发行的公司债券或者其他债务有违约或者延迟支付本息的事实，仍处于继续状态；\n（二）违反本法规定，改变公开发行公司债券所募资金的用途。"

@[legal_source] def art19 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 19, "1"⟩
  quotation := "发行人报送的证券发行申请文件，应当充分披露投资者作出价值判断和投资决策所必需的信息，内容应当真实、准确、完整。"

@[legal_source] def art20 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 20, "1"⟩
  quotation := "发行人申请首次公开发行股票的，在提交申请文件后，应当按照国务院证券监督管理机构的规定预先披露有关申请文件。"

@[legal_source] def art22 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 22, "1"⟩
  quotation := "国务院证券监督管理机构或者国务院授权的部门应当自受理证券发行申请文件之日起三个月内，依照法定条件和法定程序作出予以注册或者不予注册的决定，发行人根据要求补充、修改发行申请文件的时间不计算在内。不予注册的，应当说明理由。"

@[legal_source] def art23 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 23, "1"⟩
  quotation := "证券发行申请经注册后，发行人应当依照法律、行政法规的规定，在证券公开发行前公告公开发行募集文件，并将该文件置备于指定场所供公众查阅。"

@[legal_source] def art23p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 23, "3"⟩
  quotation := "发行人不得在公告公开发行募集文件前发行证券。"

@[legal_source] def art24p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 24, "1"⟩
  quotation := "国务院证券监督管理机构或者国务院授权的部门对已作出的证券发行注册的决定，发现不符合法定条件或者法定程序，尚未发行证券的，应当予以撤销，停止发行。已经发行尚未上市的，撤销发行注册决定，发行人应当按照发行价并加算银行同期存款利息返还证券持有人；发行人的控股股东、实际控制人以及保荐人，应当与发行人承担连带责任，但是能够证明自己没有过错的除外。"

@[legal_source] def art24p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 24, "2"⟩
  quotation := "股票的发行人在招股说明书等证券发行文件中隐瞒重要事实或者编造重大虚假内容，已经发行并上市的，国务院证券监督管理机构可以责令发行人回购证券，或者责令负有责任的控股股东、实际控制人买回证券。"

@[legal_source] def art26p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 26, "1"⟩
  quotation := "发行人向不特定对象发行的证券，法律、行政法规规定应当由证券公司承销的，发行人应当同证券公司签订承销协议。证券承销业务采取代销或者包销方式。"

@[legal_source] def art26p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 26, "2"⟩
  quotation := "证券代销是指证券公司代发行人发售证券，在承销期结束时，将未售出的证券全部退还给发行人的承销方式。"

@[legal_source] def art26p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 26, "3"⟩
  quotation := "证券包销是指证券公司将发行人的证券按照协议全部购入或者在承销期结束时将售后剩余证券全部自行购入的承销方式。"

@[legal_source] def art31 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 31, "1"⟩
  quotation := "证券的代销、包销期限最长不得超过九十日。"

@[legal_source] def art33 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 33, "1"⟩
  quotation := "股票发行采用代销方式，代销期限届满，向投资者出售的股票数量未达到拟公开发行股票数量百分之七十的，为发行失败。发行人应当按照发行价并加算银行同期存款利息返还股票认购人。"

@[legal_source] def art34 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 34, "1"⟩
  quotation := "公开发行股票，代销、包销期限届满，发行人应当在规定的期限内将股票发行情况报国务院证券监督管理机构备案。"


/-! ## 第 9 条 公开发行的认定与注册 -/

/-- 第 9 条第二款第（二）项：向特定对象发行累计超过二百人，员工持股计划人数不计入。 -/
@[legal_model] def netSpecificInvestors (specific employeePlan : Nat) : Nat :=
  specific - employeePlan

/-- 三种公开发行情形任一成立即为公开发行。 -/
@[legal_model] def isPublicOffering (unspecified : Bool) (specific employeePlan : Nat)
    (otherStatutory : Bool) : Bool :=
  unspecified || decide (200 < specific - employeePlan) || otherStatutory

theorem isPublicOffering_iff (u o : Bool) (sp ec : Nat) :
    isPublicOffering u sp ec o = true ↔
      (u = true ∨ 200 < sp - ec) ∨ o = true := by
  simp [isPublicOffering, Bool.or_eq_true, decide_eq_true_eq]

theorem public_offering_200_exact :
    isPublicOffering false 200 0 false = false := by decide

theorem public_offering_201 :
    isPublicOffering false 201 0 false = true := by decide

/-- 员工持股计划人数不计入特定对象人数：200 名特定对象加任意员工计划仍不构成公开发行。 -/
theorem employee_plan_excluded (ec : Nat) :
    isPublicOffering false (200 + ec) ec false = false ∧
    isPublicOffering false (201 + ec) ec false = true := by
  constructor <;> simp [isPublicOffering] <;> omega

theorem isPublicOffering_mono (u o : Bool) (sp sp' ec : Nat) (hsp : sp ≤ sp')
    (h : isPublicOffering u sp ec o = true) : isPublicOffering u sp' ec o = true := by
  have hsub : sp - ec ≤ sp' - ec := Nat.sub_le_sub_right hsp ec
  cases u <;> cases o <;>
    simp [isPublicOffering, decide_eq_true_eq] at h ⊢ <;> omega

/-- 未经依法注册不得公开发行证券。 -/
@[legal_model] def publicIssueRegistered (publicOffering registered : Bool) : Bool :=
  !publicOffering || registered

theorem publicIssueRegistered_iff (p r : Bool) :
    publicIssueRegistered p r = true ↔ (p = true → r = true) := by
  cases p <;> cases r <;> simp [publicIssueRegistered]

theorem public_offering_requires_registration (p : Bool)
    (h : publicIssueRegistered p false = true) : p = false := by
  simp [publicIssueRegistered] at h
  exact h

/-- 第 9 条第三款：非公开发行不得采用广告、公开劝诱和变相公开方式。 -/
@[legal_model] def nonPublicSolicitationLawful (nonPublic : Bool) (advertising : Bool)
    (publicInducement : Bool) (disguisedPublic : Bool) : Bool :=
  !nonPublic || !(advertising || publicInducement || disguisedPublic)

theorem nonPublicSolicitationLawful_iff (np ad pi dp : Bool) :
    nonPublicSolicitationLawful np ad pi dp = true ↔
      np = false ∨ (ad = false ∧ pi = false ∧ dp = false) := by
  cases np <;> cases ad <;> cases pi <;> cases dp <;> simp [nonPublicSolicitationLawful]

/-! ## 第 10 条 保荐人 -/

/-- 公开发行股票、可转债且依法承销，或公开发行其他依法实行保荐制度的证券，应聘请保荐人。 -/
@[legal_model] def requiresSponsor (publicOffering : Bool) (stockOrConvertibleBond : Bool)
    (underwritten : Bool) (otherSponsorSystem : Bool) : Bool :=
  publicOffering && ((stockOrConvertibleBond && underwritten) || otherSponsorSystem)

theorem requiresSponsor_iff (p s u o : Bool) :
    requiresSponsor p s u o = true ↔
      p = true ∧ ((s = true ∧ u = true) ∨ o = true) := by
  simp [requiresSponsor]

theorem stock_public_underwritten_needs_sponsor :
    requiresSponsor true true true false = true := by decide

theorem bond_public_not_underwritten_no_sponsor :
    requiresSponsor true false false false = false := by decide

/-! ## 第 11、13、16、28 条 报送文件的完备性 -/

/-- 清单型义务：所列各项均已提交。 -/
@[legal_model] def allSubmitted (present : List Bool) : Bool :=
  present.all id

theorem allSubmitted_iff (xs : List Bool) :
    allSubmitted xs = true ↔ ∀ b ∈ xs, b = true := by
  simp [allSubmitted, List.all_eq_true]

theorem allSubmitted_append (xs ys : List Bool) :
    allSubmitted (xs ++ ys) = (allSubmitted xs && allSubmitted ys) := by
  simp [allSubmitted, List.all_append]

theorem allSubmitted_false_cons (tl : List Bool) :
    allSubmitted (false :: tl) = false := by
  simp [allSubmitted]

/-- 第 11 条设立股份有限公司公开发行股票的六项文件。 -/
@[legal_model] def art11Complete (present : List Bool) (sponsored : Bool)
    (sponsorLetter : Bool) (approvalRequired : Bool) (approvalDoc : Bool) : Bool :=
  allSubmitted present && (!sponsored || sponsorLetter) &&
    (!approvalRequired || approvalDoc)

theorem art11Complete_iff (p : List Bool) (s l a d : Bool) :
    art11Complete p s l a d = true ↔
      allSubmitted p = true ∧ (s = true → l = true) ∧ (a = true → d = true) := by
  cases s <;> cases l <;> cases a <;> cases d <;> simp [art11Complete]

/-- 第 16 条申请公开发行公司债券的四项文件，保荐时另附保荐书。 -/
@[legal_model] def art16Complete (present : List Bool) (sponsored : Bool)
    (sponsorLetter : Bool) : Bool :=
  allSubmitted present && (!sponsored || sponsorLetter)

theorem art16Complete_iff (p : List Bool) (s l : Bool) :
    art16Complete p s l = true ↔
      allSubmitted p = true ∧ (s = true → l = true) := by
  cases s <;> cases l <;> simp [art16Complete]

/-! ## 第 12 条 首次公开发行新股的条件 -/

/-- 第 12 条第一款五项条件。五项均为外置事实，事实未核定前不作肯定判断。 -/
@[legal_model] structure IpoConditions where
  organization : Bool
  goingConcern : Bool
  auditUnqualified : Bool
  cleanCrimeRecord : Bool
  otherCsrc : Bool
  deriving DecidableEq

/-- 五项条件全部成立才符合首次公开发行新股条件。 -/
@[legal_model] def ipoEligible (c : IpoConditions) : Bool :=
  c.organization && c.goingConcern && c.auditUnqualified && c.cleanCrimeRecord && c.otherCsrc

theorem ipoEligible_iff (c : IpoConditions) :
    ipoEligible c = true ↔
      c.organization = true ∧ c.goingConcern = true ∧ c.auditUnqualified = true ∧
        c.cleanCrimeRecord = true ∧ c.otherCsrc = true := by
  simp [ipoEligible, and_assoc]

theorem ipoEligible_imp (c : IpoConditions) (h : ipoEligible c = true) :
    ¬ (c.organization = false ∨ c.goingConcern = false ∨ c.auditUnqualified = false ∨
        c.cleanCrimeRecord = false ∨ c.otherCsrc = false) := by
  simp only [ipoEligible, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  simp [h1, h2, h3, h4, h5]

/-- 缺少任一项条件即不符合条件。 -/
theorem ipo_not_eligible_of_missing (c : IpoConditions) (h : c.goingConcern = false) :
    ¬ ipoEligible c = true := by
  simp [ipoEligible, h]

/-- 第 12 条第三款：存托凭证在首次公开发行条件之外还须满足证监会规定的其他条件。 -/
@[legal_model] def cdrEligible (c : IpoConditions) (otherCdr : Bool) : Bool :=
  ipoEligible c && otherCdr

theorem cdrEligible_iff (c : IpoConditions) (o : Bool) :
    cdrEligible c o = true ↔ ipoEligible c = true ∧ o = true := by
  simp [cdrEligible]

/-! ## 第 14 条 募集资金用途 -/

/-- 擅自改变用途未纠正、或者未经股东大会认可的，不得公开发行新股。
    因而在发生擅自改变用途时，纠正与股东大会认可必须同时具备；没有擅自改变用途时，
    本条禁止条件不成立。 -/
@[legal_model] def mayIssueNewShares (unauthorizedChange corrected shareholdersApproved : Bool) : Bool :=
  !(unauthorizedChange && !(corrected && shareholdersApproved))

theorem mayIssueNewShares_iff (u c a : Bool) :
    mayIssueNewShares u c a = true ↔
      (u = false ∨ (c = true ∧ a = true)) := by
  cases u <;> cases c <;> cases a <;> simp [mayIssueNewShares]

/-- 在擅自改变用途的适用域内，只有已纠正且已获股东大会认可才可发行新股。 -/
theorem unauthorized_change_allowed_iff (c a : Bool) :
    mayIssueNewShares true c a = true ↔ c = true ∧ a = true := by
  cases c <;> cases a <;> simp [mayIssueNewShares]

/-- 擅自改变用途且未纠正时，无论是否获股东大会认可均不得发行新股。 -/
theorem unauthorized_uncorrected_bars (a : Bool) :
    mayIssueNewShares true false a = false := by
  cases a <;> rfl

/-- 擅自改变用途且未经股东大会认可时，无论是否纠正均不得发行新股。 -/
theorem unauthorized_unapproved_bars (c : Bool) :
    mayIssueNewShares true c false = false := by
  cases c <;> rfl

/-! ## 第 15 条 公开发行公司债券的条件与用途 -/

/-- “最近三年平均可分配利润足以支付公司债券一年的利息”：
三年可分配利润合计不小于年利息的三倍。 -/
@[legal_model] def profitCoversInterest (totalProfit3Years annualInterest : Nat) : Bool :=
  decide (3 * annualInterest ≤ totalProfit3Years)

theorem profitCoversInterest_iff (total interest : Nat) :
    profitCoversInterest total interest = true ↔ 3 * interest ≤ total := by
  simp [profitCoversInterest, decide_eq_true_eq]

theorem bond_profit_boundary (i : Nat) (hi : 0 < i) :
    profitCoversInterest (3 * i) i = true ∧ profitCoversInterest (3 * i - 1) i = false := by
  simp [profitCoversInterest]
  omega

/-- 第 15 条第一款三项条件。 -/
@[legal_model] structure BondConditions where
  organization : Bool
  profitCovered : Bool
  otherStateCouncil : Bool
  deriving DecidableEq

@[legal_model] def bondEligible (c : BondConditions) : Bool :=
  c.organization && c.profitCovered && c.otherStateCouncil

theorem bondEligible_iff (c : BondConditions) :
    bondEligible c = true ↔
      c.organization = true ∧ c.profitCovered = true ∧ c.otherStateCouncil = true := by
  simp [bondEligible, and_assoc]

/-- 第 15 条第二款：用途须按募集办法；改变须债券持有人会议决议；不得弥补亏损或用于非生产性支出。 -/
@[legal_model] def bondFundUseLawful (changed : Bool) (holdersMeetingApproved : Bool)
    (lossOrNonProductive : Bool) : Bool :=
  (!changed || holdersMeetingApproved) && !lossOrNonProductive

theorem bondFundUseLawful_iff (c a l : Bool) :
    bondFundUseLawful c a l = true ↔
      (c = false ∨ a = true) ∧ l = false := by
  cases c <;> cases a <;> cases l <;> simp [bondFundUseLawful]

/-! ## 第 17 条 不得再次公开发行公司债券 -/

/-- 违约或延迟支付本息仍处于继续状态，或违反规定改变募集资金用途。 -/
@[legal_model] def reofferingBarred (defaultContinuing : Bool) (misusedFunds : Bool) : Bool :=
  defaultContinuing || misusedFunds

theorem reofferingBarred_iff (d m : Bool) :
    reofferingBarred d m = true ↔ d = true ∨ m = true := by
  simp [reofferingBarred]

theorem reofferingAllowed_iff (d m : Bool) :
    reofferingBarred d m = false ↔ d = false ∧ m = false := by
  cases d <;> cases m <;> simp [reofferingBarred]

/-! ## 第 19、20、23 条 信息披露与发行前公告 -/

/-- 发行申请文件须充分披露且真实、准确、完整。 -/
@[legal_model] def issueDisclosureGood (true_ accurate complete : Bool) : Bool :=
  true_ && accurate && complete

theorem issueDisclosureGood_iff (t a c : Bool) :
    issueDisclosureGood t a c = true ↔ t = true ∧ a = true ∧ c = true := by
  simp [issueDisclosureGood, and_assoc]

/-- 第 23 条第 3 款：发行人不得在公告公开发行募集文件前发行证券。
    该布尔值为 true 表示“已注册而尚未公告，尚缺公告、不得发行”，不是许可。
    公告完成后本款禁止不再适用，但公告本身不构成发行的充分条件。 -/
@[legal_model] def missingAnnouncementBarsIssuance (registered announced : Bool) : Bool :=
  registered && !announced

theorem missingAnnouncementBarsIssuance_iff (r a : Bool) :
    missingAnnouncementBarsIssuance r a = true ↔ r = true ∧ a = false := by
  cases r <;> cases a <;> simp [missingAnnouncementBarsIssuance]

theorem missingAnnouncementBarsIssuance_registered (r : Bool) :
    missingAnnouncementBarsIssuance r false = r := by
  cases r <;> rfl

/-- 公告前对照：已注册而未公告，真实值为 true，即尚缺公告、不得发行。 -/
theorem preAnnouncement_issuance_prohibited :
    missingAnnouncementBarsIssuance true false = true := by decide

/-- 公告后对照：已注册且已公告，本款“缺公告”禁止不再适用；
    但该 false 仅表示本款不禁止，不能推出公告是发行的充分条件。 -/
theorem postAnnouncement_bar_cleared :
    missingAnnouncementBarsIssuance true true = false := by decide

/-- 已注册的发行须以完成公告为必要条件（本款只给必要禁止，不给许可）。 -/
theorem registered_issuance_requires_announcement (r a : Bool)
    (hr : r = true) (h : missingAnnouncementBarsIssuance r a = false) : a = true := by
  subst hr
  cases a <;> simp [missingAnnouncementBarsIssuance] at h ⊢

/-! ## 第 22 条 注册决定的三个月期限 -/

/-- 自受理之日起三个月内作出决定；发行人补正申请文件的时间不计入。
    以整数月份为粒度：同时要求受理月不晚于决定月（`a ≤ d`）且决定月不晚于
    受理月加三个月加补正月数（`d ≤ a + 3 + s`）。月粒度不能判断月内具体日期：
    受理日在月中的哪一天、三个月对应日届满及补正起止日均由外部核定。 -/
@[legal_model] def registrationDecisionTimely (acceptedMonth decisionMonth supplementMonths : Nat) : Bool :=
  decide (acceptedMonth ≤ decisionMonth ∧ decisionMonth ≤ acceptedMonth + 3 + supplementMonths)

theorem registrationDecisionTimely_iff (a d s : Nat) :
    registrationDecisionTimely a d s = true ↔
      a ≤ d ∧ d ≤ a + 3 + s := by
  simp [registrationDecisionTimely, decide_eq_true_eq]

theorem registrationDecision_deadline_boundary (a s : Nat) :
    registrationDecisionTimely a (a + 3 + s) s = true ∧
    registrationDecisionTimely a (a + 3 + s + 1) s = false := by
  constructor
  · simp [registrationDecisionTimely, decide_eq_true_eq]
    omega
  · unfold registrationDecisionTimely
    have hnot : ¬ (a ≤ a + 3 + s + 1 ∧ a + 3 + s + 1 ≤ a + 3 + s) := by omega
    simp [hnot]

/-- 决定月早于受理月的，不能认定为及时。 -/
theorem decision_before_acceptance_not_timely (a d s : Nat) (h : d < a) :
    registrationDecisionTimely a d s = false := by
  unfold registrationDecisionTimely
  have hnot : ¬ (a ≤ d ∧ d ≤ a + 3 + s) := by omega
  simp [hnot]

/-- 受理不晚于决定，是判定及时的必要条件。 -/
theorem timely_implies_accepted_before_decision (a d s : Nat)
    (h : registrationDecisionTimely a d s = true) : a ≤ d :=
  ((registrationDecisionTimely_iff a d s).mp h).1

/-- 月粒度边界样例：受理月 10 时，决定月 9 不及时，13 及时；
    14 仅在有 1 个月补正时及时，无补正时不及时。 -/
theorem decision_month_edges :
    registrationDecisionTimely 10 9 0 = false ∧
    registrationDecisionTimely 10 13 0 = true ∧
    registrationDecisionTimely 10 14 0 = false ∧
    registrationDecisionTimely 10 14 1 = true := by decide

/-- 补正时间不计入：补正 s 个月，期限相应顺延 s 个月。 -/
theorem supplement_time_excluded (a s : Nat) :
    registrationDecisionTimely a (a + 3 + s) s = true := by
  simp [registrationDecisionTimely, decide_eq_true_eq]
  omega

/-! ## 第 24 条 撤销注册与返还、回购 -/

/-- 撤销注册决定时的证券状态。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive RegistrationStatus where
  | notYetIssued
  | issuedNotListed
  | issuedListed
  deriving DecidableEq

/-- 已经发行尚未上市的，撤销注册后发行人应按发行价加算银行同期存款利息返还。 -/
@[legal_model] def refundRequired : RegistrationStatus → Bool
  | .notYetIssued => false
  | .issuedNotListed => true
  | .issuedListed => false

/-- 返还金额：发行价加算银行同期存款利息（分）。 -/
@[legal_model] def refundAmount (issuePrice interest : Nat) : Nat :=
  issuePrice + interest

theorem refundAmount_iff (p i total : Nat) :
    refundAmount p i = total ↔ total = p + i := by
  simp [refundAmount, eq_comm]

theorem refund_exceeds_price (p i : Nat) (hi : 0 < i) : p < refundAmount p i := by
  simp [refundAmount]
  omega

/-- 第 24 条第一款：已经发行尚未上市的，撤销发行注册决定，发行人应当按照发行价并加算
银行同期存款利息返还证券持有人；发行人的控股股东、实际控制人以及保荐人，应当与发行人
承担连带责任，但是能够证明自己没有过错的除外。无过错免责仅适用于控股股东、实际控制人
以及保荐人，不适用于发行人的返还责任。`noFaultProven` 为连带责任主体证明自己没有过错
的事实；未证明无过错的，连带责任成立（返回 `true`）。 -/
@[legal_model] def jointLiability (noFaultProven : Bool) : Bool :=
  !noFaultProven

theorem jointLiability_iff (n : Bool) :
    jointLiability n = true ↔ n = false := by
  cases n <;> simp [jointLiability]

/-- 第 24 条第二款：招股书隐瞒重要事实或编造重大虚假内容，已发行并上市的，可责令回购。 -/
@[legal_model] def repurchaseOrderPermitted (concealedOrFalse : Bool) (issuedAndListed : Bool) : Bool :=
  concealedOrFalse && issuedAndListed

theorem repurchaseOrderPermitted_iff (c l : Bool) :
    repurchaseOrderPermitted c l = true ↔ c = true ∧ l = true := by
  simp [repurchaseOrderPermitted]

/-! ## 第 26 条 代销与包销 -/

/-- 证券承销的两种法定方式。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive UnderwritingKind where
  | bestEfforts
  | firmCommitment
  deriving DecidableEq

/-- 承销期结束时未售出证券的归属：代销全部退还发行人，包销由承销商自行购入。 -/
@[legal_model] def unsoldShares : UnderwritingKind → Nat → Nat
  | .bestEfforts, unsold => unsold
  | .firmCommitment, _ => 0

theorem bestEfforts_refund_all (u : Nat) :
    unsoldShares .bestEfforts u = u := rfl

theorem firmCommitment_no_refund (u : Nat) :
    unsoldShares .firmCommitment u = 0 := rfl

/-- 第 26 条第一款：向不特定对象发行，法律规定由证券公司承销的，须签订承销协议。 -/
@[legal_model] def underwritingAgreementRequired (publicUnspecified : Bool)
    (statutorilyUnderwritten : Bool) (agreementSigned : Bool) : Bool :=
  !(publicUnspecified && statutorilyUnderwritten) || agreementSigned

theorem underwritingAgreementRequired_iff (p s a : Bool) :
    underwritingAgreementRequired p s a = true ↔
      (p = true ∧ s = true → a = true) := by
  cases p <;> cases s <;> cases a <;> simp [underwritingAgreementRequired]

/-! ## 第 31 条 承销期限与先行出售 -/

/-- 代销、包销期限最长不得超过九十日（含本日）。 -/
@[legal_model] def underwritingWithinLimit (days : Nat) : Bool :=
  decide (days ≤ 90)

theorem underwritingWithinLimit_iff (d : Nat) :
    underwritingWithinLimit d = true ↔ d ≤ 90 := by
  simp [underwritingWithinLimit, decide_eq_true_eq]

theorem underwriting_90_ok : underwritingWithinLimit 90 = true := by decide

theorem underwriting_91_over : underwritingWithinLimit 91 = false := by decide

/-- 承销期内须先行出售给认购人，不得为证券公司自身预留代销证券或预先购入并留存包销证券。 -/
@[legal_model] def noSelfAllocation (reservedForSelf : Bool) : Bool :=
  !reservedForSelf

theorem noSelfAllocation_iff (r : Bool) :
    noSelfAllocation r = true ↔ r = false := by
  cases r <;> simp [noSelfAllocation]

/-! ## 第 33 条 70% 发行失败 -/

/-- 股票代销期限届满，向投资者出售的股票数量未达到拟公开发行数量 70% 的为发行失败；
包销方式不适用本条。 -/
@[legal_model] def issuanceFailed : UnderwritingKind → Nat → Nat → Bool
  | .bestEfforts, sold, planned => decide (100 * sold < 70 * planned)
  | .firmCommitment, _, _ => false

theorem issuanceFailed_iff (k : UnderwritingKind) (s p : Nat) :
    issuanceFailed k s p = true ↔
      (k = .bestEfforts ∧ 100 * s < 70 * p) := by
  cases k <;> simp [issuanceFailed, decide_eq_true_eq]

theorem issuance_failure_70_boundary :
    issuanceFailed .bestEfforts 700 1000 = false ∧
    issuanceFailed .bestEfforts 699 1000 = true := by decide

theorem firm_commitment_never_fails (s p : Nat) :
    issuanceFailed .firmCommitment s p = false := rfl

/-- 发行失败的标准：代销方式下出售数量不足拟公开发行数量的百分之七十。 -/
theorem failed_issuance_threshold (s p : Nat)
    (h : issuanceFailed .bestEfforts s p = true) : 100 * s < 70 * p :=
  ((issuanceFailed_iff .bestEfforts s p).mp h).2

/-! ## 第 34 条 备案 -/

/-- 第 34 条：公开发行股票，代销、包销期限届满，发行人应当在规定期限内报送发行情况备案。 -/
@[legal_model] def filingDue (withinPeriod : Bool) : Bool := withinPeriod

theorem filingDue_iff (w : Bool) : filingDue w = true ↔ w = true := Iff.rfl

/-! ## 法源与模型登记 -/

@[legal_model] def moduleJudgments :=
  (
   netSpecificInvestors,
   isPublicOffering,
   publicIssueRegistered,
   nonPublicSolicitationLawful,
   requiresSponsor,
   allSubmitted,
   art11Complete,
   art16Complete,
   ipoEligible,
   cdrEligible,
   mayIssueNewShares,
   profitCoversInterest,
   bondEligible,
   bondFundUseLawful,
   reofferingBarred,
   issueDisclosureGood,
   missingAnnouncementBarsIssuance,
   registrationDecisionTimely,
   refundRequired,
   refundAmount,
   jointLiability,
   repurchaseOrderPermitted,
   unsoldShares,
   underwritingAgreementRequired,
   underwritingWithinLimit,
   noSelfAllocation,
   issuanceFailed,
   filingDue)

@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art12p1
      methods := [.literal, .systematic]
      supporting :=
        [⟨art12p2, .relatedProvision, "第二款：上市公司发行新股适用证监会规定的条件。"⟩,
         ⟨art12p3, .relatedProvision, "第三款：公开发行存托凭证适用首次公开发行新股条件。"⟩,
         ⟨art9p1, .relatedProvision, "第一款：公开发行须依法注册。"⟩,
         ⟨art15p1, .relatedProvision, "第十五条第一款：公开发行公司债券的三项条件。"⟩,
         ⟨art22, .relatedProvision, "第二十二条：自受理之日起三个月内作出注册决定，补正时间不计入。"⟩,
         ⟨art23, .relatedProvision, "第二十三条第一款：注册后发行前须公告公开发行募集文件。"⟩,
         ⟨art23p3, .relatedProvision, "第二十三条第三款：发行人不得在公告公开发行募集文件前发行证券。"⟩]
      conclusion := "首次公开发行新股须同时满足五项条件：健全且运行良好的组织机构、持续经营能力、最近三年无保留意见审计报告、发行人及控股股东实际控制人最近三年无特定刑事犯罪、经国务院批准的证监会规定的其他条件。"
      scopeNote := "只判定第 12 条第一款五项条件的形式合取与存托凭证的附加条件，不判断各项事实是否成立。"
      assumptions := ["五项条件作为已查明的外部事实输入。"]
      externalFacts := ["组织机构、持续经营能力、审计意见类型、刑事犯罪记录、证监会规定的其他条件。"] }
    moduleJudgments
end CnLaw.Semantics.SecuritiesIssuance
