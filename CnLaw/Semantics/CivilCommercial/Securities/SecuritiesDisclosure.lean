import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》信息披露：质量要求、定期报告、重大事件与虚假陈述责任

2019 年 12 月 28 日第二次修订，2020 年 3 月 1 日施行。原文取自 `corpus/securities_law.md`。
覆盖第 78 至 87 条：信息披露质量与境内外同时披露、年度报告四个月与中期报告两个月、
重大事件十二类及 30% 资产门槛、公司债券重大事件十一类及 20%/10% 净资产门槛、
董监高书面确认、公平披露、自愿披露与承诺、虚假陈述连带赔偿责任、披露渠道与监管。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅标准逻辑公理。
-/

namespace CnLaw.Semantics.SecuritiesDisclosure

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art78p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 78, "1"⟩
  quotation := "发行人及法律、行政法规和国务院证券监督管理机构规定的其他信息披露义务人，应当及时依法履行信息披露义务。"

@[legal_source] def art78p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 78, "2"⟩
  quotation := "信息披露义务人披露的信息，应当真实、准确、完整，简明清晰，通俗易懂，不得有虚假记载、误导性陈述或者重大遗漏。"

@[legal_source] def art78p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 78, "3"⟩
  quotation := "证券同时在境内境外公开发行、交易的，其信息披露义务人在境外披露的信息，应当在境内同时披露。"

@[legal_source] def art79 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 79, "1"⟩
  quotation := "上市公司、公司债券上市交易的公司、股票在国务院批准的其他全国性证券交易场所交易的公司，应当按照国务院证券监督管理机构和证券交易场所规定的内容和格式编制定期报告，并按照以下规定报送和公告：\n（一）在每一会计年度结束之日起四个月内，报送并公告年度报告，其中的年度财务会计报告应当经符合本法规定的会计师事务所审计；\n（二）在每一会计年度的上半年结束之日起二个月内，报送并公告中期报告。"

@[legal_source] def art80p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 80, "1"⟩
  quotation := "发生可能对上市公司、股票在国务院批准的其他全国性证券交易场所交易的公司的股票交易价格产生较大影响的重大事件，投资者尚未得知时，公司应当立即将有关该重大事件的情况向国务院证券监督管理机构和证券交易场所报送临时报告，并予公告，说明事件的起因、目前的状态和可能产生的法律后果。"

@[legal_source] def art80p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 80, "2"⟩
  quotation := "前款所称重大事件包括：\n（一）公司的经营方针和经营范围的重大变化；\n（二）公司的重大投资行为，公司在一年内购买、出售重大资产超过公司资产总额百分之三十，或者公司营业用主要资产的抵押、质押、出售或者报废一次超过该资产的百分之三十；\n（三）公司订立重要合同、提供重大担保或者从事关联交易，可能对公司的资产、负债、权益和经营成果产生重要影响；\n（四）公司发生重大债务和未能清偿到期重大债务的违约情况；\n（五）公司发生重大亏损或者重大损失；\n（六）公司生产经营的外部条件发生的重大变化；\n（七）公司的董事、三分之一以上监事或者经理发生变动，董事长或者经理无法履行职责；\n（八）持有公司百分之五以上股份的股东或者实际控制人持有股份或者控制公司的情况发生较大变化，公司的实际控制人及其控制的其他企业从事与公司相同或者相似业务的情况发生较大变化；\n（九）公司分配股利、增资的计划，公司股权结构的重要变化，公司减资、合并、分立、解散及申请破产的决定，或者依法进入破产程序、被责令关闭；\n（十）涉及公司的重大诉讼、仲裁，股东大会、董事会决议被依法撤销或者宣告无效；\n（十一）公司涉嫌犯罪被依法立案调查，公司的控股股东、实际控制人、董事、监事、高级管理人员涉嫌犯罪被依法采取强制措施；\n（十二）国务院证券监督管理机构规定的其他事项。"

@[legal_source] def art80p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 80, "3"⟩
  quotation := "公司的控股股东或者实际控制人对重大事件的发生、进展产生较大影响的，应当及时将其知悉的有关情况书面告知公司，并配合公司履行信息披露义务。"

@[legal_source] def art81p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 81, "1"⟩
  quotation := "发生可能对上市交易公司债券的交易价格产生较大影响的重大事件，投资者尚未得知时，公司应当立即将有关该重大事件的情况向国务院证券监督管理机构和证券交易场所报送临时报告，并予公告，说明事件的起因、目前的状态和可能产生的法律后果。"

@[legal_source] def art81p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 81, "2"⟩
  quotation := "前款所称重大事件包括：\n（一）公司股权结构或者生产经营状况发生重大变化；\n（二）公司债券信用评级发生变化；\n（三）公司重大资产抵押、质押、出售、转让、报废；\n（四）公司发生未能清偿到期债务的情况；\n（五）公司新增借款或者对外提供担保超过上年末净资产的百分之二十；\n（六）公司放弃债权或者财产超过上年末净资产的百分之十；\n（七）公司发生超过上年末净资产百分之十的重大损失；\n（八）公司分配股利，作出减资、合并、分立、解散及申请破产的决定，或者依法进入破产程序、被责令关闭；\n（九）涉及公司的重大诉讼、仲裁；\n（十）公司涉嫌犯罪被依法立案调查，公司的控股股东、实际控制人、董事、监事、高级管理人员涉嫌犯罪被依法采取强制措施；\n（十一）国务院证券监督管理机构规定的其他事项。"

@[legal_source] def art82p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 82, "1"⟩
  quotation := "发行人的董事、高级管理人员应当对证券发行文件和定期报告签署书面确认意见。"

@[legal_source] def art82p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 82, "2"⟩
  quotation := "发行人的监事会应当对董事会编制的证券发行文件和定期报告进行审核并提出书面审核意见。监事应当签署书面确认意见。"

@[legal_source] def art82p3 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 82, "3"⟩
  quotation := "发行人的董事、监事和高级管理人员应当保证发行人及时、公平地披露信息，所披露的信息真实、准确、完整。"

@[legal_source] def art82p4 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 82, "4"⟩
  quotation := "董事、监事和高级管理人员无法保证证券发行文件和定期报告内容的真实性、准确性、完整性或者有异议的，应当在书面确认意见中发表意见并陈述理由，发行人应当披露。发行人不予披露的，董事、监事和高级管理人员可以直接申请披露。"

@[legal_source] def art83p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 83, "1"⟩
  quotation := "信息披露义务人披露的信息应当同时向所有投资者披露，不得提前向任何单位和个人泄露。但是，法律、行政法规另有规定的除外。"

@[legal_source] def art83p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 83, "2"⟩
  quotation := "任何单位和个人不得非法要求信息披露义务人提供依法需要披露但尚未披露的信息。任何单位和个人提前获知的前述信息，在依法披露前应当保密。"

@[legal_source] def art84p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 84, "1"⟩
  quotation := "除依法需要披露的信息之外，信息披露义务人可以自愿披露与投资者作出价值判断和投资决策有关的信息，但不得与依法披露的信息相冲突，不得误导投资者。"

@[legal_source] def art84p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 84, "2"⟩
  quotation := "发行人及其控股股东、实际控制人、董事、监事、高级管理人员等作出公开承诺的，应当披露。不履行承诺给投资者造成损失的，应当依法承担赔偿责任。"

@[legal_source] def art85 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 85, "1"⟩
  quotation := "信息披露义务人未按照规定披露信息，或者公告的证券发行文件、定期报告、临时报告及其他信息披露资料存在虚假记载、误导性陈述或者重大遗漏，致使投资者在证券交易中遭受损失的，信息披露义务人应当承担赔偿责任；发行人的控股股东、实际控制人、董事、监事、高级管理人员和其他直接责任人员以及保荐人、承销的证券公司及其直接责任人员，应当与发行人承担连带赔偿责任，但是能够证明自己没有过错的除外。"

@[legal_source] def art86 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 86, "1"⟩
  quotation := "依法披露的信息，应当在证券交易场所的网站和符合国务院证券监督管理机构规定条件的媒体发布，同时将其置备于公司住所、证券交易场所，供社会公众查阅。"

@[legal_source] def art87p1 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 87, "1"⟩
  quotation := "国务院证券监督管理机构对信息披露义务人的信息披露行为进行监督管理。"

@[legal_source] def art87p2 : SourceText where
  provision := ⟨.registered "securities_law", "2019-12-28", 87, "2"⟩
  quotation := "证券交易场所应当对其组织交易的证券的信息披露义务人的信息披露行为进行监督，督促其依法及时、准确地披露信息。"


/-! ## 第 78 条 信息披露的质量要求 -/

@[legal_model] structure DisclosureQuality where
  truth : Bool
  accurate : Bool
  complete : Bool
  concise : Bool
  clear : Bool
  understandable : Bool
  deriving DecidableEq

/-- 第 78 条第二款：真实、准确、完整、简明清晰、通俗易懂，不得有虚假记载、误导性陈述或重大遗漏。 -/
@[legal_model] def disclosureQualityOk (q : DisclosureQuality) : Bool :=
  q.truth && q.accurate && q.complete && q.concise && q.clear && q.understandable

theorem disclosureQualityOk_iff (q : DisclosureQuality) :
    disclosureQualityOk q = true ↔
      q.truth = true ∧ q.accurate = true ∧ q.complete = true ∧
        q.concise = true ∧ q.clear = true ∧ q.understandable = true := by
  simp [disclosureQualityOk, and_assoc]

theorem disclosureQuality_false_record (q : DisclosureQuality) (h : q.truth = false) :
    ¬ disclosureQualityOk q = true := by
  simp [disclosureQualityOk, h]

/-- 第 78 条第三款：同时境内外披露的，境外披露的信息应当在境内同时披露。 -/
@[legal_model] def simultaneousDomesticDisclosure (dualListed : Bool) (foreignDisclosed : Bool)
    (domesticSameTime : Bool) : Bool :=
  !(dualListed && foreignDisclosed) || domesticSameTime

theorem simultaneousDomesticDisclosure_iff (d f s : Bool) :
    simultaneousDomesticDisclosure d f s = true ↔
      (d = true ∧ f = true → s = true) := by
  cases d <;> cases f <;> cases s <;> simp [simultaneousDomesticDisclosure]

/-! ## 第 79 条 定期报告的期限 -/

/-- 第 79 条第（一）项：每一会计年度结束之日起四个月内报送并公告年度报告。 -/
@[legal_model] def annualReportTimely (monthsAfterYearEnd : Nat) : Bool :=
  decide (monthsAfterYearEnd ≤ 4)

theorem annualReportTimely_iff (m : Nat) :
    annualReportTimely m = true ↔ m ≤ 4 := by
  simp [annualReportTimely, decide_eq_true_eq]

theorem annual_report_4_month_boundary :
    annualReportTimely 4 = true ∧ annualReportTimely 5 = false := by decide

/-- 第 79 条第（二）项：每一会计年度上半年结束之日起两个月内报送并公告中期报告。 -/
@[legal_model] def interimReportTimely (monthsAfterHalfYear : Nat) : Bool :=
  decide (monthsAfterHalfYear ≤ 2)

theorem interimReportTimely_iff (m : Nat) :
    interimReportTimely m = true ↔ m ≤ 2 := by
  simp [interimReportTimely, decide_eq_true_eq]

theorem interim_report_2_month_boundary :
    interimReportTimely 2 = true ∧ interimReportTimely 3 = false := by decide

/-- 年度报告中的年度财务会计报告应当经符合本法规定的会计师事务所审计。 -/
@[legal_model] def annualReportAudited (annualReport : Bool) (audited : Bool) : Bool :=
  !annualReport || audited

theorem annualReportAudited_iff (a u : Bool) :
    annualReportAudited a u = true ↔ (a = true → u = true) := by
  cases a <;> cases u <;> simp [annualReportAudited]

/-! ## 第 80 条 重大事件与临时报告 -/

/-- 第 80 条第一款：发生可能对股票交易价格产生较大影响的重大事件，投资者尚未得知时，
公司应当立即报送临时报告并公告。 -/
@[legal_model] def temporaryReportRequired (majorEvent : Bool) (investorsKnown : Bool) : Bool :=
  majorEvent && !investorsKnown

theorem temporaryReportRequired_iff (e k : Bool) :
    temporaryReportRequired e k = true ↔ e = true ∧ k = false := by
  cases e <;> cases k <;> simp [temporaryReportRequired]

/-- 第 80 条第二款第（二）项：一年内购买、出售重大资产超过公司资产总额 30%。 -/
@[legal_model] def majorAssetTransaction (amount totalAssets : Nat) : Bool :=
  decide (30 * totalAssets < 100 * amount)

theorem majorAssetTransaction_iff (a t : Nat) :
    majorAssetTransaction a t = true ↔ 30 * t < 100 * a := by
  simp [majorAssetTransaction, decide_eq_true_eq]

theorem majorAsset_30_percent_boundary (t : Nat) :
    majorAssetTransaction (3 * t) (10 * t) = false ∧
    majorAssetTransaction (3 * t + 1) (10 * t) = true := by
  constructor <;> simp [majorAssetTransaction, decide_eq_true_eq] <;> omega

/-- 第 80 条第二款第（二）项后半：主要资产抵押、质押、出售或报废一次超过该资产的 30%。 -/
@[legal_model] def majorAssetEncumbrance (amount assetValue : Nat) : Bool :=
  decide (30 * assetValue < 100 * amount)

theorem majorAssetEncumbrance_iff (a v : Nat) :
    majorAssetEncumbrance a v = true ↔ 30 * v < 100 * a := by
  simp [majorAssetEncumbrance, decide_eq_true_eq]

/-- 第 80 条第二款第（七）项：董事、三分之一以上监事或者经理发生变动。
`changedDirectors` 为变动董事人数，`changedSupervisors` 为变动监事人数，
`totalSupervisors` 为监事总数。任一董事变动即触发；监事变动须达到监事总数的三分之一
以上（含本数）方触发。依 2023 年修订《公司法》第 121 条不设监事会、由董事会审计委员会
行使监事会职权的公司，`totalSupervisors = 0` 为真实可达情形；此时不存在“三分之一以上
监事”，监事分支须以 `0 < totalSupervisors` 为非空守卫，不得因 `3 * 0 ≥ 0` 而零值误触发。 -/
@[legal_model] def directorChangeDisclosureThreshold (changedDirectors changedSupervisors totalSupervisors : Nat) : Bool :=
  decide (0 < changedDirectors) ||
    (decide (0 < totalSupervisors) && decide (totalSupervisors ≤ 3 * changedSupervisors))

theorem directorChangeDisclosureThreshold_iff (d s t : Nat) :
    directorChangeDisclosureThreshold d s t = true ↔
      0 < d ∨ (0 < t ∧ t ≤ 3 * s) := by
  simp [directorChangeDisclosureThreshold, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]

/-- 第 80 条第 2 款第（七）项零监事、零变动不触发临时报告义务（2023 年《公司法》第 121 条
审计委员会结构下 `totalSupervisors = 0` 的可达输入）。 -/
theorem directorChange_zero_supervisors_no_change_false :
    directorChangeDisclosureThreshold 0 0 0 = false := by decide

/-- 边界对照：无监事会、仅 1 名监事变动（`totalSupervisors = 0`）不因监事分支触发；
设 3 名监事时 1 名变动（三分之一）触发，设 4 名监事时 1 名变动（不足三分之一）不触发；
任一董事变动（`changedDirectors > 0`）触发；零监事零变动不触发。 -/
theorem directorChangeDisclosureThreshold_boundaries :
    directorChangeDisclosureThreshold 0 1 0 = false ∧
    directorChangeDisclosureThreshold 0 1 3 = true ∧
    directorChangeDisclosureThreshold 0 1 4 = false ∧
    directorChangeDisclosureThreshold 0 0 3 = false ∧
    directorChangeDisclosureThreshold 1 0 3 = true ∧
    directorChangeDisclosureThreshold 0 0 0 = false := by decide

/-- 监事总数恒为零（不设监事会）时，无论多少名监事变动（总数本身为零的退化输入），
监事分支均不触发。 -/
theorem directorChange_supervisor_branch_zero_false (s : Nat) :
    directorChangeDisclosureThreshold 0 s 0 = false := by
  simp [directorChangeDisclosureThreshold]

@[legal_auxiliary "第 80 条第二款十二项重大事件的完整列举，用于计数与完备性核验"]
def art80EventNames : List String :=
  ["经营方针和经营范围的重大变化", "重大投资、购买出售重大资产超过资产总额 30%、主要资产重大处分超过 30%",
   "订立重要合同、提供重大担保或关联交易", "重大债务及未能清偿到期重大债务",
   "重大亏损或重大损失", "生产经营外部条件的重大变化",
   "董事、三分之一以上监事或经理变动，董事长或经理无法履职", "5% 以上股东或实际控制人持股、控制情况发生较大变化",
   "利润分配、增资计划，股权结构重要变化，减资合并分立解散破产", "重大诉讼、仲裁，股东大会董事会决议被撤销或无效",
   "涉嫌犯罪被立案调查，控股股东实际控制人董监高被采取强制措施", "证监会规定的其他事项"]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem art80EventCount : art80EventNames.length = 12 := by decide

/-- 第 80 条第三款：控股股东、实际控制人对重大事件产生较大影响的，应当书面告知公司并配合披露。 -/
@[legal_model] def controllerNotifyDuty (significantInfluence : Bool) (notified : Bool) : Bool :=
  !significantInfluence || notified

theorem controllerNotifyDuty_iff (s n : Bool) :
    controllerNotifyDuty s n = true ↔ (s = true → n = true) := by
  cases s <;> cases n <;> simp [controllerNotifyDuty]

/-! ## 第 81 条 公司债券重大事件 -/

/-- 第 81 条第二款第（五）项：新增借款或者对外提供担保超过上年末净资产的 20%。 -/
@[legal_model] def borrowingOrGuaranteeThreshold (amount priorYearNetAssets : Nat) : Bool :=
  decide (20 * priorYearNetAssets < 100 * amount)

theorem borrowingOrGuaranteeThreshold_iff (a n : Nat) :
    borrowingOrGuaranteeThreshold a n = true ↔ 20 * n < 100 * a := by
  simp [borrowingOrGuaranteeThreshold, decide_eq_true_eq]

theorem borrowing_20_percent_boundary (n : Nat) :
    borrowingOrGuaranteeThreshold (n / 5) n = false ∧
    borrowingOrGuaranteeThreshold (n / 5 + 1) n = true := by
  constructor <;> simp [borrowingOrGuaranteeThreshold, decide_eq_true_eq] <;> omega

/-- 第 81 条第二款第（六）项：放弃债权或者财产超过上年末净资产的 10%。 -/
@[legal_model] def waiverThreshold (amount priorYearNetAssets : Nat) : Bool :=
  decide (10 * priorYearNetAssets < 100 * amount)

theorem waiverThreshold_iff (a n : Nat) :
    waiverThreshold a n = true ↔ 10 * n < 100 * a := by
  simp [waiverThreshold, decide_eq_true_eq]

/-- 第 81 条第二款第（七）项：发生超过上年末净资产 10% 的重大损失。 -/
@[legal_model] def majorLossThreshold (amount priorYearNetAssets : Nat) : Bool :=
  decide (10 * priorYearNetAssets < 100 * amount)

theorem majorLossThreshold_iff (a n : Nat) :
    majorLossThreshold a n = true ↔ 10 * n < 100 * a := by
  simp [majorLossThreshold, decide_eq_true_eq]

theorem majorLoss_10_percent_boundary (n : Nat) :
    majorLossThreshold (n / 10) n = false ∧
    majorLossThreshold (n / 10 + 1) n = true := by
  constructor <;> simp [majorLossThreshold, decide_eq_true_eq] <;> omega

@[legal_auxiliary "第 81 条第二款十一项债券重大事件的完整列举，用于计数与完备性核验"]
def art81EventNames : List String :=
  ["股权结构或生产经营状况重大变化", "公司债券信用评级变化", "重大资产抵押、质押、出售、转让、报废",
   "未能清偿到期债务", "新增借款或对外担保超过上年末净资产 20%", "放弃债权或财产超过上年末净资产 10%",
   "超过上年末净资产 10% 的重大损失", "分配股利、减资合并分立解散破产决定，进入破产程序或被责令关闭",
   "重大诉讼、仲裁", "涉嫌犯罪被立案调查，控股股东实际控制人董监高被采取强制措施", "证监会规定的其他事项"]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem art81EventCount : art81EventNames.length = 11 := by decide

/-- 第 81 条第一款：发生可能对上市交易公司债券交易价格产生较大影响的重大事件，
投资者尚未得知时，公司应当立即报送临时报告并公告。 -/
@[legal_model] def bondMajorEventReportRequired (majorEvent : Bool) (investorsKnown : Bool) : Bool :=
  majorEvent && !investorsKnown

theorem bondMajorEventReportRequired_iff (e k : Bool) :
    bondMajorEventReportRequired e k = true ↔ e = true ∧ k = false := by
  cases e <;> cases k <;> simp [bondMajorEventReportRequired]

/-! ## 第 82 条 董事、监事、高级管理人员的书面确认 -/

/-- 第 82 条第一款、第二款：董事、高级管理人员对证券发行文件和定期报告签署书面确认意见；
监事会审核并提出书面审核意见，监事签署书面确认意见。 -/
@[legal_model] def confirmationSigned (responsible : Bool) (signed : Bool) : Bool :=
  !responsible || signed

theorem confirmationSigned_iff (r s : Bool) :
    confirmationSigned r s = true ↔ (r = true → s = true) := by
  cases r <;> cases s <;> simp [confirmationSigned]

@[legal_model] def boardAndSupervisorConfirm (director : Bool) (supervisor : Bool)
    (directorSigned : Bool) (supervisorSigned : Bool) : Bool :=
  confirmationSigned director directorSigned && confirmationSigned supervisor supervisorSigned

theorem boardAndSupervisorConfirm_iff (d s ds ss : Bool) :
    boardAndSupervisorConfirm d s ds ss = true ↔
      (d = true → ds = true) ∧ (s = true → ss = true) := by
  cases d <;> cases s <;> cases ds <;> cases ss <;>
    simp [boardAndSupervisorConfirm, confirmationSigned]

/-! 第 82 条第四款的触发事实是“无法保证……或者有异议”的析取。
    两个入口均接受该合成事实；调用处应先用 `unableToGuaranteeOrObjection` 组合两项事实，
    不得把“有异议”单独当作本款的全部适用范围。 -/

/-- 第 82 条第四款：“无法保证”或者“有异议”任一成立即进入书面意见程序。 -/
@[legal_model] def unableToGuaranteeOrObjection (unableToGuarantee hasObjection : Bool) : Bool :=
  unableToGuarantee || hasObjection

theorem unableToGuaranteeOrObjection_iff (u o : Bool) :
    unableToGuaranteeOrObjection u o = true ↔ u = true ∨ o = true := by
  simp [unableToGuaranteeOrObjection]

/-- 第 82 条第四款：无论触发事实来自无法保证还是有异议，发行人均应披露已提出的书面意见。 -/
@[legal_model] def objectionDisclosed (unableOrObjection : Bool) (disclosed : Bool) : Bool :=
  !unableOrObjection || disclosed

theorem objectionDisclosed_iff (unableOrObjection d : Bool) :
    objectionDisclosed unableOrObjection d = true ↔
      (unableOrObjection = true → d = true) := by
  cases unableOrObjection <;> cases d <;> simp [objectionDisclosed]

/-- 发行人不予披露已提出的书面意见时，触发事实成立者可以直接申请披露。 -/
@[legal_model] def directDisclosureApplicationAllowed
    (unableOrObjection issuerRefused : Bool) : Bool :=
  unableOrObjection && issuerRefused

theorem directDisclosureApplicationAllowed_iff (unableOrObjection r : Bool) :
    directDisclosureApplicationAllowed unableOrObjection r = true ↔
      unableOrObjection = true ∧ r = true := by
  simp [directDisclosureApplicationAllowed]

/-- 将无法保证与有异议分别取值后，三组触发事实在发行人拒绝披露和正常披露两种情形下
    同时核验书面意见披露义务与直接申请权限：仅无法保证、仅有异议、两者均无。 -/
theorem art82p4_trigger_groups :
    (objectionDisclosed (unableToGuaranteeOrObjection true false) false = false ∧
      directDisclosureApplicationAllowed (unableToGuaranteeOrObjection true false) true = true) ∧
    (objectionDisclosed (unableToGuaranteeOrObjection true false) true = true ∧
      directDisclosureApplicationAllowed (unableToGuaranteeOrObjection true false) false = false) ∧
    (objectionDisclosed (unableToGuaranteeOrObjection false true) false = false ∧
      directDisclosureApplicationAllowed (unableToGuaranteeOrObjection false true) true = true) ∧
    (objectionDisclosed (unableToGuaranteeOrObjection false true) true = true ∧
      directDisclosureApplicationAllowed (unableToGuaranteeOrObjection false true) false = false) ∧
    (objectionDisclosed (unableToGuaranteeOrObjection false false) false = true ∧
      directDisclosureApplicationAllowed (unableToGuaranteeOrObjection false false) true = false) ∧
    (objectionDisclosed (unableToGuaranteeOrObjection false false) true = true ∧
      directDisclosureApplicationAllowed (unableToGuaranteeOrObjection false false) false = false) := by
  decide

/-! ## 第 83 条 公平披露与保密 -/

/-- 第 83 条第一款：披露的信息应当同时向所有投资者披露，不得提前向任何单位和个人泄露。 -/
@[legal_model] def equalAccessDisclosure (disclosedToAll : Bool) (earlyLeak : Bool) : Bool :=
  disclosedToAll && !earlyLeak

theorem equalAccessDisclosure_iff (a l : Bool) :
    equalAccessDisclosure a l = true ↔ a = true ∧ l = false := by
  cases a <;> cases l <;> simp [equalAccessDisclosure]

/-- 第 83 条第二款：提前获知依法需要披露但尚未披露信息的人，在依法披露前应当保密。 -/
@[legal_model] def advanceRecipientConfidential (receivedEarly : Bool) (confidential : Bool) : Bool :=
  !receivedEarly || confidential

theorem advanceRecipientConfidential_iff (r c : Bool) :
    advanceRecipientConfidential r c = true ↔ (r = true → c = true) := by
  cases r <;> cases c <;> simp [advanceRecipientConfidential]

/-! ## 第 84 条 自愿披露、公开承诺与不履行承诺的责任 -/

/-- 第 84 条第一款：自愿披露的信息不得与依法披露的信息相冲突，不得误导投资者。 -/
@[legal_model] def voluntaryDisclosurePermitted (conflicts : Bool) (misleads : Bool) : Bool :=
  !conflicts && !misleads

theorem voluntaryDisclosurePermitted_iff (c m : Bool) :
    voluntaryDisclosurePermitted c m = true ↔ c = false ∧ m = false := by
  cases c <;> cases m <;> simp [voluntaryDisclosurePermitted]

/-- 第 84 条第二款：发行人及其控股股东、实际控制人、董事、监事、高级管理人员等
作出公开承诺的，应当披露。 -/
@[legal_model] def publicCommitmentDisclosed (commitmentMade : Bool) (disclosed : Bool) : Bool :=
  !commitmentMade || disclosed

theorem publicCommitmentDisclosed_iff (c d : Bool) :
    publicCommitmentDisclosed c d = true ↔ (c = true → d = true) := by
  cases c <;> cases d <;> simp [publicCommitmentDisclosed]

/-- 第 84 条第二款后段：不履行承诺给投资者造成损失的，应当依法承担赔偿责任。 -/
@[legal_model] def commitmentBreachLiability (breached : Bool) (causedLoss : Bool) : Bool :=
  breached && causedLoss

theorem commitmentBreachLiability_iff (b l : Bool) :
    commitmentBreachLiability b l = true ↔ b = true ∧ l = true := by
  simp [commitmentBreachLiability]

/-! ## 第 85 条 信息披露违法与连带赔偿责任 -/

/-- 第 85 条：未按规定披露信息，或者披露文件存在虚假记载、误导性陈述或者重大遗漏。 -/
@[legal_model] def disclosureViolation (failedToDisclose : Bool) (falseRecord : Bool)
    (misleading : Bool) (materialOmission : Bool) : Bool :=
  failedToDisclose || falseRecord || misleading || materialOmission

theorem disclosureViolation_iff (f r m o : Bool) :
    disclosureViolation f r m o = true ↔
      f = true ∨ r = true ∨ m = true ∨ o = true := by
  cases f <;> cases r <;> cases m <;> cases o <;> simp [disclosureViolation]

/-- 致使投资者在证券交易中遭受损失的，信息披露义务人承担赔偿责任；
控股股东、实际控制人、董监高、其他直接责任人员以及保荐人、承销证券公司及其直接责任人员
与发行人承担连带赔偿责任，能够证明自己没有过错的除外。 -/
@[legal_model] def jointDisclosureLiability (violation : Bool) (causedLoss : Bool)
    (noFaultProven : Bool) : Bool :=
  violation && causedLoss && !noFaultProven

theorem jointDisclosureLiability_iff (v l n : Bool) :
    jointDisclosureLiability v l n = true ↔
      v = true ∧ l = true ∧ n = false := by
  simp [jointDisclosureLiability, and_assoc]

theorem no_fault_defence (violation causedLoss : Bool) :
    jointDisclosureLiability violation causedLoss true = false := by
  cases violation <;> cases causedLoss <;> rfl

/-- 第 85 条后段的责任主体范围（七类并列主体）。 -/
@[legal_auxiliary "法定列举的分类枚举类型，仅作分类标记，不单独承载判断"] inductive DisclosureLiableParty where
  | disclosureObligor
  | controllingShareholderOrController
  | directorSupervisorSeniorManager
  | otherDirectResponsiblePerson
  | sponsor
  | underwritingSecuritiesCompany
  | underwriterDirectResponsiblePerson
  deriving DecidableEq

@[legal_model] def disclosureLiabilityAttaches : DisclosureLiableParty → Bool
  | _ => true

theorem disclosureLiabilityAttaches_total (p : DisclosureLiableParty) :
    disclosureLiabilityAttaches p = true := by
  cases p <;> rfl

@[legal_auxiliary "第 85 条七类并列责任主体的完整列举，用于计数与成员核验"]
def disclosureLiableParties : List DisclosureLiableParty :=
  [.disclosureObligor, .controllingShareholderOrController, .directorSupervisorSeniorManager,
   .otherDirectResponsiblePerson, .sponsor, .underwritingSecuritiesCompany,
   .underwriterDirectResponsiblePerson]

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem disclosureLiablePartyCount : disclosureLiableParties.length = 7 := by decide

@[legal_auxiliary "列举完备性与计数的辅助定理，用于核验法定枚举"]
theorem disclosureLiablePartyComplete (p : DisclosureLiableParty) :
    p ∈ disclosureLiableParties := by
  cases p <;> simp [disclosureLiableParties]

/-! ## 第 86 条 披露渠道 -/

/-- 第 86 条：依法披露的信息应当在证券交易场所网站和符合证监会规定条件的媒体发布，
同时置备于公司住所、证券交易场所，供社会公众查阅。 -/
@[legal_model] def disclosureChannelLawful (exchangeWebsite : Bool) (qualifiedMedia : Bool)
    (placedAtDomicile : Bool) (placedAtExchange : Bool) : Bool :=
  exchangeWebsite && qualifiedMedia && placedAtDomicile && placedAtExchange

theorem disclosureChannelLawful_iff (w m d e : Bool) :
    disclosureChannelLawful w m d e = true ↔
      w = true ∧ m = true ∧ d = true ∧ e = true := by
  simp [disclosureChannelLawful, and_assoc]

theorem missing_channel_fails (w m d : Bool) :
    disclosureChannelLawful w m d false = false := by
  simp [disclosureChannelLawful]

/-! ## 第 87 条 信息披露监管职责 -/

/-- 第 87 条：证监会监督信息披露义务人；证券交易场所监督其组织交易证券的信息披露，
督促其依法及时、准确披露。 -/
@[legal_model] def exchangeDisclosureSupervision (organizedByExchange : Bool) (supervised : Bool) : Bool :=
  !organizedByExchange || supervised

theorem exchangeDisclosureSupervision_iff (o s : Bool) :
    exchangeDisclosureSupervision o s = true ↔ (o = true → s = true) := by
  cases o <;> cases s <;> simp [exchangeDisclosureSupervision]

/-! ## 法源与模型登记 -/

@[legal_model] def moduleJudgments :=
  (
    disclosureQualityOk,
    simultaneousDomesticDisclosure,
    annualReportTimely,
    interimReportTimely,
    annualReportAudited,
    temporaryReportRequired,
    majorAssetTransaction,
    majorAssetEncumbrance,
    directorChangeDisclosureThreshold,
    controllerNotifyDuty,
    borrowingOrGuaranteeThreshold,
    waiverThreshold,
    majorLossThreshold,
    bondMajorEventReportRequired,
    confirmationSigned,
    boardAndSupervisorConfirm,
    unableToGuaranteeOrObjection,
    objectionDisclosed,
    directDisclosureApplicationAllowed,
    equalAccessDisclosure,
    advanceRecipientConfidential,
    voluntaryDisclosurePermitted,
    publicCommitmentDisclosed,
    commitmentBreachLiability,
    disclosureViolation,
    jointDisclosureLiability,
    disclosureLiabilityAttaches,
    disclosureChannelLawful,
    exchangeDisclosureSupervision)

@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art85
      methods := [.literal, .systematic]
      supporting :=
        [⟨art78p2, .relatedProvision, "第七十八条第二款：披露信息应当真实、准确、完整，不得虚假记载、误导性陈述或重大遗漏。"⟩,
         ⟨art82p3, .relatedProvision, "第八十二条第三款：董事、监事和高级管理人员应当保证信息真实、准确、完整。"⟩,
         ⟨art84p2, .relatedProvision, "第八十四条第二款：公开承诺应当披露。"⟩,
         ⟨art86, .relatedProvision, "第八十六条：披露应当在交易场所网站和规定媒体发布并置备查阅。"⟩]
      conclusion := "信息披露义务人未按规定披露信息，或者披露文件存在虚假记载、误导性陈述、重大遗漏，致使投资者遭受损失的，应当承担赔偿责任；控股股东、实际控制人、董监高、其他直接责任人员以及保荐人、承销证券公司及其直接责任人员与发行人承担连带责任，能证明自己没有过错的除外。"
      scopeNote := "只判定第 85 条责任成立与免责抗辩的形式结构，不判断过错、因果关系与赔偿数额。"
      assumptions := ["违规类型、损失因果及能否证明无过错作为外部事实输入。"]
      externalFacts := ["是否存在违规披露、投资者损失、责任主体能否证明自己没有过错。"] }
    moduleJudgments
end CnLaw.Semantics.SecuritiesDisclosure
