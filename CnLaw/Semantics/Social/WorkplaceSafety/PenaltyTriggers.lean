import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国安全生产法》第92、93、94、96、102至104、106、108、109、112条 · 罚款档次与处罚触发

2021年9月1日施行本（版本键2021-09-01），全法共119条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Social.S016）。

本专题只核十一条：第92条安全评价、认证、检测、检验
机构出具失实报告的停业整顿、赔偿触发与三万元以上
十万元以下罚款，租借资质、挂靠、出具虚假报告的没收、
违法所得十万元门槛分档罚款、直接责任人员罚款、连带
赔偿与刑事责任触发，以及吊销资质资格、五年禁入与
情节严重终身禁入触发；第93条不保证安全生产资金投入
的限期改正、逾期停产停业整顿触发，导致事故时主要
负责人撤职、个人经营投资人二万元以上二十万元以下
罚款与刑事责任触发；第94条主要负责人未履行安全生产
管理职责的限期改正、二万元以上五万元以下罚款与逾期
五万元以上十万元以下罚款、停产停业整顿触发；第96条
其他负责人和安全生产管理人员未履行职责的一万元以上
三万元以下罚款，导致事故时暂停或者吊销资格、上一年
年收入百分之二十以上百分之五十以下罚款与刑事责任
触发；第102条未采取措施消除事故隐患的消除触发、
五万元以下罚款，拒不执行时停产停业整顿、直接责任
人员五万元以上十万元以下罚款与刑事责任触发；第103条
发包、出租给不具备安全生产条件或者相应资质者的限期
改正、没收、违法所得十万元门槛分档罚款、直接责任
人员罚款与连带赔偿触发，未签专门协议、未明确职责
或者未统一协调管理的五万元以下与一万元以下罚款、
逾期停产停业整顿触发；第104条同一作业区域未签协议
或者未指定专职管理人员检查协调的五万元以下与一万元
以下罚款、逾期停产停业触发；第106条免除或者减轻
事故伤亡责任协议无效与主要负责人、个人经营投资人
二万元以上十万元以下罚款；第108条拒绝、阻碍监督
检查的改正触发，拒不改正时二万元以上二十万元以下
与一万元以上二万元以下罚款、刑事责任触发；第109条
高危行业、领域未投保安全生产责任保险的限期改正、
五万元以上十万元以下与逾期十万元以上二十万元以下
罚款；第112条被责令改正且受到罚款处罚拒不改正时
按原处罚数额按日连续处罚的裁量触发与总额。

既有登记第24、46、55、59、61、65、70条不重证。
第90、91条监管人员处分，第94条第2、3款撤职与任职
禁止，第95条事故等级年收入比例列举，第97至101、
105条列举行为罚则，第103条第3款施工单位罚则，
第107条从业人员处分，第110、111条事故报告罚则，
第113条关闭与任职禁止，第114条事故罚款等级列举，
第115、116条处罚决定与赔偿执行，第117条定义、
第118条授权、第119条施行日期均不在本专题内，
不另写本地日期比较；列举项未逐项建模的条文不以
复合事实冒充涵盖，故整条留待后续专题。

金额约定：违法所得、上一年年收入与原处罚数额均以
整数分计，罚款区间以整数分计、档次含本数；第96条
年收入比例罚款区间以有理数分计，避免整数除法舍入。
负金额为非法输入，只使依赖该金额的罚款区间无结果、
没收触发保留未定，不污染不依赖金额的责令类触发。
只规定上限的档次下限为零分，表示条文只规定上限。
违法所得十万元门槛含本数：达到十万元进入二倍以上
五倍以下倍数档，不足十万元（含没有违法所得）进入
十万元以上二十万元以下固定档。并列行为、并列主体
逐项独立入参；逾期、拒不执行、拒不改正等附加事实
未定时只影响依赖该事实的区间或者触发，强三值析取
中任一分支确立时结论即确立。第112条「可以」为裁量
处罚，触发表示裁量可处，总额为原处罚数额乘以自
责令改正次日起的连续处罚日数，日数由外部事实给出。
-/

namespace CnLaw.Semantics.Social.WorkplaceSafety.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 年收入比例罚款区间：下限与上限以有理数分计，含本数。 -/
@[legal_model] structure IncomeFineRange where
  floorCents : Rat
  ceilingCents : Rat
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间与三项触发结论。 -/
@[legal_model] structure TwoFineThreeTriggerResult where
  fine : Option FineRange
  personnelFine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间与两项触发结论。 -/
@[legal_model] structure TwoFineTwoTriggerResult where
  fine : Option FineRange
  personnelFine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间与一项触发结论。 -/
@[legal_model] structure TwoFineTriggerResult where
  fine : Option FineRange
  secondFine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 固定罚款、年收入比例罚款与两项触发结论。 -/
@[legal_model] structure MixedFineResult where
  fine : Option FineRange
  incomeFine : Option IncomeFineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 按日连续处罚总额（整数分）与裁量触发结论。 -/
@[legal_model] structure DailyPenaltyResult where
  totalCents : Option Int
  trigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "违法所得十万元门槛分档：达到十万元二至五倍，不足十万元十至二十万元，负所得无结果"]
def thresholdGainsFine (status : FactStatus) (gains : Int) :
    Option FineRange :=
  if gains < 0 then none
  else if 10000000 ≤ gains then gatedFine status (2 * gains) (5 * gains)
  else gatedFine status 10000000 20000000

@[legal_auxiliary "金额为正、为零、为负分别对应确立、否定、未定，供没收触发门控"]
def positiveStatus (amount : Int) : FactStatus :=
  if 0 < amount then .established
  else if amount = 0 then .negated
  else .undetermined

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "十万元门槛分档罚款有结果的充要条件，含负所得非法输入拦截与门槛含本数"]
theorem thresholdGainsFine_eq_some_iff {status : FactStatus}
    {gains : Int} {range : FineRange} :
    thresholdGainsFine status gains = some range ↔
      status = .established ∧
        ((10000000 ≤ gains ∧ range = ⟨2 * gains, 5 * gains⟩) ∨
          (0 ≤ gains ∧ gains < 10000000 ∧
            range = ⟨10000000, 20000000⟩)) := by
  by_cases hneg : gains < 0
  · simp only [thresholdGainsFine, ite_eq_left hneg, reduceCtorEq, false_iff]
    omega
  · by_cases hge : 10000000 ≤ gains
    · simp only [thresholdGainsFine, ite_eq_right hneg, ite_eq_left hge,
        gatedFine_eq_some_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inl ⟨hge, h2⟩⟩
      · rintro ⟨h1, ⟨-, h2⟩ | ⟨-, hlt, -⟩⟩
        · exact ⟨h1, h2⟩
        · omega
    · simp only [thresholdGainsFine, ite_eq_right hneg, ite_eq_right hge,
        gatedFine_eq_some_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inr ⟨by omega, by omega, h2⟩⟩
      · rintro ⟨h1, ⟨hge', -⟩ | ⟨-, -, h2⟩⟩
        · omega
        · exact ⟨h1, h2⟩

@[legal_auxiliary "金额为正状态确立的充要条件"]
theorem positiveStatus_established_iff (amount : Int) :
    positiveStatus amount = .established ↔ 0 < amount := by
  by_cases hpos : 0 < amount
  · simp [positiveStatus, hpos]
  · by_cases hzero : amount = 0
    · simp [positiveStatus, hzero]
    · simp [positiveStatus, hpos, hzero]

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article92Paragraph1 :
    LegalModel (FactStatus → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 92 "1"
        "承担安全评价、认证、检测、检验职责的机构出具失实报告的，责令停业整顿，并处三万元以上十万元以下的罚款；给他人造成损害的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "承担安全评价、认证、检测、检验职责的机构出具失实报告时，触发责令停业整顿，并处三万元以上十万元以下的罚款；给他人造成损害时触发依法承担赔偿责任。"
     scopeNote := "只核第92条第1款停业整顿、赔偿触发与罚款区间；损害事实未定不污染停业整顿触发与罚款区间。"
     externalFacts := ["承担安全评价、认证、检测、检验职责的机构是否出具失实报告",
       "是否给他人造成损害"] },
   fun conduct damage =>
     ⟨gatedFine conduct 3000000 10000000, conduct,
       conduct.and damage⟩⟩

@[legal_model] def article92Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int →
      FactStatus → FactStatus → TwoFineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 92 "2"
        "承担安全评价、认证、检测、检验职责的机构租借资质、挂靠、出具虚假报告的，没收违法所得；违法所得在十万元以上的，并处违法所得二倍以上五倍以下的罚款，没有违法所得或者违法所得不足十万元的，单处或者并处十万元以上二十万元以下的罚款；对其直接负责的主管人员和其他直接责任人员处五万元以上十万元以下的罚款；给他人造成损害的，与生产经营单位承担连带赔偿责任；构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "承担安全评价、认证、检测、检验职责的机构租借资质、挂靠或者出具虚假报告任一确立时，触发没收违法所得；违法所得在十万元以上的并处违法所得二倍以上五倍以下罚款，没有违法所得或者不足十万元的单处或者并处十万元以上二十万元以下罚款；直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；给他人造成损害时触发与生产经营单位承担连带赔偿责任，构成犯罪时触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第92条第2款没收、机构与直接责任人员罚款区间、连带赔偿与刑事责任触发；三种行为逐项独立入参，违法所得以整数分计、负值为非法输入，十万元门槛含本数。"
     externalFacts := ["承担安全评价、认证、检测、检验职责的机构是否租借资质",
       "承担安全评价、认证、检测、检验职责的机构是否挂靠",
       "承担安全评价、认证、检测、检验职责的机构是否出具虚假报告",
       "违法所得（整数分）",
       "是否给他人造成损害",
       "是否构成犯罪"] },
   fun lendQualification affiliation falseReport gains damage criminal =>
     let conduct := (lendQualification.or affiliation).or falseReport
     ⟨thresholdGainsFine conduct gains,
       gatedFine conduct 5000000 10000000,
       conduct.and (positiveStatus gains),
       conduct.and damage,
       conduct.and criminal⟩⟩

@[legal_model] def article92Paragraph3 :
    LegalModel (FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 92 "3"
        "对有前款违法行为的机构及其直接责任人员，吊销其相应资质和资格，五年内不得从事安全评价、认证、检测、检验等工作；情节严重的，实行终身行业和职业禁入。"
     methods := [.literal]
     conclusion := "机构及其直接责任人员有第92条第2款违法行为时，触发吊销相应资质和资格、五年内不得从事安全评价、认证、检测、检验等工作；情节严重时另触发终身行业和职业禁入。"
     scopeNote := "只核第92条第3款吊销与禁入触发；五年期间的起算与届满不在本结论内，情节严重事实未定不污染吊销触发。"
     externalFacts := ["机构及其直接责任人员是否有第92条第2款违法行为",
       "是否情节严重"] },
   fun priorConduct serious => ⟨priorConduct, priorConduct.and serious⟩⟩

@[legal_model] def article93Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 93 "1"
        "生产经营单位的决策机构、主要负责人或者个人经营的投资人不依照本法规定保证安全生产所必需的资金投入，致使生产经营单位不具备安全生产条件的，责令限期改正，提供必需的资金；逾期未改正的，责令生产经营单位停产停业整顿。"
     methods := [.literal]
     conclusion := "生产经营单位的决策机构、主要负责人或者个人经营的投资人任一不依照本法规定保证安全生产所必需的资金投入、致使生产经营单位不具备安全生产条件时，触发责令限期改正、提供必需的资金；逾期未改正时另触发责令生产经营单位停产停业整顿。"
     scopeNote := "只核第93条第1款限期改正与逾期停产停业整顿触发；三类主体逐项独立入参，逾期事实未定不污染限期改正触发。"
     externalFacts := ["生产经营单位的决策机构是否不依照本法规定保证安全生产所必需的资金投入致使生产经营单位不具备安全生产条件",
       "生产经营单位的主要负责人是否不依照本法规定保证安全生产所必需的资金投入致使生产经营单位不具备安全生产条件",
       "个人经营的投资人是否不依照本法规定保证安全生产所必需的资金投入致使生产经营单位不具备安全生产条件",
       "是否逾期未改正"] },
   fun decisionBody principal investor overdue =>
     let conduct := (decisionBody.or principal).or investor
     ⟨conduct, conduct.and overdue⟩⟩

@[legal_model] def article93Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 93 "2"
        "有前款违法行为，导致发生生产安全事故的，对生产经营单位的主要负责人给予撤职处分，对个人经营的投资人处二万元以上二十万元以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "有第93条第1款违法行为且导致发生生产安全事故时，对生产经营单位的主要负责人触发撤职处分，对个人经营的投资人处二万元以上二十万元以下的罚款；构成犯罪时触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第93条第2款撤职触发、个人经营投资人罚款区间与刑事责任触发；主要负责人与个人经营投资人主体事实逐项独立入参，不以同一主体同时触发两项结论为前提。"
     externalFacts := ["是否有第93条第1款违法行为",
       "是否导致发生生产安全事故",
       "责任主体是否为生产经营单位的主要负责人",
       "责任主体是否为个人经营的投资人",
       "是否构成犯罪"] },
   fun priorConduct accident principal investor criminal =>
     let gate := priorConduct.and accident
     ⟨gatedFine (gate.and investor) 2000000 20000000,
       gate.and principal,
       gate.and criminal⟩⟩

@[legal_model] def article94Paragraph1 :
    LegalModel (FactStatus → FactStatus → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 94 "1"
        "生产经营单位的主要负责人未履行本法规定的安全生产管理职责的，责令限期改正，处二万元以上五万元以下的罚款；逾期未改正的，处五万元以上十万元以下的罚款，责令生产经营单位停产停业整顿。"
     methods := [.literal]
     conclusion := "生产经营单位的主要负责人未履行本法规定的安全生产管理职责时，触发责令限期改正并处二万元以上五万元以下的罚款；逾期未改正时另处五万元以上十万元以下的罚款并触发责令生产经营单位停产停业整顿。"
     scopeNote := "只核第94条第1款两档罚款区间与停产停业整顿触发；逾期事实未定不污染首档罚款区间，第2、3款撤职与任职禁止不在本结论内。"
     externalFacts := ["生产经营单位的主要负责人是否未履行本法规定的安全生产管理职责",
       "是否逾期未改正"] },
   fun conduct overdue =>
     ⟨gatedFine conduct 2000000 5000000,
       gatedFine (conduct.and overdue) 5000000 10000000,
       conduct.and overdue⟩⟩

@[legal_model] def article96 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus →
      MixedFineResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 96 "1"
        "生产经营单位的其他负责人和安全生产管理人员未履行本法规定的安全生产管理职责的，责令限期改正，处一万元以上三万元以下的罚款；导致发生生产安全事故的，暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "生产经营单位的其他负责人和安全生产管理人员未履行本法规定的安全生产管理职责时，处一万元以上三万元以下的罚款；导致发生生产安全事故时，触发暂停或者吊销其与安全生产有关的资格，并处上一年年收入百分之二十以上百分之五十以下的罚款；构成犯罪时触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第96条固定罚款区间、年收入比例罚款区间、资格与刑事责任触发；上一年年收入以整数分计、负值为非法输入，比例区间以有理数分计不作整数舍入，事故事实未定不污染固定罚款区间。"
     externalFacts := ["生产经营单位的其他负责人和安全生产管理人员是否未履行本法规定的安全生产管理职责",
       "是否导致发生生产安全事故",
       "上一年年收入（整数分）",
       "是否构成犯罪"] },
   fun conduct accident income criminal =>
     ⟨gatedFine conduct 1000000 3000000,
       if income < 0 then none
       else match conduct.and accident with
         | .established =>
             some ⟨(income : Rat) * 20 / 100, (income : Rat) * 50 / 100⟩
         | _ => none,
       conduct.and accident,
       conduct.and criminal⟩⟩

@[legal_model] def article102 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 102 "1"
        "生产经营单位未采取措施消除事故隐患的，责令立即消除或者限期消除，处五万元以下的罚款；生产经营单位拒不执行的，责令停产停业整顿，对其直接负责的主管人员和其他直接责任人员处五万元以上十万元以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "生产经营单位未采取措施消除事故隐患时，触发责令立即消除或者限期消除并处五万元以下的罚款；拒不执行时另触发责令停产停业整顿并对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下的罚款；构成犯罪时触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第102条消除与停产停业整顿触发、单位与直接责任人员罚款区间及刑事责任触发；拒不执行事实未定不污染消除触发与单位罚款区间，只规定上限档下限为零分。"
     externalFacts := ["生产经营单位是否未采取措施消除事故隐患",
       "生产经营单位是否拒不执行",
       "是否构成犯罪"] },
   fun conduct refusal criminal =>
     ⟨gatedFine conduct 0 5000000,
       gatedFine (conduct.and refusal) 5000000 10000000,
       conduct.and refusal,
       conduct.and criminal⟩⟩

@[legal_model] def article103Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus →
      TwoFineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 103 "1"
        "生产经营单位将生产经营项目、场所、设备发包或者出租给不具备安全生产条件或者相应资质的单位或者个人的，责令限期改正，没收违法所得；违法所得十万元以上的，并处违法所得二倍以上五倍以下的罚款；没有违法所得或者违法所得不足十万元的，单处或者并处十万元以上二十万元以下的罚款；对其直接负责的主管人员和其他直接责任人员处一万元以上二万元以下的罚款；导致发生生产安全事故给他人造成损害的，与承包方、承租方承担连带赔偿责任。"
     methods := [.literal]
     conclusion := "生产经营单位将生产经营项目、场所、设备发包或者出租给不具备安全生产条件或者相应资质的单位或者个人任一确立时，触发责令限期改正、没收违法所得；违法所得十万元以上的并处违法所得二倍以上五倍以下罚款，没有违法所得或者不足十万元的单处或者并处十万元以上二十万元以下罚款；直接负责的主管人员和其他直接责任人员处一万元以上二万元以下罚款；导致发生生产安全事故给他人造成损害时触发与承包方、承租方承担连带赔偿责任。"
     scopeNote := "只核第103条第1款限期改正、没收、单位与直接责任人员罚款区间及连带赔偿触发；发包与出租逐项独立入参，违法所得以整数分计、负值为非法输入，十万元门槛含本数。"
     externalFacts := ["生产经营单位是否将生产经营项目、场所、设备发包给不具备安全生产条件或者相应资质的单位或者个人",
       "生产经营单位是否将生产经营项目、场所、设备出租给不具备安全生产条件或者相应资质的单位或者个人",
       "违法所得（整数分）",
       "是否导致发生生产安全事故给他人造成损害"] },
   fun contractOut lease gains accidentDamage =>
     let conduct := contractOut.or lease
     ⟨thresholdGainsFine conduct gains,
       gatedFine conduct 1000000 2000000,
       conduct,
       conduct.and (positiveStatus gains),
       conduct.and accidentDamage⟩⟩

@[legal_model] def article103Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 103 "2"
        "生产经营单位未与承包单位、承租单位签订专门的安全生产管理协议或者未在承包合同、租赁合同中明确各自的安全生产管理职责，或者未对承包单位、承租单位的安全生产统一协调、管理的，责令限期改正，处五万元以下的罚款，对其直接负责的主管人员和其他直接责任人员处一万元以下的罚款；逾期未改正的，责令停产停业整顿。"
     methods := [.literal]
     conclusion := "生产经营单位未与承包单位、承租单位签订专门的安全生产管理协议、未在承包合同或者租赁合同中明确各自的安全生产管理职责、或者未对承包单位和承租单位的安全生产统一协调管理任一确立时，触发责令限期改正，处五万元以下罚款并对直接负责的主管人员和其他直接责任人员处一万元以下罚款；逾期未改正时另触发责令停产停业整顿。"
     scopeNote := "只核第103条第2款限期改正与停产停业整顿触发、单位与直接责任人员罚款区间；三项未履行事实逐项独立入参，只规定上限档下限为零分，逾期事实未定不污染罚款区间。"
     externalFacts := ["生产经营单位是否未与承包单位、承租单位签订专门的安全生产管理协议",
       "生产经营单位是否未在承包合同、租赁合同中明确各自的安全生产管理职责",
       "生产经营单位是否未对承包单位、承租单位的安全生产统一协调、管理",
       "是否逾期未改正"] },
   fun noAgreement noDuties noCoordination overdue =>
     let conduct := (noAgreement.or noDuties).or noCoordination
     ⟨gatedFine conduct 0 5000000,
       gatedFine conduct 0 1000000,
       conduct,
       conduct.and overdue⟩⟩

@[legal_model] def article104 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 104 "1"
        "两个以上生产经营单位在同一作业区域内进行可能危及对方安全生产的生产经营活动，未签订安全生产管理协议或者未指定专职安全生产管理人员进行安全检查与协调的，责令限期改正，处五万元以下的罚款，对其直接负责的主管人员和其他直接责任人员处一万元以下的罚款；逾期未改正的，责令停产停业。"
     methods := [.literal]
     conclusion := "两个以上生产经营单位在同一作业区域内进行可能危及对方安全生产的生产经营活动，且未签订安全生产管理协议或者未指定专职安全生产管理人员进行安全检查与协调任一确立时，触发责令限期改正，处五万元以下罚款并对直接负责的主管人员和其他直接责任人员处一万元以下罚款；逾期未改正时另触发责令停产停业。"
     scopeNote := "只核第104条限期改正与停产停业触发、单位与直接责任人员罚款区间；同一作业区域事实与两项未履行事实分别入参，只规定上限档下限为零分。"
     externalFacts := ["两个以上生产经营单位是否在同一作业区域内进行可能危及对方安全生产的生产经营活动",
       "是否未签订安全生产管理协议",
       "是否未指定专职安全生产管理人员进行安全检查与协调",
       "是否逾期未改正"] },
   fun sameArea noAgreement noManager overdue =>
     let conduct := sameArea.and (noAgreement.or noManager)
     ⟨gatedFine conduct 0 5000000,
       gatedFine conduct 0 1000000,
       conduct,
       conduct.and overdue⟩⟩

@[legal_model] def article106Invalid :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 106 "1"
        "生产经营单位与从业人员订立协议，免除或者减轻其对从业人员因生产安全事故伤亡依法应承担的责任的，该协议无效；"
     methods := [.literal]
     conclusion := "生产经营单位与从业人员订立的协议免除或者减轻其对从业人员因生产安全事故伤亡依法应承担的责任任一确立时，该协议无效。"
     scopeNote := "只核第106条前半句协议无效结论；免除与减轻逐项独立入参，罚款见 article106Fine。"
     externalFacts := ["生产经营单位与从业人员订立的协议是否免除其对从业人员因生产安全事故伤亡依法应承担的责任",
       "生产经营单位与从业人员订立的协议是否减轻其对从业人员因生产安全事故伤亡依法应承担的责任"] },
   fun exempt reduce => exempt.or reduce⟩

@[legal_model] def article106Fine :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 106 "1"
        "对生产经营单位的主要负责人、个人经营的投资人处二万元以上十万元以下的罚款。"
     methods := [.literal]
     conclusion := "生产经营单位与从业人员订立的协议免除或者减轻其对从业人员因生产安全事故伤亡依法应承担的责任任一确立时，对生产经营单位的主要负责人、个人经营的投资人处二万元以上十万元以下的罚款。"
     scopeNote := "只核第106条后半句罚款区间与触发；触发事实为第106条前半句的免除或者减轻责任协议，协议无效结论见 article106Invalid。"
     externalFacts := ["生产经营单位与从业人员订立的协议是否免除其对从业人员因生产安全事故伤亡依法应承担的责任",
       "生产经营单位与从业人员订立的协议是否减轻其对从业人员因生产安全事故伤亡依法应承担的责任"] },
   fun exempt reduce =>
     let conduct := exempt.or reduce
     ⟨gatedFine conduct 2000000 10000000, conduct⟩⟩

@[legal_model] def article108 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      TwoFineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 108 "1"
        "违反本法规定，生产经营单位拒绝、阻碍负有安全生产监督管理职责的部门依法实施监督检查的，责令改正；拒不改正的，处二万元以上二十万元以下的罚款；对其直接负责的主管人员和其他直接责任人员处一万元以上二万元以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "生产经营单位拒绝或者阻碍负有安全生产监督管理职责的部门依法实施监督检查任一确立时，触发责令改正；拒不改正时处二万元以上二十万元以下罚款并对直接负责的主管人员和其他直接责任人员处一万元以上二万元以下罚款；构成犯罪时触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第108条改正与刑事责任触发、单位与直接责任人员罚款区间；拒绝与阻碍逐项独立入参，拒不改正事实未定不污染改正触发。"
     externalFacts := ["生产经营单位是否拒绝负有安全生产监督管理职责的部门依法实施监督检查",
       "生产经营单位是否阻碍负有安全生产监督管理职责的部门依法实施监督检查",
       "是否拒不改正",
       "是否构成犯罪"] },
   fun refuse obstruct refusalToCorrect criminal =>
     let conduct := refuse.or obstruct
     ⟨gatedFine (conduct.and refusalToCorrect) 2000000 20000000,
       gatedFine (conduct.and refusalToCorrect) 1000000 2000000,
       conduct,
       conduct.and criminal⟩⟩

@[legal_model] def article109 :
    LegalModel (FactStatus → FactStatus → FactStatus →
      TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 109 "1"
        "高危行业、领域的生产经营单位未按照国家规定投保安全生产责任保险的，责令限期改正，处五万元以上十万元以下的罚款；逾期未改正的，处十万元以上二十万元以下的罚款。"
     methods := [.literal]
     conclusion := "高危行业、领域的生产经营单位未按照国家规定投保安全生产责任保险时，触发责令限期改正并处五万元以上十万元以下的罚款；逾期未改正时另处十万元以上二十万元以下的罚款。"
     scopeNote := "只核第109条限期改正触发与两档罚款区间；高危行业、领域主体类别为明示入参，逾期事实未定不污染首档罚款区间。"
     externalFacts := ["生产经营单位是否属于高危行业、领域",
       "是否未按照国家规定投保安全生产责任保险",
       "是否逾期未改正"] },
   fun highRisk uninsured overdue =>
     let conduct := highRisk.and uninsured
     ⟨gatedFine conduct 5000000 10000000,
       gatedFine (conduct.and overdue) 10000000 20000000,
       conduct⟩⟩

@[legal_model] def article112 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → Nat →
      DailyPenaltyResult) :=
  ⟨{ source := .inEdition ⟨"cn_06_016", "2021-09-01"⟩ 112 "1"
        "生产经营单位违反本法规定，被责令改正且受到罚款处罚，拒不改正的，负有安全生产监督管理职责的部门可以自作出责令改正之日的次日起，按照原处罚数额按日连续处罚。"
     methods := [.literal]
     conclusion := "生产经营单位违反本法规定、被责令改正且受到罚款处罚并拒不改正时，负有安全生产监督管理职责的部门可以自作出责令改正之日的次日起按照原处罚数额按日连续处罚，总额为原处罚数额乘以连续处罚日数。"
     scopeNote := "只核第112条裁量按日连续处罚触发与总额；原处罚数额以整数分计、负值为非法输入，连续处罚日数自责令改正次日起算由外部事实给出，区间表示裁量可处范围。"
     externalFacts := ["生产经营单位是否违反本法规定被责令改正",
       "生产经营单位是否受到罚款处罚",
       "生产经营单位是否拒不改正",
       "原处罚数额（整数分）",
       "自作出责令改正之日的次日起连续处罚日数"] },
   fun orderedCorrection fined refusal originalFine days =>
     let gate := (orderedCorrection.and fined).and refusal
     ⟨if originalFine < 0 then none
       else match gate with
         | .established => some (originalFine * (days : Int))
         | _ => none,
       gate⟩⟩

theorem article92Paragraph1_established :
    (article92Paragraph1.expected .established
        .established).fine = some ⟨3000000, 10000000⟩ ∧
      (article92Paragraph1.expected .established
        .established).secondTrigger = .established := by
  decide
theorem article92Paragraph1_gates :
    (article92Paragraph1.expected .established
        .undetermined).fine = some ⟨3000000, 10000000⟩ ∧
      (article92Paragraph1.expected .established
        .undetermined).secondTrigger = .undetermined ∧
      (article92Paragraph1.expected .negated
        .established).fine = none ∧
      (article92Paragraph1.expected .undetermined
        .established).firstTrigger = .undetermined := by
  decide
theorem article92Paragraph1_characterization (conduct damage :
    FactStatus) (range : FineRange) :
    (article92Paragraph1.expected conduct damage).fine = some range ∧
      (article92Paragraph1.expected conduct damage).secondTrigger =
        .established ↔
      conduct = .established ∧ damage = .established ∧
        range = ⟨3000000, 10000000⟩ := by
  change (gatedFine conduct 3000000 10000000 = some range ∧
      conduct.and damage = .established) ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    and_assoc, and_left_comm, and_comm]

theorem article92Paragraph2_established :
    (article92Paragraph2.expected .established .negated .negated
        10000000 .established .negated).fine =
        some ⟨20000000, 50000000⟩ ∧
      (article92Paragraph2.expected .negated .negated .established
        9999999 .negated .established).fine =
        some ⟨10000000, 20000000⟩ ∧
      (article92Paragraph2.expected .negated .established .negated
        0 .negated .negated).fine = some ⟨10000000, 20000000⟩ ∧
      (article92Paragraph2.expected .established .negated .negated
        10000000 .established .negated).personnelFine =
        some ⟨5000000, 10000000⟩ := by
  decide
theorem article92Paragraph2_gates :
    (article92Paragraph2.expected .established .negated .negated
        (-1) .negated .negated).fine = none ∧
      (article92Paragraph2.expected .established .negated .negated
        (-1) .negated .negated).firstTrigger = .undetermined ∧
      (article92Paragraph2.expected .established .negated .negated
        (-1) .negated .negated).personnelFine =
        some ⟨5000000, 10000000⟩ ∧
      (article92Paragraph2.expected .undetermined .negated .negated
        10000000 .negated .negated).fine = none ∧
      (article92Paragraph2.expected .established .undetermined .negated
        10000000 .undetermined .undetermined).fine =
        some ⟨20000000, 50000000⟩ ∧
      (article92Paragraph2.expected .established .negated .negated
        0 .negated .negated).firstTrigger = .negated := by
  decide
theorem article92Paragraph2_fine_characterization (lendQualification
    affiliation falseReport : FactStatus) (gains : Int)
    (damage criminal : FactStatus) (range : FineRange) :
    (article92Paragraph2.expected lendQualification affiliation
        falseReport gains damage criminal).fine = some range ↔
      (lendQualification = .established ∨
        affiliation = .established ∨
        falseReport = .established) ∧
        ((10000000 ≤ gains ∧ range = ⟨2 * gains, 5 * gains⟩) ∨
          (0 ≤ gains ∧ gains < 10000000 ∧
            range = ⟨10000000, 20000000⟩)) := by
  change thresholdGainsFine
      ((lendQualification.or affiliation).or falseReport) gains =
        some range ↔ _
  rw [thresholdGainsFine_eq_some_iff]
  simp [factStatus_or_established_iff, or_assoc]
theorem article92Paragraph2_threshold_jump :
    (article92Paragraph2.expected .established .negated .negated
        9999999 .negated .negated).fine =
        some ⟨10000000, 20000000⟩ ∧
      (article92Paragraph2.expected .established .negated .negated
        10000000 .negated .negated).fine =
        some ⟨20000000, 50000000⟩ := by
  decide

theorem article92Paragraph3_established :
    (article92Paragraph3.expected .established
        .established).firstTrigger = .established ∧
      (article92Paragraph3.expected .established
        .established).secondTrigger = .established := by
  decide
theorem article92Paragraph3_gates :
    (article92Paragraph3.expected .established
        .undetermined).firstTrigger = .established ∧
      (article92Paragraph3.expected .established
        .undetermined).secondTrigger = .undetermined ∧
      (article92Paragraph3.expected .negated
        .established).secondTrigger = .negated := by
  decide
theorem article92Paragraph3_triggers_iff (priorConduct serious :
    FactStatus) :
    (article92Paragraph3.expected priorConduct serious).firstTrigger =
        .established ∧
      (article92Paragraph3.expected priorConduct serious).secondTrigger =
        .established ↔
      priorConduct = .established ∧ serious = .established := by
  change (priorConduct = .established ∧
      priorConduct.and serious = .established) ↔ _
  simp [factStatus_and_established_iff]

theorem article93Paragraph1_established :
    (article93Paragraph1.expected .established .negated .negated
        .established).secondTrigger = .established ∧
      (article93Paragraph1.expected .negated .negated .established
        .negated).firstTrigger = .established := by
  decide
theorem article93Paragraph1_gates :
    (article93Paragraph1.expected .established .negated .negated
        .undetermined).firstTrigger = .established ∧
      (article93Paragraph1.expected .established .negated .negated
        .undetermined).secondTrigger = .undetermined ∧
      (article93Paragraph1.expected .negated .negated .negated
        .established).secondTrigger = .negated ∧
      (article93Paragraph1.expected .undetermined .negated .negated
        .negated).firstTrigger = .undetermined ∧
      (article93Paragraph1.expected .established .undetermined .negated
        .negated).firstTrigger = .established := by
  decide
theorem article93Paragraph1_triggers_iff (decisionBody principal
    investor overdue : FactStatus) :
    (article93Paragraph1.expected decisionBody principal investor
        overdue).firstTrigger = .established ∧
      (article93Paragraph1.expected decisionBody principal investor
        overdue).secondTrigger = .established ↔
      (decisionBody = .established ∨ principal = .established ∨
        investor = .established) ∧ overdue = .established := by
  change (((decisionBody.or principal).or investor) = .established ∧
      ((decisionBody.or principal).or investor).and overdue =
        .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    or_assoc]

theorem article93Paragraph2_established :
    (article93Paragraph2.expected .established .established
        .established .negated .negated).firstTrigger =
        .established ∧
      (article93Paragraph2.expected .established .established
        .negated .established .established).fine =
        some ⟨2000000, 20000000⟩ ∧
      (article93Paragraph2.expected .established .established
        .negated .established .established).secondTrigger =
        .established := by
  decide
theorem article93Paragraph2_gates :
    (article93Paragraph2.expected .established .undetermined
        .established .established .negated).fine = none ∧
      (article93Paragraph2.expected .established .established
        .undetermined .negated .negated).firstTrigger =
        .undetermined ∧
      (article93Paragraph2.expected .negated .established
        .established .established .established).secondTrigger =
        .negated ∧
      (article93Paragraph2.expected .established .established
        .established .undetermined .negated).fine = none := by
  decide
theorem article93Paragraph2_characterization (priorConduct accident
    principal investor criminal : FactStatus) (range : FineRange) :
    (article93Paragraph2.expected priorConduct accident principal
        investor criminal).fine = some range ∧
      (article93Paragraph2.expected priorConduct accident principal
        investor criminal).firstTrigger = .established ↔
      priorConduct = .established ∧ accident = .established ∧
        investor = .established ∧ principal = .established ∧
        range = ⟨2000000, 20000000⟩ := by
  change (gatedFine ((priorConduct.and accident).and investor)
        2000000 20000000 = some range ∧
      (priorConduct.and accident).and principal = .established) ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    and_assoc, and_left_comm, and_comm]

theorem article94Paragraph1_established :
    (article94Paragraph1.expected .established
        .established).fine = some ⟨2000000, 5000000⟩ ∧
      (article94Paragraph1.expected .established
        .established).secondFine = some ⟨5000000, 10000000⟩ ∧
      (article94Paragraph1.expected .established
        .established).trigger = .established := by
  decide
theorem article94Paragraph1_gates :
    (article94Paragraph1.expected .established
        .undetermined).fine = some ⟨2000000, 5000000⟩ ∧
      (article94Paragraph1.expected .established
        .undetermined).secondFine = none ∧
      (article94Paragraph1.expected .established
        .undetermined).trigger = .undetermined ∧
      (article94Paragraph1.expected .negated
        .established).secondFine = none ∧
      (article94Paragraph1.expected .undetermined
        .negated).fine = none := by
  decide
theorem article94Paragraph1_characterization (conduct overdue :
    FactStatus) (range : FineRange) :
    (article94Paragraph1.expected conduct overdue).secondFine =
        some range ↔
      conduct = .established ∧ overdue = .established ∧
        range = ⟨5000000, 10000000⟩ := by
  change gatedFine (conduct.and overdue) 5000000 10000000 =
      some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    and_assoc]

theorem article96_established :
    (article96.expected .established .established 10000000
        .negated).fine = some ⟨1000000, 3000000⟩ ∧
      (article96.expected .established .established 10000000
        .negated).incomeFine =
        some ⟨((10000000 : Int) : Rat) * 20 / 100,
          ((10000000 : Int) : Rat) * 50 / 100⟩ ∧
      (article96.expected .established .established 10000000
        .established).secondTrigger = .established := by
  exact ⟨rfl, rfl, rfl⟩
theorem article96_gates :
    (article96.expected .established .undetermined 10000000
        .negated).fine = some ⟨1000000, 3000000⟩ ∧
      (article96.expected .established .undetermined 10000000
        .negated).incomeFine = none ∧
      (article96.expected .established .established (-1)
        .negated).incomeFine = none ∧
      (article96.expected .established .established (-1)
        .negated).fine = some ⟨1000000, 3000000⟩ ∧
      (article96.expected .negated .established 10000000
        .established).secondTrigger = .negated ∧
      (article96.expected .established .established 0
        .negated).incomeFine =
        some ⟨((0 : Int) : Rat) * 20 / 100, ((0 : Int) : Rat) * 50 / 100⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem article96_income_fine_characterization (conduct accident :
    FactStatus) (income : Int) (criminal : FactStatus)
    (range : IncomeFineRange) :
    (article96.expected conduct accident income criminal).incomeFine =
        some range ↔
      conduct = .established ∧ accident = .established ∧
        0 ≤ income ∧
        range = ⟨(income : Rat) * 20 / 100,
          (income : Rat) * 50 / 100⟩ := by
  by_cases hneg : income < 0
  · simp only [article96]
    simp [hneg]
    omega
  · cases conduct <;> cases accident <;>
      simp [article96, hneg, FactStatus.and,
        eq_comm]
    omega

theorem article102_established :
    (article102.expected .established .established
        .negated).fine = some ⟨0, 5000000⟩ ∧
      (article102.expected .established .established
        .negated).personnelFine = some ⟨5000000, 10000000⟩ ∧
      (article102.expected .established .established
        .established).secondTrigger = .established := by
  decide
theorem article102_gates :
    (article102.expected .established .undetermined
        .negated).fine = some ⟨0, 5000000⟩ ∧
      (article102.expected .established .undetermined
        .negated).personnelFine = none ∧
      (article102.expected .established .undetermined
        .negated).firstTrigger = .undetermined ∧
      (article102.expected .negated .established
        .established).personnelFine = none ∧
      (article102.expected .undetermined .negated
        .negated).fine = none := by
  decide
theorem article102_characterization (conduct refusal criminal :
    FactStatus) (range : FineRange) :
    (article102.expected conduct refusal criminal).personnelFine =
        some range ∧
      (article102.expected conduct refusal criminal).firstTrigger =
        .established ↔
      conduct = .established ∧ refusal = .established ∧
        range = ⟨5000000, 10000000⟩ := by
  change (gatedFine (conduct.and refusal) 5000000 10000000 =
        some range ∧
      conduct.and refusal = .established) ↔ _
  simp only [gatedFine_eq_some_iff, factStatus_and_established_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h1, h2⟩

theorem article103Paragraph1_established :
    (article103Paragraph1.expected .established .negated 10000000
        .established).fine = some ⟨20000000, 50000000⟩ ∧
      (article103Paragraph1.expected .negated .established 9999999
        .negated).fine = some ⟨10000000, 20000000⟩ ∧
      (article103Paragraph1.expected .established .negated 10000000
        .established).thirdTrigger = .established ∧
      (article103Paragraph1.expected .established .negated 10000000
        .established).personnelFine = some ⟨1000000, 2000000⟩ := by
  decide
theorem article103Paragraph1_gates :
    (article103Paragraph1.expected .established .negated (-1)
        .negated).fine = none ∧
      (article103Paragraph1.expected .established .negated (-1)
        .negated).firstTrigger = .established ∧
      (article103Paragraph1.expected .established .negated (-1)
        .negated).secondTrigger = .undetermined ∧
      (article103Paragraph1.expected .undetermined .negated 10000000
        .negated).fine = none ∧
      (article103Paragraph1.expected .established .undetermined
        10000000 .undetermined).fine =
        some ⟨20000000, 50000000⟩ ∧
      (article103Paragraph1.expected .established .negated 0
        .negated).secondTrigger = .negated := by
  decide
theorem article103Paragraph1_fine_characterization (contractOut lease :
    FactStatus) (gains : Int) (accidentDamage : FactStatus)
    (range : FineRange) :
    (article103Paragraph1.expected contractOut lease gains
        accidentDamage).fine = some range ↔
      (contractOut = .established ∨ lease = .established) ∧
        ((10000000 ≤ gains ∧ range = ⟨2 * gains, 5 * gains⟩) ∨
          (0 ≤ gains ∧ gains < 10000000 ∧
            range = ⟨10000000, 20000000⟩)) := by
  change thresholdGainsFine (contractOut.or lease) gains =
      some range ↔ _
  rw [thresholdGainsFine_eq_some_iff]
  simp [factStatus_or_established_iff]

theorem article103Paragraph2_established :
    (article103Paragraph2.expected .established .negated .negated
        .established).fine = some ⟨0, 5000000⟩ ∧
      (article103Paragraph2.expected .negated .negated .established
        .negated).personnelFine = some ⟨0, 1000000⟩ ∧
      (article103Paragraph2.expected .established .negated .negated
        .established).secondTrigger = .established := by
  decide
theorem article103Paragraph2_gates :
    (article103Paragraph2.expected .established .negated .negated
        .undetermined).fine = some ⟨0, 5000000⟩ ∧
      (article103Paragraph2.expected .established .negated .negated
        .undetermined).secondTrigger = .undetermined ∧
      (article103Paragraph2.expected .negated .negated .negated
        .established).fine = none ∧
      (article103Paragraph2.expected .undetermined .negated .negated
        .negated).firstTrigger = .undetermined ∧
      (article103Paragraph2.expected .established .undetermined .negated
        .negated).firstTrigger = .established := by
  decide
theorem article103Paragraph2_triggers_iff (noAgreement noDuties
    noCoordination overdue : FactStatus) :
    (article103Paragraph2.expected noAgreement noDuties noCoordination
        overdue).firstTrigger = .established ∧
      (article103Paragraph2.expected noAgreement noDuties noCoordination
        overdue).secondTrigger = .established ↔
      (noAgreement = .established ∨ noDuties = .established ∨
        noCoordination = .established) ∧ overdue = .established := by
  change (((noAgreement.or noDuties).or noCoordination) =
        .established ∧
      ((noAgreement.or noDuties).or noCoordination).and overdue =
        .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    or_assoc]

theorem article104_established :
    (article104.expected .established .established .negated
        .established).fine = some ⟨0, 5000000⟩ ∧
      (article104.expected .established .negated .established
        .negated).personnelFine = some ⟨0, 1000000⟩ ∧
      (article104.expected .established .established .negated
        .established).secondTrigger = .established := by
  decide
theorem article104_gates :
    (article104.expected .negated .established .established
        .established).fine = none ∧
      (article104.expected .established .negated .negated
        .established).fine = none ∧
      (article104.expected .undetermined .established .negated
        .negated).firstTrigger = .undetermined ∧
      (article104.expected .established .established .undetermined
        .undetermined).fine = some ⟨0, 5000000⟩ ∧
      (article104.expected .established .established .negated
        .undetermined).secondTrigger = .undetermined := by
  decide
theorem article104_triggers_iff (sameArea noAgreement noManager
    overdue : FactStatus) :
    (article104.expected sameArea noAgreement noManager
        overdue).firstTrigger = .established ∧
      (article104.expected sameArea noAgreement noManager
        overdue).secondTrigger = .established ↔
      sameArea = .established ∧
        (noAgreement = .established ∨ noManager = .established) ∧
        overdue = .established := by
  change ((sameArea.and (noAgreement.or noManager)) = .established ∧
      (sameArea.and (noAgreement.or noManager)).and overdue =
        .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    and_left_comm, and_comm]

theorem article106_established :
    article106Invalid.expected .established .negated =
        .established ∧
      article106Invalid.expected .negated .established =
        .established ∧
      (article106Fine.expected .established .negated).fine =
        some ⟨2000000, 10000000⟩ := by
  decide
theorem article106_gates :
    article106Invalid.expected .negated .negated = .negated ∧
      article106Invalid.expected .undetermined .negated =
        .undetermined ∧
      article106Invalid.expected .established .undetermined =
        .established ∧
      (article106Fine.expected .undetermined .negated).fine = none ∧
      (article106Fine.expected .negated .established).trigger =
        .established := by
  decide
theorem article106_characterization (exempt reduce : FactStatus)
    (range : FineRange) :
    article106Invalid.expected exempt reduce = .established ∧
      (article106Fine.expected exempt reduce).fine = some range ↔
      (exempt = .established ∨ reduce = .established) ∧
        range = ⟨2000000, 10000000⟩ := by
  change ((exempt.or reduce) = .established ∧
      gatedFine (exempt.or reduce) 2000000 10000000 = some range) ↔ _
  simp [gatedFine_eq_some_iff, factStatus_or_established_iff]

theorem article108_established :
    (article108.expected .established .negated .established
        .negated).fine = some ⟨2000000, 20000000⟩ ∧
      (article108.expected .negated .established .established
        .established).personnelFine = some ⟨1000000, 2000000⟩ ∧
      (article108.expected .negated .established .established
        .established).secondTrigger = .established := by
  decide
theorem article108_gates :
    (article108.expected .established .negated .undetermined
        .negated).firstTrigger = .established ∧
      (article108.expected .established .negated .undetermined
        .negated).fine = none ∧
      (article108.expected .negated .negated .established
        .established).fine = none ∧
      (article108.expected .undetermined .negated .negated
        .negated).firstTrigger = .undetermined ∧
      (article108.expected .established .undetermined .established
        .negated).fine = some ⟨2000000, 20000000⟩ := by
  decide
theorem article108_characterization (refuse obstruct
    refusalToCorrect criminal : FactStatus) (range : FineRange) :
    (article108.expected refuse obstruct refusalToCorrect
        criminal).fine = some range ↔
      (refuse = .established ∨ obstruct = .established) ∧
        refusalToCorrect = .established ∧
        range = ⟨2000000, 20000000⟩ := by
  change gatedFine ((refuse.or obstruct).and refusalToCorrect)
      2000000 20000000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    factStatus_or_established_iff, and_assoc]

theorem article109_established :
    (article109.expected .established .established
        .established).fine = some ⟨5000000, 10000000⟩ ∧
      (article109.expected .established .established
        .established).secondFine = some ⟨10000000, 20000000⟩ ∧
      (article109.expected .established .established
        .negated).trigger = .established := by
  decide
theorem article109_gates :
    (article109.expected .negated .established
        .established).fine = none ∧
      (article109.expected .undetermined .established
        .negated).trigger = .undetermined ∧
      (article109.expected .established .established
        .undetermined).fine = some ⟨5000000, 10000000⟩ ∧
      (article109.expected .established .established
        .undetermined).secondFine = none ∧
      (article109.expected .established .negated
        .established).secondFine = none := by
  decide
theorem article109_characterization (highRisk uninsured overdue :
    FactStatus) (range : FineRange) :
    (article109.expected highRisk uninsured overdue).secondFine =
        some range ↔
      highRisk = .established ∧ uninsured = .established ∧
        overdue = .established ∧ range = ⟨10000000, 20000000⟩ := by
  change gatedFine ((highRisk.and uninsured).and overdue)
      10000000 20000000 = some range ↔ _
  simp [gatedFine_eq_some_iff, factStatus_and_established_iff,
    and_assoc]

theorem article112_established :
    (article112.expected .established .established .established
        5000000 3).totalCents = some 15000000 ∧
      (article112.expected .established .established .established
        5000000 3).trigger = .established ∧
      (article112.expected .established .established .established
        5000000 0).totalCents = some 0 := by
  decide
theorem article112_gates :
    (article112.expected .established .established .undetermined
        5000000 3).totalCents = none ∧
      (article112.expected .established .established .undetermined
        5000000 3).trigger = .undetermined ∧
      (article112.expected .established .negated .established
        5000000 3).totalCents = none ∧
      (article112.expected .established .established .established
        (-1) 3).totalCents = none ∧
      (article112.expected .established .established .established
        (-1) 3).trigger = .established := by
  decide
theorem article112_characterization (orderedCorrection fined refusal :
    FactStatus) (originalFine : Int) (days : Nat) (total : Int) :
    (article112.expected orderedCorrection fined refusal originalFine
        days).totalCents = some total ↔
      orderedCorrection = .established ∧ fined = .established ∧
        refusal = .established ∧ 0 ≤ originalFine ∧
        total = originalFine * (days : Int) := by
  by_cases hneg : originalFine < 0
  · simp only [article112]
    simp [hneg]
    omega
  · cases orderedCorrection <;> cases fined <;> cases refusal <;>
      simp [article112, hneg, FactStatus.and,
        eq_comm]
    omega
theorem article112_daily_growth (originalFine : Int) (days : Nat)
    (hpos : 0 < originalFine) :
    (article112.expected .established .established .established
        originalFine (days + 1)).totalCents =
      some (originalFine * (days : Int) + originalFine) := by
  simp only [article112]
  simp only [FactStatus.and, ite_eq_right (show ¬ originalFine < 0 by omega)]
  rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]

end CnLaw.Semantics.Social.WorkplaceSafety.PenaltyTriggers
