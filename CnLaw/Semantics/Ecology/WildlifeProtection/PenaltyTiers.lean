import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国野生动物保护法》第45至54、56至60条 · 罚款档次与处罚触发

2022年12月30日修订、2023年5月1日施行本（版本键2023-05-01，
与既有 WildlifeProtection 模块一致），全法共64条。原文逐字
核对仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S008）；第52条第1款镜像引文末尾
截断，该款引文按镜像条件与处置字段拼合的完整原文核对，
待语料修复后复核。

本专题只核十五条：第45条不依法履行职责的处分与刑事
责任；第46条违反第十二条第三款、第十三条第二款的
转致处罚；第47条以收容救护为名买卖的没收、价值
二至二十倍罚款、信用记录公布与刑事责任；第48条
国家重点保护野生动物列举猎捕行为的没收、吊销特许
猎捕证、价值二至二十倍或者一至十万元罚款与未备案
改正、逾期罚款、情节严重吊销；第49条有重要生态、
科学、社会价值陆生野生动物与地方重点保护野生动物
列举猎捕行为、其他陆生野生动物破坏生态猎捕的罚款
档次及未取得持枪证持枪猎捕的治安管理处罚；第50条
以食用为目的猎捕、交易、运输的从重转致与情节严重
罚款；第51条未取得人工繁育许可证繁育与未备案繁育
的罚款；第52条凭据缺失出售、购买、利用、运输、
携带、寄递与企业未查验、承运、寄递的罚款；第53条
食用、为食用非法购买与生产、经营食品的罚款；第54条
广告转致处罚；第56条进出口转致处罚；第57条向境外
提供特有遗传资源的价值或者违法所得一至五倍罚款；
第58条从境外引进物种的五至五十万元罚款与检疫转致；
第59条放生、丢弃引进野生动物的限期捕回与一至十万元
罚款；第60条伪造、变造、买卖、转让、租借证件标识
批准文件的五至五十万元罚款与治安管理处罚。

既有登记第20、21、22、25、28、29、31、55条不重证，
故第55条交易服务罚款不在本专题内；在审专题涉及的
第32、33、34、37、40、42条实体规则不在本专题内，
本专题只核其罚则条文。第61条罚没处理办法、第62条
价值评估标准、第63条公益诉讼与第64条施行均不在
本专题内，施行条款不另写本地日期比较。

金额约定：价值、违法所得与罚款区间均以整数分计、
档次含本数。没有猎获物或者价值不足门槛的固定档，
以价值零分表示没有猎获物，门槛为不足严格小于、恰达
门槛进入倍数档。负价值、负违法所得为非法输入，只使
依赖该金额的罚款区间无结果，不污染没收、吊销、信用
记录、刑事责任等不依赖金额的触发。并列行为、并列
主体、并列对象逐项独立入参；情节严重、逾期不改正、
构成犯罪等附加事实未定时只影响依赖该事实的结论，
强三值析取中任一分支确立时结论即确立，不把未定当作
否定。多项结论依次对应各模型结论与范围说明列明的
顺序。
-/

namespace CnLaw.Semantics.Ecology.WildlifeProtection.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 两项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与三项触发结论。 -/
@[legal_model] structure FineThreeTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "按价值或者违法所得倍数罚款，负基数为非法输入无结果"]
def multipleFine (status : FactStatus) (base floorMultiple
    ceilingMultiple : Int) : Option FineRange :=
  if base < 0 then none
  else gatedFine status (floorMultiple * base) (ceilingMultiple * base)

@[legal_auxiliary "没有或者价值不足门槛固定档、恰达门槛倍数档，负价值无结果"]
def thresholdFine (status : FactStatus) (value threshold fixedFloor
    fixedCeiling floorMultiple ceilingMultiple : Int) :
    Option FineRange :=
  if value < 0 then none
  else if value < threshold then gatedFine status fixedFloor fixedCeiling
  else gatedFine status (floorMultiple * value) (ceilingMultiple * value)

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "倍数罚款有结果的充要条件，含负基数非法输入拦截"]
theorem multipleFine_eq_some_iff {status : FactStatus}
    {base floorMultiple ceilingMultiple : Int} {range : FineRange} :
    multipleFine status base floorMultiple ceilingMultiple =
        some range ↔
      status = .established ∧ 0 ≤ base ∧
        range = ⟨floorMultiple * base, ceilingMultiple * base⟩ := by
  by_cases hneg : base < 0
  · simp only [multipleFine, ite_eq_left hneg, reduceCtorEq, false_iff]
    omega
  · simp only [multipleFine, ite_eq_right hneg, gatedFine_eq_some_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩

@[legal_auxiliary "门槛分档罚款有结果的充要条件，含负价值拦截与恰达门槛进入倍数档"]
theorem thresholdFine_eq_some_iff {status : FactStatus}
    {value threshold fixedFloor fixedCeiling floorMultiple
      ceilingMultiple : Int} {range : FineRange} :
    thresholdFine status value threshold fixedFloor fixedCeiling
        floorMultiple ceilingMultiple = some range ↔
      status = .established ∧
        ((0 ≤ value ∧ threshold ≤ value ∧
            range = ⟨floorMultiple * value, ceilingMultiple * value⟩) ∨
          (0 ≤ value ∧ value < threshold ∧
            range = ⟨fixedFloor, fixedCeiling⟩)) := by
  by_cases hneg : value < 0
  · simp only [thresholdFine, ite_eq_left hneg, reduceCtorEq, false_iff]
    rintro ⟨-, ⟨h0, -, -⟩ | ⟨h0, -, -⟩⟩
    · omega
    · omega
  · by_cases hlt : value < threshold
    · simp only [thresholdFine, ite_eq_right hneg, ite_eq_left hlt,
        gatedFine_eq_some_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inr ⟨by omega, hlt, h2⟩⟩
      · rintro ⟨h1, ⟨-, hge, -⟩ | ⟨-, -, h2⟩⟩
        · omega
        · exact ⟨h1, h2⟩
    · simp only [thresholdFine, ite_eq_right hneg, ite_eq_right hlt,
        gatedFine_eq_some_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inl ⟨by omega, by omega, h2⟩⟩
      · rintro ⟨h1, ⟨-, -, h2⟩ | ⟨-, hlt', -⟩⟩
        · exact ⟨h1, h2⟩
        · omega

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article45 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 45 "1"
        "野生动物保护主管部门或者其他有关部门不依法作出行政许可决定，发现违法行为或者接到对违法行为的举报不依法处理，或者有其他滥用职权、玩忽职守、徇私舞弊等不依法履行职责的行为的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "不依法作出行政许可决定、发现违法行为不依法处理、接到举报不依法处理，或者有其他滥用职权、玩忽职守、徇私舞弊等不依法履行职责行为任一确立时，触发对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪另触发刑事责任。"
     scopeNote := "只核第45条处分与刑事责任两项触发，依次为第一、第二项结论；四类不依法履行职责行为逐项独立入参，处分种类不在本结论内。"
     externalFacts := ["野生动物保护主管部门或者其他有关部门是否不依法作出行政许可决定",
       "是否发现违法行为不依法处理",
       "是否接到对违法行为的举报不依法处理",
       "是否有其他滥用职权、玩忽职守、徇私舞弊等不依法履行职责的行为",
       "是否构成犯罪"] },
   fun noPermitDecision foundNotHandled reportNotHandled otherMisconduct crime =>
     let conduct := ((noPermitDecision.or foundNotHandled).or reportNotHandled).or otherMisconduct
     ⟨conduct, conduct.and crime⟩⟩

theorem article45_established :
    (article45.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article45.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article45_gates :
    (article45.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article45.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article45.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article45.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article45_characterization (noPermitDecision : FactStatus) (foundNotHandled : FactStatus) (reportNotHandled : FactStatus) (otherMisconduct : FactStatus) (crime : FactStatus) :
    ((article45.expected noPermitDecision foundNotHandled reportNotHandled otherMisconduct crime).firstTrigger = .established ↔
        (((noPermitDecision = .established ∨ foundNotHandled = .established) ∨ reportNotHandled = .established) ∨ otherMisconduct = .established)) ∧
      ((article45.expected noPermitDecision foundNotHandled reportNotHandled otherMisconduct crime).secondTrigger = .established ↔
        (((noPermitDecision = .established ∨ foundNotHandled = .established) ∨ reportNotHandled = .established) ∨ otherMisconduct = .established) ∧ crime = .established) := by
  simp [article45, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article46 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 46 "1"
        "违反本法第十二条第三款、第十三条第二款规定的，依照有关法律法规的规定处罚。"
     methods := [.literal]
     conclusion := "违反本法第十二条第三款或者第十三条第二款规定任一确立时，触发依照有关法律法规的规定处罚。"
     scopeNote := "只核第46条转致处罚触发；两处被违反规定逐项独立入参，有关法律法规的处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第十二条第三款规定",
       "是否违反本法第十三条第二款规定"] },
   fun viol12 viol13 =>
     viol12.or viol13⟩

theorem article46_established :
    article46.expected .established .established = .established := by
  decide

theorem article46_gates :
    article46.expected .undetermined .undetermined = .undetermined ∧
      article46.expected .negated .negated = .negated := by
  decide

theorem article46_characterization (viol12 : FactStatus) (viol13 : FactStatus) :
    (article46.expected viol12 viol13 = .established ↔
        viol12 = .established ∨ viol13 = .established) := by
  simp [article46, factStatus_or_established_iff]

@[legal_model] def article47 :
    LegalModel (FactStatus → Int → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 47 "1"
        "违反本法第十五条第四款规定，以收容救护为名买卖野生动物及其制品的，由县级以上人民政府野生动物保护主管部门没收野生动物及其制品、违法所得，并处野生动物及其制品价值二倍以上二十倍以下罚款，将有关违法信息记入社会信用记录，并向社会公布；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第十五条第四款规定、以收容救护为名买卖野生动物及其制品时，触发没收野生动物及其制品和违法所得，并处野生动物及其制品价值二倍以上二十倍以下罚款，将有关违法信息记入社会信用记录并向社会公布；构成犯罪另触发刑事责任。"
     scopeNote := "只核第47条罚款区间与没收、信用记录并公布、刑事责任三项触发；价值以整数分计、负值为非法输入，负价值不污染三项触发。"
     externalFacts := ["是否违反本法第十五条第四款规定以收容救护为名买卖野生动物及其制品",
       "野生动物及其制品价值（整数分）",
       "是否构成犯罪"] },
   fun conduct value crime =>
     ⟨multipleFine conduct value 2 20, conduct, conduct, conduct.and crime⟩⟩

theorem article47_established :
    (article47.expected .established 1000000 .established).fine = some ⟨2000000, 20000000⟩ ∧
      (article47.expected .established 1000000 .established).firstTrigger = .established ∧
      (article47.expected .established 1000000 .established).secondTrigger = .established ∧
      (article47.expected .established 1000000 .established).thirdTrigger = .established := by
  decide

theorem article47_gates :
    (article47.expected .undetermined 1000000 .undetermined).fine = none ∧
      (article47.expected .negated 1000000 .negated).fine = none ∧
      (article47.expected .established (-1) .established).fine = none ∧
      (article47.expected .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article47.expected .negated 1000000 .negated).firstTrigger = .negated ∧
      (article47.expected .established (-1) .established).firstTrigger = .established ∧
      (article47.expected .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article47.expected .negated 1000000 .negated).secondTrigger = .negated ∧
      (article47.expected .established (-1) .established).secondTrigger = .established ∧
      (article47.expected .undetermined 1000000 .undetermined).thirdTrigger = .undetermined ∧
      (article47.expected .negated 1000000 .negated).thirdTrigger = .negated ∧
      (article47.expected .established (-1) .established).thirdTrigger = .established := by
  decide

theorem article47_characterization (conduct : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article47.expected conduct value crime).fine = some range ↔
        (conduct = .established) ∧ 0 ≤ value ∧
          range = ⟨2 * value, 20 * value⟩) ∧
      ((article47.expected conduct value crime).firstTrigger = .established ↔
        conduct = .established) ∧
      ((article47.expected conduct value crime).secondTrigger = .established ↔
        conduct = .established) ∧
      ((article47.expected conduct value crime).thirdTrigger = .established ↔
        conduct = .established ∧ crime = .established) := by
  simp [article47, multipleFine_eq_some_iff, factStatus_and_established_iff]

@[legal_model] def article48Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 48 "1"
        "违反本法第二十条、第二十一条、第二十三条第一款、第二十四条第一款规定，有下列行为之一的，由县级以上人民政府野生动物保护主管部门、海警机构和有关自然保护地管理机构按照职责分工没收猎获物、猎捕工具和违法所得，吊销特许猎捕证，并处猎获物价值二倍以上二十倍以下罚款；没有猎获物或者猎获物价值不足五千元的，并处一万元以上十万元以下罚款；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "有第48条第1款列举行为之一时，触发没收猎获物、猎捕工具和违法所得，吊销特许猎捕证；猎获物价值不足五千元（没有猎获物按价值零分计）并处一万元以上十万元以下罚款，价值五千元以上并处价值二倍以上二十倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第48条第1款罚款区间与没收、吊销特许猎捕证、刑事责任三项触发；列举项不逐项建模，触发事实明示限定为本款列举行为之一，价值以整数分计、负值为非法输入，五千元门槛为不足严格小于、恰五千元进入倍数档。"
     externalFacts := ["是否有第48条第1款列举行为之一",
       "猎获物价值（整数分，没有猎获物时为零）",
       "是否构成犯罪"] },
   fun listed value crime =>
     ⟨thresholdFine listed value 500000 1000000 10000000 2 20, listed, listed, listed.and crime⟩⟩

theorem article48Paragraph1_established :
    (article48Paragraph1.expected .established 500000 .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article48Paragraph1.expected .established 499999 .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article48Paragraph1.expected .established 0 .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article48Paragraph1.expected .established 500000 .established).firstTrigger = .established ∧
      (article48Paragraph1.expected .established 500000 .established).secondTrigger = .established ∧
      (article48Paragraph1.expected .established 500000 .established).thirdTrigger = .established := by
  decide

theorem article48Paragraph1_gates :
    (article48Paragraph1.expected .undetermined 500000 .undetermined).fine = none ∧
      (article48Paragraph1.expected .negated 500000 .negated).fine = none ∧
      (article48Paragraph1.expected .established (-1) .established).fine = none ∧
      (article48Paragraph1.expected .undetermined 500000 .undetermined).firstTrigger = .undetermined ∧
      (article48Paragraph1.expected .negated 500000 .negated).firstTrigger = .negated ∧
      (article48Paragraph1.expected .established (-1) .established).firstTrigger = .established ∧
      (article48Paragraph1.expected .undetermined 500000 .undetermined).secondTrigger = .undetermined ∧
      (article48Paragraph1.expected .negated 500000 .negated).secondTrigger = .negated ∧
      (article48Paragraph1.expected .established (-1) .established).secondTrigger = .established ∧
      (article48Paragraph1.expected .undetermined 500000 .undetermined).thirdTrigger = .undetermined ∧
      (article48Paragraph1.expected .negated 500000 .negated).thirdTrigger = .negated ∧
      (article48Paragraph1.expected .established (-1) .established).thirdTrigger = .established := by
  decide

theorem article48Paragraph1_characterization (listed : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article48Paragraph1.expected listed value crime).fine = some range ↔
        (listed = .established) ∧
          ((0 ≤ value ∧ 500000 ≤ value ∧
              range = ⟨2 * value, 20 * value⟩) ∨
            (0 ≤ value ∧ value < 500000 ∧
              range = ⟨1000000, 10000000⟩))) ∧
      ((article48Paragraph1.expected listed value crime).firstTrigger = .established ↔
        listed = .established) ∧
      ((article48Paragraph1.expected listed value crime).secondTrigger = .established ↔
        listed = .established) ∧
      ((article48Paragraph1.expected listed value crime).thirdTrigger = .established ↔
        listed = .established ∧ crime = .established) := by
  simp [article48Paragraph1, thresholdFine_eq_some_iff, factStatus_and_established_iff]

@[legal_model] def article48Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 48 "2"
        "违反本法第二十三条第一款规定，未将猎捕情况向野生动物保护主管部门备案的，由核发特许猎捕证、狩猎证的野生动物保护主管部门责令限期改正；逾期不改正的，处一万元以上十万元以下罚款；情节严重的，吊销特许猎捕证、狩猎证。"
     methods := [.literal]
     conclusion := "违反本法第二十三条第一款规定、未将猎捕情况向野生动物保护主管部门备案时，触发责令限期改正；逾期不改正的处一万元以上十万元以下罚款，逾期不改正且情节严重的另触发吊销特许猎捕证、狩猎证。"
     scopeNote := "只核第48条第2款罚款区间与责令限期改正、吊销两项触发；吊销门控为逾期不改正与情节严重合取，口径待法学复核，逾期与情节严重未定不污染责令限期改正触发。"
     externalFacts := ["是否违反本法第二十三条第一款规定未将猎捕情况向野生动物保护主管部门备案",
       "是否逾期不改正",
       "是否情节严重"] },
   fun conduct overdue serious =>
     ⟨gatedFine (conduct.and overdue) 1000000 10000000, conduct, (conduct.and overdue).and serious⟩⟩

theorem article48Paragraph2_established :
    (article48Paragraph2.expected .established .established .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article48Paragraph2.expected .established .established .established).firstTrigger = .established ∧
      (article48Paragraph2.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article48Paragraph2_gates :
    (article48Paragraph2.expected .undetermined .undetermined .undetermined).fine = none ∧
      (article48Paragraph2.expected .negated .negated .negated).fine = none ∧
      (article48Paragraph2.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article48Paragraph2.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article48Paragraph2.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article48Paragraph2.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article48Paragraph2_characterization (conduct : FactStatus) (overdue : FactStatus) (serious : FactStatus) (range : FineRange) :
    ((article48Paragraph2.expected conduct overdue serious).fine = some range ↔
        (conduct = .established ∧ overdue = .established) ∧ range = ⟨1000000, 10000000⟩) ∧
      ((article48Paragraph2.expected conduct overdue serious).firstTrigger = .established ↔
        conduct = .established) ∧
      ((article48Paragraph2.expected conduct overdue serious).secondTrigger = .established ↔
        (conduct = .established ∧ overdue = .established) ∧ serious = .established) := by
  simp [article48Paragraph2, gatedFine_eq_some_iff, factStatus_and_established_iff]

@[legal_model] def article49Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 49 "1"
        "违反本法第二十条、第二十二条、第二十三条第一款、第二十四条第一款规定，有下列行为之一的，由县级以上地方人民政府野生动物保护主管部门和有关自然保护地管理机构按照职责分工没收猎获物、猎捕工具和违法所得，吊销狩猎证，并处猎获物价值一倍以上十倍以下罚款；没有猎获物或者猎获物价值不足二千元的，并处二千元以上二万元以下罚款；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "有第49条第1款列举行为之一时，触发没收猎获物、猎捕工具和违法所得，吊销狩猎证；猎获物价值不足二千元（没有猎获物按价值零分计）并处二千元以上二万元以下罚款，价值二千元以上并处价值一倍以上十倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第49条第1款罚款区间与没收、吊销狩猎证、刑事责任三项触发；列举项不逐项建模，触发事实明示限定为本款列举行为之一，价值负值为非法输入，二千元门槛为不足严格小于、恰二千元进入倍数档。"
     externalFacts := ["是否有第49条第1款列举行为之一",
       "猎获物价值（整数分，没有猎获物时为零）",
       "是否构成犯罪"] },
   fun listed value crime =>
     ⟨thresholdFine listed value 200000 200000 2000000 1 10, listed, listed, listed.and crime⟩⟩

theorem article49Paragraph1_established :
    (article49Paragraph1.expected .established 200000 .established).fine = some ⟨200000, 2000000⟩ ∧
      (article49Paragraph1.expected .established 199999 .established).fine = some ⟨200000, 2000000⟩ ∧
      (article49Paragraph1.expected .established 0 .established).fine = some ⟨200000, 2000000⟩ ∧
      (article49Paragraph1.expected .established 200000 .established).firstTrigger = .established ∧
      (article49Paragraph1.expected .established 200000 .established).secondTrigger = .established ∧
      (article49Paragraph1.expected .established 200000 .established).thirdTrigger = .established := by
  decide

theorem article49Paragraph1_gates :
    (article49Paragraph1.expected .undetermined 200000 .undetermined).fine = none ∧
      (article49Paragraph1.expected .negated 200000 .negated).fine = none ∧
      (article49Paragraph1.expected .established (-1) .established).fine = none ∧
      (article49Paragraph1.expected .undetermined 200000 .undetermined).firstTrigger = .undetermined ∧
      (article49Paragraph1.expected .negated 200000 .negated).firstTrigger = .negated ∧
      (article49Paragraph1.expected .established (-1) .established).firstTrigger = .established ∧
      (article49Paragraph1.expected .undetermined 200000 .undetermined).secondTrigger = .undetermined ∧
      (article49Paragraph1.expected .negated 200000 .negated).secondTrigger = .negated ∧
      (article49Paragraph1.expected .established (-1) .established).secondTrigger = .established ∧
      (article49Paragraph1.expected .undetermined 200000 .undetermined).thirdTrigger = .undetermined ∧
      (article49Paragraph1.expected .negated 200000 .negated).thirdTrigger = .negated ∧
      (article49Paragraph1.expected .established (-1) .established).thirdTrigger = .established := by
  decide

theorem article49Paragraph1_characterization (listed : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article49Paragraph1.expected listed value crime).fine = some range ↔
        (listed = .established) ∧
          ((0 ≤ value ∧ 200000 ≤ value ∧
              range = ⟨1 * value, 10 * value⟩) ∨
            (0 ≤ value ∧ value < 200000 ∧
              range = ⟨200000, 2000000⟩))) ∧
      ((article49Paragraph1.expected listed value crime).firstTrigger = .established ↔
        listed = .established) ∧
      ((article49Paragraph1.expected listed value crime).secondTrigger = .established ↔
        listed = .established) ∧
      ((article49Paragraph1.expected listed value crime).thirdTrigger = .established ↔
        listed = .established ∧ crime = .established) := by
  simp [article49Paragraph1, thresholdFine_eq_some_iff, factStatus_and_established_iff]

@[legal_model] def article49Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 49 "2"
        "违反本法第二十条、第二十四条第一款规定，在自然保护地、禁猎区、禁猎期或者使用禁用的工具、方法猎捕其他陆生野生动物，破坏生态的，由县级以上地方人民政府野生动物保护主管部门和有关自然保护地管理机构按照职责分工没收猎获物、猎捕工具和违法所得，并处猎获物价值一倍以上三倍以下罚款；没有猎获物或者猎获物价值不足一千元的，并处一千元以上三千元以下罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "在自然保护地、禁猎区或者禁猎期猎捕其他陆生野生动物，或者使用禁用的工具、方法猎捕其他陆生野生动物，且破坏生态时，触发没收猎获物、猎捕工具和违法所得；猎获物价值不足一千元（没有猎获物按价值零分计）并处一千元以上三千元以下罚款，价值一千元以上并处价值一倍以上三倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第49条第2款罚款区间与没收、刑事责任两项触发；地点、期间与禁用工具方法逐项独立入参，破坏生态为独立合取条件，价值负值为非法输入，一千元门槛为不足严格小于、恰一千元进入倍数档。"
     externalFacts := ["是否违反本法第二十条、第二十四条第一款规定在自然保护地或者禁猎区猎捕其他陆生野生动物",
       "是否违反本法第二十条、第二十四条第一款规定在禁猎期猎捕其他陆生野生动物",
       "是否违反本法第二十条、第二十四条第一款规定使用禁用的工具、方法猎捕其他陆生野生动物",
       "是否破坏生态",
       "猎获物价值（整数分，没有猎获物时为零）",
       "是否构成犯罪"] },
   fun place period bannedMeans ecoDamage value crime =>
     let conduct := ((place.or period).or bannedMeans).and ecoDamage
     ⟨thresholdFine conduct value 100000 100000 300000 1 3, conduct, conduct.and crime⟩⟩

theorem article49Paragraph2_established :
    (article49Paragraph2.expected .established .established .established .established 100000 .established).fine = some ⟨100000, 300000⟩ ∧
      (article49Paragraph2.expected .established .established .established .established 99999 .established).fine = some ⟨100000, 300000⟩ ∧
      (article49Paragraph2.expected .established .established .established .established 0 .established).fine = some ⟨100000, 300000⟩ ∧
      (article49Paragraph2.expected .established .established .established .established 100000 .established).firstTrigger = .established ∧
      (article49Paragraph2.expected .established .established .established .established 100000 .established).secondTrigger = .established := by
  decide

theorem article49Paragraph2_gates :
    (article49Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 100000 .undetermined).fine = none ∧
      (article49Paragraph2.expected .negated .negated .negated .negated 100000 .negated).fine = none ∧
      (article49Paragraph2.expected .established .established .established .established (-1) .established).fine = none ∧
      (article49Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 100000 .undetermined).firstTrigger = .undetermined ∧
      (article49Paragraph2.expected .negated .negated .negated .negated 100000 .negated).firstTrigger = .negated ∧
      (article49Paragraph2.expected .established .established .established .established (-1) .established).firstTrigger = .established ∧
      (article49Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 100000 .undetermined).secondTrigger = .undetermined ∧
      (article49Paragraph2.expected .negated .negated .negated .negated 100000 .negated).secondTrigger = .negated ∧
      (article49Paragraph2.expected .established .established .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article49Paragraph2_characterization (place : FactStatus) (period : FactStatus) (bannedMeans : FactStatus) (ecoDamage : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article49Paragraph2.expected place period bannedMeans ecoDamage value crime).fine = some range ↔
        (((place = .established ∨ period = .established) ∨ bannedMeans = .established) ∧ ecoDamage = .established) ∧
          ((0 ≤ value ∧ 100000 ≤ value ∧
              range = ⟨1 * value, 3 * value⟩) ∨
            (0 ≤ value ∧ value < 100000 ∧
              range = ⟨100000, 300000⟩))) ∧
      ((article49Paragraph2.expected place period bannedMeans ecoDamage value crime).firstTrigger = .established ↔
        ((place = .established ∨ period = .established) ∨ bannedMeans = .established) ∧ ecoDamage = .established) ∧
      ((article49Paragraph2.expected place period bannedMeans ecoDamage value crime).secondTrigger = .established ↔
        (((place = .established ∨ period = .established) ∨ bannedMeans = .established) ∧ ecoDamage = .established) ∧ crime = .established) := by
  simp [article49Paragraph2, thresholdFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article49Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 49 "3"
        "违反本法第二十三条第二款规定，未取得持枪证持枪猎捕野生动物，构成违反治安管理行为的，还应当由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第二十三条第二款规定、未取得持枪证持枪猎捕野生动物且构成违反治安管理行为时，触发由公安机关依法给予治安管理处罚；构成犯罪另触发刑事责任。"
     scopeNote := "只核第49条第3款治安管理处罚与刑事责任两项触发；构成违反治安管理行为与构成犯罪为独立入参，治安管理处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第二十三条第二款规定未取得持枪证持枪猎捕野生动物",
       "是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun conduct publicOrder crime =>
     ⟨conduct.and publicOrder, conduct.and crime⟩⟩

theorem article49Paragraph3_established :
    (article49Paragraph3.expected .established .established .established).firstTrigger = .established ∧
      (article49Paragraph3.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article49Paragraph3_gates :
    (article49Paragraph3.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article49Paragraph3.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article49Paragraph3.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article49Paragraph3.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article49Paragraph3_characterization (conduct : FactStatus) (publicOrder : FactStatus) (crime : FactStatus) :
    ((article49Paragraph3.expected conduct publicOrder crime).firstTrigger = .established ↔
        conduct = .established ∧ publicOrder = .established) ∧
      ((article49Paragraph3.expected conduct publicOrder crime).secondTrigger = .established ↔
        conduct = .established ∧ crime = .established) := by
  simp [article49Paragraph3, factStatus_and_established_iff]

@[legal_model] def article50Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 50 "1"
        "违反本法第三十一条第二款规定，以食用为目的猎捕、交易、运输在野外环境自然生长繁殖的国家重点保护野生动物或者有重要生态、科学、社会价值的陆生野生动物的，依照本法第四十八条、第四十九条、第五十二条的规定从重处罚。"
     methods := [.literal]
     conclusion := "违反本法第三十一条第二款规定，以食用为目的猎捕、交易或者运输在野外环境自然生长繁殖的国家重点保护野生动物或者有重要生态、科学、社会价值的陆生野生动物任一确立时，触发依照本法第四十八条、第四十九条、第五十二条的规定从重处罚。"
     scopeNote := "只核第50条第1款从重处罚转致触发；猎捕、交易、运输逐项独立入参，从重幅度与被转致条款的处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第三十一条第二款规定以食用为目的猎捕在野外环境自然生长繁殖的国家重点保护野生动物或者有重要生态、科学、社会价值的陆生野生动物",
       "是否违反本法第三十一条第二款规定以食用为目的交易在野外环境自然生长繁殖的国家重点保护野生动物或者有重要生态、科学、社会价值的陆生野生动物",
       "是否违反本法第三十一条第二款规定以食用为目的运输在野外环境自然生长繁殖的国家重点保护野生动物或者有重要生态、科学、社会价值的陆生野生动物"] },
   fun hunt trade transport =>
     (hunt.or trade).or transport⟩

theorem article50Paragraph1_established :
    article50Paragraph1.expected .established .established .established = .established := by
  decide

theorem article50Paragraph1_gates :
    article50Paragraph1.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article50Paragraph1.expected .negated .negated .negated = .negated := by
  decide

theorem article50Paragraph1_characterization (hunt : FactStatus) (trade : FactStatus) (transport : FactStatus) :
    (article50Paragraph1.expected hunt trade transport = .established ↔
        (hunt = .established ∨ trade = .established) ∨ transport = .established) := by
  simp [article50Paragraph1, factStatus_or_established_iff]

@[legal_model] def article50Paragraph2 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 50 "2"
        "违反本法第三十一条第二款规定，以食用为目的猎捕在野外环境自然生长繁殖的其他陆生野生动物的，由县级以上地方人民政府野生动物保护主管部门和有关自然保护地管理机构按照职责分工没收猎获物、猎捕工具和违法所得；情节严重的，并处猎获物价值一倍以上五倍以下罚款，没有猎获物或者猎获物价值不足二千元的，并处二千元以上一万元以下罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第三十一条第二款规定、以食用为目的猎捕在野外环境自然生长繁殖的其他陆生野生动物时，触发没收猎获物、猎捕工具和违法所得；情节严重的，猎获物价值不足二千元（没有猎获物按价值零分计）并处二千元以上一万元以下罚款，价值二千元以上并处价值一倍以上五倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第50条第2款情节严重门控的罚款区间与没收、刑事责任两项触发；情节严重未定不污染没收触发，价值负值为非法输入，二千元门槛为不足严格小于、恰二千元进入倍数档。"
     externalFacts := ["是否违反本法第三十一条第二款规定以食用为目的猎捕在野外环境自然生长繁殖的其他陆生野生动物",
       "是否情节严重",
       "猎获物价值（整数分，没有猎获物时为零）",
       "是否构成犯罪"] },
   fun conduct serious value crime =>
     ⟨thresholdFine (conduct.and serious) value 200000 200000 1000000 1 5, conduct, conduct.and crime⟩⟩

theorem article50Paragraph2_established :
    (article50Paragraph2.expected .established .established 200000 .established).fine = some ⟨200000, 1000000⟩ ∧
      (article50Paragraph2.expected .established .established 199999 .established).fine = some ⟨200000, 1000000⟩ ∧
      (article50Paragraph2.expected .established .established 0 .established).fine = some ⟨200000, 1000000⟩ ∧
      (article50Paragraph2.expected .established .established 200000 .established).firstTrigger = .established ∧
      (article50Paragraph2.expected .established .established 200000 .established).secondTrigger = .established := by
  decide

theorem article50Paragraph2_gates :
    (article50Paragraph2.expected .undetermined .undetermined 200000 .undetermined).fine = none ∧
      (article50Paragraph2.expected .negated .negated 200000 .negated).fine = none ∧
      (article50Paragraph2.expected .established .established (-1) .established).fine = none ∧
      (article50Paragraph2.expected .undetermined .undetermined 200000 .undetermined).firstTrigger = .undetermined ∧
      (article50Paragraph2.expected .negated .negated 200000 .negated).firstTrigger = .negated ∧
      (article50Paragraph2.expected .established .established (-1) .established).firstTrigger = .established ∧
      (article50Paragraph2.expected .undetermined .undetermined 200000 .undetermined).secondTrigger = .undetermined ∧
      (article50Paragraph2.expected .negated .negated 200000 .negated).secondTrigger = .negated ∧
      (article50Paragraph2.expected .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article50Paragraph2_characterization (conduct : FactStatus) (serious : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article50Paragraph2.expected conduct serious value crime).fine = some range ↔
        (conduct = .established ∧ serious = .established) ∧
          ((0 ≤ value ∧ 200000 ≤ value ∧
              range = ⟨1 * value, 5 * value⟩) ∨
            (0 ≤ value ∧ value < 200000 ∧
              range = ⟨200000, 1000000⟩))) ∧
      ((article50Paragraph2.expected conduct serious value crime).firstTrigger = .established ↔
        conduct = .established) ∧
      ((article50Paragraph2.expected conduct serious value crime).secondTrigger = .established ↔
        conduct = .established ∧ crime = .established) := by
  simp [article50Paragraph2, thresholdFine_eq_some_iff, factStatus_and_established_iff]

@[legal_model] def article50Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 50 "3"
        "违反本法第三十一条第二款规定，以食用为目的交易、运输在野外环境自然生长繁殖的其他陆生野生动物的，由县级以上地方人民政府野生动物保护主管部门和市场监督管理部门按照职责分工没收野生动物；情节严重的，并处野生动物价值一倍以上五倍以下罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第三十一条第二款规定，以食用为目的交易或者运输在野外环境自然生长繁殖的其他陆生野生动物任一确立时，触发没收野生动物；情节严重的并处野生动物价值一倍以上五倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第50条第3款情节严重门控的罚款区间与没收、刑事责任两项触发；交易与运输逐项独立入参，情节严重未定不污染没收触发，价值负值为非法输入，本款无没有或者不足固定档。"
     externalFacts := ["是否违反本法第三十一条第二款规定以食用为目的交易在野外环境自然生长繁殖的其他陆生野生动物",
       "是否违反本法第三十一条第二款规定以食用为目的运输在野外环境自然生长繁殖的其他陆生野生动物",
       "是否情节严重",
       "野生动物价值（整数分）",
       "是否构成犯罪"] },
   fun trade transport serious value crime =>
     let conduct := trade.or transport
     ⟨multipleFine (conduct.and serious) value 1 5, conduct, conduct.and crime⟩⟩

theorem article50Paragraph3_established :
    (article50Paragraph3.expected .established .established .established 1000000 .established).fine = some ⟨1000000, 5000000⟩ ∧
      (article50Paragraph3.expected .established .established .established 1000000 .established).firstTrigger = .established ∧
      (article50Paragraph3.expected .established .established .established 1000000 .established).secondTrigger = .established := by
  decide

theorem article50Paragraph3_gates :
    (article50Paragraph3.expected .undetermined .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article50Paragraph3.expected .negated .negated .negated 1000000 .negated).fine = none ∧
      (article50Paragraph3.expected .established .established .established (-1) .established).fine = none ∧
      (article50Paragraph3.expected .undetermined .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article50Paragraph3.expected .negated .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article50Paragraph3.expected .established .established .established (-1) .established).firstTrigger = .established ∧
      (article50Paragraph3.expected .undetermined .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article50Paragraph3.expected .negated .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article50Paragraph3.expected .established .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article50Paragraph3_characterization (trade : FactStatus) (transport : FactStatus) (serious : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article50Paragraph3.expected trade transport serious value crime).fine = some range ↔
        ((trade = .established ∨ transport = .established) ∧ serious = .established) ∧ 0 ≤ value ∧
          range = ⟨1 * value, 5 * value⟩) ∧
      ((article50Paragraph3.expected trade transport serious value crime).firstTrigger = .established ↔
        trade = .established ∨ transport = .established) ∧
      ((article50Paragraph3.expected trade transport serious value crime).secondTrigger = .established ↔
        (trade = .established ∨ transport = .established) ∧ crime = .established) := by
  simp [article50Paragraph3, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article51Paragraph1 :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 51 "1"
        "违反本法第二十五条第二款规定，未取得人工繁育许可证，繁育国家重点保护野生动物或者依照本法第二十九条第二款规定调出国家重点保护野生动物名录的野生动物的，由县级以上人民政府野生动物保护主管部门没收野生动物及其制品，并处野生动物及其制品价值一倍以上十倍以下罚款。"
     methods := [.literal]
     conclusion := "违反本法第二十五条第二款规定，未取得人工繁育许可证繁育国家重点保护野生动物，或者繁育依照本法第二十九条第二款规定调出国家重点保护野生动物名录的野生动物任一确立时，触发没收野生动物及其制品，并处野生动物及其制品价值一倍以上十倍以下罚款。"
     scopeNote := "只核第51条第1款罚款区间与没收触发；两类繁育对象逐项独立入参，价值负值为非法输入且不污染没收触发。"
     externalFacts := ["是否违反本法第二十五条第二款规定未取得人工繁育许可证繁育国家重点保护野生动物",
       "是否违反本法第二十五条第二款规定未取得人工繁育许可证繁育依照本法第二十九条第二款规定调出国家重点保护野生动物名录的野生动物",
       "野生动物及其制品价值（整数分）"] },
   fun keyProtected removed value =>
     let conduct := keyProtected.or removed
     ⟨multipleFine conduct value 1 10, conduct⟩⟩

theorem article51Paragraph1_established :
    (article51Paragraph1.expected .established .established 1000000).fine = some ⟨1000000, 10000000⟩ ∧
      (article51Paragraph1.expected .established .established 1000000).trigger = .established := by
  decide

theorem article51Paragraph1_gates :
    (article51Paragraph1.expected .undetermined .undetermined 1000000).fine = none ∧
      (article51Paragraph1.expected .negated .negated 1000000).fine = none ∧
      (article51Paragraph1.expected .established .established (-1)).fine = none ∧
      (article51Paragraph1.expected .undetermined .undetermined 1000000).trigger = .undetermined ∧
      (article51Paragraph1.expected .negated .negated 1000000).trigger = .negated ∧
      (article51Paragraph1.expected .established .established (-1)).trigger = .established := by
  decide

theorem article51Paragraph1_characterization (keyProtected : FactStatus) (removed : FactStatus) (value : Int) (range : FineRange) :
    ((article51Paragraph1.expected keyProtected removed value).fine = some range ↔
        (keyProtected = .established ∨ removed = .established) ∧ 0 ≤ value ∧
          range = ⟨1 * value, 10 * value⟩) ∧
      ((article51Paragraph1.expected keyProtected removed value).trigger = .established ↔
        keyProtected = .established ∨ removed = .established) := by
  simp [article51Paragraph1, multipleFine_eq_some_iff, factStatus_or_established_iff]

@[legal_model] def article51Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 51 "2"
        "违反本法第二十五条第三款规定，人工繁育有重要生态、科学、社会价值的陆生野生动物或者依照本法第二十九条第二款规定调出有重要生态、科学、社会价值的陆生野生动物名录的野生动物未备案的，由县级人民政府野生动物保护主管部门责令限期改正；逾期不改正的，处五百元以上二千元以下罚款。"
     methods := [.literal]
     conclusion := "违反本法第二十五条第三款规定，人工繁育有重要生态、科学、社会价值的陆生野生动物未备案，或者人工繁育依照本法第二十九条第二款规定调出该名录的野生动物未备案任一确立时，触发责令限期改正；逾期不改正的处五百元以上二千元以下罚款。"
     scopeNote := "只核第51条第2款罚款区间与责令限期改正触发；两类繁育对象逐项独立入参，逾期未定不污染责令限期改正触发。"
     externalFacts := ["是否违反本法第二十五条第三款规定人工繁育有重要生态、科学、社会价值的陆生野生动物未备案",
       "是否违反本法第二十五条第三款规定人工繁育依照本法第二十九条第二款规定调出有重要生态、科学、社会价值的陆生野生动物名录的野生动物未备案",
       "是否逾期不改正"] },
   fun valued removed overdue =>
     let conduct := valued.or removed
     ⟨gatedFine (conduct.and overdue) 50000 200000, conduct⟩⟩

theorem article51Paragraph2_established :
    (article51Paragraph2.expected .established .established .established).fine = some ⟨50000, 200000⟩ ∧
      (article51Paragraph2.expected .established .established .established).trigger = .established := by
  decide

theorem article51Paragraph2_gates :
    (article51Paragraph2.expected .undetermined .undetermined .undetermined).fine = none ∧
      (article51Paragraph2.expected .negated .negated .negated).fine = none ∧
      (article51Paragraph2.expected .undetermined .undetermined .undetermined).trigger = .undetermined ∧
      (article51Paragraph2.expected .negated .negated .negated).trigger = .negated := by
  decide

theorem article51Paragraph2_characterization (valued : FactStatus) (removed : FactStatus) (overdue : FactStatus) (range : FineRange) :
    ((article51Paragraph2.expected valued removed overdue).fine = some range ↔
        ((valued = .established ∨ removed = .established) ∧ overdue = .established) ∧ range = ⟨50000, 200000⟩) ∧
      ((article51Paragraph2.expected valued removed overdue).trigger = .established ↔
        valued = .established ∨ removed = .established) := by
  simp [article51Paragraph2, gatedFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article52Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → FactStatus → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 52 "1"
        "违反本法第二十八条第一款和第二款、第二十九条第一款、第三十四条第一款规定，未经批准、未取得或者未按照规定使用专用标识，或者未持有、未附有人工繁育许可证、批准文件的副本或者专用标识出售、购买、利用、运输、携带、寄递国家重点保护野生动物及其制品或者依照本法第二十九条第二款规定调出国家重点保护野生动物名录的野生动物及其制品的，由县级以上人民政府野生动物保护主管部门和市场监督管理部门按照职责分工没收野生动物及其制品和违法所得，责令关闭违法经营场所，并处野生动物及其制品价值二倍以上二十倍以下罚款；情节严重的，吊销人工繁育许可证、撤销批准文件、收回专用标识；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第二十八条第一款和第二款、第二十九条第一款、第三十四条第一款规定，未经批准、未取得或者未按照规定使用专用标识，或者未持有、未附有人工繁育许可证、批准文件的副本或者专用标识，出售、购买、利用、运输、携带或者寄递国家重点保护野生动物及其制品或者调出该名录的野生动物及其制品任一确立时，触发没收野生动物及其制品和违法所得、责令关闭违法经营场所，并处价值二倍以上二十倍以下罚款；情节严重另触发吊销人工繁育许可证、撤销批准文件、收回专用标识；构成犯罪另触发刑事责任。"
     scopeNote := "只核第52条第1款罚款区间与没收并关闭、情节严重三项处置、刑事责任三项触发；六类行为逐项独立入参且均明示限定于本款凭据缺失与对象范围，价值负值为非法输入且不污染触发。"
     externalFacts := ["是否违反本法第二十八条第一款和第二款、第二十九条第一款、第三十四条第一款规定，未经批准、未取得或者未按照规定使用专用标识，或者未持有、未附有人工繁育许可证、批准文件的副本或者专用标识出售国家重点保护野生动物及其制品或者依照本法第二十九条第二款规定调出国家重点保护野生动物名录的野生动物及其制品",
       "是否同上凭据缺失情形下购买国家重点保护野生动物及其制品或者调出该名录的野生动物及其制品",
       "是否同上凭据缺失情形下利用国家重点保护野生动物及其制品或者调出该名录的野生动物及其制品",
       "是否同上凭据缺失情形下运输国家重点保护野生动物及其制品或者调出该名录的野生动物及其制品",
       "是否同上凭据缺失情形下携带国家重点保护野生动物及其制品或者调出该名录的野生动物及其制品",
       "是否同上凭据缺失情形下寄递国家重点保护野生动物及其制品或者调出该名录的野生动物及其制品",
       "野生动物及其制品价值（整数分）",
       "是否情节严重",
       "是否构成犯罪"] },
   fun sell buy use transport carry mail value serious crime =>
     let conduct := ((((sell.or buy).or use).or transport).or carry).or mail
     ⟨multipleFine conduct value 2 20, conduct, conduct.and serious, conduct.and crime⟩⟩

theorem article52Paragraph1_established :
    (article52Paragraph1.expected .established .established .established .established .established .established 1000000 .established .established).fine = some ⟨2000000, 20000000⟩ ∧
      (article52Paragraph1.expected .established .established .established .established .established .established 1000000 .established .established).firstTrigger = .established ∧
      (article52Paragraph1.expected .established .established .established .established .established .established 1000000 .established .established).secondTrigger = .established ∧
      (article52Paragraph1.expected .established .established .established .established .established .established 1000000 .established .established).thirdTrigger = .established := by
  decide

theorem article52Paragraph1_gates :
    (article52Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined .undetermined).fine = none ∧
      (article52Paragraph1.expected .negated .negated .negated .negated .negated .negated 1000000 .negated .negated).fine = none ∧
      (article52Paragraph1.expected .established .established .established .established .established .established (-1) .established .established).fine = none ∧
      (article52Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article52Paragraph1.expected .negated .negated .negated .negated .negated .negated 1000000 .negated .negated).firstTrigger = .negated ∧
      (article52Paragraph1.expected .established .established .established .established .established .established (-1) .established .established).firstTrigger = .established ∧
      (article52Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article52Paragraph1.expected .negated .negated .negated .negated .negated .negated 1000000 .negated .negated).secondTrigger = .negated ∧
      (article52Paragraph1.expected .established .established .established .established .established .established (-1) .established .established).secondTrigger = .established ∧
      (article52Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article52Paragraph1.expected .negated .negated .negated .negated .negated .negated 1000000 .negated .negated).thirdTrigger = .negated ∧
      (article52Paragraph1.expected .established .established .established .established .established .established (-1) .established .established).thirdTrigger = .established := by
  decide

theorem article52Paragraph1_characterization (sell : FactStatus) (buy : FactStatus) (use : FactStatus) (transport : FactStatus) (carry : FactStatus) (mail : FactStatus) (value : Int) (serious : FactStatus) (crime : FactStatus) (range : FineRange) :
    ((article52Paragraph1.expected sell buy use transport carry mail value serious crime).fine = some range ↔
        (((((sell = .established ∨ buy = .established) ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧ 0 ≤ value ∧
          range = ⟨2 * value, 20 * value⟩) ∧
      ((article52Paragraph1.expected sell buy use transport carry mail value serious crime).firstTrigger = .established ↔
        ((((sell = .established ∨ buy = .established) ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧
      ((article52Paragraph1.expected sell buy use transport carry mail value serious crime).secondTrigger = .established ↔
        (((((sell = .established ∨ buy = .established) ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧ serious = .established) ∧
      ((article52Paragraph1.expected sell buy use transport carry mail value serious crime).thirdTrigger = .established ↔
        (((((sell = .established ∨ buy = .established) ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧ crime = .established) := by
  simp [article52Paragraph1, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article52Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 52 "2"
        "违反本法第二十八条第三款、第二十九条第一款、第三十四条第二款规定，未持有合法来源证明或者专用标识出售、利用、运输、携带、寄递有重要生态、科学、社会价值的陆生野生动物、地方重点保护野生动物或者依照本法第二十九条第二款规定调出有重要生态、科学、社会价值的陆生野生动物名录的野生动物及其制品的，由县级以上地方人民政府野生动物保护主管部门和市场监督管理部门按照职责分工没收野生动物，并处野生动物价值一倍以上十倍以下罚款；构成犯罪的，依法追究刑事责任"
     methods := [.literal]
     conclusion := "违反本法第二十八条第三款、第二十九条第一款、第三十四条第二款规定，未持有合法来源证明或者专用标识出售、利用、运输、携带或者寄递有重要生态、科学、社会价值的陆生野生动物、地方重点保护野生动物或者调出该名录的野生动物及其制品任一确立时，触发没收野生动物，并处野生动物价值一倍以上十倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第52条第2款罚款区间与没收、刑事责任两项触发；五类行为逐项独立入参且均明示限定于本款凭据缺失与对象范围，价值负值为非法输入且不污染触发。"
     externalFacts := ["是否违反本法第二十八条第三款、第二十九条第一款、第三十四条第二款规定，未持有合法来源证明或者专用标识出售有重要生态、科学、社会价值的陆生野生动物、地方重点保护野生动物或者依照本法第二十九条第二款规定调出有重要生态、科学、社会价值的陆生野生动物名录的野生动物及其制品",
       "是否同上凭据缺失情形下利用有重要生态、科学、社会价值的陆生野生动物、地方重点保护野生动物或者调出该名录的野生动物及其制品",
       "是否同上凭据缺失情形下运输有重要生态、科学、社会价值的陆生野生动物、地方重点保护野生动物或者调出该名录的野生动物及其制品",
       "是否同上凭据缺失情形下携带该等野生动物及其制品",
       "是否同上凭据缺失情形下寄递该等野生动物及其制品",
       "野生动物价值（整数分）",
       "是否构成犯罪"] },
   fun sell use transport carry mail value crime =>
     let conduct := (((sell.or use).or transport).or carry).or mail
     ⟨multipleFine conduct value 1 10, conduct, conduct.and crime⟩⟩

theorem article52Paragraph2_established :
    (article52Paragraph2.expected .established .established .established .established .established 1000000 .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article52Paragraph2.expected .established .established .established .established .established 1000000 .established).firstTrigger = .established ∧
      (article52Paragraph2.expected .established .established .established .established .established 1000000 .established).secondTrigger = .established := by
  decide

theorem article52Paragraph2_gates :
    (article52Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article52Paragraph2.expected .negated .negated .negated .negated .negated 1000000 .negated).fine = none ∧
      (article52Paragraph2.expected .established .established .established .established .established (-1) .established).fine = none ∧
      (article52Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article52Paragraph2.expected .negated .negated .negated .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article52Paragraph2.expected .established .established .established .established .established (-1) .established).firstTrigger = .established ∧
      (article52Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article52Paragraph2.expected .negated .negated .negated .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article52Paragraph2.expected .established .established .established .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article52Paragraph2_characterization (sell : FactStatus) (use : FactStatus) (transport : FactStatus) (carry : FactStatus) (mail : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article52Paragraph2.expected sell use transport carry mail value crime).fine = some range ↔
        ((((sell = .established ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧ 0 ≤ value ∧
          range = ⟨1 * value, 10 * value⟩) ∧
      ((article52Paragraph2.expected sell use transport carry mail value crime).firstTrigger = .established ↔
        (((sell = .established ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧
      ((article52Paragraph2.expected sell use transport carry mail value crime).secondTrigger = .established ↔
        ((((sell = .established ∨ use = .established) ∨ transport = .established) ∨ carry = .established) ∨ mail = .established) ∧ crime = .established) := by
  simp [article52Paragraph2, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article52Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 52 "3"
        "违反本法第三十四条第四款规定，铁路、道路、水运、民航、邮政、快递等企业未按照规定查验或者承运、寄递野生动物及其制品的，由交通运输、铁路监督管理、民用航空、邮政管理等相关主管部门按照职责分工没收违法所得，并处违法所得一倍以上五倍以下罚款；情节严重的，吊销经营许可证。"
     methods := [.literal]
     conclusion := "铁路、道路、水运、民航、邮政、快递等企业违反本法第三十四条第四款规定，未按照规定查验，或者承运、寄递野生动物及其制品任一确立时，触发没收违法所得，并处违法所得一倍以上五倍以下罚款；情节严重另触发吊销经营许可证。"
     scopeNote := "只核第52条第3款罚款区间与没收、吊销经营许可证两项触发；未查验、承运、寄递逐项独立入参且主体明示限定为本款列举企业，违法所得负值为非法输入且不污染触发。"
     externalFacts := ["铁路、道路、水运、民航、邮政、快递等企业是否违反本法第三十四条第四款规定未按照规定查验野生动物及其制品",
       "该等企业是否违反本法第三十四条第四款规定承运野生动物及其制品",
       "该等企业是否违反本法第三十四条第四款规定寄递野生动物及其制品",
       "违法所得（整数分）",
       "是否情节严重"] },
   fun noCheck carry mail gains serious =>
     let conduct := (noCheck.or carry).or mail
     ⟨multipleFine conduct gains 1 5, conduct, conduct.and serious⟩⟩

theorem article52Paragraph3_established :
    (article52Paragraph3.expected .established .established .established 1000000 .established).fine = some ⟨1000000, 5000000⟩ ∧
      (article52Paragraph3.expected .established .established .established 1000000 .established).firstTrigger = .established ∧
      (article52Paragraph3.expected .established .established .established 1000000 .established).secondTrigger = .established := by
  decide

theorem article52Paragraph3_gates :
    (article52Paragraph3.expected .undetermined .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article52Paragraph3.expected .negated .negated .negated 1000000 .negated).fine = none ∧
      (article52Paragraph3.expected .established .established .established (-1) .established).fine = none ∧
      (article52Paragraph3.expected .undetermined .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article52Paragraph3.expected .negated .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article52Paragraph3.expected .established .established .established (-1) .established).firstTrigger = .established ∧
      (article52Paragraph3.expected .undetermined .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article52Paragraph3.expected .negated .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article52Paragraph3.expected .established .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article52Paragraph3_characterization (noCheck : FactStatus) (carry : FactStatus) (mail : FactStatus) (gains : Int) (serious : FactStatus) (range : FineRange) :
    ((article52Paragraph3.expected noCheck carry mail gains serious).fine = some range ↔
        ((noCheck = .established ∨ carry = .established) ∨ mail = .established) ∧ 0 ≤ gains ∧
          range = ⟨1 * gains, 5 * gains⟩) ∧
      ((article52Paragraph3.expected noCheck carry mail gains serious).firstTrigger = .established ↔
        (noCheck = .established ∨ carry = .established) ∨ mail = .established) ∧
      ((article52Paragraph3.expected noCheck carry mail gains serious).secondTrigger = .established ↔
        ((noCheck = .established ∨ carry = .established) ∨ mail = .established) ∧ serious = .established) := by
  simp [article52Paragraph3, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article53Paragraph1Protected :
    LegalModel (FactStatus → FactStatus → Int → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 53 "1"
        "违反本法第三十一条第一款、第四款规定，食用或者为食用非法购买本法规定保护的野生动物及其制品的，由县级以上人民政府野生动物保护主管部门和市场监督管理部门按照职责分工责令停止违法行为，没收野生动物及其制品，并处野生动物及其制品价值二倍以上二十倍以下罚款；"
     methods := [.literal]
     conclusion := "违反本法第三十一条第一款、第四款规定，食用或者为食用非法购买本法规定保护的野生动物及其制品任一确立时，触发责令停止违法行为、没收野生动物及其制品，并处价值二倍以上二十倍以下罚款。"
     scopeNote := "只核第53条第1款前半句罚款区间与停止、没收两项触发；食用与为食用非法购买逐项独立入参，价值负值为非法输入且不污染触发，本款后半句与刑事责任见 article53Paragraph1Other。"
     externalFacts := ["是否违反本法第三十一条第一款、第四款规定食用本法规定保护的野生动物及其制品",
       "是否违反本法第三十一条第一款、第四款规定为食用非法购买本法规定保护的野生动物及其制品",
       "野生动物及其制品价值（整数分）"] },
   fun eat buyForEat value =>
     let conduct := eat.or buyForEat
     ⟨multipleFine conduct value 2 20, conduct, conduct⟩⟩

theorem article53Paragraph1Protected_established :
    (article53Paragraph1Protected.expected .established .established 1000000).fine = some ⟨2000000, 20000000⟩ ∧
      (article53Paragraph1Protected.expected .established .established 1000000).firstTrigger = .established ∧
      (article53Paragraph1Protected.expected .established .established 1000000).secondTrigger = .established := by
  decide

theorem article53Paragraph1Protected_gates :
    (article53Paragraph1Protected.expected .undetermined .undetermined 1000000).fine = none ∧
      (article53Paragraph1Protected.expected .negated .negated 1000000).fine = none ∧
      (article53Paragraph1Protected.expected .established .established (-1)).fine = none ∧
      (article53Paragraph1Protected.expected .undetermined .undetermined 1000000).firstTrigger = .undetermined ∧
      (article53Paragraph1Protected.expected .negated .negated 1000000).firstTrigger = .negated ∧
      (article53Paragraph1Protected.expected .established .established (-1)).firstTrigger = .established ∧
      (article53Paragraph1Protected.expected .undetermined .undetermined 1000000).secondTrigger = .undetermined ∧
      (article53Paragraph1Protected.expected .negated .negated 1000000).secondTrigger = .negated ∧
      (article53Paragraph1Protected.expected .established .established (-1)).secondTrigger = .established := by
  decide

theorem article53Paragraph1Protected_characterization (eat : FactStatus) (buyForEat : FactStatus) (value : Int) (range : FineRange) :
    ((article53Paragraph1Protected.expected eat buyForEat value).fine = some range ↔
        (eat = .established ∨ buyForEat = .established) ∧ 0 ≤ value ∧
          range = ⟨2 * value, 20 * value⟩) ∧
      ((article53Paragraph1Protected.expected eat buyForEat value).firstTrigger = .established ↔
        eat = .established ∨ buyForEat = .established) ∧
      ((article53Paragraph1Protected.expected eat buyForEat value).secondTrigger = .established ↔
        eat = .established ∨ buyForEat = .established) := by
  simp [article53Paragraph1Protected, multipleFine_eq_some_iff, factStatus_or_established_iff]

@[legal_model] def article53Paragraph1Other :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 53 "1"
        "食用或者为食用非法购买其他陆生野生动物及其制品的，责令停止违法行为，给予批评教育，没收野生动物及其制品，情节严重的，并处野生动物及其制品价值一倍以上五倍以下罚款；构成犯罪的，依法追究刑事责任"
     methods := [.literal]
     conclusion := "食用或者为食用非法购买其他陆生野生动物及其制品任一确立时，触发责令停止违法行为、给予批评教育、没收野生动物及其制品；情节严重的并处价值一倍以上五倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第53条第1款后半句情节严重门控的罚款区间与停止批评教育没收、刑事责任两项触发；食用与为食用非法购买逐项独立入参，情节严重未定不污染第一项触发，价值负值为非法输入。"
     externalFacts := ["是否食用其他陆生野生动物及其制品",
       "是否为食用非法购买其他陆生野生动物及其制品",
       "是否情节严重",
       "野生动物及其制品价值（整数分）",
       "是否构成犯罪"] },
   fun eat buyForEat serious value crime =>
     let conduct := eat.or buyForEat
     ⟨multipleFine (conduct.and serious) value 1 5, conduct, conduct.and crime⟩⟩

theorem article53Paragraph1Other_established :
    (article53Paragraph1Other.expected .established .established .established 1000000 .established).fine = some ⟨1000000, 5000000⟩ ∧
      (article53Paragraph1Other.expected .established .established .established 1000000 .established).firstTrigger = .established ∧
      (article53Paragraph1Other.expected .established .established .established 1000000 .established).secondTrigger = .established := by
  decide

theorem article53Paragraph1Other_gates :
    (article53Paragraph1Other.expected .undetermined .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article53Paragraph1Other.expected .negated .negated .negated 1000000 .negated).fine = none ∧
      (article53Paragraph1Other.expected .established .established .established (-1) .established).fine = none ∧
      (article53Paragraph1Other.expected .undetermined .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article53Paragraph1Other.expected .negated .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article53Paragraph1Other.expected .established .established .established (-1) .established).firstTrigger = .established ∧
      (article53Paragraph1Other.expected .undetermined .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article53Paragraph1Other.expected .negated .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article53Paragraph1Other.expected .established .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article53Paragraph1Other_characterization (eat : FactStatus) (buyForEat : FactStatus) (serious : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article53Paragraph1Other.expected eat buyForEat serious value crime).fine = some range ↔
        ((eat = .established ∨ buyForEat = .established) ∧ serious = .established) ∧ 0 ≤ value ∧
          range = ⟨1 * value, 5 * value⟩) ∧
      ((article53Paragraph1Other.expected eat buyForEat serious value crime).firstTrigger = .established ↔
        eat = .established ∨ buyForEat = .established) ∧
      ((article53Paragraph1Other.expected eat buyForEat serious value crime).secondTrigger = .established ↔
        (eat = .established ∨ buyForEat = .established) ∧ crime = .established) := by
  simp [article53Paragraph1Other, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article53Paragraph2Protected :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 53 "2"
        "违反本法第三十一条第三款规定，生产、经营使用本法规定保护的野生动物及其制品制作的食品的，由县级以上人民政府野生动物保护主管部门和市场监督管理部门按照职责分工责令停止违法行为，没收野生动物及其制品和违法所得，责令关闭违法经营场所，并处违法所得十五倍以上三十倍以下罚款；"
     methods := [.literal]
     conclusion := "违反本法第三十一条第三款规定，生产或者经营使用本法规定保护的野生动物及其制品制作的食品任一确立时，触发责令停止违法行为、没收野生动物及其制品和违法所得、责令关闭违法经营场所，并处违法所得十五倍以上三十倍以下罚款。"
     scopeNote := "只核第53条第2款前半句罚款区间与停止没收关闭触发；生产与经营逐项独立入参，违法所得负值为非法输入且不污染触发，本款后半句与刑事责任见 article53Paragraph2Other。"
     externalFacts := ["是否违反本法第三十一条第三款规定生产使用本法规定保护的野生动物及其制品制作的食品",
       "是否违反本法第三十一条第三款规定经营使用本法规定保护的野生动物及其制品制作的食品",
       "违法所得（整数分）"] },
   fun produce operate gains =>
     let conduct := produce.or operate
     ⟨multipleFine conduct gains 15 30, conduct⟩⟩

theorem article53Paragraph2Protected_established :
    (article53Paragraph2Protected.expected .established .established 1000000).fine = some ⟨15000000, 30000000⟩ ∧
      (article53Paragraph2Protected.expected .established .established 1000000).trigger = .established := by
  decide

theorem article53Paragraph2Protected_gates :
    (article53Paragraph2Protected.expected .undetermined .undetermined 1000000).fine = none ∧
      (article53Paragraph2Protected.expected .negated .negated 1000000).fine = none ∧
      (article53Paragraph2Protected.expected .established .established (-1)).fine = none ∧
      (article53Paragraph2Protected.expected .undetermined .undetermined 1000000).trigger = .undetermined ∧
      (article53Paragraph2Protected.expected .negated .negated 1000000).trigger = .negated ∧
      (article53Paragraph2Protected.expected .established .established (-1)).trigger = .established := by
  decide

theorem article53Paragraph2Protected_characterization (produce : FactStatus) (operate : FactStatus) (gains : Int) (range : FineRange) :
    ((article53Paragraph2Protected.expected produce operate gains).fine = some range ↔
        (produce = .established ∨ operate = .established) ∧ 0 ≤ gains ∧
          range = ⟨15 * gains, 30 * gains⟩) ∧
      ((article53Paragraph2Protected.expected produce operate gains).trigger = .established ↔
        produce = .established ∨ operate = .established) := by
  simp [article53Paragraph2Protected, multipleFine_eq_some_iff, factStatus_or_established_iff]

@[legal_model] def article53Paragraph2Other :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 53 "2"
        "生产、经营使用其他陆生野生动物及其制品制作的食品的，给予批评教育，没收野生动物及其制品和违法所得，情节严重的，并处违法所得一倍以上十倍以下罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "生产或者经营使用其他陆生野生动物及其制品制作的食品任一确立时，触发给予批评教育、没收野生动物及其制品和违法所得；情节严重的并处违法所得一倍以上十倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第53条第2款后半句情节严重门控的罚款区间与批评教育没收、刑事责任两项触发；生产与经营逐项独立入参，情节严重未定不污染第一项触发，违法所得负值为非法输入。"
     externalFacts := ["是否生产使用其他陆生野生动物及其制品制作的食品",
       "是否经营使用其他陆生野生动物及其制品制作的食品",
       "是否情节严重",
       "违法所得（整数分）",
       "是否构成犯罪"] },
   fun produce operate serious gains crime =>
     let conduct := produce.or operate
     ⟨multipleFine (conduct.and serious) gains 1 10, conduct, conduct.and crime⟩⟩

theorem article53Paragraph2Other_established :
    (article53Paragraph2Other.expected .established .established .established 1000000 .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article53Paragraph2Other.expected .established .established .established 1000000 .established).firstTrigger = .established ∧
      (article53Paragraph2Other.expected .established .established .established 1000000 .established).secondTrigger = .established := by
  decide

theorem article53Paragraph2Other_gates :
    (article53Paragraph2Other.expected .undetermined .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article53Paragraph2Other.expected .negated .negated .negated 1000000 .negated).fine = none ∧
      (article53Paragraph2Other.expected .established .established .established (-1) .established).fine = none ∧
      (article53Paragraph2Other.expected .undetermined .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article53Paragraph2Other.expected .negated .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article53Paragraph2Other.expected .established .established .established (-1) .established).firstTrigger = .established ∧
      (article53Paragraph2Other.expected .undetermined .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article53Paragraph2Other.expected .negated .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article53Paragraph2Other.expected .established .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article53Paragraph2Other_characterization (produce : FactStatus) (operate : FactStatus) (serious : FactStatus) (gains : Int) (crime : FactStatus) (range : FineRange) :
    ((article53Paragraph2Other.expected produce operate serious gains crime).fine = some range ↔
        ((produce = .established ∨ operate = .established) ∧ serious = .established) ∧ 0 ≤ gains ∧
          range = ⟨1 * gains, 10 * gains⟩) ∧
      ((article53Paragraph2Other.expected produce operate serious gains crime).firstTrigger = .established ↔
        produce = .established ∨ operate = .established) ∧
      ((article53Paragraph2Other.expected produce operate serious gains crime).secondTrigger = .established ↔
        (produce = .established ∨ operate = .established) ∧ crime = .established) := by
  simp [article53Paragraph2Other, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 54 "1"
        "违反本法第三十二条规定，为出售、购买、利用野生动物及其制品或者禁止使用的猎捕工具发布广告的，依照《中华人民共和国广告法》的规定处罚。"
     methods := [.literal]
     conclusion := "违反本法第三十二条规定，为出售、购买、利用野生动物及其制品发布广告，或者为禁止使用的猎捕工具发布广告任一确立时，触发依照《中华人民共和国广告法》的规定处罚。"
     scopeNote := "只核第54条转致处罚触发；两类广告对象逐项独立入参，广告法的处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第三十二条规定为出售、购买、利用野生动物及其制品发布广告",
       "是否违反本法第三十二条规定为禁止使用的猎捕工具发布广告"] },
   fun animalAd toolAd =>
     animalAd.or toolAd⟩

theorem article54_established :
    article54.expected .established .established = .established := by
  decide

theorem article54_gates :
    article54.expected .undetermined .undetermined = .undetermined ∧
      article54.expected .negated .negated = .negated := by
  decide

theorem article54_characterization (animalAd : FactStatus) (toolAd : FactStatus) :
    (article54.expected animalAd toolAd = .established ↔
        animalAd = .established ∨ toolAd = .established) := by
  simp [article54, factStatus_or_established_iff]

@[legal_model] def article56 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 56 "1"
        "违反本法第三十七条规定，进出口野生动物及其制品的，由海关、公安机关、海警机构依照法律、行政法规和国家有关规定处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第三十七条规定进出口野生动物及其制品时，触发由海关、公安机关、海警机构依照法律、行政法规和国家有关规定处罚；构成犯罪另触发刑事责任。"
     scopeNote := "只核第56条转致处罚与刑事责任两项触发；被转致规定的处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第三十七条规定进出口野生动物及其制品",
       "是否构成犯罪"] },
   fun conduct crime =>
     ⟨conduct, conduct.and crime⟩⟩

theorem article56_established :
    (article56.expected .established .established).firstTrigger = .established ∧
      (article56.expected .established .established).secondTrigger = .established := by
  decide

theorem article56_gates :
    (article56.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article56.expected .negated .negated).firstTrigger = .negated ∧
      (article56.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article56.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article56_characterization (conduct : FactStatus) (crime : FactStatus) :
    ((article56.expected conduct crime).firstTrigger = .established ↔
        conduct = .established) ∧
      ((article56.expected conduct crime).secondTrigger = .established ↔
        conduct = .established ∧ crime = .established) := by
  simp [article56, factStatus_and_established_iff]

@[legal_model] def article57 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 57 "1"
        "违反本法第三十八条规定，向境外机构或者人员提供我国特有的野生动物遗传资源的，由县级以上人民政府野生动物保护主管部门没收野生动物及其制品和违法所得，并处野生动物及其制品价值或者违法所得一倍以上五倍以下罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第三十八条规定，向境外机构或者向境外人员提供我国特有的野生动物遗传资源任一确立时，触发没收野生动物及其制品和违法所得，并处野生动物及其制品价值或者违法所得一倍以上五倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第57条罚款区间与没收、刑事责任两项触发；境外机构与境外人员逐项独立入参，罚款基数为价值或者违法所得、由外部核定后以整数分输入，基数选择口径待法学复核，负基数为非法输入且不污染触发。"
     externalFacts := ["是否违反本法第三十八条规定向境外机构提供我国特有的野生动物遗传资源",
       "是否违反本法第三十八条规定向境外人员提供我国特有的野生动物遗传资源",
       "野生动物及其制品价值或者违法所得（整数分）",
       "是否构成犯罪"] },
   fun toOrg toPerson base crime =>
     let conduct := toOrg.or toPerson
     ⟨multipleFine conduct base 1 5, conduct, conduct.and crime⟩⟩

theorem article57_established :
    (article57.expected .established .established 1000000 .established).fine = some ⟨1000000, 5000000⟩ ∧
      (article57.expected .established .established 1000000 .established).firstTrigger = .established ∧
      (article57.expected .established .established 1000000 .established).secondTrigger = .established := by
  decide

theorem article57_gates :
    (article57.expected .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article57.expected .negated .negated 1000000 .negated).fine = none ∧
      (article57.expected .established .established (-1) .established).fine = none ∧
      (article57.expected .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article57.expected .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article57.expected .established .established (-1) .established).firstTrigger = .established ∧
      (article57.expected .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article57.expected .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article57.expected .established .established (-1) .established).secondTrigger = .established := by
  decide

theorem article57_characterization (toOrg : FactStatus) (toPerson : FactStatus) (base : Int) (crime : FactStatus) (range : FineRange) :
    ((article57.expected toOrg toPerson base crime).fine = some range ↔
        (toOrg = .established ∨ toPerson = .established) ∧ 0 ≤ base ∧
          range = ⟨1 * base, 5 * base⟩) ∧
      ((article57.expected toOrg toPerson base crime).firstTrigger = .established ↔
        toOrg = .established ∨ toPerson = .established) ∧
      ((article57.expected toOrg toPerson base crime).secondTrigger = .established ↔
        (toOrg = .established ∨ toPerson = .established) ∧ crime = .established) := by
  simp [article57, multipleFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article58 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 58 "1"
        "违反本法第四十条第一款规定，从境外引进野生动物物种的，由县级以上人民政府野生动物保护主管部门没收所引进的野生动物，并处五万元以上五十万元以下罚款；未依法实施进境检疫的，依照《中华人民共和国进出境动植物检疫法》的规定处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第四十条第一款规定从境外引进野生动物物种时，触发没收所引进的野生动物，并处五万元以上五十万元以下罚款；未依法实施进境检疫另触发依照进出境动植物检疫法的规定处罚；构成犯罪另触发刑事责任。"
     scopeNote := "只核第58条罚款区间与没收、检疫转致、刑事责任三项触发；未依法实施进境检疫与构成犯罪为独立入参，被转致处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第四十条第一款规定从境外引进野生动物物种",
       "是否未依法实施进境检疫",
       "是否构成犯罪"] },
   fun conduct noQuarantine crime =>
     ⟨gatedFine conduct 5000000 50000000, conduct, conduct.and noQuarantine, conduct.and crime⟩⟩

theorem article58_established :
    (article58.expected .established .established .established).fine = some ⟨5000000, 50000000⟩ ∧
      (article58.expected .established .established .established).firstTrigger = .established ∧
      (article58.expected .established .established .established).secondTrigger = .established ∧
      (article58.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article58_gates :
    (article58.expected .undetermined .undetermined .undetermined).fine = none ∧
      (article58.expected .negated .negated .negated).fine = none ∧
      (article58.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article58.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article58.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article58.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article58.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article58.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article58_characterization (conduct : FactStatus) (noQuarantine : FactStatus) (crime : FactStatus) (range : FineRange) :
    ((article58.expected conduct noQuarantine crime).fine = some range ↔
        (conduct = .established) ∧ range = ⟨5000000, 50000000⟩) ∧
      ((article58.expected conduct noQuarantine crime).firstTrigger = .established ↔
        conduct = .established) ∧
      ((article58.expected conduct noQuarantine crime).secondTrigger = .established ↔
        conduct = .established ∧ noQuarantine = .established) ∧
      ((article58.expected conduct noQuarantine crime).thirdTrigger = .established ↔
        conduct = .established ∧ crime = .established) := by
  simp [article58, gatedFine_eq_some_iff, factStatus_and_established_iff]

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 59 "1"
        "违反本法第四十条第二款规定，将从境外引进的野生动物放生、丢弃的，由县级以上人民政府野生动物保护主管部门责令限期捕回，处一万元以上十万元以下罚款；逾期不捕回的，由有关野生动物保护主管部门代为捕回或者采取降低影响的措施，所需费用由被责令限期捕回者承担；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第四十条第二款规定，将从境外引进的野生动物放生或者丢弃任一确立时，触发责令限期捕回并处一万元以上十万元以下罚款；逾期不捕回另触发代为捕回或者采取降低影响的措施且费用由被责令限期捕回者承担；构成犯罪另触发刑事责任。"
     scopeNote := "只核第59条罚款区间与责令限期捕回、逾期代为处置并承担费用、刑事责任三项触发；放生与丢弃逐项独立入参，逾期未定不污染前两项中的责令与罚款。"
     externalFacts := ["是否违反本法第四十条第二款规定将从境外引进的野生动物放生",
       "是否违反本法第四十条第二款规定将从境外引进的野生动物丢弃",
       "是否逾期不捕回",
       "是否构成犯罪"] },
   fun release discard overdue crime =>
     let conduct := release.or discard
     ⟨gatedFine conduct 1000000 10000000, conduct, conduct.and overdue, conduct.and crime⟩⟩

theorem article59_established :
    (article59.expected .established .established .established .established).fine = some ⟨1000000, 10000000⟩ ∧
      (article59.expected .established .established .established .established).firstTrigger = .established ∧
      (article59.expected .established .established .established .established).secondTrigger = .established ∧
      (article59.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article59_gates :
    (article59.expected .undetermined .undetermined .undetermined .undetermined).fine = none ∧
      (article59.expected .negated .negated .negated .negated).fine = none ∧
      (article59.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article59.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article59.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article59.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article59.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article59.expected .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article59_characterization (release : FactStatus) (discard : FactStatus) (overdue : FactStatus) (crime : FactStatus) (range : FineRange) :
    ((article59.expected release discard overdue crime).fine = some range ↔
        (release = .established ∨ discard = .established) ∧ range = ⟨1000000, 10000000⟩) ∧
      ((article59.expected release discard overdue crime).firstTrigger = .established ↔
        release = .established ∨ discard = .established) ∧
      ((article59.expected release discard overdue crime).secondTrigger = .established ↔
        (release = .established ∨ discard = .established) ∧ overdue = .established) ∧
      ((article59.expected release discard overdue crime).thirdTrigger = .established ↔
        (release = .established ∨ discard = .established) ∧ crime = .established) := by
  simp [article59, gatedFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article60 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_008", "2023-05-01"⟩ 60 "1"
        "违反本法第四十二条第一款规定，伪造、变造、买卖、转让、租借有关证件、专用标识或者有关批准文件的，由县级以上人民政府野生动物保护主管部门没收违法证件、专用标识、有关批准文件和违法所得，并处五万元以上五十万元以下罚款；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法第四十二条第一款规定，伪造、变造、买卖、转让或者租借有关证件、专用标识或者有关批准文件任一确立时，触发没收违法证件、专用标识、有关批准文件和违法所得，并处五万元以上五十万元以下罚款；构成违反治安管理行为另触发治安管理处罚；构成犯罪另触发刑事责任。"
     scopeNote := "只核第60条罚款区间与没收、治安管理处罚、刑事责任三项触发；五类行为逐项独立入参且对象明示限定为有关证件、专用标识或者有关批准文件，治安管理处罚内容不在本结论内。"
     externalFacts := ["是否违反本法第四十二条第一款规定伪造有关证件、专用标识或者有关批准文件",
       "是否违反本法第四十二条第一款规定变造有关证件、专用标识或者有关批准文件",
       "是否违反本法第四十二条第一款规定买卖有关证件、专用标识或者有关批准文件",
       "是否违反本法第四十二条第一款规定转让有关证件、专用标识或者有关批准文件",
       "是否违反本法第四十二条第一款规定租借有关证件、专用标识或者有关批准文件",
       "是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun forge alter trade transfer rent publicOrder crime =>
     let conduct := (((forge.or alter).or trade).or transfer).or rent
     ⟨gatedFine conduct 5000000 50000000, conduct, conduct.and publicOrder, conduct.and crime⟩⟩

theorem article60_established :
    (article60.expected .established .established .established .established .established .established .established).fine = some ⟨5000000, 50000000⟩ ∧
      (article60.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article60.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article60.expected .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article60_gates :
    (article60.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fine = none ∧
      (article60.expected .negated .negated .negated .negated .negated .negated .negated).fine = none ∧
      (article60.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article60.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article60.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article60.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article60.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article60.expected .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article60_characterization (forge : FactStatus) (alter : FactStatus) (trade : FactStatus) (transfer : FactStatus) (rent : FactStatus) (publicOrder : FactStatus) (crime : FactStatus) (range : FineRange) :
    ((article60.expected forge alter trade transfer rent publicOrder crime).fine = some range ↔
        ((((forge = .established ∨ alter = .established) ∨ trade = .established) ∨ transfer = .established) ∨ rent = .established) ∧ range = ⟨5000000, 50000000⟩) ∧
      ((article60.expected forge alter trade transfer rent publicOrder crime).firstTrigger = .established ↔
        (((forge = .established ∨ alter = .established) ∨ trade = .established) ∨ transfer = .established) ∨ rent = .established) ∧
      ((article60.expected forge alter trade transfer rent publicOrder crime).secondTrigger = .established ↔
        (((( forge = .established ∨ alter = .established) ∨ trade = .established) ∨ transfer = .established) ∨ rent = .established) ∧ publicOrder = .established) ∧
      ((article60.expected forge alter trade transfer rent publicOrder crime).thirdTrigger = .established ↔
        (((( forge = .established ∨ alter = .established) ∨ trade = .established) ∨ transfer = .established) ∨ rent = .established) ∧ crime = .established) := by
  simp [article60, gatedFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Ecology.WildlifeProtection.PenaltyTiers
