import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第28、29条第3款、30条第2款、31、33、35、36、37条 · 救济、监督、罚款档次与处罚触发

2021年4月29日第五次修正并施行本（版本键2021-04-29，
与既有 ImportExportInspection 模块一致），全法共39条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S008）；镜像将条件与处置
分字段存放的条文，引文按条件与处置字段拼合的完整
原文核对，待语料修复后复核。

本专题只核八处：第28条对复验结论或者处罚决定不服
申请行政复议、提起诉讼；第29条第3款商检工作人员
不得滥用职权、谋取私利；第30条第2款主要岗位职责
权限明确、相互分离、相互制约；第31条控告、检举与
收到机关查处、保密；第33条进出口掺杂掺假、以假
充真、以次充好或者以不合格冒充合格商品的责令停止
进口或者出口、没收违法所得、货值金额百分之五十
以上三倍以下罚款与刑事责任；第35条工作人员泄露
商业秘密的行政处分、没收违法所得与刑事责任；
第36条工作人员滥用职权故意刁难、徇私舞弊伪造检验
结果或者玩忽职守延误检验出证的行政处分与刑事责任；
第37条商检机构和其他检验机构依照国家有关规定
收取费用。

既有登记第3、5、8、11、12、13、15、16、17、18、
19、21、22、25、26、27、32、34条不重证，故第32条
擅自销售使用或者出口罚款、第34条伪造变造买卖盗窃
商检单证等处罚不在本专题内。第38条实施条例授权与
第39条施行不在本专题内，施行条款不另写本地日期
比较。

金额约定：货值金额与罚款区间均以整数分计、档次含
本数。百分之五十下限取不低于货值金额一半的最小
整数分（货值101分时下限51分），奇数分取整口径待
法学复核。负货值金额为非法输入，只使依赖该金额的
罚款区间无结果，不污染责令停止、没收、刑事责任等
不依赖金额的触发。并列行为、并列主体、并列对象
逐项独立入参；有违法所得、构成犯罪等附加事实未定
时只影响依赖该事实的结论，强三值析取中任一分支
确立时结论即确立，不把未定当作否定。多项结论依次
对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.PenaltyTiers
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

/-- 三项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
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

@[legal_auxiliary "货值金额百分之五十以上三倍以下罚款，下限取不低于一半的最小整数分，负货值为非法输入无结果"]
def percentFine (status : FactStatus) (value : Int) :
    Option FineRange :=
  if value < 0 then none
  else gatedFine status ((value + 1) / 2) (3 * value)

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "百分之五十至三倍罚款有结果的充要条件，含负货值非法输入拦截"]
theorem percentFine_eq_some_iff {status : FactStatus}
    {value : Int} {range : FineRange} :
    percentFine status value = some range ↔
      status = .established ∧ 0 ≤ value ∧
        range = ⟨(value + 1) / 2, 3 * value⟩ := by
  by_cases hneg : value < 0
  · simp only [percentFine, ite_eq_left hneg, reduceCtorEq, false_iff]
    omega
  · simp only [percentFine, ite_eq_right hneg, gatedFine_eq_some_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article28 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 28 "1"
        "当事人对商检机构、国家商检部门作出的复验结论不服或者对商检机构作出的处罚决定不服的，可以依法申请行政复议，也可以依法向人民法院提起诉讼。"
     methods := [.literal]
     conclusion := "当事人对商检机构、国家商检部门作出的复验结论不服，或者对商检机构作出的处罚决定不服任一确立时，既可依法申请行政复议，也可依法向人民法院提起诉讼。"
     scopeNote := "只核第28条申请行政复议与提起诉讼两项救济触发，依次为第一、第二项结论；两类不服对象逐项独立入参，复议与诉讼的程序、期限不在本结论内。"
     externalFacts := ["当事人是否对商检机构、国家商检部门作出的复验结论不服",
       "当事人是否对商检机构作出的处罚决定不服"] },
   fun dissatisfiedRetest dissatisfiedPenalty =>
     let dissatisfied := dissatisfiedRetest.or dissatisfiedPenalty
     ⟨dissatisfied, dissatisfied⟩⟩

theorem article28_established :
    (article28.expected .established .established).firstTrigger = .established ∧
      (article28.expected .established .established).secondTrigger = .established := by
  decide

theorem article28_gates :
    (article28.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article28.expected .negated .negated).firstTrigger = .negated ∧
      (article28.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article28.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article28_characterization (dissatisfiedRetest : FactStatus) (dissatisfiedPenalty : FactStatus) :
    ((article28.expected dissatisfiedRetest dissatisfiedPenalty).firstTrigger = .established ↔
        dissatisfiedRetest = .established ∨ dissatisfiedPenalty = .established) ∧
      ((article28.expected dissatisfiedRetest dissatisfiedPenalty).secondTrigger = .established ↔
        dissatisfiedRetest = .established ∨ dissatisfiedPenalty = .established) := by
  simp [article28, factStatus_or_established_iff]

@[legal_model] def article29Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 29 "3"
        "商检工作人员必须忠于职守，文明服务，遵守职业道德，不得滥用职权，谋取私利。"
     methods := [.literal]
     conclusion := "商检工作人员滥用职权或者谋取私利任一确立时，触发违反本款不得滥用职权、谋取私利的禁止性规定。"
     scopeNote := "只核第29条第3款禁止性规定违反触发；滥用职权与谋取私利逐项独立入参，忠于职守、文明服务、遵守职业道德的积极义务不在本结论内，违反的处分后果见第36条模型。"
     externalFacts := ["商检工作人员是否滥用职权",
       "商检工作人员是否谋取私利"] },
   fun abusePower seekPrivateGain =>
     abusePower.or seekPrivateGain⟩

theorem article29Paragraph3_established :
    article29Paragraph3.expected .established .established = .established := by
  decide

theorem article29Paragraph3_gates :
    article29Paragraph3.expected .undetermined .undetermined = .undetermined ∧
      article29Paragraph3.expected .negated .negated = .negated := by
  decide

theorem article29Paragraph3_characterization (abusePower : FactStatus) (seekPrivateGain : FactStatus) :
    (article29Paragraph3.expected abusePower seekPrivateGain = .established ↔
        abusePower = .established ∨ seekPrivateGain = .established) := by
  simp [article29Paragraph3, factStatus_or_established_iff]

@[legal_model] def article30Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 30 "2"
        "商检机构内部负责受理报检、检验、出证放行等主要岗位的职责权限应当明确，并相互分离、相互制约。"
     methods := [.literal]
     conclusion := "商检机构内部负责受理报检、检验、出证放行等主要岗位的职责权限明确、相互分离且相互制约三者均确立时，触发本款内部岗位设置要求已满足。"
     scopeNote := "只核第30条第2款主要岗位设置要求满足触发；职责权限明确、相互分离、相互制约逐项独立入参，任一未确立时不编码为已违反，只保留未满足本款合取要求。"
     externalFacts := ["商检机构内部主要岗位的职责权限是否明确",
       "主要岗位是否相互分离",
       "主要岗位是否相互制约"] },
   fun dutiesClear postsSeparated postsConstrained =>
     (dutiesClear.and postsSeparated).and postsConstrained⟩

theorem article30Paragraph2_established :
    article30Paragraph2.expected .established .established .established = .established := by
  decide

theorem article30Paragraph2_gates :
    article30Paragraph2.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article30Paragraph2.expected .negated .negated .negated = .negated := by
  decide

theorem article30Paragraph2_characterization (dutiesClear : FactStatus) (postsSeparated : FactStatus) (postsConstrained : FactStatus) :
    (article30Paragraph2.expected dutiesClear postsSeparated postsConstrained = .established ↔
        (dutiesClear = .established ∧ postsSeparated = .established) ∧ postsConstrained = .established) := by
  simp [article30Paragraph2, factStatus_and_established_iff]

@[legal_model] def article31 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 31 "1"
        "任何单位和个人均有权对国家商检部门、商检机构及其工作人员的违法、违纪行为进行控告、检举。收到控告、检举的机关应当依法按照职责分工及时查处，并为控告人、检举人保密。"
     methods := [.literal]
     conclusion := "收到对国家商检部门、商检机构及其工作人员违法、违纪行为的控告或者检举任一确立时，收到机关触发依法按照职责分工及时查处，并触发为控告人、检举人保密。"
     scopeNote := "只核第31条及时查处与保密两项触发，依次为第一、第二项结论；控告与检举逐项独立入参，任何单位和个人均有权控告、检举的权利本身不在本结论内，职责分工的具体划分不在本结论内。"
     externalFacts := ["是否收到对国家商检部门、商检机构及其工作人员违法、违纪行为的控告",
       "是否收到对国家商检部门、商检机构及其工作人员违法、违纪行为的检举"] },
   fun accusationReceived reportReceived =>
     let received := accusationReceived.or reportReceived
     ⟨received, received⟩⟩

theorem article31_established :
    (article31.expected .established .established).firstTrigger = .established ∧
      (article31.expected .established .established).secondTrigger = .established := by
  decide

theorem article31_gates :
    (article31.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article31.expected .negated .negated).firstTrigger = .negated ∧
      (article31.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article31.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article31_characterization (accusationReceived : FactStatus) (reportReceived : FactStatus) :
    ((article31.expected accusationReceived reportReceived).firstTrigger = .established ↔
        accusationReceived = .established ∨ reportReceived = .established) ∧
      ((article31.expected accusationReceived reportReceived).secondTrigger = .established ↔
        accusationReceived = .established ∨ reportReceived = .established) := by
  simp [article31, factStatus_or_established_iff]

@[legal_model] def article33 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 33 "1"
        "进口或者出口属于掺杂掺假、以假充真、以次充好的商品或者以不合格进出口商品冒充合格进出口商品的，由商检机构责令停止进口或者出口，没收违法所得，并处货值金额百分之五十以上三倍以下的罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "进口或者出口掺杂掺假、以假充真、以次充好商品，或者以不合格进出口商品冒充合格进出口商品任一确立时，触发责令停止进口或者出口、没收违法所得，并处货值金额百分之五十以上三倍以下罚款；构成犯罪另触发刑事责任。"
     scopeNote := "只核第33条罚款区间与责令停止进口或者出口、没收违法所得、刑事责任三项触发，依次为第一至第三项结论；四类商品逐项独立入参且每项明示限定为进口或者出口该类商品，货值金额以整数分计、负值为非法输入，百分之五十下限取不低于货值一半的最小整数分，奇数分取整口径待法学复核，负货值不污染三项触发。"
     externalFacts := ["是否进口或者出口掺杂掺假的商品",
       "是否进口或者出口以假充真的商品",
       "是否进口或者出口以次充好的商品",
       "是否以不合格进出口商品冒充合格进出口商品",
       "货值金额（整数分）",
       "是否构成犯罪"] },
   fun adulterated fake inferior misrepresented value crime =>
     let conduct := ((adulterated.or fake).or inferior).or misrepresented
     ⟨percentFine conduct value, conduct, conduct, conduct.and crime⟩⟩

theorem article33_established :
    (article33.expected .established .established .established .established 1000000 .established).fine = some ⟨500000, 3000000⟩ ∧
      (article33.expected .established .established .established .established 101 .established).fine = some ⟨51, 303⟩ ∧
      (article33.expected .established .established .established .established 1000000 .established).firstTrigger = .established ∧
      (article33.expected .established .established .established .established 1000000 .established).secondTrigger = .established ∧
      (article33.expected .established .established .established .established 1000000 .established).thirdTrigger = .established := by
  decide

theorem article33_gates :
    (article33.expected .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).fine = none ∧
      (article33.expected .negated .negated .negated .negated 1000000 .negated).fine = none ∧
      (article33.expected .established .established .established .established (-1) .established).fine = none ∧
      (article33.expected .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).firstTrigger = .undetermined ∧
      (article33.expected .negated .negated .negated .negated 1000000 .negated).firstTrigger = .negated ∧
      (article33.expected .established .established .established .established (-1) .established).firstTrigger = .established ∧
      (article33.expected .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).secondTrigger = .undetermined ∧
      (article33.expected .negated .negated .negated .negated 1000000 .negated).secondTrigger = .negated ∧
      (article33.expected .established .established .established .established (-1) .established).secondTrigger = .established ∧
      (article33.expected .undetermined .undetermined .undetermined .undetermined 1000000 .undetermined).thirdTrigger = .undetermined ∧
      (article33.expected .negated .negated .negated .negated 1000000 .negated).thirdTrigger = .negated ∧
      (article33.expected .established .established .established .established (-1) .established).thirdTrigger = .established := by
  decide

theorem article33_characterization (adulterated : FactStatus) (fake : FactStatus) (inferior : FactStatus) (misrepresented : FactStatus) (value : Int) (crime : FactStatus) (range : FineRange) :
    ((article33.expected adulterated fake inferior misrepresented value crime).fine = some range ↔
        (((adulterated = .established ∨ fake = .established) ∨ inferior = .established) ∨ misrepresented = .established) ∧ 0 ≤ value ∧ range = ⟨(value + 1) / 2, 3 * value⟩) ∧
      ((article33.expected adulterated fake inferior misrepresented value crime).firstTrigger = .established ↔
        ((adulterated = .established ∨ fake = .established) ∨ inferior = .established) ∨ misrepresented = .established) ∧
      ((article33.expected adulterated fake inferior misrepresented value crime).secondTrigger = .established ↔
        ((adulterated = .established ∨ fake = .established) ∨ inferior = .established) ∨ misrepresented = .established) ∧
      ((article33.expected adulterated fake inferior misrepresented value crime).thirdTrigger = .established ↔
        (((adulterated = .established ∨ fake = .established) ∨ inferior = .established) ∨ misrepresented = .established) ∧ crime = .established) := by
  simp [article33, percentFine_eq_some_iff, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article35 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 35 "1"
        "国家商检部门、商检机构的工作人员违反本法规定，泄露所知悉的商业秘密的，依法给予行政处分，有违法所得的，没收违法所得；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "国家商检部门、商检机构的工作人员违反本法规定泄露所知悉的商业秘密时，触发依法给予行政处分；有违法所得另触发没收违法所得，构成犯罪另触发刑事责任。"
     scopeNote := "只核第35条行政处分、没收违法所得、刑事责任三项触发，依次为第一至第三项结论；泄露行为明示限定为违反本法规定泄露所知悉的商业秘密，有违法所得与构成犯罪未定不污染行政处分触发，处分种类不在本结论内。"
     externalFacts := ["国家商检部门、商检机构的工作人员是否违反本法规定泄露所知悉的商业秘密",
       "是否有违法所得",
       "是否构成犯罪"] },
   fun leakSecret hasIllegalGains crime =>
     ⟨leakSecret, leakSecret.and hasIllegalGains, leakSecret.and crime⟩⟩

theorem article35_established :
    (article35.expected .established .established .established).firstTrigger = .established ∧
      (article35.expected .established .established .established).secondTrigger = .established ∧
      (article35.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article35_gates :
    (article35.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article35.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article35.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article35.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article35.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article35.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article35_characterization (leakSecret : FactStatus) (hasIllegalGains : FactStatus) (crime : FactStatus) :
    ((article35.expected leakSecret hasIllegalGains crime).firstTrigger = .established ↔
        leakSecret = .established) ∧
      ((article35.expected leakSecret hasIllegalGains crime).secondTrigger = .established ↔
        leakSecret = .established ∧ hasIllegalGains = .established) ∧
      ((article35.expected leakSecret hasIllegalGains crime).thirdTrigger = .established ↔
        leakSecret = .established ∧ crime = .established) := by
  simp [article35, factStatus_and_established_iff]

@[legal_model] def article36 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 36 "1"
        "国家商检部门、商检机构的工作人员滥用职权，故意刁难的，徇私舞弊，伪造检验结果的，或者玩忽职守，延误检验出证的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "国家商检部门、商检机构的工作人员滥用职权故意刁难、徇私舞弊伪造检验结果，或者玩忽职守延误检验出证任一确立时，触发依法给予行政处分；构成犯罪另触发刑事责任。"
     scopeNote := "只核第36条行政处分与刑事责任两项触发，依次为第一、第二项结论；三类工作人员行为逐项独立入参，处分种类不在本结论内。"
     externalFacts := ["国家商检部门、商检机构的工作人员是否滥用职权故意刁难",
       "国家商检部门、商检机构的工作人员是否徇私舞弊伪造检验结果",
       "国家商检部门、商检机构的工作人员是否玩忽职守延误检验出证",
       "是否构成犯罪"] },
   fun abuseObstruct favouritismForge neglectDelay crime =>
     let conduct := (abuseObstruct.or favouritismForge).or neglectDelay
     ⟨conduct, conduct.and crime⟩⟩

theorem article36_established :
    (article36.expected .established .established .established .established).firstTrigger = .established ∧
      (article36.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article36_gates :
    (article36.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article36.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article36.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article36.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article36_characterization (abuseObstruct : FactStatus) (favouritismForge : FactStatus) (neglectDelay : FactStatus) (crime : FactStatus) :
    ((article36.expected abuseObstruct favouritismForge neglectDelay crime).firstTrigger = .established ↔
        (abuseObstruct = .established ∨ favouritismForge = .established) ∨ neglectDelay = .established) ∧
      ((article36.expected abuseObstruct favouritismForge neglectDelay crime).secondTrigger = .established ↔
        ((abuseObstruct = .established ∨ favouritismForge = .established) ∨ neglectDelay = .established) ∧ crime = .established) := by
  simp [article36, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article37 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 37 "1"
        "商检机构和其他检验机构依照本法的规定实施检验和办理检验鉴定业务，依照国家有关规定收取费用。"
     methods := [.literal]
     conclusion := "商检机构或者其他检验机构依照本法的规定实施检验或者办理检验鉴定业务，且依照国家有关规定时，触发收取费用。"
     scopeNote := "只核第37条收取费用触发；商检机构与其他检验机构、实施检验与办理检验鉴定业务逐项独立入参，费用标准与国家有关规定的具体内容不在本结论内。"
     externalFacts := ["是否由商检机构实施或者办理",
       "是否由其他检验机构实施或者办理",
       "是否依照本法的规定实施检验",
       "是否依照本法的规定办理检验鉴定业务",
       "是否依照国家有关规定"] },
   fun byInspectionInstitution byOtherInstitution inspectionBusiness appraisalBusiness perStateRules =>
     ((byInspectionInstitution.or byOtherInstitution).and (inspectionBusiness.or appraisalBusiness)).and perStateRules⟩

theorem article37_established :
    article37.expected .established .established .established .established .established = .established := by
  decide

theorem article37_gates :
    article37.expected .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article37.expected .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article37_characterization (byInspectionInstitution : FactStatus) (byOtherInstitution : FactStatus) (inspectionBusiness : FactStatus) (appraisalBusiness : FactStatus) (perStateRules : FactStatus) :
    (article37.expected byInspectionInstitution byOtherInstitution inspectionBusiness appraisalBusiness perStateRules = .established ↔
        ((byInspectionInstitution = .established ∨ byOtherInstitution = .established) ∧ (inspectionBusiness = .established ∨ appraisalBusiness = .established)) ∧ perStateRules = .established) := by
  simp [article37, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Economic.ImportExportInspection.PenaltyTiers
