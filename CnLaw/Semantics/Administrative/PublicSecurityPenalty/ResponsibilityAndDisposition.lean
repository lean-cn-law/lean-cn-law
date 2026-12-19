import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第12至23、25条 · 责任能力、从轻从重与不执行拘留、追究期限

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
既有登记仅第27条，不重证。

本专题只核十二条：第12条年龄分档；第13条精神病人、
智力残疾人责任能力；第14条盲人、又聋又哑的人裁量
资格；第15条第一款醉酒处罚；第16条分别决定、合并
执行与拘留二十日上限；第17条共同违反与教唆、胁迫、
诱骗；第18条单位违反的责任人员与他法单位处罚；
第19条制止不法侵害；第20条从轻、减轻或者不予处罚
六项情形；第21条自愿如实陈述从宽资格；第22条从重
处罚四项情形；第23条不执行行政拘留四类情形与例外；
第25条六个月追究期限与起算点。第10、11条处罚种类
与收缴追缴、第15条第二款保护性约束、第24条矫治
教育转致、第26条起分则不在本专题内。

第20、22、23条引文止于列举引入句，列举情形据镜像
条件字段逐项独立入参、不编造镜像外文字，在范围说明
中写明；第12、13、16至19条引文由镜像分句片段按
原文标点拼接，各分句逐字见镜像规范层。年龄以月整数、追究期限以半月整数入参
以刻画阈值两侧取值，负值保留未定、不落入否定分支。并列主体、并列行为、
并列处置逐项独立入参；合取与析取为强克莱尼语义，
任一析取分支确立时析取即确立，未定只在可能影响
结果时传播、不塌陷为否定、也不污染无关结论。
多项结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.ResponsibilityAndDisposition
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值否定确证条件，供制止行为与期限起算分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

@[legal_model] def article12 :
    LegalModel (Int → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 12, "1"⟩, "已满十四周岁不满十八周岁的人违反治安管理的，从轻或者减轻处罚；不满十四周岁的人违反治安管理的，不予处罚，但是应当责令其监护人严加管教。"⟩
     methods := [.literal]
     conclusion := "不满十四周岁违反治安管理的，不予处罚并责令监护人严加管教；已满十四周岁不满十八周岁违反治安管理的，从轻或者减轻处罚。恰满十四周岁落入从轻减轻档，恰满十八周岁两档均不适用。"
     scopeNote := "只核第12条不予处罚、责令监护人严加管教、从轻或者减轻处罚三项，依次为第一至第三项结论；年龄以月整数入参（十四周岁为168个月、十八周岁为216个月）以刻画阈值两侧月份，负月数保留未定、不落入否定分支，年龄认定与监护人管教内容不在本结论内。"
     externalFacts := ["行为人年龄（月）", "是否违反治安管理"] },
   fun ageMonths violation => if ageMonths < 0 then ⟨.undetermined, .undetermined, .undetermined⟩ else if ageMonths < 168 then ⟨violation, violation, .negated⟩ else if ageMonths < 216 then ⟨.negated, .negated, violation⟩ else ⟨.negated, .negated, .negated⟩⟩

theorem article12_established :
    (article12.expected 162 .established).firstTrigger = .established ∧
      (article12.expected 162 .established).secondTrigger = .established := by
  decide

theorem article12_gates :
    (article12.expected 167 .established).thirdTrigger = .negated ∧
      (article12.expected 168 .established).thirdTrigger = .established ∧
      (article12.expected 168 .established).firstTrigger = .negated ∧
      (article12.expected 215 .established).thirdTrigger = .established ∧
      (article12.expected 216 .established).firstTrigger = .negated ∧
      (article12.expected 216 .established).thirdTrigger = .negated ∧
      (article12.expected (-1) .established).firstTrigger = .undetermined ∧
      (article12.expected (-1) .negated).thirdTrigger = .undetermined := by
  decide

theorem article12_characterization (ageMonths : Int) (violation : FactStatus) (hage : 0 ≤ ageMonths) :
    ((article12.expected ageMonths violation).firstTrigger = .established ↔ (ageMonths < 168 ∧ violation = .established)) ∧
      ((article12.expected ageMonths violation).secondTrigger = .established ↔ (ageMonths < 168 ∧ violation = .established)) ∧
      ((article12.expected ageMonths violation).thirdTrigger = .established ↔ (168 ≤ ageMonths ∧ ageMonths < 216 ∧ violation = .established)) := by
  have h0 : ¬ ageMonths < 0 := by omega
  by_cases h14 : ageMonths < 168 <;> by_cases h18 : ageMonths < 216 <;> cases violation <;> simp [article12, h0, h14, h18] <;> omega

@[legal_model] def article13 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 13, "1"⟩, "精神病人、智力残疾人在不能辨认或者不能控制自己行为的时候违反治安管理的，不予处罚，但是应当责令其监护人加强看护管理和治疗。间歇性的精神病人在精神正常的时候违反治安管理的，应当给予处罚。尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人违反治安管理的，应当给予处罚，但是可以从轻或者减轻处罚。"⟩
     methods := [.literal]
     conclusion := "不能辨认或者不能控制自己行为时违反治安管理的，不予处罚并责令监护人加强看护管理和治疗；间歇性精神病人在精神正常时或者尚未完全丧失辨认控制能力者违反治安管理的，应当给予处罚，后者另可从轻或者减轻处罚。"
     scopeNote := "只核第13条不予处罚、责令监护人加强看护管理和治疗、应当给予处罚、可以从轻或者减轻处罚四项，依次为第一至第四项结论；不能辨认与不能控制逐项独立入参，辨认控制能力与精神状态认定不在本结论内。"
     externalFacts := ["精神病人、智力残疾人是否在不能辨认自己行为的时候违反治安管理", "精神病人、智力残疾人是否在不能控制自己行为的时候违反治安管理", "间歇性的精神病人是否在精神正常的时候违反治安管理", "尚未完全丧失辨认或者控制自己行为能力的精神病人、智力残疾人是否违反治安管理"] },
   fun cannotRecognize cannotControl intermittentNormal notFullyLost => ⟨(cannotRecognize.or cannotControl), (cannotRecognize.or cannotControl), (intermittentNormal.or notFullyLost), notFullyLost⟩⟩

theorem article13_established :
    (article13.expected .established .negated .negated .negated).firstTrigger = .established ∧
      (article13.expected .established .negated .negated .negated).secondTrigger = .established := by
  decide

theorem article13_gates :
    (article13.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article13.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article13.expected .negated .negated .established .negated).thirdTrigger = .established ∧
      (article13.expected .negated .negated .negated .established).fourthTrigger = .established := by
  decide

theorem article13_characterization (cannotRecognize : FactStatus) (cannotControl : FactStatus) (intermittentNormal : FactStatus) (notFullyLost : FactStatus) :
    ((article13.expected cannotRecognize cannotControl intermittentNormal notFullyLost).firstTrigger = .established ↔ (cannotRecognize = .established ∨ cannotControl = .established)) ∧
      ((article13.expected cannotRecognize cannotControl intermittentNormal notFullyLost).secondTrigger = .established ↔ (cannotRecognize = .established ∨ cannotControl = .established)) ∧
      ((article13.expected cannotRecognize cannotControl intermittentNormal notFullyLost).thirdTrigger = .established ↔ (intermittentNormal = .established ∨ notFullyLost = .established)) ∧
      ((article13.expected cannotRecognize cannotControl intermittentNormal notFullyLost).fourthTrigger = .established ↔ notFullyLost = .established) := by
  simp [article13, factStatus_or_established_iff]

@[legal_model] def article14 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 14, "1"⟩, "盲人或者又聋又哑的人违反治安管理的，可以从轻、减轻或者不予处罚。"⟩
     methods := [.literal]
     conclusion := "盲人或者又聋又哑的人违反治安管理的，可以从轻、减轻或者不予处罚；任一主体情形确立即取得该裁量资格。"
     scopeNote := "只核第14条可以从轻、减轻或者不予处罚的裁量资格触发；盲人与又聋又哑逐项独立入参，是否实际从轻、减轻或者不予处罚属裁量、不在本结论内，主体认定不在本结论内。"
     externalFacts := ["盲人是否违反治安管理", "又聋又哑的人是否违反治安管理"] },
   fun blindViolation deafMuteViolation => (blindViolation.or deafMuteViolation)⟩

theorem article14_established :
    article14.expected .established .negated = .established := by
  decide

theorem article14_gates :
    article14.expected .undetermined .undetermined = .undetermined ∧
      article14.expected .negated .negated = .negated ∧
      article14.expected .negated .established = .established := by
  decide

theorem article14_characterization (blindViolation : FactStatus) (deafMuteViolation : FactStatus) :
    (article14.expected blindViolation deafMuteViolation = .established ↔ (blindViolation = .established ∨ deafMuteViolation = .established)) := by
  simp [article14, factStatus_or_established_iff]

@[legal_model] def article15 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 15, "1"⟩, "醉酒的人违反治安管理的，应当给予处罚。"⟩
     methods := [.literal]
     conclusion := "醉酒的人违反治安管理的，应当给予处罚；醉酒状态不免除处罚。"
     scopeNote := "只核第15条第一款应当给予处罚触发；醉酒与违反治安管理分别入参、须同时确立，第二款保护性约束措施不在本专题内，醉酒认定不在本结论内。"
     externalFacts := ["行为人是否醉酒", "是否违反治安管理"] },
   fun intoxicated violation => (intoxicated.and violation)⟩

theorem article15_established :
    article15.expected .established .established = .established := by
  decide

theorem article15_gates :
    article15.expected .undetermined .undetermined = .undetermined ∧
      article15.expected .established .negated = .negated ∧
      article15.expected .negated .established = .negated := by
  decide

theorem article15_characterization (intoxicated : FactStatus) (violation : FactStatus) :
    (article15.expected intoxicated violation = .established ↔ (intoxicated = .established ∧ violation = .established)) := by
  simp [article15, factStatus_and_established_iff]

@[legal_model] def article16 :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 16, "1"⟩, "有两种以上违反治安管理行为的，分别决定，合并执行处罚。行政拘留处罚合并执行的，最长不超过二十日。"⟩
     methods := [.literal]
     conclusion := "有两种以上违反治安管理行为的，分别决定、合并执行处罚。"
     scopeNote := "只核第16条分别决定与合并执行两项，依次为第一、第二项结论；合并执行行政拘留二十日上限另由 article16DetentionCap 核对，行为种类计数认定不在本结论内。"
     externalFacts := ["是否有两种以上违反治安管理行为"] },
   fun twoOrMoreActs => ⟨twoOrMoreActs, twoOrMoreActs⟩⟩

theorem article16_established :
    (article16.expected .established).firstTrigger = .established ∧
      (article16.expected .established).secondTrigger = .established := by
  decide

theorem article16_gates :
    (article16.expected .undetermined).firstTrigger = .undetermined ∧
      (article16.expected .negated).secondTrigger = .negated := by
  decide

theorem article16_characterization (twoOrMoreActs : FactStatus) :
    ((article16.expected twoOrMoreActs).firstTrigger = .established ↔ twoOrMoreActs = .established) ∧
      ((article16.expected twoOrMoreActs).secondTrigger = .established ↔ twoOrMoreActs = .established) := by
  simp [article16]

@[legal_model] def article16DetentionCap :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 16, "1"⟩, "行政拘留处罚合并执行的，最长不超过二十日"⟩
     methods := [.literal]
     conclusion := "合并执行的行政拘留最长不超过二十日；恰达二十日在内，二十一日出界。"
     scopeNote := "只核第16条合并执行行政拘留的期限上限合规；合并执行总日数以整数日入参，负日数保留未定、不落入否定分支，单项拘留决定与合并计算过程不在本结论内。"
     externalFacts := ["合并执行的行政拘留总日数"] },
   fun totalDays => if totalDays < 0 then .undetermined else if totalDays ≤ 20 then .established else .negated⟩

theorem article16DetentionCap_established :
    article16DetentionCap.expected 20 = .established := by
  decide

theorem article16DetentionCap_gates :
    article16DetentionCap.expected 21 = .negated ∧
      article16DetentionCap.expected 0 = .established ∧
      article16DetentionCap.expected (-1) = .undetermined := by
  decide

theorem article16DetentionCap_characterization (totalDays : Int) (hdays : 0 ≤ totalDays) :
    (article16DetentionCap.expected totalDays = .established ↔ totalDays ≤ 20) := by
  have h : ¬ totalDays < 0 := by omega
  by_cases h1 : totalDays ≤ 20 <;> simp [article16DetentionCap, h, h1]

@[legal_model] def article17 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 17, "1"⟩, "共同违反治安管理的，根据行为人在违反治安管理行为中所起的作用，分别处罚。教唆、胁迫、诱骗他人违反治安管理的，按照其教唆、胁迫、诱骗的行为处罚。"⟩
     methods := [.literal]
     conclusion := "共同违反治安管理的，根据行为人所起作用分别处罚；教唆、胁迫或者诱骗他人违反治安管理的，按照其教唆、胁迫、诱骗的行为处罚。"
     scopeNote := "只核第17条分别处罚与按照教唆、胁迫、诱骗行为处罚两项，依次为第一、第二项结论；教唆、胁迫、诱骗逐项独立入参，所起作用认定与具体处罚不在本结论内。"
     externalFacts := ["是否共同违反治安管理", "是否教唆他人违反治安管理", "是否胁迫他人违反治安管理", "是否诱骗他人违反治安管理"] },
   fun jointViolation instigation coercion inducement => ⟨jointViolation, ((instigation.or coercion).or inducement)⟩⟩

theorem article17_established :
    (article17.expected .established .established .established .established).firstTrigger = .established ∧
      (article17.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article17_gates :
    (article17.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article17.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article17.expected .negated .negated .negated .established).secondTrigger = .established := by
  decide

theorem article17_characterization (jointViolation : FactStatus) (instigation : FactStatus) (coercion : FactStatus) (inducement : FactStatus) :
    ((article17.expected jointViolation instigation coercion inducement).firstTrigger = .established ↔ jointViolation = .established) ∧
      ((article17.expected jointViolation instigation coercion inducement).secondTrigger = .established ↔ (instigation = .established ∨ coercion = .established ∨ inducement = .established)) := by
  simp [article17, factStatus_or_established_iff, or_assoc]

@[legal_model] def article18 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 18, "1"⟩, "单位违反治安管理的，对其直接负责的主管人员和其他直接责任人员依照本法的规定处罚。其他法律、行政法规对同一行为规定给予单位处罚的，依照其规定处罚。"⟩
     methods := [.literal]
     conclusion := "单位违反治安管理的，对其直接负责的主管人员和其他直接责任人员依照本法规定处罚；其他法律、行政法规对同一行为规定给予单位处罚的，依照其规定处罚。"
     scopeNote := "只核第18条处罚直接负责的主管人员、处罚其他直接责任人员、依照其他法律行政法规对单位处罚三项，依次为第一至第三项结论；单位违反与他法单位处罚规定分别入参，责任人员认定与他法处罚内容不在本结论内。"
     externalFacts := ["单位是否违反治安管理", "其他法律、行政法规是否对同一行为规定给予单位处罚"] },
   fun unitViolation otherLawUnitPenalty => ⟨unitViolation, unitViolation, otherLawUnitPenalty⟩⟩

theorem article18_established :
    (article18.expected .established .established).firstTrigger = .established ∧
      (article18.expected .established .established).secondTrigger = .established ∧
      (article18.expected .established .established).thirdTrigger = .established := by
  decide

theorem article18_gates :
    (article18.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article18.expected .negated .negated).firstTrigger = .negated ∧
      (article18.expected .negated .established).thirdTrigger = .established := by
  decide

theorem article18_characterization (unitViolation : FactStatus) (otherLawUnitPenalty : FactStatus) :
    ((article18.expected unitViolation otherLawUnitPenalty).firstTrigger = .established ↔ unitViolation = .established) ∧
      ((article18.expected unitViolation otherLawUnitPenalty).secondTrigger = .established ↔ unitViolation = .established) ∧
      ((article18.expected unitViolation otherLawUnitPenalty).thirdTrigger = .established ↔ otherLawUnitPenalty = .established) := by
  simp [article18]

@[legal_model] def article19 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 19, "1"⟩, "为了免受正在进行的不法侵害而采取的制止行为，造成损害的，不属于违反治安管理行为，不受处罚。制止行为明显超过必要限度，造成较大损害的，依法给予处罚，但是应当减轻处罚；情节较轻的，不予处罚。"⟩
     methods := [.literal]
     conclusion := "为免受正在进行的不法侵害采取制止行为造成损害且未明显超过必要限度的，不属于违反治安管理行为、不受处罚；明显超过必要限度造成较大损害的，依法给予处罚但是应当减轻处罚，情节较轻的不予处罚。"
     scopeNote := "只核第19条不属于违反治安管理行为不受处罚、依法处罚但应当减轻处罚、情节较轻不予处罚三项，依次为第一至第三项结论；制止行为、明显超过必要限度、较大损害、情节较轻逐项独立入参，必要限度与损害程度认定不在本结论内。"
     externalFacts := ["是否为免受正在进行的不法侵害而采取制止行为并造成损害", "制止行为是否明显超过必要限度", "是否造成较大损害", "情节是否较轻"] },
   fun defensiveAct clearlyExcessive greaterDamage minorCircumstances => ⟨(defensiveAct.and clearlyExcessive.not), (clearlyExcessive.and greaterDamage), ((clearlyExcessive.and greaterDamage).and minorCircumstances)⟩⟩

theorem article19_established :
    (article19.expected .established .negated .negated .negated).firstTrigger = .established := by
  decide

theorem article19_gates :
    (article19.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article19.expected .established .established .established .negated).firstTrigger = .negated ∧
      (article19.expected .established .established .established .negated).secondTrigger = .established ∧
      (article19.expected .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article19_characterization (defensiveAct : FactStatus) (clearlyExcessive : FactStatus) (greaterDamage : FactStatus) (minorCircumstances : FactStatus) :
    ((article19.expected defensiveAct clearlyExcessive greaterDamage minorCircumstances).firstTrigger = .established ↔ (defensiveAct = .established ∧ clearlyExcessive = .negated)) ∧
      ((article19.expected defensiveAct clearlyExcessive greaterDamage minorCircumstances).secondTrigger = .established ↔ (clearlyExcessive = .established ∧ greaterDamage = .established)) ∧
      ((article19.expected defensiveAct clearlyExcessive greaterDamage minorCircumstances).thirdTrigger = .established ↔ (clearlyExcessive = .established ∧ greaterDamage = .established ∧ minorCircumstances = .established)) := by
  simp [article19, factStatus_and_established_iff, factStatus_not_established_iff, and_assoc]

@[legal_model] def article20 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 20, "1"⟩, "违反治安管理有下列情形之一的，从轻、减轻或者不予处罚"⟩
     methods := [.literal]
     conclusion := "违反治安管理有情节轻微、主动消除或者减轻违法后果、取得被侵害人谅解、出于他人胁迫或者诱骗、主动投案如实陈述、立功表现情形之一的，从轻、减轻或者不予处罚。"
     scopeNote := "只核第20条从轻、减轻或者不予处罚的资格触发；六项情形据仓库镜像条件字段逐项独立入参、任一确立即触发，引文止于列举引入句，是否实际从轻、减轻或者不予处罚属裁量、不在本结论内。"
     externalFacts := ["情节是否轻微", "是否主动消除或者减轻违法后果", "是否取得被侵害人谅解", "是否出于他人胁迫或者诱骗", "是否主动投案向公安机关如实陈述自己的违法行为", "是否有立功表现"] },
   fun minorSeverity eliminateConsequences victimForgiveness coercedOrInduced voluntarySurrender meritoriousService => ((((minorSeverity.or eliminateConsequences).or victimForgiveness).or coercedOrInduced).or voluntarySurrender).or meritoriousService⟩

theorem article20_established :
    article20.expected .negated .negated .established .negated .negated .negated = .established := by
  decide

theorem article20_gates :
    article20.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article20.expected .negated .negated .negated .negated .negated .negated = .negated ∧
      article20.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined = .established := by
  decide

theorem article20_characterization (minorSeverity : FactStatus) (eliminateConsequences : FactStatus) (victimForgiveness : FactStatus) (coercedOrInduced : FactStatus) (voluntarySurrender : FactStatus) (meritoriousService : FactStatus) :
    (article20.expected minorSeverity eliminateConsequences victimForgiveness coercedOrInduced voluntarySurrender meritoriousService = .established ↔ (minorSeverity = .established ∨ eliminateConsequences = .established ∨ victimForgiveness = .established ∨ coercedOrInduced = .established ∨ voluntarySurrender = .established ∨ meritoriousService = .established)) := by
  simp [article20, factStatus_or_established_iff, or_assoc]

@[legal_model] def article21 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 21, "1"⟩, "违反治安管理行为人自愿向公安机关如实陈述自己的违法行为，承认违法事实，愿意接受处罚的，可以依法从宽处理"⟩
     methods := [.literal]
     conclusion := "行为人自愿向公安机关如实陈述自己的违法行为、承认违法事实并愿意接受处罚的，可以依法从宽处理；三项须同时确立。"
     scopeNote := "只核第21条可以依法从宽处理的资格触发；自愿如实陈述、承认违法事实、愿意接受处罚逐项独立入参、合取门控，是否实际从宽及从宽幅度属裁量、不在本结论内。"
     externalFacts := ["是否自愿向公安机关如实陈述自己的违法行为", "是否承认违法事实", "是否愿意接受处罚"] },
   fun voluntaryTruthfulStatement acknowledgeFacts willingToAccept => ((voluntaryTruthfulStatement.and acknowledgeFacts).and willingToAccept)⟩

theorem article21_established :
    article21.expected .established .established .established = .established := by
  decide

theorem article21_gates :
    article21.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article21.expected .established .established .negated = .negated := by
  decide

theorem article21_characterization (voluntaryTruthfulStatement : FactStatus) (acknowledgeFacts : FactStatus) (willingToAccept : FactStatus) :
    (article21.expected voluntaryTruthfulStatement acknowledgeFacts willingToAccept = .established ↔ (voluntaryTruthfulStatement = .established ∧ acknowledgeFacts = .established ∧ willingToAccept = .established)) := by
  simp [article21, factStatus_and_established_iff, and_assoc]

@[legal_model] def article22 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 22, "1"⟩, "违反治安管理有下列情形之一的，从重处罚"⟩
     methods := [.literal]
     conclusion := "违反治安管理有较严重后果、教唆胁迫诱骗他人违反治安管理、对报案人控告人举报人证人打击报复、一年以内曾受过治安管理处罚情形之一的，从重处罚。"
     scopeNote := "只核第22条从重处罚触发；四项情形据仓库镜像条件字段逐项独立入参、任一确立即触发，引文止于列举引入句，从重幅度与一年以内期间起算认定不在本结论内。"
     externalFacts := ["是否有较严重后果", "是否教唆、胁迫、诱骗他人违反治安管理", "是否对报案人、控告人、举报人、证人打击报复", "是否一年以内曾受过治安管理处罚"] },
   fun seriousConsequences instigateCoerceInduce retaliation punishedWithinYear => (((seriousConsequences.or instigateCoerceInduce).or retaliation).or punishedWithinYear)⟩

theorem article22_established :
    article22.expected .negated .negated .negated .established = .established := by
  decide

theorem article22_gates :
    article22.expected .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article22.expected .negated .negated .negated .negated = .negated := by
  decide

theorem article22_characterization (seriousConsequences : FactStatus) (instigateCoerceInduce : FactStatus) (retaliation : FactStatus) (punishedWithinYear : FactStatus) :
    (article22.expected seriousConsequences instigateCoerceInduce retaliation punishedWithinYear = .established ↔ (seriousConsequences = .established ∨ instigateCoerceInduce = .established ∨ retaliation = .established ∨ punishedWithinYear = .established)) := by
  simp [article22, factStatus_or_established_iff, or_assoc]

@[legal_model] def article23NonExecution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 23, "1"⟩, "违反治安管理行为人有下列情形之一，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚"⟩
     methods := [.literal]
     conclusion := "已满十四周岁不满十六周岁、已满十六周岁不满十八周岁初次违反治安管理、七十周岁以上、怀孕或者哺乳自己不满一周岁婴儿的行为人，依照本法应当给予行政拘留处罚的，不执行行政拘留处罚。"
     scopeNote := "只核第23条第一款不执行行政拘留处罚触发；四类情形据仓库镜像条件字段逐项独立入参并与应当给予行政拘留处罚合取门控，年龄、初次、怀孕哺乳认定与第二款例外另由 article23Exception 核对。"
     externalFacts := ["是否依照本法应当给予行政拘留处罚", "是否已满十四周岁不满十六周岁", "是否已满十六周岁不满十八周岁且初次违反治安管理", "是否七十周岁以上", "是否怀孕或者哺乳自己不满一周岁婴儿"] },
   fun detentionApplicable age14To16 age16To18First over70 pregnantOrNursing => (detentionApplicable.and (((age14To16.or age16To18First).or over70).or pregnantOrNursing))⟩

theorem article23NonExecution_established :
    article23NonExecution.expected .established .negated .negated .negated .established = .established := by
  decide

theorem article23NonExecution_gates :
    article23NonExecution.expected .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article23NonExecution.expected .negated .established .negated .negated .negated = .negated ∧
      article23NonExecution.expected .established .negated .negated .negated .negated = .negated := by
  decide

theorem article23NonExecution_characterization (detentionApplicable : FactStatus) (age14To16 : FactStatus) (age16To18First : FactStatus) (over70 : FactStatus) (pregnantOrNursing : FactStatus) :
    (article23NonExecution.expected detentionApplicable age14To16 age16To18First over70 pregnantOrNursing = .established ↔ (detentionApplicable = .established ∧ (age14To16 = .established ∨ age16To18First = .established ∨ over70 = .established ∨ pregnantOrNursing = .established))) := by
  simp [article23NonExecution, factStatus_and_established_iff, factStatus_or_established_iff, or_assoc]

@[legal_model] def article23Exception :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 23, "2"⟩, "前款第一项、第二项、第三项规定的行为人违反治安管理情节严重、影响恶劣的，或者第一项、第三项规定的行为人在一年以内二次以上违反治安管理的，不受前款规定的限制"⟩
     methods := [.literal]
     conclusion := "第一至第三项行为人情节严重、影响恶劣的，或者第一、第三项行为人在一年以内二次以上违反治安管理的，不受不执行行政拘留规定的限制；第四项怀孕哺乳情形不在例外列举内。"
     scopeNote := "只核第23条第二款不受前款限制的例外触发；第一至第四项类别、情节严重影响恶劣、一年以内二次以上逐项独立入参，第四项单独确立不触发本例外，情节与次数期间认定不在本结论内。"
     externalFacts := ["是否属于前款第一项已满十四周岁不满十六周岁", "是否属于前款第二项已满十六周岁不满十八周岁初次违反治安管理", "是否属于前款第三项七十周岁以上", "是否属于前款第四项怀孕或者哺乳自己不满一周岁婴儿", "违反治安管理是否情节严重、影响恶劣", "是否在一年以内二次以上违反治安管理"] },
   fun item1 item2 item3 _item4 seriousBadImpact twiceWithinYear => ((((item1.or item2).or item3).and seriousBadImpact).or ((item1.or item3).and twiceWithinYear))⟩

theorem article23Exception_established :
    article23Exception.expected .negated .negated .established .negated .established .negated = .established := by
  decide

theorem article23Exception_gates :
    article23Exception.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article23Exception.expected .negated .negated .negated .established .established .established = .negated ∧
      article23Exception.expected .negated .established .negated .negated .negated .established = .negated ∧
      article23Exception.expected .established .negated .negated .negated .negated .established = .established := by
  decide

theorem article23Exception_characterization (item1 : FactStatus) (item2 : FactStatus) (item3 : FactStatus) (item4 : FactStatus) (seriousBadImpact : FactStatus) (twiceWithinYear : FactStatus) :
    (article23Exception.expected item1 item2 item3 item4 seriousBadImpact twiceWithinYear = .established ↔ (((item1 = .established ∨ item2 = .established ∨ item3 = .established) ∧ seriousBadImpact = .established) ∨ ((item1 = .established ∨ item3 = .established) ∧ twiceWithinYear = .established))) := by
  simp [article23Exception, factStatus_and_established_iff, factStatus_or_established_iff, or_assoc]

@[legal_model] def article25Limitation :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 25, "1"⟩, "违反治安管理行为在六个月以内没有被公安机关发现的，不再处罚。"⟩
     methods := [.literal]
     conclusion := "违反治安管理行为在六个月以内没有被公安机关发现的，不再处罚；发现时点超过六个月时不再处罚确立，恰在六个月时被发现不在此列。"
     scopeNote := "只核第25条第一款不再处罚的期间边界；以行为发生或者终了起算至被发现的半月数整数入参（六个月为12个半月），负数保留未定、不落入否定分支，六个月历法起算与发现认定不在本结论内、待法学复核。"
     externalFacts := ["自起算点至被公安机关发现的半月数"] },
   fun halfMonthsToDiscovery => if halfMonthsToDiscovery < 0 then .undetermined else if 12 < halfMonthsToDiscovery then .established else .negated⟩

theorem article25Limitation_established :
    article25Limitation.expected 13 = .established := by
  decide

theorem article25Limitation_gates :
    article25Limitation.expected 12 = .negated ∧
      article25Limitation.expected 11 = .negated ∧
      article25Limitation.expected (-1) = .undetermined := by
  decide

theorem article25Limitation_characterization (halfMonthsToDiscovery : Int) (hmonths : 0 ≤ halfMonthsToDiscovery) :
    (article25Limitation.expected halfMonthsToDiscovery = .established ↔ 12 < halfMonthsToDiscovery) := by
  have h : ¬ halfMonthsToDiscovery < 0 := by omega
  by_cases h1 : 12 < halfMonthsToDiscovery <;> simp [article25Limitation, h, h1]

@[legal_model] def article25Anchor :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 25, "2"⟩, "前款规定的期限，从违反治安管理行为发生之日起计算；违反治安管理行为有连续或者继续状态的，从行为终了之日起计算。"⟩
     methods := [.literal]
     conclusion := "追究期限一般从违反治安管理行为发生之日起计算；行为有连续或者继续状态的，从行为终了之日起计算。"
     scopeNote := "只核第25条第二款期限起算点分流两项，依次为从发生之日起计算、从终了之日起计算；连续与继续状态合并为单一外部事实入参，历法日期计算不在本结论内。"
     externalFacts := ["违反治安管理行为是否有连续或者继续状态"] },
   fun continuousOrContinuing => ⟨continuousOrContinuing.not, continuousOrContinuing⟩⟩

theorem article25Anchor_established :
    (article25Anchor.expected .negated).firstTrigger = .established := by
  decide

theorem article25Anchor_gates :
    (article25Anchor.expected .established).firstTrigger = .negated ∧
      (article25Anchor.expected .established).secondTrigger = .established ∧
      (article25Anchor.expected .undetermined).firstTrigger = .undetermined ∧
      (article25Anchor.expected .undetermined).secondTrigger = .undetermined := by
  decide

theorem article25Anchor_characterization (continuousOrContinuing : FactStatus) :
    ((article25Anchor.expected continuousOrContinuing).firstTrigger = .established ↔ continuousOrContinuing = .negated) ∧
      ((article25Anchor.expected continuousOrContinuing).secondTrigger = .established ↔ continuousOrContinuing = .established) := by
  simp [article25Anchor, factStatus_not_established_iff]

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.ResponsibilityAndDisposition
