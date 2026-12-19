import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第110、111、112、114、115、117、118、119、120条 · 法律责任触发、罚款幅度与处置分流

2022年6月24日修订、2023年1月1日起施行本（版本键
2023-01-01，与既有体育法专题一致），全法共122条。原文逐字
核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S025）。

本专题只核九条：第110条体育组织违反本法规定的责令改正、
警告、处分、限期停止活动、撤换主管人员与情节严重撤销登记；
第111条学校违反本法有关规定的责令改正与处分；第112条
运动员、教练员、裁判员弄虚作假等行为的处理、名单、没收与
一万元以上十万元以下罚款，以及利用体育赛事赌博的查处；
第114条侵占、破坏公共体育场地设施的制止、责令改正与实际
损失五倍以下罚款；第115条未经批准临时占用公共体育场地
设施的限期改正、逾期十万元以上五十万元以下罚款与没收；
第117条运动员违规使用兴奋剂的取消资格、取消成绩或者禁赛
处理；第118条组织、强迫等使运动员使用兴奋剂与向运动员
提供兴奋剂的没收、罚款与从业禁止；第119条民事责任、治安
管理处罚与刑事责任分流；第120条损害国家主权、安全、发展
利益和尊严时可以采取相应措施。既有登记第26、27、90、92、
95至98、102、106、113、116条不重证；第109条镜像未收列举
各项、第113条列举各项镜像未收、第121条办法制定与第122条
施行不在本专题内，施行条款不另写本地日期比较。

并列行为、并列主体、并列处置逐项独立入参；情节严重、逾期
未改正、构成犯罪等附加事实未定时只影响依赖该事实的结论，
未定不塌陷为否定、也不污染无关结论，强三值析取中任一分支
确立时结论即确立。罚款拟定额与实际损失以整数分入参：可以
处上限以下罚款的裁量性罚款零分表示不处罚款，区间罚款触发
确立时拟定额须落入区间、触发否定时只以零分合规，负数拟定
额与负数实际损失为非法输入保留未定。多项结论依次对应各
模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.Sports.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 1项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerSingle where
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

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

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

/-- 裁量性罚款拟定额（整数分）合规核对：零分表示不处罚款，
负数拟定额为非法输入保留未定，触发未定时正拟定额保留未定。 -/
@[legal_auxiliary "裁量性罚款拟定额合规核对，供实际损失倍数罚款模型共用"]
def optionalFineFits (trigger : FactStatus) (capFen proposalFen : Int) : FactStatus :=
  if proposalFen < 0 then .undetermined
  else if proposalFen = 0 then .established
  else match trigger with
    | .established => if proposalFen ≤ capFen then .established else .negated
    | .negated => .negated
    | .undetermined => .undetermined

@[legal_auxiliary "裁量性罚款拟定额合规确证条件，供刻画证明"]
theorem optionalFineFits_established_iff (trigger : FactStatus)
    (capFen proposalFen : Int) :
    optionalFineFits trigger capFen proposalFen = .established ↔
      0 ≤ proposalFen ∧
        (proposalFen = 0 ∨ (trigger = .established ∧ proposalFen ≤ capFen)) := by
  cases trigger <;> simp only [optionalFineFits] <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- 实际损失五倍以下罚款拟定额合规核对：负数实际损失为非法
输入保留未定且不污染其他结论，其余同裁量性罚款核对。 -/
@[legal_auxiliary "实际损失五倍以下罚款拟定额合规核对，供第114条罚款幅度模型使用"]
def lossMultipleFineFits (trigger : FactStatus) (actualLossFen proposalFen : Int) :
    FactStatus :=
  if actualLossFen < 0 then .undetermined
  else optionalFineFits trigger (5 * actualLossFen) proposalFen

@[legal_auxiliary "实际损失五倍以下罚款拟定额合规确证条件，供第114条刻画证明"]
theorem lossMultipleFineFits_established_iff (trigger : FactStatus)
    (actualLossFen proposalFen : Int) :
    lossMultipleFineFits trigger actualLossFen proposalFen = .established ↔
      0 ≤ actualLossFen ∧ 0 ≤ proposalFen ∧
        (proposalFen = 0 ∨
          (trigger = .established ∧ proposalFen ≤ 5 * actualLossFen)) := by
  unfold lossMultipleFineFits
  by_cases h : actualLossFen < 0
  · simp only [h, ↓reduceIte]
    exact iff_of_false (by decide) (by omega)
  · simp only [h, ↓reduceIte, optionalFineFits_established_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩

/-- 区间罚款拟定额（整数分）合规核对：条文未写可以，触发
确立时拟定额须落入区间，触发否定时只以零分合规，负数拟定
额保留未定，触发未定时零分或者区间内拟定额保留未定、区间
外正拟定额无论触发与否均不合规。 -/
@[legal_auxiliary "区间罚款拟定额合规核对，供各条罚款幅度模型共用"]
def rangeFineFits (trigger : FactStatus) (lowFen highFen proposalFen : Int) :
    FactStatus :=
  if proposalFen < 0 then .undetermined
  else match trigger with
    | .established =>
        if lowFen ≤ proposalFen ∧ proposalFen ≤ highFen then .established
        else .negated
    | .negated => if proposalFen = 0 then .established else .negated
    | .undetermined =>
        if proposalFen = 0 ∨ (lowFen ≤ proposalFen ∧ proposalFen ≤ highFen)
        then .undetermined else .negated

@[legal_auxiliary "区间罚款拟定额合规确证条件，供各条刻画证明"]
theorem rangeFineFits_established_iff (trigger : FactStatus)
    (lowFen highFen proposalFen : Int) (hlow : 0 < lowFen) :
    rangeFineFits trigger lowFen highFen proposalFen = .established ↔
      (trigger = .established ∧ lowFen ≤ proposalFen ∧ proposalFen ≤ highFen) ∨
        (trigger = .negated ∧ proposalFen = 0) := by
  cases trigger <;> simp only [rangeFineFits] <;> (try split) <;> (try split) <;> simp_all <;> omega

@[legal_auxiliary "区间罚款触发未定时区间内拟定额保留未定，供边界核对"]
theorem rangeFineFits_undetermined_in_band (lowFen highFen proposalFen : Int)
    (hlow : 0 < lowFen) (h : lowFen ≤ proposalFen ∧ proposalFen ≤ highFen) :
    rangeFineFits .undetermined lowFen highFen proposalFen = .undetermined := by
  unfold rangeFineFits
  rw [ite_eq_right (by omega : ¬ proposalFen < 0), ite_eq_left (Or.inr h)]

@[legal_auxiliary "区间罚款触发未定时区间外正拟定额不合规，供边界核对"]
theorem rangeFineFits_undetermined_out_of_band (lowFen highFen proposalFen : Int)
    (hpos : 0 < proposalFen) (h : proposalFen < lowFen ∨ highFen < proposalFen) :
    rangeFineFits .undetermined lowFen highFen proposalFen = .negated := by
  unfold rangeFineFits
  rw [ite_eq_right (by omega : ¬ proposalFen < 0),
    ite_eq_right (by omega : ¬ (proposalFen = 0 ∨
      (lowFen ≤ proposalFen ∧ proposalFen ≤ highFen)))]


@[legal_model] def article110 :
    LegalModel (FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 110 "1"
        "体育组织违反本法规定的，由相关部门责令改正，给予警告，对负有责任的领导人员和直接责任人员依法给予处分；可以限期停止活动，并可责令撤换直接负责的主管人员；情节严重的，予以撤销登记。"
     methods := [.literal]
     conclusion := "体育组织违反本法规定时，触发相关部门责令改正、给予警告与对负有责任的领导人员和直接责任人员依法给予处分，并触发可以限期停止活动与可责令撤换直接负责的主管人员；情节严重时另触发予以撤销登记。"
     scopeNote := "只核第110条责令改正给予警告并依法给予处分、可以限期停止活动、可责令撤换直接负责的主管人员、情节严重予以撤销登记四项，依次为第一至第四项结论；体育组织违反本法规定为带主体限定的外部事实，情节严重未定时只影响撤销登记一项，处分种类条文未定不在本结论内。"
     externalFacts := ["体育组织是否违反本法规定", "是否情节严重"] },
   fun sportsOrganizationViolates seriousCircumstances =>
     ⟨sportsOrganizationViolates, sportsOrganizationViolates, sportsOrganizationViolates, (sportsOrganizationViolates.and seriousCircumstances)⟩⟩

theorem article110_established :
    (article110.expected .established .established).firstTrigger = .established ∧
      (article110.expected .established .established).secondTrigger = .established ∧
      (article110.expected .established .established).thirdTrigger = .established ∧
      (article110.expected .established .established).fourthTrigger = .established := by
  decide

theorem article110_gates :
    (article110.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article110.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article110.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article110.expected .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article110.expected .negated .negated).firstTrigger = .negated ∧
      (article110.expected .negated .negated).secondTrigger = .negated ∧
      (article110.expected .negated .negated).thirdTrigger = .negated ∧
      (article110.expected .negated .negated).fourthTrigger = .negated := by
  decide

theorem article110_characterization (sportsOrganizationViolates : FactStatus) (seriousCircumstances : FactStatus) :
    ((article110.expected sportsOrganizationViolates seriousCircumstances).firstTrigger = .established ↔
        sportsOrganizationViolates = .established) ∧
      ((article110.expected sportsOrganizationViolates seriousCircumstances).secondTrigger = .established ↔
        sportsOrganizationViolates = .established) ∧
      ((article110.expected sportsOrganizationViolates seriousCircumstances).thirdTrigger = .established ↔
        sportsOrganizationViolates = .established) ∧
      ((article110.expected sportsOrganizationViolates seriousCircumstances).fourthTrigger = .established ↔
        (sportsOrganizationViolates = .established ∧ seriousCircumstances = .established)) := by
  simp [article110, factStatus_and_established_iff]

@[legal_model] def article111 :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 111 "1"
        "学校违反本法有关规定的，由有关主管部门责令改正；对负有责任的领导人员和直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "学校违反本法有关规定时，触发有关主管部门责令改正与对负有责任的领导人员和直接责任人员依法给予处分。"
     scopeNote := "只核第111条责令改正、依法给予处分两项，依次为第一、第二项结论；学校违反本法有关规定为带主体限定的外部事实，处分种类条文未定不在本结论内。"
     externalFacts := ["学校是否违反本法有关规定"] },
   fun schoolViolates =>
     ⟨schoolViolates, schoolViolates⟩⟩

theorem article111_established :
    (article111.expected .established).firstTrigger = .established ∧
      (article111.expected .established).secondTrigger = .established := by
  decide

theorem article111_gates :
    (article111.expected .undetermined).firstTrigger = .undetermined ∧
      (article111.expected .undetermined).secondTrigger = .undetermined ∧
      (article111.expected .negated).firstTrigger = .negated ∧
      (article111.expected .negated).secondTrigger = .negated := by
  decide

theorem article111_characterization (schoolViolates : FactStatus) :
    ((article111.expected schoolViolates).firstTrigger = .established ↔
        schoolViolates = .established) ∧
      ((article111.expected schoolViolates).secondTrigger = .established ↔
        schoolViolates = .established) := by
  simp [article111]

@[legal_model] def article112Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 112 "1"
        "运动员、教练员、裁判员违反本法规定，有违反体育道德和体育赛事规则，弄虚作假、营私舞弊等行为的，由体育组织按照有关规定给予处理；情节严重、社会影响恶劣的，由县级以上人民政府体育行政部门纳入限制、禁止参加竞技体育活动名单；有违法所得的，没收违法所得，并处一万元以上十万元以下的罚款。"
     methods := [.literal]
     conclusion := "运动员、教练员或者裁判员违反本法规定，有违反体育道德和体育赛事规则、弄虚作假、营私舞弊等行为时，触发体育组织按照有关规定给予处理；情节严重且社会影响恶劣时另触发纳入限制、禁止参加竞技体育活动名单；有违法所得时另触发没收违法所得与处一万元以上十万元以下罚款，拟定罚款额以整数分核对。"
     scopeNote := "只核第112条第1款体育组织按照有关规定给予处理、纳入限制禁止参加竞技体育活动名单、没收违法所得、拟定罚款额合规四项，依次为第一至第四项结论；运动员、教练员、裁判员逐项独立入参，违反体育道德和体育赛事规则、弄虚作假、营私舞弊与等行为所指其他同类行为逐项独立入参，情节严重与社会影响恶劣合取才触发名单，有违法所得才触发没收与罚款，罚款为一万元以上十万元以下区间拟定额合规核对、负数拟定额保留未定、触发未定时区间外正拟定额为不合规。"
     externalFacts := ["主体是否为运动员", "主体是否为教练员", "主体是否为裁判员", "是否违反本法规定", "是否有违反体育道德和体育赛事规则的行为", "是否有弄虚作假行为", "是否有营私舞弊行为", "是否有等行为所指其他同类行为", "是否情节严重", "是否社会影响恶劣", "是否有违法所得", "拟定罚款额（整数分）"] },
   fun athlete coach referee violatesThisLaw violatesEthicsAndRules falsification favoritism otherSimilarConduct seriousCircumstances badSocialImpact illegalGains proposalFen =>
     ⟨((((athlete.or coach).or referee).and violatesThisLaw).and (((violatesEthicsAndRules.or falsification).or favoritism).or otherSimilarConduct)), ((((((athlete.or coach).or referee).and violatesThisLaw).and (((violatesEthicsAndRules.or falsification).or favoritism).or otherSimilarConduct)).and seriousCircumstances).and badSocialImpact), (((((athlete.or coach).or referee).and violatesThisLaw).and (((violatesEthicsAndRules.or falsification).or favoritism).or otherSimilarConduct)).and illegalGains), rangeFineFits (((((athlete.or coach).or referee).and violatesThisLaw).and (((violatesEthicsAndRules.or falsification).or favoritism).or otherSimilarConduct)).and illegalGains) 1000000 10000000 proposalFen⟩⟩

theorem article112Paragraph1_established :
    (article112Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established 1000000).firstTrigger = .established ∧
      (article112Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established 1000000).secondTrigger = .established ∧
      (article112Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established 1000000).thirdTrigger = .established ∧
      (article112Paragraph1.expected .established .established .established .established .established .established .established .established .established .established .established 1000000).fourthTrigger = .established := by
  decide

theorem article112Paragraph1_gates :
    (article112Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article112Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article112Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article112Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article112Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article112Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article112Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated 0).thirdTrigger = .negated ∧
      (article112Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated 0).fourthTrigger = .established := by
  decide

theorem article112Paragraph1_characterization (athlete : FactStatus) (coach : FactStatus) (referee : FactStatus) (violatesThisLaw : FactStatus) (violatesEthicsAndRules : FactStatus) (falsification : FactStatus) (favoritism : FactStatus) (otherSimilarConduct : FactStatus) (seriousCircumstances : FactStatus) (badSocialImpact : FactStatus) (illegalGains : FactStatus) (proposalFen : Int) :
    ((article112Paragraph1.expected athlete coach referee violatesThisLaw violatesEthicsAndRules falsification favoritism otherSimilarConduct seriousCircumstances badSocialImpact illegalGains proposalFen).firstTrigger = .established ↔
        ((((athlete = .established ∨ coach = .established) ∨ referee = .established) ∧ violatesThisLaw = .established) ∧ (((violatesEthicsAndRules = .established ∨ falsification = .established) ∨ favoritism = .established) ∨ otherSimilarConduct = .established))) ∧
      ((article112Paragraph1.expected athlete coach referee violatesThisLaw violatesEthicsAndRules falsification favoritism otherSimilarConduct seriousCircumstances badSocialImpact illegalGains proposalFen).secondTrigger = .established ↔
        ((((((athlete = .established ∨ coach = .established) ∨ referee = .established) ∧ violatesThisLaw = .established) ∧ (((violatesEthicsAndRules = .established ∨ falsification = .established) ∨ favoritism = .established) ∨ otherSimilarConduct = .established)) ∧ seriousCircumstances = .established) ∧ badSocialImpact = .established)) ∧
      ((article112Paragraph1.expected athlete coach referee violatesThisLaw violatesEthicsAndRules falsification favoritism otherSimilarConduct seriousCircumstances badSocialImpact illegalGains proposalFen).thirdTrigger = .established ↔
        (((((athlete = .established ∨ coach = .established) ∨ referee = .established) ∧ violatesThisLaw = .established) ∧ (((violatesEthicsAndRules = .established ∨ falsification = .established) ∨ favoritism = .established) ∨ otherSimilarConduct = .established)) ∧ illegalGains = .established)) ∧
      ((article112Paragraph1.expected athlete coach referee violatesThisLaw violatesEthicsAndRules falsification favoritism otherSimilarConduct seriousCircumstances badSocialImpact illegalGains proposalFen).fourthTrigger = .established ↔
        (((((((athlete = .established ∨ coach = .established) ∨ referee = .established) ∧ violatesThisLaw = .established) ∧ (((violatesEthicsAndRules = .established ∨ falsification = .established) ∨ favoritism = .established) ∨ otherSimilarConduct = .established)) ∧ illegalGains = .established) ∧ (1000000 ≤ proposalFen ∧ proposalFen ≤ 10000000)) ∨ ((((((athlete.or coach).or referee).and violatesThisLaw).and (((violatesEthicsAndRules.or falsification).or favoritism).or otherSimilarConduct)).and illegalGains) = .negated ∧ proposalFen = 0))) := by
  simp [article112Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff, rangeFineFits_established_iff]

@[legal_model] def article112Paragraph2 :
    LegalModel (FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 112 "2"
        "利用体育赛事从事赌博活动的，由公安机关依法查处。"
     methods := [.literal]
     conclusion := "利用体育赛事从事赌博活动时，触发由公安机关依法查处。"
     scopeNote := "只核第112条第2款由公安机关依法查处一项触发；利用体育赛事从事赌博活动为带方式限定的外部事实，查处所依据的具体处罚条文不在本结论内。"
     externalFacts := ["是否利用体育赛事从事赌博活动"] },
   fun gamblingUsingSportsEvent =>
     ⟨gamblingUsingSportsEvent⟩⟩

theorem article112Paragraph2_established :
    (article112Paragraph2.expected .established).firstTrigger = .established := by
  decide

theorem article112Paragraph2_gates :
    (article112Paragraph2.expected .undetermined).firstTrigger = .undetermined ∧
      (article112Paragraph2.expected .negated).firstTrigger = .negated := by
  decide

theorem article112Paragraph2_characterization (gamblingUsingSportsEvent : FactStatus) :
    ((article112Paragraph2.expected gamblingUsingSportsEvent).firstTrigger = .established ↔
        gamblingUsingSportsEvent = .established) := by
  simp [article112Paragraph2]

@[legal_model] def article114 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → Int → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 114 "1"
        "违反本法规定，侵占、破坏公共体育场地设施的，由县级以上地方人民政府体育行政部门会同有关部门予以制止，责令改正，并可处实际损失五倍以下的罚款。"
     methods := [.literal]
     conclusion := "违反本法规定侵占或者破坏公共体育场地设施时，触发县级以上地方人民政府体育行政部门会同有关部门予以制止与责令改正，并触发并可处实际损失五倍以下罚款；实际损失与拟定罚款额以整数分核对，不处罚款或者不超过实际损失五倍为合规。"
     scopeNote := "只核第114条予以制止、责令改正、拟定罚款额合规三项，依次为第一至第三项结论；侵占、破坏公共体育场地设施逐项独立入参，罚款为裁量性拟定额合规核对、零分表示不处罚款、负数实际损失或者负数拟定额保留未定且不污染制止与责令改正两项。"
     externalFacts := ["是否违反本法规定", "是否侵占公共体育场地设施", "是否破坏公共体育场地设施", "实际损失（整数分）", "拟定罚款额（整数分，零分表示不处罚款）"] },
   fun violatesThisLaw encroachesFacilities damagesFacilities actualLossFen proposalFen =>
     ⟨(violatesThisLaw.and (encroachesFacilities.or damagesFacilities)), (violatesThisLaw.and (encroachesFacilities.or damagesFacilities)), lossMultipleFineFits (violatesThisLaw.and (encroachesFacilities.or damagesFacilities)) actualLossFen proposalFen⟩⟩

theorem article114_established :
    (article114.expected .established .established .established 100000 100000).firstTrigger = .established ∧
      (article114.expected .established .established .established 100000 100000).secondTrigger = .established ∧
      (article114.expected .established .established .established 100000 100000).thirdTrigger = .established := by
  decide

theorem article114_gates :
    (article114.expected .undetermined .undetermined .undetermined 0 0).firstTrigger = .undetermined ∧
      (article114.expected .undetermined .undetermined .undetermined 0 0).secondTrigger = .undetermined ∧
      (article114.expected .undetermined .undetermined .undetermined 0 0).thirdTrigger = .established ∧
      (article114.expected .negated .negated .negated 0 0).firstTrigger = .negated ∧
      (article114.expected .negated .negated .negated 0 0).secondTrigger = .negated ∧
      (article114.expected .negated .negated .negated 0 0).thirdTrigger = .established := by
  decide

theorem article114_characterization (violatesThisLaw : FactStatus) (encroachesFacilities : FactStatus) (damagesFacilities : FactStatus) (actualLossFen : Int) (proposalFen : Int) :
    ((article114.expected violatesThisLaw encroachesFacilities damagesFacilities actualLossFen proposalFen).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ (encroachesFacilities = .established ∨ damagesFacilities = .established))) ∧
      ((article114.expected violatesThisLaw encroachesFacilities damagesFacilities actualLossFen proposalFen).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ (encroachesFacilities = .established ∨ damagesFacilities = .established))) ∧
      ((article114.expected violatesThisLaw encroachesFacilities damagesFacilities actualLossFen proposalFen).thirdTrigger = .established ↔
        (0 ≤ actualLossFen ∧ 0 ≤ proposalFen ∧ (proposalFen = 0 ∨ ((violatesThisLaw = .established ∧ (encroachesFacilities = .established ∨ damagesFacilities = .established)) ∧ proposalFen ≤ 5 * actualLossFen)))) := by
  simp [article114, factStatus_or_established_iff, factStatus_and_established_iff, lossMultipleFineFits_established_iff]

@[legal_model] def article115 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 115 "1"
        "违反本法规定，未经批准临时占用公共体育场地设施的，由县级以上地方人民政府体育行政部门会同有关部门责令限期改正；逾期未改正的，对公共体育场地设施管理单位处十万元以上五十万元以下的罚款；有违法所得的，没收违法所得。"
     methods := [.literal]
     conclusion := "违反本法规定未经批准临时占用公共体育场地设施时，触发责令限期改正；逾期未改正时另触发对公共体育场地设施管理单位处十万元以上五十万元以下罚款，拟定罚款额以整数分核对；逾期未改正且有违法所得时另触发没收违法所得。"
     scopeNote := "只核第115条责令限期改正、逾期未改正罚款触发、拟定罚款额合规、没收违法所得四项，依次为第一至第四项结论；违反本法规定、未经批准、临时占用公共体育场地设施合取，逾期未改正未定时只影响罚款与没收两项，罚款为十万元以上五十万元以下区间拟定额合规核对、负数拟定额保留未定、触发未定时区间外正拟定额为不合规，没收违法所得以逾期未改正为前提的读法待法学复核。"
     externalFacts := ["是否违反本法规定", "是否未经批准", "是否临时占用公共体育场地设施", "是否逾期未改正", "是否有违法所得", "拟定罚款额（整数分）"] },
   fun violatesThisLaw withoutApproval temporaryOccupation overdueNotCorrected illegalGains proposalFen =>
     ⟨((violatesThisLaw.and withoutApproval).and temporaryOccupation), (((violatesThisLaw.and withoutApproval).and temporaryOccupation).and overdueNotCorrected), rangeFineFits (((violatesThisLaw.and withoutApproval).and temporaryOccupation).and overdueNotCorrected) 10000000 50000000 proposalFen, ((((violatesThisLaw.and withoutApproval).and temporaryOccupation).and overdueNotCorrected).and illegalGains)⟩⟩

theorem article115_established :
    (article115.expected .established .established .established .established .established 10000000).firstTrigger = .established ∧
      (article115.expected .established .established .established .established .established 10000000).secondTrigger = .established ∧
      (article115.expected .established .established .established .established .established 10000000).thirdTrigger = .established ∧
      (article115.expected .established .established .established .established .established 10000000).fourthTrigger = .established := by
  decide

theorem article115_gates :
    (article115.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article115.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article115.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article115.expected .undetermined .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article115.expected .negated .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article115.expected .negated .negated .negated .negated .negated 0).secondTrigger = .negated ∧
      (article115.expected .negated .negated .negated .negated .negated 0).thirdTrigger = .established ∧
      (article115.expected .negated .negated .negated .negated .negated 0).fourthTrigger = .negated := by
  decide

theorem article115_characterization (violatesThisLaw : FactStatus) (withoutApproval : FactStatus) (temporaryOccupation : FactStatus) (overdueNotCorrected : FactStatus) (illegalGains : FactStatus) (proposalFen : Int) :
    ((article115.expected violatesThisLaw withoutApproval temporaryOccupation overdueNotCorrected illegalGains proposalFen).firstTrigger = .established ↔
        ((violatesThisLaw = .established ∧ withoutApproval = .established) ∧ temporaryOccupation = .established)) ∧
      ((article115.expected violatesThisLaw withoutApproval temporaryOccupation overdueNotCorrected illegalGains proposalFen).secondTrigger = .established ↔
        (((violatesThisLaw = .established ∧ withoutApproval = .established) ∧ temporaryOccupation = .established) ∧ overdueNotCorrected = .established)) ∧
      ((article115.expected violatesThisLaw withoutApproval temporaryOccupation overdueNotCorrected illegalGains proposalFen).thirdTrigger = .established ↔
        (((((violatesThisLaw = .established ∧ withoutApproval = .established) ∧ temporaryOccupation = .established) ∧ overdueNotCorrected = .established) ∧ (10000000 ≤ proposalFen ∧ proposalFen ≤ 50000000)) ∨ ((((violatesThisLaw.and withoutApproval).and temporaryOccupation).and overdueNotCorrected) = .negated ∧ proposalFen = 0))) ∧
      ((article115.expected violatesThisLaw withoutApproval temporaryOccupation overdueNotCorrected illegalGains proposalFen).fourthTrigger = .established ↔
        ((((violatesThisLaw = .established ∧ withoutApproval = .established) ∧ temporaryOccupation = .established) ∧ overdueNotCorrected = .established) ∧ illegalGains = .established)) := by
  simp [article115, factStatus_and_established_iff, rangeFineFits_established_iff]

@[legal_model] def article117 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 117 "1"
        "运动员违规使用兴奋剂的，由有关体育社会组织、运动员管理单位、体育赛事活动组织者作出取消参赛资格、取消比赛成绩或者禁赛等处理。"
     methods := [.literal]
     conclusion := "运动员违规使用兴奋剂时，触发有关体育社会组织、运动员管理单位、体育赛事活动组织者作出取消参赛资格、取消比赛成绩或者禁赛等处理。"
     scopeNote := "只核第117条取消参赛资格、取消比赛成绩、禁赛三项处理触发，依次为第一至第三项结论；三项为条文或者所列可选择处理，等处理所指其他处理不在本结论内，主体限于运动员。"
     externalFacts := ["主体是否为运动员", "是否违规使用兴奋剂"] },
   fun athlete dopingViolation =>
     ⟨(athlete.and dopingViolation), (athlete.and dopingViolation), (athlete.and dopingViolation)⟩⟩

theorem article117_established :
    (article117.expected .established .established).firstTrigger = .established ∧
      (article117.expected .established .established).secondTrigger = .established ∧
      (article117.expected .established .established).thirdTrigger = .established := by
  decide

theorem article117_gates :
    (article117.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article117.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article117.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article117.expected .negated .negated).firstTrigger = .negated ∧
      (article117.expected .negated .negated).secondTrigger = .negated ∧
      (article117.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article117_characterization (athlete : FactStatus) (dopingViolation : FactStatus) :
    ((article117.expected athlete dopingViolation).firstTrigger = .established ↔
        (athlete = .established ∧ dopingViolation = .established)) ∧
      ((article117.expected athlete dopingViolation).secondTrigger = .established ↔
        (athlete = .established ∧ dopingViolation = .established)) ∧
      ((article117.expected athlete dopingViolation).thirdTrigger = .established ↔
        (athlete = .established ∧ dopingViolation = .established)) := by
  simp [article117, factStatus_and_established_iff]

@[legal_model] def article118Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 118 "1"
        "组织、强迫、欺骗、教唆、引诱运动员在体育运动中使用兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂；直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重的，终身不得从事体育管理工作和运动员辅助工作。"
     methods := [.literal]
     conclusion := "组织、强迫、欺骗、教唆或者引诱运动员在体育运动中使用兴奋剂时，触发没收非法持有的兴奋剂与直接负责的主管人员和其他直接责任人员四年内不得从事体育管理工作和运动员辅助工作；情节严重时另触发终身不得从事体育管理工作和运动员辅助工作。"
     scopeNote := "只核第118条第1款没收非法持有的兴奋剂、四年内不得从事体育管理工作和运动员辅助工作、情节严重终身不得从事体育管理工作和运动员辅助工作三项，依次为第一至第三项结论；组织、强迫、欺骗、教唆、引诱逐项独立入参，情节严重未定时只影响终身一项，情节严重时四年内与终身两项同时确立的衔接读法待法学复核。"
     externalFacts := ["是否组织运动员在体育运动中使用兴奋剂", "是否强迫运动员在体育运动中使用兴奋剂", "是否欺骗运动员在体育运动中使用兴奋剂", "是否教唆运动员在体育运动中使用兴奋剂", "是否引诱运动员在体育运动中使用兴奋剂", "运动员是否在体育运动中使用兴奋剂", "是否情节严重"] },
   fun organizes forces deceives instigates induces athleteUsesDopingInSport seriousCircumstances =>
     ⟨(((((organizes.or forces).or deceives).or instigates).or induces).and athleteUsesDopingInSport), (((((organizes.or forces).or deceives).or instigates).or induces).and athleteUsesDopingInSport), ((((((organizes.or forces).or deceives).or instigates).or induces).and athleteUsesDopingInSport).and seriousCircumstances)⟩⟩

theorem article118Paragraph1_established :
    (article118Paragraph1.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article118Paragraph1.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article118Paragraph1.expected .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article118Paragraph1_gates :
    (article118Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article118Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article118Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article118Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article118Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article118Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article118Paragraph1_characterization (organizes : FactStatus) (forces : FactStatus) (deceives : FactStatus) (instigates : FactStatus) (induces : FactStatus) (athleteUsesDopingInSport : FactStatus) (seriousCircumstances : FactStatus) :
    ((article118Paragraph1.expected organizes forces deceives instigates induces athleteUsesDopingInSport seriousCircumstances).firstTrigger = .established ↔
        (((((organizes = .established ∨ forces = .established) ∨ deceives = .established) ∨ instigates = .established) ∨ induces = .established) ∧ athleteUsesDopingInSport = .established)) ∧
      ((article118Paragraph1.expected organizes forces deceives instigates induces athleteUsesDopingInSport seriousCircumstances).secondTrigger = .established ↔
        (((((organizes = .established ∨ forces = .established) ∨ deceives = .established) ∨ instigates = .established) ∨ induces = .established) ∧ athleteUsesDopingInSport = .established)) ∧
      ((article118Paragraph1.expected organizes forces deceives instigates induces athleteUsesDopingInSport seriousCircumstances).thirdTrigger = .established ↔
        ((((((organizes = .established ∨ forces = .established) ∨ deceives = .established) ∨ instigates = .established) ∨ induces = .established) ∧ athleteUsesDopingInSport = .established) ∧ seriousCircumstances = .established)) := by
  simp [article118Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article118Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 118 "2"
        "向运动员提供或者变相提供兴奋剂的，由国务院体育行政部门或者省、自治区、直辖市人民政府体育行政部门没收非法持有的兴奋剂，并处五万元以上五十万元以下的罚款；有违法所得的，没收违法所得；并给予禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚。"
     methods := [.literal]
     conclusion := "向运动员提供或者变相提供兴奋剂时，触发没收非法持有的兴奋剂、处五万元以上五十万元以下罚款与禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚，拟定罚款额以整数分核对；有违法所得时另触发没收违法所得。"
     scopeNote := "只核第118条第2款没收非法持有的兴奋剂、拟定罚款额合规、没收违法所得、禁止一定年限直至终身从事体育管理工作和运动员辅助工作的处罚四项，依次为第一至第四项结论；提供、变相提供逐项独立入参且对象限于运动员，罚款为五万元以上五十万元以下区间拟定额合规核对、负数拟定额保留未定、触发未定时区间外正拟定额为不合规，禁止年限的具体裁量条文未定不在本结论内。"
     externalFacts := ["是否提供兴奋剂", "是否变相提供兴奋剂", "是否向运动员提供", "是否有违法所得", "拟定罚款额（整数分）"] },
   fun providesDoping disguisedProvidesDoping toAthlete illegalGains proposalFen =>
     ⟨((providesDoping.or disguisedProvidesDoping).and toAthlete), rangeFineFits ((providesDoping.or disguisedProvidesDoping).and toAthlete) 5000000 50000000 proposalFen, (((providesDoping.or disguisedProvidesDoping).and toAthlete).and illegalGains), ((providesDoping.or disguisedProvidesDoping).and toAthlete)⟩⟩

theorem article118Paragraph2_established :
    (article118Paragraph2.expected .established .established .established .established 5000000).firstTrigger = .established ∧
      (article118Paragraph2.expected .established .established .established .established 5000000).secondTrigger = .established ∧
      (article118Paragraph2.expected .established .established .established .established 5000000).thirdTrigger = .established ∧
      (article118Paragraph2.expected .established .established .established .established 5000000).fourthTrigger = .established := by
  decide

theorem article118Paragraph2_gates :
    (article118Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 0).firstTrigger = .undetermined ∧
      (article118Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 0).secondTrigger = .undetermined ∧
      (article118Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 0).thirdTrigger = .undetermined ∧
      (article118Paragraph2.expected .undetermined .undetermined .undetermined .undetermined 0).fourthTrigger = .undetermined ∧
      (article118Paragraph2.expected .negated .negated .negated .negated 0).firstTrigger = .negated ∧
      (article118Paragraph2.expected .negated .negated .negated .negated 0).secondTrigger = .established ∧
      (article118Paragraph2.expected .negated .negated .negated .negated 0).thirdTrigger = .negated ∧
      (article118Paragraph2.expected .negated .negated .negated .negated 0).fourthTrigger = .negated := by
  decide

theorem article118Paragraph2_characterization (providesDoping : FactStatus) (disguisedProvidesDoping : FactStatus) (toAthlete : FactStatus) (illegalGains : FactStatus) (proposalFen : Int) :
    ((article118Paragraph2.expected providesDoping disguisedProvidesDoping toAthlete illegalGains proposalFen).firstTrigger = .established ↔
        ((providesDoping = .established ∨ disguisedProvidesDoping = .established) ∧ toAthlete = .established)) ∧
      ((article118Paragraph2.expected providesDoping disguisedProvidesDoping toAthlete illegalGains proposalFen).secondTrigger = .established ↔
        ((((providesDoping = .established ∨ disguisedProvidesDoping = .established) ∧ toAthlete = .established) ∧ (5000000 ≤ proposalFen ∧ proposalFen ≤ 50000000)) ∨ (((providesDoping.or disguisedProvidesDoping).and toAthlete) = .negated ∧ proposalFen = 0))) ∧
      ((article118Paragraph2.expected providesDoping disguisedProvidesDoping toAthlete illegalGains proposalFen).thirdTrigger = .established ↔
        (((providesDoping = .established ∨ disguisedProvidesDoping = .established) ∧ toAthlete = .established) ∧ illegalGains = .established)) ∧
      ((article118Paragraph2.expected providesDoping disguisedProvidesDoping toAthlete illegalGains proposalFen).fourthTrigger = .established ↔
        ((providesDoping = .established ∨ disguisedProvidesDoping = .established) ∧ toAthlete = .established)) := by
  simp [article118Paragraph2, factStatus_or_established_iff, factStatus_and_established_iff, rangeFineFits_established_iff]

@[legal_model] def article119 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 119 "1"
        "违反本法规定，造成财产损失或者其他损害的，依法承担民事责任；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定造成财产损失或者其他损害时，触发依法承担民事责任；构成违反治安管理行为时触发由公安机关依法给予治安管理处罚；构成犯罪时触发依法追究刑事责任。"
     scopeNote := "只核第119条依法承担民事责任、治安管理处罚、依法追究刑事责任三项，依次为第一至第三项结论；财产损失、其他损害逐项独立入参，违反治安管理行为与构成犯罪各自独立入参且未定时只影响依赖该事实的一项，三项责任的具体内容不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否造成财产损失", "是否造成其他损害", "是否构成违反治安管理行为", "是否构成犯罪"] },
   fun violatesThisLaw propertyLoss otherDamage publicSecurityViolation crimeConstituted =>
     ⟨(violatesThisLaw.and (propertyLoss.or otherDamage)), publicSecurityViolation, crimeConstituted⟩⟩

theorem article119_established :
    (article119.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article119.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article119.expected .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article119_gates :
    (article119.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article119.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article119.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article119.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article119.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article119.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article119_characterization (violatesThisLaw : FactStatus) (propertyLoss : FactStatus) (otherDamage : FactStatus) (publicSecurityViolation : FactStatus) (crimeConstituted : FactStatus) :
    ((article119.expected violatesThisLaw propertyLoss otherDamage publicSecurityViolation crimeConstituted).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ (propertyLoss = .established ∨ otherDamage = .established))) ∧
      ((article119.expected violatesThisLaw propertyLoss otherDamage publicSecurityViolation crimeConstituted).secondTrigger = .established ↔
        publicSecurityViolation = .established) ∧
      ((article119.expected violatesThisLaw propertyLoss otherDamage publicSecurityViolation crimeConstituted).thirdTrigger = .established ↔
        crimeConstituted = .established) := by
  simp [article119, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article120 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerSingle) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2023-01-01"⟩ 120 "1"
        "任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益和尊严的，中华人民共和国可以根据实际情况采取相应措施。"
     methods := [.literal]
     conclusion := "任何国家、地区或者组织在国际体育运动中损害中华人民共和国主权、安全、发展利益或者尊严时，触发中华人民共和国可以根据实际情况采取相应措施。"
     scopeNote := "只核第120条中华人民共和国可以根据实际情况采取相应措施一项触发；国家、地区、组织逐项独立入参，损害主权、安全、发展利益、尊严逐项独立入参并析取，相应措施的具体内容条文未定不在本结论内。"
     externalFacts := ["主体是否为国家", "主体是否为地区", "主体是否为组织", "是否在国际体育运动中", "是否损害中华人民共和国主权", "是否损害中华人民共和国安全", "是否损害中华人民共和国发展利益", "是否损害中华人民共和国尊严"] },
   fun country region organization inInternationalSport harmsSovereignty harmsSecurity harmsDevelopmentInterests harmsDignity =>
     ⟨((((country.or region).or organization).and inInternationalSport).and (((harmsSovereignty.or harmsSecurity).or harmsDevelopmentInterests).or harmsDignity))⟩⟩

theorem article120_established :
    (article120.expected .established .established .established .established .established .established .established .established).firstTrigger = .established := by
  decide

theorem article120_gates :
    (article120.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article120.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated := by
  decide

theorem article120_characterization (country : FactStatus) (region : FactStatus) (organization : FactStatus) (inInternationalSport : FactStatus) (harmsSovereignty : FactStatus) (harmsSecurity : FactStatus) (harmsDevelopmentInterests : FactStatus) (harmsDignity : FactStatus) :
    ((article120.expected country region organization inInternationalSport harmsSovereignty harmsSecurity harmsDevelopmentInterests harmsDignity).firstTrigger = .established ↔
        ((((country = .established ∨ region = .established) ∨ organization = .established) ∧ inInternationalSport = .established) ∧ (((harmsSovereignty = .established ∨ harmsSecurity = .established) ∨ harmsDevelopmentInterests = .established) ∨ harmsDignity = .established))) := by
  simp [article120, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Administrative.Sports.PenaltyTriggers
