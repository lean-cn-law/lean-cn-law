import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国长江保护法》第83条、第85条、第87条、第89条至第94条 · 罚款档次与处罚触发

2020年12月26日通过，2021年3月1日起施行
（版本键2021-03-01），全法共96条。原文逐字核对
仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S019）。

本专题只核九条：第83条有关部门直接负责的主管
人员和其他直接责任人员的处分档次触发；第85条
在长江流域开放水域养殖、投放外来物种或者其他
非本地物种种质资源的两档罚款与代为捕回触发；
第87条非法侵占河湖水域、违法利用占用河湖岸线
的罚款；第89条磷矿开采加工、磷肥和含磷农药
制造等企业超标超总量排放含磷水污染物的企业与
责任人员罚款；第90条水上运输剧毒化学品和禁止
内河运输的其他危险化学品的企业与责任人员罚款
（镜像该条「情节严重的」前为半角分号，引文按
镜像逐字保留）；第91条未依法取得许可采砂、在
禁止采砂区和禁止采砂期采砂的货值倍数罚款与
货值不足十万元的固定罚款、吊销许可证触发；
第92条本法未作行政处罚规定时适用有关法律、
行政法规的转致触发；第93条侵权责任与生态环境
损害修复、赔偿请求触发；第94条刑事责任触发。

既有登记第26、27、28、30、31、51、53、84、86、
88条不重证，故本专题不含第84、86、88条；第95条
用语含义与第96条施行日期不在本专题内，不另写
本地日期比较。第83条冒号后列举行为镜像规范层
未逐项给出原文，以单一外部事实入参并明示待
复核补齐，引文止于冒号。

金额约定：罚款区间与货值金额以整数分计，档次
含本数；「十万元以下」裁量档下限为零，表示
可以不处或者处零至上限；货值金额为负属非法
输入，区间无结果，不编码为零罚款。责令停止、
责令改正、责令限期捕回、限期拆除恢复原状、
没收不在本专题结论内（责令改正只核触发）；
处分、代为捕回、停产整顿、停业整顿、责令关闭、
吊销许可证与转致只核触发或者资格。并列行为、
并列主体逐项独立入参；情节严重、造成严重后果、
逾期不捕回等附加事实未定时，可能影响的区间
无结果、相应触发保留未定，且不污染不依赖该
事实的区间或者触发。
-/

namespace CnLaw.Semantics.Ecology.YangtzeRiver.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 企业罚款区间、责任人员罚款区间与一项触发结论。 -/
@[legal_model] structure TwoFineTriggerResult where
  fine : Option FineRange
  responsibleFine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 三项触发结论。 -/
@[legal_model] structure ThreeTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取否定条件，供并列主体否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供合取要件否定刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article83 :
    LegalModel (FactStatus → FactStatus → ThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 83 "1"
        "违反本法规定，有下列行为之一的，对直接负责的主管人员和其他直接责任人员依法给予警告、记过、记大过或者降级处分；造成严重后果的，给予撤职或者开除处分，其主要负责人应当引咎辞职："
     methods := [.literal]
     conclusion := "国务院有关部门和长江流域地方各级人民政府及其有关部门的直接负责的主管人员和其他直接责任人员有列举行为之一的，触发警告、记过、记大过或者降级处分；造成严重后果的，触发撤职或者开除处分，其主要负责人应当引咎辞职。"
     scopeNote := "只核第83条处分档次与引咎辞职触发；冒号后列举行为镜像规范层未逐项给出原文，以单一外部事实入参，待复核补齐后逐项拆分。"
     externalFacts := ["是否属于第83条列举行为之一（列举项原文待补齐）",
       "是否造成严重后果"] },
   fun conduct serious => ⟨conduct, conduct.and serious, conduct.and serious⟩⟩
theorem article83_established :
    (article83.expected .established .negated).firstTrigger = .established ∧
      (article83.expected .established .established).secondTrigger = .established ∧
      (article83.expected .established .established).thirdTrigger = .established := by
  decide
theorem article83_gates :
    (article83.expected .negated .established).firstTrigger = .negated ∧
      (article83.expected .established .undetermined).firstTrigger = .established ∧
      (article83.expected .established .undetermined).secondTrigger = .undetermined ∧
      (article83.expected .undetermined .established).secondTrigger = .undetermined := by
  decide
theorem article83_firstTrigger_iff (conduct serious : FactStatus) :
    (article83.expected conduct serious).firstTrigger = .established ↔
      conduct = .established := by
  cases conduct <;> cases serious <;> simp [article83, FactStatus.and]
theorem article83_severe_triggers_iff (conduct serious : FactStatus) :
    ((article83.expected conduct serious).secondTrigger = .established ↔
      conduct = .established ∧ serious = .established) ∧
      (article83.expected conduct serious).thirdTrigger =
        (article83.expected conduct serious).secondTrigger := by
  cases conduct <;> cases serious <;> simp [article83, FactStatus.and]

@[legal_model] def article85 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 85 "1"
        "违反本法规定，在长江流域开放水域养殖、投放外来物种或者其他非本地物种种质资源的，由县级以上人民政府农业农村主管部门责令限期捕回，处十万元以下罚款；造成严重后果的，处十万元以上一百万元以下罚款；逾期不捕回的，由有关人民政府农业农村主管部门代为捕回或者采取降低负面影响的措施，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "在长江流域开放水域养殖、投放外来物种或者其他非本地物种种质资源的，处十万元以下罚款；造成严重后果的，处十万元以上一百万元以下罚款；逾期不捕回的，触发代为捕回或者采取降低负面影响的措施。"
     scopeNote := "只核第85条罚款区间与代为捕回触发；责令限期捕回、所需费用由违法者承担不在本结论内，养殖与投放逐项独立入参。"
     externalFacts := ["是否在长江流域开放水域养殖外来物种或者其他非本地物种种质资源",
       "是否在长江流域开放水域投放外来物种或者其他非本地物种种质资源",
       "是否造成严重后果",
       "是否逾期不捕回"] },
   fun breed release serious overdue => ⟨match breed.or release, serious with | .established, .negated => some ⟨0, 10000000⟩ | .established, .established => some ⟨10000000, 100000000⟩ | _, _ => none, (breed.or release).and overdue⟩⟩
theorem article85_established :
    (article85.expected .established .negated .negated .negated).fine = some ⟨0, 10000000⟩ ∧
      (article85.expected .negated .established .established .established).fine =
        some ⟨10000000, 100000000⟩ ∧
      (article85.expected .negated .established .established .established).trigger =
        .established := by
  decide
theorem article85_gates :
    (article85.expected .negated .negated .established .established).fine = none ∧
      (article85.expected .established .negated .undetermined .negated).fine = none ∧
      (article85.expected .established .negated .negated .undetermined).fine =
        some ⟨0, 10000000⟩ ∧
      (article85.expected .established .negated .negated .undetermined).trigger =
        .undetermined := by
  decide
theorem article85_fine_characterization (breed release serious overdue : FactStatus)
    (range : FineRange) :
    (article85.expected breed release serious overdue).fine = some range ↔
      ((breed = .established ∨ release = .established) ∧ serious = .negated ∧
        range = ⟨0, 10000000⟩) ∨
      ((breed = .established ∨ release = .established) ∧ serious = .established ∧
        range = ⟨10000000, 100000000⟩) := by
  cases breed <;> cases release <;> cases serious <;> cases overdue <;>
    simp [article85, FactStatus.or, FactStatus.and, eq_comm]
theorem article85_trigger_iff (breed release serious overdue : FactStatus) :
    (article85.expected breed release serious overdue).trigger = .established ↔
      (breed = .established ∨ release = .established) ∧ overdue = .established := by
  cases breed <;> cases release <;> cases serious <;> cases overdue <;>
    simp [article85, FactStatus.or, FactStatus.and]

@[legal_model] def article87 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 87 "1"
        "违反本法规定，非法侵占长江流域河湖水域，或者违法利用、占用河湖岸线的，由县级以上人民政府水行政、自然资源等主管部门按照职责分工，责令停止违法行为，限期拆除并恢复原状，所需费用由违法者承担，没收违法所得，并处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "非法侵占长江流域河湖水域，或者违法利用、占用河湖岸线的，并处五万元以上五十万元以下罚款，并触发责令停止违法行为、限期拆除并恢复原状。"
     scopeNote := "只核第87条罚款区间与责令停止、限期拆除恢复原状触发；所需费用由违法者承担、没收违法所得不在本结论内，两类行为逐项独立入参。"
     externalFacts := ["是否非法侵占长江流域河湖水域",
       "是否违法利用、占用河湖岸线"] },
   fun occupy use => ⟨match occupy.or use with | .established => some ⟨5000000, 50000000⟩ | _ => none, occupy.or use⟩⟩
theorem article87_established :
    (article87.expected .established .negated).fine = some ⟨5000000, 50000000⟩ ∧
      (article87.expected .negated .established).fine = some ⟨5000000, 50000000⟩ ∧
      (article87.expected .negated .established).trigger = .established := by
  decide
theorem article87_gates :
    (article87.expected .negated .negated).fine = none ∧
      (article87.expected .undetermined .negated).fine = none ∧
      (article87.expected .undetermined .negated).trigger = .undetermined ∧
      (article87.expected .undetermined .established).fine = some ⟨5000000, 50000000⟩ := by
  decide
theorem article87_fine_characterization (occupy use : FactStatus) (range : FineRange) :
    (article87.expected occupy use).fine = some range ↔
      (occupy = .established ∨ use = .established) ∧ range = ⟨5000000, 50000000⟩ := by
  cases occupy <;> cases use <;> simp [article87, FactStatus.or, eq_comm]
theorem article87_trigger_iff (occupy use : FactStatus) :
    (article87.expected occupy use).trigger = .established ↔
      occupy = .established ∨ use = .established := by
  cases occupy <;> cases use <;> simp [article87, FactStatus.or]

@[legal_model] def article89 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 89 "1"
        "长江流域磷矿开采加工、磷肥和含磷农药制造等企业违反本法规定，超过排放标准或者总量控制指标排放含磷水污染物的，由县级以上人民政府生态环境主管部门责令停止违法行为，并处二十万元以上二百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，责令停产整顿，或者报经有批准权的人民政府批准，责令关闭。"
     methods := [.literal]
     conclusion := "长江流域磷矿开采加工、磷肥和含磷农药制造等企业超过排放标准或者总量控制指标排放含磷水污染物的，并处二十万元以上二百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，触发责令停产整顿或者报经批准责令关闭。"
     scopeNote := "只核第89条企业与责任人员罚款区间、停产整顿或者责令关闭资格触发；责令停止违法行为不在本结论内，主体类别、超过排放标准、超过总量控制指标逐项独立入参。"
     externalFacts := ["是否属于长江流域磷矿开采加工、磷肥和含磷农药制造等企业",
       "是否超过排放标准排放含磷水污染物",
       "是否超过总量控制指标排放含磷水污染物",
       "是否情节严重"] },
   fun subject standard total serious => ⟨match subject.and (standard.or total) with | .established => some ⟨20000000, 200000000⟩ | _ => none, match subject.and (standard.or total) with | .established => some ⟨5000000, 10000000⟩ | _ => none, (subject.and (standard.or total)).and serious⟩⟩
theorem article89_established :
    (article89.expected .established .established .negated .negated).fine =
        some ⟨20000000, 200000000⟩ ∧
      (article89.expected .established .negated .established .negated).responsibleFine =
        some ⟨5000000, 10000000⟩ ∧
      (article89.expected .established .established .negated .established).trigger =
        .established := by
  decide
theorem article89_gates :
    (article89.expected .negated .established .established .established).fine = none ∧
      (article89.expected .established .negated .negated .established).fine = none ∧
      (article89.expected .established .established .negated .undetermined).fine =
        some ⟨20000000, 200000000⟩ ∧
      (article89.expected .established .established .negated .undetermined).trigger =
        .undetermined := by
  decide
theorem article89_fines_characterization (subject standard total serious : FactStatus)
    (range responsible : FineRange) :
    ((article89.expected subject standard total serious).fine = some range ↔
      subject = .established ∧ (standard = .established ∨ total = .established) ∧
        range = ⟨20000000, 200000000⟩) ∧
    ((article89.expected subject standard total serious).responsibleFine = some responsible ↔
      subject = .established ∧ (standard = .established ∨ total = .established) ∧
        responsible = ⟨5000000, 10000000⟩) := by
  cases subject <;> cases standard <;> cases total <;> cases serious <;>
    simp [article89, FactStatus.or, FactStatus.and, eq_comm]
theorem article89_trigger_iff (subject standard total serious : FactStatus) :
    (article89.expected subject standard total serious).trigger = .established ↔
      subject = .established ∧ (standard = .established ∨ total = .established) ∧
        serious = .established := by
  cases subject <;> cases standard <;> cases total <;> cases serious <;>
    simp [article89, FactStatus.or, FactStatus.and]

@[legal_model] def article90 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoFineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 90 "1"
        "违反本法规定，在长江流域水上运输剧毒化学品和国家规定禁止通过内河运输的其他危险化学品的，由县级以上人民政府交通运输主管部门或者海事管理机构责令改正，没收违法所得，并处二十万元以上二百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款;情节严重的，责令停业整顿，或者吊销相关许可证。"
     methods := [.literal]
     conclusion := "在长江流域水上运输剧毒化学品和国家规定禁止通过内河运输的其他危险化学品的，并处二十万元以上二百万元以下罚款，对直接负责的主管人员和其他直接责任人员处五万元以上十万元以下罚款；情节严重的，触发责令停业整顿或者吊销相关许可证。"
     scopeNote := "只核第90条罚款与责任人员罚款区间、停业整顿或者吊销相关许可证资格触发；责令改正、没收违法所得不在本结论内，剧毒化学品与禁止内河运输的其他危险化学品逐项独立入参，引文半角分号按镜像保留。"
     externalFacts := ["是否在长江流域水上运输剧毒化学品",
       "是否在长江流域水上运输国家规定禁止通过内河运输的其他危险化学品",
       "是否情节严重"] },
   fun toxic prohibited serious => ⟨match toxic.or prohibited with | .established => some ⟨20000000, 200000000⟩ | _ => none, match toxic.or prohibited with | .established => some ⟨5000000, 10000000⟩ | _ => none, (toxic.or prohibited).and serious⟩⟩
theorem article90_established :
    (article90.expected .established .negated .negated).fine = some ⟨20000000, 200000000⟩ ∧
      (article90.expected .negated .established .negated).responsibleFine =
        some ⟨5000000, 10000000⟩ ∧
      (article90.expected .established .negated .established).trigger = .established ∧
      (article90.expected .established .negated .negated).fine =
        (article89.expected .established .established .negated .negated).fine := by
  decide
theorem article90_gates :
    (article90.expected .negated .negated .established).fine = none ∧
      (article90.expected .undetermined .negated .established).fine = none ∧
      (article90.expected .established .negated .undetermined).fine =
        some ⟨20000000, 200000000⟩ ∧
      (article90.expected .established .negated .undetermined).trigger = .undetermined := by
  decide
theorem article90_fines_characterization (toxic prohibited serious : FactStatus)
    (range responsible : FineRange) :
    ((article90.expected toxic prohibited serious).fine = some range ↔
      (toxic = .established ∨ prohibited = .established) ∧
        range = ⟨20000000, 200000000⟩) ∧
    ((article90.expected toxic prohibited serious).responsibleFine = some responsible ↔
      (toxic = .established ∨ prohibited = .established) ∧
        responsible = ⟨5000000, 10000000⟩) := by
  cases toxic <;> cases prohibited <;> cases serious <;>
    simp [article90, FactStatus.or, FactStatus.and, eq_comm]
theorem article90_trigger_iff (toxic prohibited serious : FactStatus) :
    (article90.expected toxic prohibited serious).trigger = .established ↔
      (toxic = .established ∨ prohibited = .established) ∧ serious = .established := by
  cases toxic <;> cases prohibited <;> cases serious <;>
    simp [article90, FactStatus.or, FactStatus.and]

@[legal_model] def article91 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 91 "1"
        "违反本法规定，在长江流域未依法取得许可从事采砂活动，或者在禁止采砂区和禁止采砂期从事采砂活动的，由国务院水行政主管部门有关流域管理机构或者县级以上地方人民政府水行政主管部门责令停止违法行为，没收违法所得以及用于违法活动的船舶、设备、工具，并处货值金额二倍以上二十倍以下罚款；货值金额不足十万元的，并处二十万元以上二百万元以下罚款；已经取得河道采砂许可证的，吊销河道采砂许可证。"
     methods := [.literal]
     conclusion := "在长江流域未依法取得许可从事采砂活动，或者在禁止采砂区和禁止采砂期从事采砂活动的，并处货值金额二倍以上二十倍以下罚款；货值金额不足十万元的，并处二十万元以上二百万元以下罚款；已经取得河道采砂许可证的，触发吊销河道采砂许可证。"
     scopeNote := "只核第91条罚款区间与吊销河道采砂许可证触发；责令停止违法行为、没收违法所得以及用于违法活动的船舶设备工具不在本结论内，两类采砂行为逐项独立入参，货值金额以整数分计、为负区间无结果。"
     externalFacts := ["是否在长江流域未依法取得许可从事采砂活动",
       "是否在禁止采砂区和禁止采砂期从事采砂活动",
       "货值金额（整数分）",
       "是否已经取得河道采砂许可证"] },
   fun unlicensed banned value licensed => ⟨match unlicensed.or banned with | .established => if value < 0 then none else if value < 10000000 then some ⟨20000000, 200000000⟩ else some ⟨2 * value, 20 * value⟩ | _ => none, (unlicensed.or banned).and licensed⟩⟩
theorem article91_established :
    (article91.expected .established .negated 9999999 .negated).fine =
        some ⟨20000000, 200000000⟩ ∧
      (article91.expected .negated .established 10000000 .established).fine =
        some ⟨20000000, 200000000⟩ ∧
      (article91.expected .established .negated 10000001 .established).fine =
        some ⟨20000002, 200000020⟩ ∧
      (article91.expected .established .negated 0 .established).trigger = .established := by
  decide
theorem article91_gates :
    (article91.expected .negated .negated 10000000 .established).fine = none ∧
      (article91.expected .undetermined .negated 10000000 .established).fine = none ∧
      (article91.expected .established .negated (-1) .established).fine = none ∧
      (article91.expected .established .negated 10000000 .undetermined).fine =
        some ⟨20000000, 200000000⟩ ∧
      (article91.expected .established .negated 10000000 .undetermined).trigger =
        .undetermined := by
  decide
theorem article91_fine_characterization (unlicensed banned : FactStatus) (value : Int)
    (licensed : FactStatus) (range : FineRange) :
    (article91.expected unlicensed banned value licensed).fine = some range ↔
      (unlicensed = .established ∨ banned = .established) ∧
        ((0 ≤ value ∧ value < 10000000 ∧ range = ⟨20000000, 200000000⟩) ∨
          (10000000 ≤ value ∧ range = ⟨2 * value, 20 * value⟩)) := by
  have hv0 : (0 ≤ value) ↔ ¬ value < 0 := by omega
  have hv1 : (10000000 ≤ value) ↔ ¬ value < 10000000 := by omega
  cases unlicensed <;> cases banned <;> cases licensed <;>
    simp only [article91, FactStatus.or, FactStatus.and] <;>
    by_cases h1 : value < 0 <;> by_cases h2 : value < 10000000 <;>
    simp [h1, h2, hv0, hv1, eq_comm] <;> omega
theorem article91_trigger_iff (unlicensed banned : FactStatus) (value : Int)
    (licensed : FactStatus) :
    (article91.expected unlicensed banned value licensed).trigger = .established ↔
      (unlicensed = .established ∨ banned = .established) ∧ licensed = .established := by
  cases unlicensed <;> cases banned <;> cases licensed <;>
    simp [article91, FactStatus.or, FactStatus.and]

@[legal_model] def article92 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 92 "1"
        "对破坏长江流域自然资源、污染长江流域环境、损害长江流域生态系统等违法行为，本法未作行政处罚规定的，适用有关法律、行政法规的规定。"
     methods := [.literal]
     conclusion := "对破坏长江流域自然资源、污染长江流域环境、损害长江流域生态系统等违法行为，本法未作行政处罚规定的，触发适用有关法律、行政法规的规定。"
     scopeNote := "只核第92条转致触发；三类违法行为逐项独立入参，本法是否已作行政处罚规定须明确否定才触发转致，未定保留未定。"
     externalFacts := ["是否破坏长江流域自然资源等违法行为",
       "是否污染长江流域环境等违法行为",
       "是否损害长江流域生态系统等违法行为",
       "本法是否已作行政处罚规定"] },
   fun destroy pollute damage provided => ((destroy.or pollute).or damage).and (match provided with | .negated => .established | .established => .negated | .undetermined => .undetermined)⟩
theorem article92_established :
    article92.expected .established .negated .negated .negated = .established ∧
      article92.expected .negated .negated .established .negated = .established := by
  decide
theorem article92_gates :
    article92.expected .established .negated .negated .established = .negated ∧
      article92.expected .established .negated .negated .undetermined = .undetermined ∧
      article92.expected .negated .negated .negated .negated = .negated ∧
      article92.expected .undetermined .negated .negated .negated = .undetermined := by
  decide
theorem article92_established_iff (destroy pollute damage provided : FactStatus) :
    article92.expected destroy pollute damage provided = .established ↔
      (destroy = .established ∨ pollute = .established ∨ damage = .established) ∧
        provided = .negated := by
  cases destroy <;> cases pollute <;> cases damage <;> cases provided <;>
    simp [article92, FactStatus.or, FactStatus.and]
theorem article92_negated_iff (destroy pollute damage provided : FactStatus) :
    article92.expected destroy pollute damage provided = .negated ↔
      (destroy = .negated ∧ pollute = .negated ∧ damage = .negated) ∨
        provided = .established := by
  cases destroy <;> cases pollute <;> cases damage <;> cases provided <;>
    simp [article92, FactStatus.or, FactStatus.and]

@[legal_model] def article93Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 93 "1"
        "因污染长江流域环境、破坏长江流域生态造成他人损害的，侵权人应当承担侵权责任。"
     methods := [.literal]
     conclusion := "因污染长江流域环境、破坏长江流域生态造成他人损害的，触发侵权人承担侵权责任。"
     scopeNote := "只核第93条第1款侵权责任触发；污染环境、破坏生态与造成他人损害逐项独立入参。"
     externalFacts := ["是否污染长江流域环境",
       "是否破坏长江流域生态",
       "是否造成他人损害"] },
   fun pollute damage harm => (pollute.or damage).and harm⟩
theorem article93Paragraph1_established :
    article93Paragraph1.expected .established .negated .established = .established ∧
      article93Paragraph1.expected .negated .established .established = .established := by
  decide
theorem article93Paragraph1_gates :
    article93Paragraph1.expected .established .established .negated = .negated ∧
      article93Paragraph1.expected .negated .negated .established = .negated ∧
      article93Paragraph1.expected .undetermined .negated .established = .undetermined ∧
      article93Paragraph1.expected .established .negated .undetermined = .undetermined := by
  decide
theorem article93Paragraph1_established_iff (pollute damage harm : FactStatus) :
    article93Paragraph1.expected pollute damage harm = .established ↔
      (pollute = .established ∨ damage = .established) ∧ harm = .established := by
  cases pollute <;> cases damage <;> cases harm <;>
    simp [article93Paragraph1, FactStatus.or, FactStatus.and]
theorem article93Paragraph1_negated_iff (pollute damage harm : FactStatus) :
    article93Paragraph1.expected pollute damage harm = .negated ↔
      (pollute = .negated ∧ damage = .negated) ∨ harm = .negated := by
  cases pollute <;> cases damage <;> cases harm <;>
    simp [article93Paragraph1, FactStatus.or, FactStatus.and]

@[legal_model] def article93Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 93 "2"
        "违反国家规定造成长江流域生态环境损害的，国家规定的机关或者法律规定的组织有权请求侵权人承担修复责任、赔偿损失和有关费用。"
     methods := [.literal]
     conclusion := "违反国家规定造成长江流域生态环境损害的，国家规定的机关或者法律规定的组织有权请求侵权人承担修复责任、赔偿损失和有关费用。"
     scopeNote := "只核第93条第2款修复、赔偿请求权触发；违反国家规定、造成生态环境损害与请求主体类别逐项独立入参。"
     externalFacts := ["是否违反国家规定",
       "是否造成长江流域生态环境损害",
       "请求主体是否属于国家规定的机关",
       "请求主体是否属于法律规定的组织"] },
   fun violation damage organ organization => (violation.and damage).and (organ.or organization)⟩
theorem article93Paragraph2_established :
    article93Paragraph2.expected .established .established .established .negated =
        .established ∧
      article93Paragraph2.expected .established .established .negated .established =
        .established := by
  decide
theorem article93Paragraph2_gates :
    article93Paragraph2.expected .negated .established .established .established =
        .negated ∧
      article93Paragraph2.expected .established .established .negated .negated = .negated ∧
      article93Paragraph2.expected .established .undetermined .established .negated =
        .undetermined ∧
      article93Paragraph2.expected .established .established .undetermined .negated =
        .undetermined := by
  decide
theorem article93Paragraph2_established_iff
    (violation damage organ organization : FactStatus) :
    article93Paragraph2.expected violation damage organ organization = .established ↔
      violation = .established ∧ damage = .established ∧
        (organ = .established ∨ organization = .established) := by
  cases violation <;> cases damage <;> cases organ <;> cases organization <;>
    simp [article93Paragraph2, FactStatus.or, FactStatus.and]
theorem article93Paragraph2_negated_iff
    (violation damage organ organization : FactStatus) :
    article93Paragraph2.expected violation damage organ organization = .negated ↔
      violation = .negated ∨ damage = .negated ∨
        (organ = .negated ∧ organization = .negated) := by
  cases violation <;> cases damage <;> cases organ <;> cases organization <;>
    simp [article93Paragraph2, FactStatus.or, FactStatus.and]

@[legal_model] def article94 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2021-03-01"⟩ 94 "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定，构成犯罪的，触发依法追究刑事责任。"
     scopeNote := "只核第94条刑事责任触发；违反本法规定与构成犯罪逐项独立入参。"
     externalFacts := ["是否违反本法规定",
       "是否构成犯罪"] },
   fun violation crime => violation.and crime⟩
theorem article94_established :
    article94.expected .established .established = .established := by
  decide
theorem article94_gates :
    article94.expected .negated .established = .negated ∧
      article94.expected .established .negated = .negated ∧
      article94.expected .undetermined .established = .undetermined ∧
      article94.expected .established .undetermined = .undetermined := by
  decide
theorem article94_established_iff (violation crime : FactStatus) :
    article94.expected violation crime = .established ↔
      violation = .established ∧ crime = .established := by
  cases violation <;> cases crime <;> simp [article94, FactStatus.and]
theorem article94_negated_iff (violation crime : FactStatus) :
    article94.expected violation crime = .negated ↔
      violation = .negated ∨ crime = .negated := by
  cases violation <;> cases crime <;> simp [article94, FactStatus.and]

end CnLaw.Semantics.Ecology.YangtzeRiver.PenaltyTiers
