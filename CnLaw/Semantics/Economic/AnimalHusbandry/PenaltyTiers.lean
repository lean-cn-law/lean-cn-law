import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国畜牧法》第77条至第81条、第83条、第84条、第86条至第90条、第92条 · 罚款档次与处罚触发

2022年10月30日修订，2023年3月1日起施行
（版本键2023-03-01），全法共94条。原文逐字核对
仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S037）。

本专题只核十三条：第77条农业农村主管部门及其
工作人员列举行为的处分触发；第78条擅自处理受
保护的畜禽遗传资源造成损失的罚款；第79条列举
行为的罚款与没收触发；第80条未经批准向境外
输出畜禽遗传资源依照海关法追究责任与海关移送
扣留资源触发；第81条销售、推广未经审定或者
鉴定的畜禽品种、配套系按违法所得分档罚款与
没收触发；第83条违反第二十九条依照广告法追究
责任触发；第84条使用的种畜禽不符合种用标准
按违法所得分档罚款与没收触发；第86条兴办畜禽
养殖场未备案、未建立或者未保存养殖档案的罚款
与责令限期改正触发；第87条违反第四十三条养殖
畜禽依照有关法律、行政法规处理处罚触发；
第88条第1款未附具合格证明、家畜系谱等三类
行为的罚款与责令改正触发、第2款未附具检疫
证明、伪造变造畜禽标识等依照动物防疫法追究
责任触发；第89条未经定点从事畜禽屠宰活动依照
有关法律法规处理处罚触发；第90条畜禽屠宰企业
不再具备规定条件的停业整顿、责令关闭与吊销
定点屠宰证书触发；第92条构成犯罪依法追究刑事
责任触发。

既有登记第13、15至17、21、24、26、28、31、39
至41、50、62、82、85、91条不重证，故本专题不含
第82、85、91条；第93条用语含义与第94条施行
日期不在本专题内，不另写本地日期比较。第77条
与第79条冒号后列举行为镜像规范层未逐项给出，
本专题收窄为「有列举行为之一」单项外部事实
入参、引文止于冒号，不编造列举项，并明示待
复核；第79条引文末尾冒号为镜像原文的半角
冒号，逐字保留。

金额约定：罚款区间与违法所得均以整数分计，
档次含本数；「可以处一万元以下」等裁量档下限
为零，表示可以不处或者处零至上限；没有违法
所得以违法所得为零计，落入不足门槛档；违法
所得为负数属非法输入，区间无结果、不编码为
零，且不污染没收等独立触发。责令停止违法行为
不在本专题结论内；没收、责令限期改正、责令
改正、处分、转致其他法律追究责任、移送、停业
整顿、责令关闭与吊销证书只核触发。并列行为、
并列主体逐项独立入参；附加事实未定时，可能
影响的区间无结果、相应触发保留未定，且不污染
不依赖该事实的区间或者触发。
-/

namespace CnLaw.Semantics.Economic.AnimalHusbandry.PenaltyTiers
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

/-- 一项触发结论。 -/
@[legal_model] structure TriggerResult where
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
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

@[legal_auxiliary "三值析取否定条件，供并列行为否定刻画证明"]
theorem factStatus_or_negated_iff (a b : FactStatus) :
    (a.or b) = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取否定条件，供合取要件否定刻画证明"]
theorem factStatus_and_negated_iff (a b : FactStatus) :
    (a.and b) = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article77 :
    LegalModel (FactStatus → TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 77 "1"
        "违反本法规定，县级以上人民政府农业农村主管部门及其工作人员有下列行为之一的，对直接负责的主管人员和其他直接责任人员依法给予处分："
     methods := [.literal]
     conclusion := "县级以上人民政府农业农村主管部门及其工作人员有第七十七条列举行为之一的，触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第77条处分触发；冒号后列举行为镜像规范层未逐项给出，收窄为有列举行为之一单项外部事实入参、引文止于冒号，处分种类与程序不在本结论内。"
     externalFacts := ["县级以上人民政府农业农村主管部门及其工作人员是否有第七十七条列举行为之一（镜像未逐项给出列举项）"] },
   fun listed => ⟨listed⟩⟩

theorem article77_established :
    (article77.expected .established).trigger = .established := by
  decide
theorem article77_gates :
    (article77.expected .negated).trigger = .negated ∧
      (article77.expected .undetermined).trigger = .undetermined := by
  decide
theorem article77_trigger_iff (listed : FactStatus) :
    (article77.expected listed).trigger = .established ↔
      listed = .established := by
  cases listed <;> simp [article77]
theorem article77_trigger_negated_iff (listed : FactStatus) :
    (article77.expected listed).trigger = .negated ↔
      listed = .negated := by
  cases listed <;> simp [article77]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 78 "1"
        "违反本法第十四条第二款规定，擅自处理受保护的畜禽遗传资源，造成畜禽遗传资源损失的，由省级以上人民政府农业农村主管部门处十万元以上一百万元以下罚款。"
     methods := [.literal]
     conclusion := "违反第十四条第二款规定，擅自处理受保护的畜禽遗传资源且造成畜禽遗传资源损失的，处十万元以上一百万元以下罚款。"
     scopeNote := "只核第78条罚款区间；擅自处理与造成损失两项要件合取入参，罚款触发与区间同门控，处罚机关层级不在本结论内。"
     externalFacts := ["是否违反第十四条第二款规定擅自处理受保护的畜禽遗传资源",
       "是否造成畜禽遗传资源损失"] },
   fun conduct loss =>
     let gate := conduct.and loss
     ⟨match gate with
      | .established => some ⟨10000000, 100000000⟩
      | _ => none, gate⟩⟩

theorem article78_established :
    (article78.expected .established .established).fine =
        some ⟨10000000, 100000000⟩ ∧
      (article78.expected .established .established).trigger =
        .established := by
  decide
theorem article78_gates :
    (article78.expected .established .negated).fine = none ∧
      (article78.expected .negated .established).fine = none ∧
      (article78.expected .established .undetermined).fine = none ∧
      (article78.expected .established .undetermined).trigger =
        .undetermined := by
  decide
theorem article78_fine_characterization (conduct loss : FactStatus)
    (range : FineRange) :
    (article78.expected conduct loss).fine = some range ↔
      conduct = .established ∧ loss = .established ∧
        range = ⟨10000000, 100000000⟩ := by
  cases conduct <;> cases loss <;>
    simp [article78, FactStatus.and, eq_comm]
theorem article78_trigger_iff (conduct loss : FactStatus) :
    (article78.expected conduct loss).trigger = .established ↔
      conduct = .established ∧ loss = .established := by
  cases conduct <;> cases loss <;> simp [article78, FactStatus.and]

@[legal_model] def article79 :
    LegalModel (FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 79 "1"
        "违反本法规定，有下列行为之一的，由省级以上人民政府农业农村主管部门责令停止违法行为，没收畜禽遗传资源和违法所得，并处五万元以上五十万元以下罚款:"
     methods := [.literal]
     conclusion := "有第七十九条列举行为之一的，并处五万元以上五十万元以下罚款并触发没收畜禽遗传资源和违法所得。"
     scopeNote := "只核第79条罚款区间与没收触发；冒号后列举行为镜像规范层未逐项给出，收窄为有列举行为之一单项外部事实入参、引文止于镜像原文半角冒号，责令停止违法行为不在本结论内。"
     externalFacts := ["是否有第七十九条列举行为之一（镜像未逐项给出列举项）"] },
   fun listed =>
     ⟨match listed with
      | .established => some ⟨5000000, 50000000⟩
      | _ => none, listed⟩⟩

theorem article79_established :
    (article79.expected .established).fine = some ⟨5000000, 50000000⟩ ∧
      (article79.expected .established).trigger = .established := by
  decide
theorem article79_gates :
    (article79.expected .negated).fine = none ∧
      (article79.expected .undetermined).fine = none ∧
      (article79.expected .undetermined).trigger = .undetermined := by
  decide
theorem article79_fine_characterization (listed : FactStatus)
    (range : FineRange) :
    (article79.expected listed).fine = some range ↔
      listed = .established ∧ range = ⟨5000000, 50000000⟩ := by
  cases listed <;> simp [article79, eq_comm]
theorem article79_trigger_iff (listed : FactStatus) :
    (article79.expected listed).trigger = .established ↔
      listed = .established := by
  cases listed <;> simp [article79]

@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 80 "1"
        "违反本法规定，未经国务院农业农村主管部门批准，向境外输出畜禽遗传资源的，依照《中华人民共和国海关法》的有关规定追究法律责任。"
     supporting := [⟨.inEdition ⟨"cn_05_037", "2023-03-01"⟩ 80 "1"
        "海关应当将扣留的畜禽遗传资源移送省、自治区、直辖市人民政府农业农村主管部门处理。",
       .relatedProvision, "同一款第二句的海关移送义务，与第一句转致追究责任并列核验。"⟩]
     methods := [.literal]
     conclusion := "未经国务院农业农村主管部门批准向境外输出畜禽遗传资源的，触发依照海关法有关规定追究法律责任；海关扣留畜禽遗传资源的，触发移送省级农业农村主管部门处理。"
     scopeNote := "只核第80条转致海关法追究责任与海关移送扣留资源两项触发；未经批准与向境外输出合取入参，海关法具体处罚与移送程序不在本结论内。"
     externalFacts := ["是否未经国务院农业农村主管部门批准",
       "是否向境外输出畜禽遗传资源",
       "海关是否扣留了畜禽遗传资源"] },
   fun noApproval exportAbroad detained =>
     ⟨noApproval.and exportAbroad, detained⟩⟩

theorem article80_established :
    (article80.expected .established .established .established).firstTrigger =
        .established ∧
      (article80.expected .established .established .established).secondTrigger =
        .established := by
  decide
theorem article80_gates :
    (article80.expected .negated .established .established).firstTrigger =
        .negated ∧
      (article80.expected .established .established .negated).secondTrigger =
        .negated ∧
      (article80.expected .undetermined .established .undetermined).firstTrigger =
        .undetermined ∧
      (article80.expected .established .negated .undetermined).secondTrigger =
        .undetermined := by
  decide
theorem article80_first_trigger_iff (noApproval exportAbroad detained : FactStatus) :
    (article80.expected noApproval exportAbroad detained).firstTrigger =
        .established ↔
      noApproval = .established ∧ exportAbroad = .established := by
  cases noApproval <;> cases exportAbroad <;> cases detained <;>
    simp [article80, FactStatus.and]
theorem article80_second_trigger_iff (noApproval exportAbroad detained : FactStatus) :
    (article80.expected noApproval exportAbroad detained).secondTrigger =
        .established ↔
      detained = .established := by
  cases noApproval <;> cases exportAbroad <;> cases detained <;>
    simp [article80, FactStatus.and]

@[legal_model] def article81 :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 81 "1"
        "违反本法规定，销售、推广未经审定或者鉴定的畜禽品种、配套系的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，没收畜禽和违法所得；违法所得在五万元以上的，并处违法所得一倍以上三倍以下罚款；没有违法所得或者违法所得不足五万元的，并处五千元以上五万元以下罚款。"
     methods := [.literal]
     conclusion := "销售或者推广未经审定或者鉴定的畜禽品种、配套系的，违法所得在五万元以上的并处违法所得一倍以上三倍以下罚款，没有违法所得或者违法所得不足五万元的并处五千元以上五万元以下罚款，并触发没收畜禽和违法所得。"
     scopeNote := "只核第81条按违法所得分档罚款区间与没收触发；销售与推广逐项独立入参，违法所得以整数分计、为零表示没有违法所得、为负数区间无结果且不污染没收触发，责令停止违法行为不在本结论内。"
     externalFacts := ["是否销售未经审定或者鉴定的畜禽品种、配套系",
       "是否推广未经审定或者鉴定的畜禽品种、配套系",
       "违法所得（整数分，零表示没有违法所得）"] },
   fun sell promote gainsFen =>
     let conduct := sell.or promote
     ⟨match conduct with
      | .established =>
          if 5000000 ≤ gainsFen then some ⟨gainsFen, 3 * gainsFen⟩
          else if 0 ≤ gainsFen then some ⟨500000, 5000000⟩
          else none
      | _ => none, conduct⟩⟩

theorem article81_established :
    (article81.expected .established .negated 5000000).fine =
        some ⟨5000000, 15000000⟩ ∧
      (article81.expected .negated .established 4999999).fine =
        some ⟨500000, 5000000⟩ ∧
      (article81.expected .established .negated 0).fine =
        some ⟨500000, 5000000⟩ ∧
      (article81.expected .established .negated 5000000).trigger =
        .established := by
  decide
theorem article81_gates :
    (article81.expected .negated .negated 5000000).fine = none ∧
      (article81.expected .undetermined .negated 5000000).fine = none ∧
      (article81.expected .undetermined .negated 5000000).trigger =
        .undetermined ∧
      (article81.expected .established .undetermined (-1)).fine = none ∧
      (article81.expected .established .undetermined (-1)).trigger =
        .established ∧
      (article81.expected .established .undetermined 6000000).fine =
        some ⟨6000000, 18000000⟩ := by
  decide
theorem article81_fine_characterization (sell promote : FactStatus)
    (gainsFen : Int) (range : FineRange) :
    (article81.expected sell promote gainsFen).fine = some range ↔
      ((sell = .established ∨ promote = .established) ∧
          5000000 ≤ gainsFen ∧ range = ⟨gainsFen, 3 * gainsFen⟩) ∨
      ((sell = .established ∨ promote = .established) ∧
          0 ≤ gainsFen ∧ gainsFen < 5000000 ∧
          range = ⟨500000, 5000000⟩) := by
  cases sell <;> cases promote <;>
    simp [article81, FactStatus.or, eq_comm] <;>
    split <;> simp_all <;> omega
theorem article81_trigger_iff (sell promote : FactStatus) (gainsFen : Int) :
    (article81.expected sell promote gainsFen).trigger = .established ↔
      sell = .established ∨ promote = .established := by
  cases sell <;> cases promote <;> simp [article81, FactStatus.or]

@[legal_model] def article83 :
    LegalModel (FactStatus → TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 83 "1"
        "违反本法第二十九条规定的，依照《中华人民共和国广告法》的有关规定追究法律责任。"
     methods := [.literal]
     conclusion := "违反第二十九条规定的，触发依照广告法有关规定追究法律责任。"
     scopeNote := "只核第83条转致广告法追究责任触发；第二十九条具体行为与广告法处罚不在本结论内。"
     externalFacts := ["是否违反第二十九条规定"] },
   fun violate => ⟨violate⟩⟩

theorem article83_established :
    (article83.expected .established).trigger = .established := by
  decide
theorem article83_gates :
    (article83.expected .negated).trigger = .negated ∧
      (article83.expected .undetermined).trigger = .undetermined := by
  decide
theorem article83_trigger_iff (violate : FactStatus) :
    (article83.expected violate).trigger = .established ↔
      violate = .established := by
  cases violate <;> simp [article83]
theorem article83_trigger_negated_iff (violate : FactStatus) :
    (article83.expected violate).trigger = .negated ↔
      violate = .negated := by
  cases violate <;> simp [article83]

@[legal_model] def article84 :
    LegalModel (FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 84 "1"
        "违反本法规定，使用的种畜禽不符合种用标准的，由县级以上地方人民政府农业农村主管部门责令停止违法行为，没收种畜禽和违法所得；违法所得在五千元以上的，并处违法所得一倍以上二倍以下罚款；没有违法所得或者违法所得不足五千元的，并处一千元以上五千元以下罚款。"
     methods := [.literal]
     conclusion := "使用的种畜禽不符合种用标准的，违法所得在五千元以上的并处违法所得一倍以上二倍以下罚款，没有违法所得或者违法所得不足五千元的并处一千元以上五千元以下罚款，并触发没收种畜禽和违法所得。"
     scopeNote := "只核第84条按违法所得分档罚款区间与没收触发；违法所得以整数分计、为零表示没有违法所得、为负数区间无结果且不污染没收触发，责令停止违法行为不在本结论内。"
     externalFacts := ["是否使用的种畜禽不符合种用标准",
       "违法所得（整数分，零表示没有违法所得）"] },
   fun conduct gainsFen =>
     ⟨match conduct with
      | .established =>
          if 500000 ≤ gainsFen then some ⟨gainsFen, 2 * gainsFen⟩
          else if 0 ≤ gainsFen then some ⟨100000, 500000⟩
          else none
      | _ => none, conduct⟩⟩

theorem article84_established :
    (article84.expected .established 500000).fine =
        some ⟨500000, 1000000⟩ ∧
      (article84.expected .established 499999).fine =
        some ⟨100000, 500000⟩ ∧
      (article84.expected .established 0).fine =
        some ⟨100000, 500000⟩ ∧
      (article84.expected .established 500000).trigger =
        .established := by
  decide
theorem article84_gates :
    (article84.expected .negated 500000).fine = none ∧
      (article84.expected .undetermined 500000).fine = none ∧
      (article84.expected .undetermined 500000).trigger =
        .undetermined ∧
      (article84.expected .established (-1)).fine = none ∧
      (article84.expected .established (-1)).trigger =
        .established := by
  decide
theorem article84_fine_characterization (conduct : FactStatus)
    (gainsFen : Int) (range : FineRange) :
    (article84.expected conduct gainsFen).fine = some range ↔
      (conduct = .established ∧ 500000 ≤ gainsFen ∧
          range = ⟨gainsFen, 2 * gainsFen⟩) ∨
      (conduct = .established ∧ 0 ≤ gainsFen ∧ gainsFen < 500000 ∧
          range = ⟨100000, 500000⟩) := by
  cases conduct <;> simp [article84, eq_comm] <;>
    split <;> simp_all <;> omega
theorem article84_trigger_iff (conduct : FactStatus) (gainsFen : Int) :
    (article84.expected conduct gainsFen).trigger = .established ↔
      conduct = .established := by
  cases conduct <;> simp [article84]

@[legal_model] def article86 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 86 "1"
        "违反本法规定，兴办畜禽养殖场未备案，畜禽养殖场未建立养殖档案或者未按照规定保存养殖档案的，由县级以上地方人民政府农业农村主管部门责令限期改正，可以处一万元以下罚款。"
     methods := [.literal]
     conclusion := "兴办畜禽养殖场未备案、畜禽养殖场未建立养殖档案或者未按照规定保存养殖档案任一确立的，可以处一万元以下罚款并触发责令限期改正。"
     scopeNote := "只核第86条罚款区间与责令限期改正触发；三类行为逐项独立入参，裁量档下限为零表示可以不处，改正期限不在本结论内。"
     externalFacts := ["是否兴办畜禽养殖场未备案",
       "是否畜禽养殖场未建立养殖档案",
       "是否畜禽养殖场未按照规定保存养殖档案"] },
   fun unfiled noRecords notKept =>
     let conduct := (unfiled.or noRecords).or notKept
     ⟨match conduct with
      | .established => some ⟨0, 1000000⟩
      | _ => none, conduct⟩⟩

theorem article86_established :
    (article86.expected .established .negated .negated).fine =
        some ⟨0, 1000000⟩ ∧
      (article86.expected .negated .negated .established).fine =
        some ⟨0, 1000000⟩ ∧
      (article86.expected .negated .established .negated).trigger =
        .established := by
  decide
theorem article86_gates :
    (article86.expected .negated .negated .negated).fine = none ∧
      (article86.expected .undetermined .negated .negated).fine = none ∧
      (article86.expected .undetermined .negated .negated).trigger =
        .undetermined ∧
      (article86.expected .established .undetermined .negated).fine =
        some ⟨0, 1000000⟩ := by
  decide
theorem article86_fine_characterization
    (unfiled noRecords notKept : FactStatus) (range : FineRange) :
    (article86.expected unfiled noRecords notKept).fine = some range ↔
      (unfiled = .established ∨ noRecords = .established ∨
          notKept = .established) ∧
        range = ⟨0, 1000000⟩ := by
  cases unfiled <;> cases noRecords <;> cases notKept <;>
    simp [article86, FactStatus.or, eq_comm]
theorem article86_trigger_iff (unfiled noRecords notKept : FactStatus) :
    (article86.expected unfiled noRecords notKept).trigger =
        .established ↔
      unfiled = .established ∨ noRecords = .established ∨
        notKept = .established := by
  cases unfiled <;> cases noRecords <;> cases notKept <;>
    simp [article86, FactStatus.or]

@[legal_model] def article87 :
    LegalModel (FactStatus → TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 87 "1"
        "违反本法第四十三条规定养殖畜禽的，依照有关法律、行政法规的规定处理、处罚。"
     methods := [.literal]
     conclusion := "违反第四十三条规定养殖畜禽的，触发依照有关法律、行政法规的规定处理、处罚。"
     scopeNote := "只核第87条转致有关法律、行政法规处理处罚触发；第四十三条具体禁养范围与转致规范处罚不在本结论内。"
     externalFacts := ["是否违反第四十三条规定养殖畜禽"] },
   fun violate => ⟨violate⟩⟩

theorem article87_established :
    (article87.expected .established).trigger = .established := by
  decide
theorem article87_gates :
    (article87.expected .negated).trigger = .negated ∧
      (article87.expected .undetermined).trigger = .undetermined := by
  decide
theorem article87_trigger_iff (violate : FactStatus) :
    (article87.expected violate).trigger = .established ↔
      violate = .established := by
  cases violate <;> simp [article87]
theorem article87_trigger_negated_iff (violate : FactStatus) :
    (article87.expected violate).trigger = .negated ↔
      violate = .negated := by
  cases violate <;> simp [article87]

@[legal_model] def article88Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 88 "1"
        "违反本法规定，销售的种畜禽未附具种畜禽合格证明、家畜系谱，销售、收购国务院农业农村主管部门规定应当加施标识而没有标识的畜禽，或者重复使用畜禽标识的，由县级以上地方人民政府农业农村主管部门和市场监督管理部门按照职责分工责令改正，可以处二千元以下罚款。"
     methods := [.literal]
     conclusion := "销售的种畜禽未附具种畜禽合格证明、未附具家畜系谱，销售、收购应当加施标识而没有标识的畜禽，或者重复使用畜禽标识任一确立的，可以处二千元以下罚款并触发责令改正。"
     scopeNote := "只核第88条第1款罚款区间与责令改正触发；未附具合格证明、未附具家畜系谱、销售收购无标识畜禽、重复使用标识逐项独立入参，裁量档下限为零表示可以不处，职责分工不在本结论内。"
     externalFacts := ["是否销售的种畜禽未附具种畜禽合格证明",
       "是否销售的种畜禽未附具家畜系谱",
       "是否销售、收购国务院农业农村主管部门规定应当加施标识而没有标识的畜禽",
       "是否重复使用畜禽标识"] },
   fun noCertificate noPedigree unmarked reuse =>
     let conduct := ((noCertificate.or noPedigree).or unmarked).or reuse
     ⟨match conduct with
      | .established => some ⟨0, 200000⟩
      | _ => none, conduct⟩⟩

theorem article88Paragraph1_established :
    (article88Paragraph1.expected .established .negated .negated .negated).fine =
        some ⟨0, 200000⟩ ∧
      (article88Paragraph1.expected .negated .negated .negated .established).fine =
        some ⟨0, 200000⟩ ∧
      (article88Paragraph1.expected .negated .established .negated .negated).trigger =
        .established := by
  decide
theorem article88Paragraph1_gates :
    (article88Paragraph1.expected .negated .negated .negated .negated).fine =
        none ∧
      (article88Paragraph1.expected .undetermined .negated .negated .negated).fine =
        none ∧
      (article88Paragraph1.expected .undetermined .negated .negated .negated).trigger =
        .undetermined ∧
      (article88Paragraph1.expected .established .undetermined .negated .negated).fine =
        some ⟨0, 200000⟩ := by
  decide
theorem article88Paragraph1_fine_characterization
    (noCertificate noPedigree unmarked reuse : FactStatus)
    (range : FineRange) :
    (article88Paragraph1.expected noCertificate noPedigree unmarked reuse).fine =
        some range ↔
      (noCertificate = .established ∨ noPedigree = .established ∨
          unmarked = .established ∨ reuse = .established) ∧
        range = ⟨0, 200000⟩ := by
  cases noCertificate <;> cases noPedigree <;> cases unmarked <;>
    cases reuse <;> simp [article88Paragraph1, FactStatus.or, eq_comm]
theorem article88Paragraph1_trigger_iff
    (noCertificate noPedigree unmarked reuse : FactStatus) :
    (article88Paragraph1.expected noCertificate noPedigree unmarked reuse).trigger =
        .established ↔
      noCertificate = .established ∨ noPedigree = .established ∨
        unmarked = .established ∨ reuse = .established := by
  cases noCertificate <;> cases noPedigree <;> cases unmarked <;>
    cases reuse <;> simp [article88Paragraph1, FactStatus.or]

@[legal_model] def article88Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 88 "2"
        "销售的种畜禽未附具检疫证明，伪造、变造畜禽标识，或者持有、使用伪造、变造的畜禽标识的，依照《中华人民共和国动物防疫法》的有关规定追究法律责任。"
     methods := [.literal]
     conclusion := "销售的种畜禽未附具检疫证明、伪造或者变造畜禽标识、持有或者使用伪造变造的畜禽标识任一确立的，触发依照动物防疫法有关规定追究法律责任。"
     scopeNote := "只核第88条第2款转致动物防疫法追究责任触发；三类行为逐项独立入参，动物防疫法具体处罚不在本结论内。"
     externalFacts := ["是否销售的种畜禽未附具检疫证明",
       "是否伪造、变造畜禽标识",
       "是否持有、使用伪造、变造的畜禽标识"] },
   fun noQuarantine forge holdUse =>
     ⟨(noQuarantine.or forge).or holdUse⟩⟩

theorem article88Paragraph2_established :
    (article88Paragraph2.expected .established .negated .negated).trigger =
        .established ∧
      (article88Paragraph2.expected .negated .negated .established).trigger =
        .established := by
  decide
theorem article88Paragraph2_gates :
    (article88Paragraph2.expected .negated .negated .negated).trigger =
        .negated ∧
      (article88Paragraph2.expected .undetermined .negated .negated).trigger =
        .undetermined ∧
      (article88Paragraph2.expected .established .undetermined .negated).trigger =
        .established := by
  decide
theorem article88Paragraph2_trigger_iff
    (noQuarantine forge holdUse : FactStatus) :
    (article88Paragraph2.expected noQuarantine forge holdUse).trigger =
        .established ↔
      noQuarantine = .established ∨ forge = .established ∨
        holdUse = .established := by
  cases noQuarantine <;> cases forge <;> cases holdUse <;>
    simp [article88Paragraph2, FactStatus.or]
theorem article88Paragraph2_trigger_negated_iff
    (noQuarantine forge holdUse : FactStatus) :
    (article88Paragraph2.expected noQuarantine forge holdUse).trigger =
        .negated ↔
      noQuarantine = .negated ∧ forge = .negated ∧
        holdUse = .negated := by
  cases noQuarantine <;> cases forge <;> cases holdUse <;>
    simp [article88Paragraph2, FactStatus.or]

@[legal_model] def article89 :
    LegalModel (FactStatus → FactStatus → TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 89 "1"
        "违反本法规定，未经定点从事畜禽屠宰活动的，依照有关法律法规的规定处理、处罚。"
     methods := [.literal]
     conclusion := "未经定点从事畜禽屠宰活动的，触发依照有关法律法规的规定处理、处罚。"
     scopeNote := "只核第89条转致有关法律法规处理处罚触发；未经定点与从事畜禽屠宰活动合取入参，转致规范处罚不在本结论内。"
     externalFacts := ["是否未经定点",
       "是否从事畜禽屠宰活动"] },
   fun undesignated slaughter => ⟨undesignated.and slaughter⟩⟩

theorem article89_established :
    (article89.expected .established .established).trigger =
        .established := by
  decide
theorem article89_gates :
    (article89.expected .negated .established).trigger = .negated ∧
      (article89.expected .established .negated).trigger = .negated ∧
      (article89.expected .undetermined .established).trigger =
        .undetermined := by
  decide
theorem article89_trigger_iff (undesignated slaughter : FactStatus) :
    (article89.expected undesignated slaughter).trigger = .established ↔
      undesignated = .established ∧ slaughter = .established := by
  cases undesignated <;> cases slaughter <;> simp [article89, FactStatus.and]
theorem article89_trigger_negated_iff (undesignated slaughter : FactStatus) :
    (article89.expected undesignated slaughter).trigger = .negated ↔
      undesignated = .negated ∨ slaughter = .negated := by
  cases undesignated <;> cases slaughter <;> simp [article89, FactStatus.and]

@[legal_model] def article90 :
    LegalModel (FactStatus → FactStatus → FactStatus → ThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 90 "1"
        "县级以上地方人民政府农业农村主管部门发现畜禽屠宰企业不再具备本法规定条件的，应当责令停业整顿，并限期整改；逾期仍未达到本法规定条件的，责令关闭，对实行定点屠宰管理的，由发证机关依法吊销定点屠宰证书。"
     methods := [.literal]
     conclusion := "发现畜禽屠宰企业不再具备本法规定条件的，触发责令停业整顿并限期整改；逾期仍未达到本法规定条件的，触发责令关闭；对实行定点屠宰管理的，触发由发证机关依法吊销定点屠宰证书。"
     scopeNote := "只核第90条停业整顿限期整改、责令关闭与吊销定点屠宰证书三项触发；不再具备条件、逾期仍未达到、实行定点屠宰管理逐项独立入参，整改期限与吊销程序不在本结论内。"
     externalFacts := ["是否发现畜禽屠宰企业不再具备本法规定条件",
       "是否逾期仍未达到本法规定条件",
       "是否对该企业实行定点屠宰管理"] },
   fun notQualified overdue designated =>
     ⟨notQualified, notQualified.and overdue,
       (notQualified.and overdue).and designated⟩⟩

theorem article90_established :
    (article90.expected .established .negated .negated).firstTrigger =
        .established ∧
      (article90.expected .established .established .negated).secondTrigger =
        .established ∧
      (article90.expected .established .established .established).thirdTrigger =
        .established := by
  decide
theorem article90_gates :
    (article90.expected .negated .established .established).firstTrigger =
        .negated ∧
      (article90.expected .established .negated .established).secondTrigger =
        .negated ∧
      (article90.expected .established .established .negated).thirdTrigger =
        .negated ∧
      (article90.expected .established .undetermined .established).firstTrigger =
        .established ∧
      (article90.expected .established .undetermined .established).secondTrigger =
        .undetermined := by
  decide
theorem article90_triggers_iff
    (notQualified overdue designated : FactStatus) :
    ((article90.expected notQualified overdue designated).firstTrigger =
        .established ↔ notQualified = .established) ∧
    ((article90.expected notQualified overdue designated).secondTrigger =
        .established ↔
      notQualified = .established ∧ overdue = .established) ∧
    ((article90.expected notQualified overdue designated).thirdTrigger =
        .established ↔
      notQualified = .established ∧ overdue = .established ∧
        designated = .established) := by
  cases notQualified <;> cases overdue <;> cases designated <;>
    simp [article90, FactStatus.and]
theorem article90_third_trigger_negated_iff
    (notQualified overdue designated : FactStatus) :
    (article90.expected notQualified overdue designated).thirdTrigger =
        .negated ↔
      notQualified = .negated ∨ overdue = .negated ∨
        designated = .negated := by
  cases notQualified <;> cases overdue <;> cases designated <;>
    simp [article90, FactStatus.and]

@[legal_model] def article92 :
    LegalModel (FactStatus → TriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_037", "2023-03-01"⟩ 92 "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反本法规定构成犯罪的，触发依法追究刑事责任。"
     scopeNote := "只核第92条刑事责任追究触发；构成何种犯罪与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定构成犯罪"] },
   fun crime => ⟨crime⟩⟩

theorem article92_established :
    (article92.expected .established).trigger = .established := by
  decide
theorem article92_gates :
    (article92.expected .negated).trigger = .negated ∧
      (article92.expected .undetermined).trigger = .undetermined := by
  decide
theorem article92_trigger_iff (crime : FactStatus) :
    (article92.expected crime).trigger = .established ↔
      crime = .established := by
  cases crime <;> simp [article92]
theorem article92_trigger_negated_iff (crime : FactStatus) :
    (article92.expected crime).trigger = .negated ↔
      crime = .negated := by
  cases crime <;> simp [article92]


end CnLaw.Semantics.Economic.AnimalHusbandry.PenaltyTiers
