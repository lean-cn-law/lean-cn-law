import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国动物防疫法》第92、93、94、95、96、99、101、102、103、104、105、106、107、108、109条 · 法律责任触发、罚款幅度与处置分流

1997年7月3日通过，2007年8月30日修订，2013年、2015年
两次修正，2021年1月22日第二次修订、2021年5月1日起
施行（版本键 2021-05-01），全法共113条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S027）。

本专题只核十五条：第92条四种免疫与消毒缺失的改正与
罚款、逾期委托代为处理；第93条未建免疫档案或者未加施
畜禽标识转致《畜牧法》处罚；第94条运载工具等不符合
动物防疫要求的改正与两档罚款；第95条染疫对象未按
规定处置的限期处理、逾期委托与罚款，及造成环境污染
或者生态破坏转致环境保护法律法规处罚；第96条患人畜
共患传染病人员直接从事所列活动的改正、拒不改正与
情节严重两档罚款；第99条四类场所条件变化不再符合
第二十四条条件的警告、限期改正与逾期吊销合格证；
第101条禁止或者限制调运特定动物、动物产品由高风险区
调入低风险区的没收与运输费用倍数罚款；第102条道路
跨省运输动物未经指定通道入省境或者过省境的两档罚款；
第103条转让、伪造、变造与持有、使用伪造或者变造的
检疫证明、检疫标志、畜禽标识的没收与罚款；第104条
擅自发布疫情等三种行为的改正与罚款；第105条无证诊疗
的停止、没收与罚款分档，诊疗机构未按规定防护消毒隔离
处置废弃物的改正、扩散罚款与吊销许可证；第106条未经
执业兽医备案经营性诊疗的停止、没收与对行为人、机构
罚款，执业兽医三种行为的警告、暂停诊疗与吊销资格；
第107条兽医器械产品质量不符合要求的限期整改与情节
严重停业整顿罚款；第108条所列活动单位和个人五种行为
的改正、拒不改正罚款与可以停业整顿；第109条造成人畜
共患传染病传播流行的从重处分处罚、治安管理处罚与
刑事责任分流、民事责任。既有登记第29、51、97、98、
100条不重证；他人在审专题涉及的第4、30、31、32、36、
38、39、40、42条不在本专题内。

第92、104、106条第2款、108条引文在仓库固定镜像中
止于冒号，列举行为取镜像规范层条件字段逐项入参、
不编码穷尽、不编造镜像外文字，逐条在范围说明中写明。
「可以处」「可以责令」只核权限触发，不编码为必须
处罚或者必须停业整顿。罚款金额以人民币分整数计，
区间含本数；大于零的下限档零不合规；负金额保留未定、
不落入否定分支、也不污染无关触发结论。

并列主体、并列行为、并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.AnimalEpidemic.RemainingPenalties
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

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article92 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 92, "1"⟩, "违反本法规定，有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令限期改正，可以处一千元以下罚款；逾期不改正的，处一千元以上五千元以下罚款，由县级以上地方人民政府农业农村主管部门委托动物诊疗机构、无害化处理场所等代为处理，所需费用由违法行为人承担:"⟩
     methods := [.literal]
     conclusion := "有下列行为之一时，责令限期改正与可以处一千元以下罚款的权限触发第一项；逾期不改正时，处一千元以上五千元以下罚款、委托动物诊疗机构或者无害化处理场所等代为处理与所需费用由违法行为人承担触发第二项。四种行为并列独立入参，任一确立时其余未定不污染触发。"
     scopeNote := "只核第92条两项处置触发，结论依次对应限期改正与一千元以下罚款权限、逾期罚款与委托代为处理及费用承担；仓库固定镜像本条引文止于冒号，四种列举行为取镜像规范层条件字段逐项入参、不编码穷尽，罚款金额区间合规另由 article92Fine 核对，委托机构选择与费用数额不在本结论内。"
     externalFacts := ["是否对饲养的动物未按照动物疫病强制免疫计划或者免疫技术规范实施免疫接种", "是否对饲养的种用、乳用动物未按照国务院农业农村主管部门的要求定期开展疫病检测，或者经检测不合格而未按照规定处理", "是否对饲养的犬只未按照规定定期进行狂犬病免疫接种", "是否动物、动物产品的运载工具在装载前和卸载后未按照规定及时清洗、消毒", "是否逾期不改正"] },
   fun noForcedImmunization noPeriodicTestingOrHandling noRabiesImmunization noVehicleCleaningDisinfection overdueNotCorrected => ⟨(((noForcedImmunization.or noPeriodicTestingOrHandling).or noRabiesImmunization).or noVehicleCleaningDisinfection), ((((noForcedImmunization.or noPeriodicTestingOrHandling).or noRabiesImmunization).or noVehicleCleaningDisinfection).and overdueNotCorrected)⟩⟩

theorem article92_established :
    (article92.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article92.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article92_gates :
    (article92.expected .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article92.expected .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article92.expected .negated .established .established .established .established).firstTrigger = .established ∧
      (article92.expected .negated .established .established .established .established).secondTrigger = .established ∧
      (article92.expected .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article92.expected .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article92.expected .established .negated .established .established .established).firstTrigger = .established ∧
      (article92.expected .established .negated .established .established .established).secondTrigger = .established ∧
      (article92.expected .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article92.expected .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article92.expected .established .established .negated .established .established).firstTrigger = .established ∧
      (article92.expected .established .established .negated .established .established).secondTrigger = .established ∧
      (article92.expected .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article92.expected .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article92.expected .established .established .established .negated .established).firstTrigger = .established ∧
      (article92.expected .established .established .established .negated .established).secondTrigger = .established ∧
      (article92.expected .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article92.expected .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article92.expected .established .established .established .established .negated).firstTrigger = .established ∧
      (article92.expected .established .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article92_characterization (noForcedImmunization : FactStatus) (noPeriodicTestingOrHandling : FactStatus) (noRabiesImmunization : FactStatus) (noVehicleCleaningDisinfection : FactStatus) (overdueNotCorrected : FactStatus) :
    ((article92.expected noForcedImmunization noPeriodicTestingOrHandling noRabiesImmunization noVehicleCleaningDisinfection overdueNotCorrected).firstTrigger = .established ↔
        (((noForcedImmunization = .established ∨ noPeriodicTestingOrHandling = .established) ∨ noRabiesImmunization = .established) ∨ noVehicleCleaningDisinfection = .established)) ∧
      ((article92.expected noForcedImmunization noPeriodicTestingOrHandling noRabiesImmunization noVehicleCleaningDisinfection overdueNotCorrected).secondTrigger = .established ↔
        ((((noForcedImmunization = .established ∨ noPeriodicTestingOrHandling = .established) ∨ noRabiesImmunization = .established) ∨ noVehicleCleaningDisinfection = .established) ∧ overdueNotCorrected = .established)) := by
  simp [article92, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article92Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 92, "1"⟩, "可以处一千元以下罚款；逾期不改正的，处一千元以上五千元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款大于零且在一千元以下时，第一档幅度合规确立；拟定罚款在一千元以上五千元以下时，第二档幅度合规确立；恰为一千元时两档均合规。"
     scopeNote := "只核第92条两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 0 < fineCents ∧ fineCents ≤ 100000 then .established else .negated, if 100000 ≤ fineCents ∧ fineCents ≤ 500000 then .established else .negated⟩⟩

theorem article92Fine_established :
    (article92Fine.expected 1).firstTrigger = .established ∧
      (article92Fine.expected 100000).firstTrigger = .established ∧
      (article92Fine.expected 100000).secondTrigger = .established ∧
      (article92Fine.expected 500000).secondTrigger = .established := by
  decide

theorem article92Fine_gates :
    (article92Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article92Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article92Fine.expected 0).firstTrigger = .negated ∧
      (article92Fine.expected 0).secondTrigger = .negated ∧
      (article92Fine.expected 99999).firstTrigger = .established ∧
      (article92Fine.expected 99999).secondTrigger = .negated ∧
      (article92Fine.expected 100001).firstTrigger = .negated ∧
      (article92Fine.expected 100001).secondTrigger = .established ∧
      (article92Fine.expected 500001).firstTrigger = .negated ∧
      (article92Fine.expected 500001).secondTrigger = .negated := by
  decide

theorem article92Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article92Fine.expected fineCents).firstTrigger = .established ↔ 0 < fineCents ∧ fineCents ≤ 100000) ∧
      ((article92Fine.expected fineCents).secondTrigger = .established ↔ 100000 ≤ fineCents ∧ fineCents ≤ 500000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 0 < fineCents ∧ fineCents ≤ 100000 <;>
    by_cases h2 : 100000 ≤ fineCents ∧ fineCents ≤ 500000 <;>
    simp [article92Fine, h, h1, h2]

@[legal_model] def article93 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 93, "1"⟩, "违反本法规定，对经强制免疫的动物未按照规定建立免疫档案，或者未按照规定加施畜禽标识的，依照《中华人民共和国畜牧法》的有关规定处罚。"⟩
     methods := [.literal]
     conclusion := "对经强制免疫的动物未按照规定建立免疫档案，或者未按照规定加施畜禽标识时，依照《中华人民共和国畜牧法》的有关规定处罚的转致触发；建立档案与加施标识两项缺失并列独立入参，任一确立时另一未定不污染。"
     scopeNote := "只核第93条转致《中华人民共和国畜牧法》有关规定处罚的触发；经强制免疫的动物为门控主体对象，未建立免疫档案与未加施畜禽标识逐项独立入参，《中华人民共和国畜牧法》具体处罚种类与幅度不在本结论内。"
     externalFacts := ["对象是否为经强制免疫的动物", "是否未按照规定建立免疫档案", "是否未按照规定加施畜禽标识"] },
   fun forciblyImmunizedAnimal noImmunizationArchive noLivestockIdentification => (forciblyImmunizedAnimal.and (noImmunizationArchive.or noLivestockIdentification))⟩

theorem article93_established :
    article93.expected .established .established .established = .established := by
  decide

theorem article93_gates :
    article93.expected .undetermined .established .established = .undetermined ∧
      article93.expected .negated .established .established = .negated ∧
      article93.expected .established .undetermined .established = .established ∧
      article93.expected .established .negated .established = .established ∧
      article93.expected .established .established .undetermined = .established ∧
      article93.expected .established .established .negated = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article93_characterization (forciblyImmunizedAnimal : FactStatus) (noImmunizationArchive : FactStatus) (noLivestockIdentification : FactStatus) :
    article93.expected forciblyImmunizedAnimal noImmunizationArchive noLivestockIdentification = .established ↔
      (forciblyImmunizedAnimal = .established ∧ (noImmunizationArchive = .established ∨ noLivestockIdentification = .established)) := by
  simp [article93, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article94 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 94, "1"⟩, "违反本法规定，动物、动物产品的运载工具、垫料、包装物、容器等不符合国务院农业农村主管部门规定的动物防疫要求的，由县级以上地方人民政府农业农村主管部门责令改正，可以处五千元以下罚款；情节严重的，处五千元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "动物、动物产品的运载工具、垫料、包装物、容器等不符合国务院农业农村主管部门规定的动物防疫要求时，责令改正与可以处五千元以下罚款的权限触发第一项；情节严重时，处五千元以上五万元以下罚款触发第二项，情节严重未定不污染第一项。"
     scopeNote := "只核第94条两项处置触发；运载工具、垫料、包装物、容器与「等」所涵盖的其他物品不符合动物防疫要求逐项独立入参，罚款金额区间合规另由 article94Fine 核对，动物防疫要求的具体内容不在本结论内。"
     externalFacts := ["是否动物、动物产品的运载工具不符合国务院农业农村主管部门规定的动物防疫要求", "是否垫料不符合国务院农业农村主管部门规定的动物防疫要求", "是否包装物不符合国务院农业农村主管部门规定的动物防疫要求", "是否容器不符合国务院农业农村主管部门规定的动物防疫要求", "是否等其他物品不符合国务院农业农村主管部门规定的动物防疫要求", "是否情节严重"] },
   fun vehicleNoncompliant beddingNoncompliant packagingNoncompliant containerNoncompliant otherItemNoncompliant seriousCircumstances => ⟨((((vehicleNoncompliant.or beddingNoncompliant).or packagingNoncompliant).or containerNoncompliant).or otherItemNoncompliant), (((((vehicleNoncompliant.or beddingNoncompliant).or packagingNoncompliant).or containerNoncompliant).or otherItemNoncompliant).and seriousCircumstances)⟩⟩

theorem article94_established :
    (article94.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article94.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article94_gates :
    (article94.expected .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article94.expected .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article94.expected .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article94.expected .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article94.expected .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article94.expected .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article94.expected .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article94.expected .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article94.expected .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article94.expected .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article94.expected .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article94.expected .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article94.expected .established .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article94.expected .established .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article94.expected .established .established .established .negated .established .established).firstTrigger = .established ∧
      (article94.expected .established .established .established .negated .established .established).secondTrigger = .established ∧
      (article94.expected .established .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article94.expected .established .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article94.expected .established .established .established .established .negated .established).firstTrigger = .established ∧
      (article94.expected .established .established .established .established .negated .established).secondTrigger = .established ∧
      (article94.expected .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article94.expected .established .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article94.expected .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article94.expected .established .established .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article94_characterization (vehicleNoncompliant : FactStatus) (beddingNoncompliant : FactStatus) (packagingNoncompliant : FactStatus) (containerNoncompliant : FactStatus) (otherItemNoncompliant : FactStatus) (seriousCircumstances : FactStatus) :
    ((article94.expected vehicleNoncompliant beddingNoncompliant packagingNoncompliant containerNoncompliant otherItemNoncompliant seriousCircumstances).firstTrigger = .established ↔
        ((((vehicleNoncompliant = .established ∨ beddingNoncompliant = .established) ∨ packagingNoncompliant = .established) ∨ containerNoncompliant = .established) ∨ otherItemNoncompliant = .established)) ∧
      ((article94.expected vehicleNoncompliant beddingNoncompliant packagingNoncompliant containerNoncompliant otherItemNoncompliant seriousCircumstances).secondTrigger = .established ↔
        (((((vehicleNoncompliant = .established ∨ beddingNoncompliant = .established) ∨ packagingNoncompliant = .established) ∨ containerNoncompliant = .established) ∨ otherItemNoncompliant = .established) ∧ seriousCircumstances = .established)) := by
  simp [article94, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article94Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 94, "1"⟩, "可以处五千元以下罚款；情节严重的，处五千元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款大于零且在五千元以下时，第一档幅度合规确立；拟定罚款在五千元以上五万元以下时，第二档幅度合规确立；恰为五千元时两档均合规。"
     scopeNote := "只核第94条两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，情节严重认定不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 0 < fineCents ∧ fineCents ≤ 500000 then .established else .negated, if 500000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩⟩

theorem article94Fine_established :
    (article94Fine.expected 1).firstTrigger = .established ∧
      (article94Fine.expected 500000).firstTrigger = .established ∧
      (article94Fine.expected 500000).secondTrigger = .established ∧
      (article94Fine.expected 5000000).secondTrigger = .established := by
  decide

theorem article94Fine_gates :
    (article94Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article94Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article94Fine.expected 0).firstTrigger = .negated ∧
      (article94Fine.expected 0).secondTrigger = .negated ∧
      (article94Fine.expected 499999).firstTrigger = .established ∧
      (article94Fine.expected 499999).secondTrigger = .negated ∧
      (article94Fine.expected 500001).firstTrigger = .negated ∧
      (article94Fine.expected 500001).secondTrigger = .established ∧
      (article94Fine.expected 5000001).firstTrigger = .negated ∧
      (article94Fine.expected 5000001).secondTrigger = .negated := by
  decide

theorem article94Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article94Fine.expected fineCents).firstTrigger = .established ↔ 0 < fineCents ∧ fineCents ≤ 500000) ∧
      ((article94Fine.expected fineCents).secondTrigger = .established ↔ 500000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 0 < fineCents ∧ fineCents ≤ 500000 <;>
    by_cases h2 : 500000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article94Fine, h, h1, h2]

@[legal_model] def article95 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 95, "1"⟩, "违反本法规定，对染疫动物及其排泄物、染疫动物产品或者被染疫动物、动物产品污染的运载工具、垫料、包装物、容器等未按照规定处置的，由县级以上地方人民政府农业农村主管部门责令限期处理；逾期不处理的，由县级以上地方人民政府农业农村主管部门委托有关单位代为处理，所需费用由违法行为人承担，处五千元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "对染疫动物及其排泄物、染疫动物产品或者被污染的运载工具、垫料、包装物、容器等未按照规定处置时，责令限期处理触发第一项；逾期不处理时，委托有关单位代为处理、所需费用由违法行为人承担与处五千元以上五万元以下罚款触发第二项，逾期未定不污染第一项。"
     scopeNote := "只核第95条第1款两项处置触发；三类处置对象与未按照规定处置逐项独立入参，罚款金额区间合规另由 article95Fine 核对，处置的具体方式与费用数额不在本结论内。"
     externalFacts := ["处置对象是否为染疫动物及其排泄物", "处置对象是否为染疫动物产品", "处置对象是否为被染疫动物、动物产品污染的运载工具、垫料、包装物、容器等", "是否未按照规定处置", "是否逾期不处理"] },
   fun infectedAnimalOrExcreta infectedAnimalProduct contaminatedVehicleBeddingPackagingContainer notDisposedAsRequired overdueNotHandled => ⟨(((infectedAnimalOrExcreta.or infectedAnimalProduct).or contaminatedVehicleBeddingPackagingContainer).and notDisposedAsRequired), ((((infectedAnimalOrExcreta.or infectedAnimalProduct).or contaminatedVehicleBeddingPackagingContainer).and notDisposedAsRequired).and overdueNotHandled)⟩⟩

theorem article95_established :
    (article95.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article95.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article95_gates :
    (article95.expected .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article95.expected .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article95.expected .negated .established .established .established .established).firstTrigger = .established ∧
      (article95.expected .negated .established .established .established .established).secondTrigger = .established ∧
      (article95.expected .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article95.expected .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article95.expected .established .negated .established .established .established).firstTrigger = .established ∧
      (article95.expected .established .negated .established .established .established).secondTrigger = .established ∧
      (article95.expected .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article95.expected .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article95.expected .established .established .negated .established .established).firstTrigger = .established ∧
      (article95.expected .established .established .negated .established .established).secondTrigger = .established ∧
      (article95.expected .established .established .established .undetermined .established).firstTrigger = .undetermined ∧
      (article95.expected .established .established .established .undetermined .established).secondTrigger = .undetermined ∧
      (article95.expected .established .established .established .negated .established).firstTrigger = .negated ∧
      (article95.expected .established .established .established .negated .established).secondTrigger = .negated ∧
      (article95.expected .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article95.expected .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article95.expected .established .established .established .established .negated).firstTrigger = .established ∧
      (article95.expected .established .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article95_characterization (infectedAnimalOrExcreta : FactStatus) (infectedAnimalProduct : FactStatus) (contaminatedVehicleBeddingPackagingContainer : FactStatus) (notDisposedAsRequired : FactStatus) (overdueNotHandled : FactStatus) :
    ((article95.expected infectedAnimalOrExcreta infectedAnimalProduct contaminatedVehicleBeddingPackagingContainer notDisposedAsRequired overdueNotHandled).firstTrigger = .established ↔
        (((infectedAnimalOrExcreta = .established ∨ infectedAnimalProduct = .established) ∨ contaminatedVehicleBeddingPackagingContainer = .established) ∧ notDisposedAsRequired = .established)) ∧
      ((article95.expected infectedAnimalOrExcreta infectedAnimalProduct contaminatedVehicleBeddingPackagingContainer notDisposedAsRequired overdueNotHandled).secondTrigger = .established ↔
        ((((infectedAnimalOrExcreta = .established ∨ infectedAnimalProduct = .established) ∨ contaminatedVehicleBeddingPackagingContainer = .established) ∧ notDisposedAsRequired = .established) ∧ overdueNotHandled = .established)) := by
  simp [article95, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article95Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 95, "2"⟩, "造成环境污染或者生态破坏的，依照环境保护有关法律法规进行处罚。"⟩
     methods := [.literal]
     conclusion := "造成环境污染或者生态破坏时，依照环境保护有关法律法规进行处罚的转致触发；环境污染与生态破坏并列独立入参，任一确立时另一未定不污染。"
     scopeNote := "只核第95条第2款转致环境保护有关法律法规处罚的触发；环境污染与生态破坏逐项独立入参，具体处罚种类与幅度不在本结论内。"
     externalFacts := ["是否造成环境污染", "是否造成生态破坏"] },
   fun environmentalPollution ecologicalDamage => (environmentalPollution.or ecologicalDamage)⟩

theorem article95Para2_established :
    article95Para2.expected .established .established = .established := by
  decide

theorem article95Para2_gates :
    article95Para2.expected .undetermined .established = .established ∧
      article95Para2.expected .negated .established = .established ∧
      article95Para2.expected .established .undetermined = .established ∧
      article95Para2.expected .established .negated = .established := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem article95Para2_characterization (environmentalPollution : FactStatus) (ecologicalDamage : FactStatus) :
    article95Para2.expected environmentalPollution ecologicalDamage = .established ↔
      (environmentalPollution = .established ∨ ecologicalDamage = .established) := by
  simp [article95Para2, factStatus_or_established_iff]

@[legal_model] def article95Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 95, "1"⟩, "处五千元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五千元以上五万元以下时，本条罚款幅度合规确立；区间外不合规，恰为五千元或者五万元均在内。"
     scopeNote := "只核第95条第1款罚款区间的金额合规；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，是否逾期不处理不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 500000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩

theorem article95Fine_established :
    article95Fine.expected 500000 = .established ∧
      article95Fine.expected 5000000 = .established := by
  decide

theorem article95Fine_gates :
    article95Fine.expected (-1) = .undetermined ∧
      article95Fine.expected 0 = .negated ∧
      article95Fine.expected 499999 = .negated ∧
      article95Fine.expected 5000001 = .negated := by
  decide

theorem article95Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article95Fine.expected fineCents = .established ↔ 500000 ≤ fineCents ∧ fineCents ≤ 5000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 500000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article95Fine, h, h1]

@[legal_model] def article96 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 96, "1"⟩, "违反本法规定，患有人畜共患传染病的人员，直接从事动物疫病监测、检测、检验检疫，动物诊疗以及易感染动物的饲养、屠宰、经营、隔离、运输等活动的，由县级以上地方人民政府农业农村或者野生动物保护主管部门责令改正；拒不改正的，处一千元以上一万元以下罚款；情节严重的，处一万元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "患有人畜共患传染病的人员直接从事所列活动时，责令改正触发第一项；拒不改正时，处一千元以上一万元以下罚款触发第二项；情节严重时，处一万元以上五万元以下罚款触发第三项。拒不改正与情节严重逐项独立入参，任一未定不污染其余两项。"
     scopeNote := "只核第96条三项处置触发，结论依次对应责令改正、拒不改正罚款、情节严重罚款；患病人员与十种直接从事活动逐项独立入参，罚款金额区间合规另由 article96Fine 核对，拒不改正与情节严重是否须同时具备待法学复核、本模型按条文并列分列。"
     externalFacts := ["主体是否为患有人畜共患传染病的人员", "是否直接从事动物疫病监测活动", "是否直接从事动物疫病检测活动", "是否直接从事检验检疫活动", "是否直接从事动物诊疗活动", "是否直接从事易感染动物的饲养活动", "是否直接从事易感染动物的屠宰活动", "是否直接从事易感染动物的经营活动", "是否直接从事易感染动物的隔离活动", "是否直接从事易感染动物的运输活动", "是否直接从事等其他活动", "是否拒不改正", "是否情节严重"] },
   fun zoonoticDiseaseCarrier diseaseSurveillance diseaseTesting inspectionQuarantine animalDiagnosisTreatment susceptibleAnimalRaising susceptibleAnimalSlaughter susceptibleAnimalTrade susceptibleAnimalIsolation susceptibleAnimalTransport otherDirectActivity refusesCorrection seriousCircumstances => ⟨(zoonoticDiseaseCarrier.and (((((((((diseaseSurveillance.or diseaseTesting).or inspectionQuarantine).or animalDiagnosisTreatment).or susceptibleAnimalRaising).or susceptibleAnimalSlaughter).or susceptibleAnimalTrade).or susceptibleAnimalIsolation).or susceptibleAnimalTransport).or otherDirectActivity)), ((zoonoticDiseaseCarrier.and (((((((((diseaseSurveillance.or diseaseTesting).or inspectionQuarantine).or animalDiagnosisTreatment).or susceptibleAnimalRaising).or susceptibleAnimalSlaughter).or susceptibleAnimalTrade).or susceptibleAnimalIsolation).or susceptibleAnimalTransport).or otherDirectActivity)).and refusesCorrection), ((zoonoticDiseaseCarrier.and (((((((((diseaseSurveillance.or diseaseTesting).or inspectionQuarantine).or animalDiagnosisTreatment).or susceptibleAnimalRaising).or susceptibleAnimalSlaughter).or susceptibleAnimalTrade).or susceptibleAnimalIsolation).or susceptibleAnimalTransport).or otherDirectActivity)).and seriousCircumstances)⟩⟩

theorem article96_established :
    (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article96_gates :
    (article96.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .undetermined ∧
      (article96.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .undetermined ∧
      (article96.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .undetermined ∧
      (article96.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .negated ∧
      (article96.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .negated ∧
      (article96.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .negated ∧
      (article96.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .undetermined .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .undetermined .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .undetermined .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .negated .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .negated .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .negated .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .undetermined .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .undetermined .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .undetermined .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .negated .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .negated .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .negated .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .undetermined .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .undetermined .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .undetermined .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .negated .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .negated .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .negated .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .undetermined .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .undetermined .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .undetermined .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .negated .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .negated .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .negated .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .undetermined .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .undetermined .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .undetermined .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .negated .established .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .negated .established .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .negated .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .undetermined .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .undetermined .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .undetermined .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .negated .established .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .undetermined .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .negated .established .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .negated .established .established).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .negated .established .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined .established).secondTrigger = .undetermined ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .negated .established).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .negated .established).secondTrigger = .negated ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .negated .established).thirdTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).thirdTrigger = .undetermined ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated).secondTrigger = .established ∧
      (article96.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated).thirdTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article96_characterization (zoonoticDiseaseCarrier : FactStatus) (diseaseSurveillance : FactStatus) (diseaseTesting : FactStatus) (inspectionQuarantine : FactStatus) (animalDiagnosisTreatment : FactStatus) (susceptibleAnimalRaising : FactStatus) (susceptibleAnimalSlaughter : FactStatus) (susceptibleAnimalTrade : FactStatus) (susceptibleAnimalIsolation : FactStatus) (susceptibleAnimalTransport : FactStatus) (otherDirectActivity : FactStatus) (refusesCorrection : FactStatus) (seriousCircumstances : FactStatus) :
    ((article96.expected zoonoticDiseaseCarrier diseaseSurveillance diseaseTesting inspectionQuarantine animalDiagnosisTreatment susceptibleAnimalRaising susceptibleAnimalSlaughter susceptibleAnimalTrade susceptibleAnimalIsolation susceptibleAnimalTransport otherDirectActivity refusesCorrection seriousCircumstances).firstTrigger = .established ↔
        (zoonoticDiseaseCarrier = .established ∧ (((((((((diseaseSurveillance = .established ∨ diseaseTesting = .established) ∨ inspectionQuarantine = .established) ∨ animalDiagnosisTreatment = .established) ∨ susceptibleAnimalRaising = .established) ∨ susceptibleAnimalSlaughter = .established) ∨ susceptibleAnimalTrade = .established) ∨ susceptibleAnimalIsolation = .established) ∨ susceptibleAnimalTransport = .established) ∨ otherDirectActivity = .established))) ∧
      ((article96.expected zoonoticDiseaseCarrier diseaseSurveillance diseaseTesting inspectionQuarantine animalDiagnosisTreatment susceptibleAnimalRaising susceptibleAnimalSlaughter susceptibleAnimalTrade susceptibleAnimalIsolation susceptibleAnimalTransport otherDirectActivity refusesCorrection seriousCircumstances).secondTrigger = .established ↔
        ((zoonoticDiseaseCarrier = .established ∧ (((((((((diseaseSurveillance = .established ∨ diseaseTesting = .established) ∨ inspectionQuarantine = .established) ∨ animalDiagnosisTreatment = .established) ∨ susceptibleAnimalRaising = .established) ∨ susceptibleAnimalSlaughter = .established) ∨ susceptibleAnimalTrade = .established) ∨ susceptibleAnimalIsolation = .established) ∨ susceptibleAnimalTransport = .established) ∨ otherDirectActivity = .established)) ∧ refusesCorrection = .established)) ∧
      ((article96.expected zoonoticDiseaseCarrier diseaseSurveillance diseaseTesting inspectionQuarantine animalDiagnosisTreatment susceptibleAnimalRaising susceptibleAnimalSlaughter susceptibleAnimalTrade susceptibleAnimalIsolation susceptibleAnimalTransport otherDirectActivity refusesCorrection seriousCircumstances).thirdTrigger = .established ↔
        ((zoonoticDiseaseCarrier = .established ∧ (((((((((diseaseSurveillance = .established ∨ diseaseTesting = .established) ∨ inspectionQuarantine = .established) ∨ animalDiagnosisTreatment = .established) ∨ susceptibleAnimalRaising = .established) ∨ susceptibleAnimalSlaughter = .established) ∨ susceptibleAnimalTrade = .established) ∨ susceptibleAnimalIsolation = .established) ∨ susceptibleAnimalTransport = .established) ∨ otherDirectActivity = .established)) ∧ seriousCircumstances = .established)) := by
  simp [article96, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article96Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 96, "1"⟩, "拒不改正的，处一千元以上一万元以下罚款；情节严重的，处一万元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在一千元以上一万元以下时，第一档幅度合规确立；拟定罚款在一万元以上五万元以下时，第二档幅度合规确立；恰为一万元时两档均合规。"
     scopeNote := "只核第96条两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，拒不改正与情节严重认定不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 100000 ≤ fineCents ∧ fineCents ≤ 1000000 then .established else .negated, if 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩⟩

theorem article96Fine_established :
    (article96Fine.expected 100000).firstTrigger = .established ∧
      (article96Fine.expected 1000000).firstTrigger = .established ∧
      (article96Fine.expected 1000000).secondTrigger = .established ∧
      (article96Fine.expected 5000000).secondTrigger = .established := by
  decide

theorem article96Fine_gates :
    (article96Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article96Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article96Fine.expected 0).firstTrigger = .negated ∧
      (article96Fine.expected 0).secondTrigger = .negated ∧
      (article96Fine.expected 99999).firstTrigger = .negated ∧
      (article96Fine.expected 99999).secondTrigger = .negated ∧
      (article96Fine.expected 999999).firstTrigger = .established ∧
      (article96Fine.expected 999999).secondTrigger = .negated ∧
      (article96Fine.expected 1000001).firstTrigger = .negated ∧
      (article96Fine.expected 1000001).secondTrigger = .established ∧
      (article96Fine.expected 5000001).firstTrigger = .negated ∧
      (article96Fine.expected 5000001).secondTrigger = .negated := by
  decide

theorem article96Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article96Fine.expected fineCents).firstTrigger = .established ↔ 100000 ≤ fineCents ∧ fineCents ≤ 1000000) ∧
      ((article96Fine.expected fineCents).secondTrigger = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 100000 ≤ fineCents ∧ fineCents ≤ 1000000 <;>
    by_cases h2 : 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article96Fine, h, h1, h2]

@[legal_model] def article99 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 99, "1"⟩, "动物饲养场和隔离场所、动物屠宰加工场所以及动物和动物产品无害化处理场所，生产经营条件发生变化，不再符合本法第二十四条规定的动物防疫条件继续从事相关活动的，由县级以上地方人民政府农业农村主管部门给予警告，责令限期改正；逾期仍达不到规定条件的，吊销动物防疫条件合格证，并通报市场监督管理部门依法处理。"⟩
     methods := [.literal]
     conclusion := "四类场所生产经营条件发生变化、不再符合第二十四条规定的动物防疫条件继续从事相关活动时，给予警告与责令限期改正触发第一项；逾期仍达不到规定条件时，吊销动物防疫条件合格证与通报市场监督管理部门依法处理触发第二项，逾期未定不污染第一项。"
     scopeNote := "只核第99条两项处置触发；四类场所、条件变化不再符合第二十四条条件、继续从事相关活动逐项独立入参，第二十四条动物防疫条件的具体内容与通报后处理不在本结论内。"
     externalFacts := ["主体是否为动物饲养场", "主体是否为隔离场所", "主体是否为动物屠宰加工场所", "主体是否为动物和动物产品无害化处理场所", "是否生产经营条件发生变化，不再符合本法第二十四条规定的动物防疫条件", "是否继续从事相关活动", "是否逾期仍达不到规定条件"] },
   fun animalRaisingSite isolationSite slaughterProcessingSite harmlessTreatmentSite conditionsChangedNoncompliant continuesActivity overdueStillNoncompliant => ⟨(((((animalRaisingSite.or isolationSite).or slaughterProcessingSite).or harmlessTreatmentSite).and conditionsChangedNoncompliant).and continuesActivity), ((((((animalRaisingSite.or isolationSite).or slaughterProcessingSite).or harmlessTreatmentSite).and conditionsChangedNoncompliant).and continuesActivity).and overdueStillNoncompliant)⟩⟩

theorem article99_established :
    (article99.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article99_gates :
    (article99.expected .undetermined .established .established .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .undetermined .established .established .established .established .established .established).secondTrigger = .established ∧
      (article99.expected .negated .established .established .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .negated .established .established .established .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article99.expected .established .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article99.expected .established .established .established .established .undetermined .established .established).firstTrigger = .undetermined ∧
      (article99.expected .established .established .established .established .undetermined .established .established).secondTrigger = .undetermined ∧
      (article99.expected .established .established .established .established .negated .established .established).firstTrigger = .negated ∧
      (article99.expected .established .established .established .established .negated .established .established).secondTrigger = .negated ∧
      (article99.expected .established .established .established .established .established .undetermined .established).firstTrigger = .undetermined ∧
      (article99.expected .established .established .established .established .established .undetermined .established).secondTrigger = .undetermined ∧
      (article99.expected .established .established .established .established .established .negated .established).firstTrigger = .negated ∧
      (article99.expected .established .established .established .established .established .negated .established).secondTrigger = .negated ∧
      (article99.expected .established .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article99.expected .established .established .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article99.expected .established .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article99.expected .established .established .established .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article99_characterization (animalRaisingSite : FactStatus) (isolationSite : FactStatus) (slaughterProcessingSite : FactStatus) (harmlessTreatmentSite : FactStatus) (conditionsChangedNoncompliant : FactStatus) (continuesActivity : FactStatus) (overdueStillNoncompliant : FactStatus) :
    ((article99.expected animalRaisingSite isolationSite slaughterProcessingSite harmlessTreatmentSite conditionsChangedNoncompliant continuesActivity overdueStillNoncompliant).firstTrigger = .established ↔
        (((((animalRaisingSite = .established ∨ isolationSite = .established) ∨ slaughterProcessingSite = .established) ∨ harmlessTreatmentSite = .established) ∧ conditionsChangedNoncompliant = .established) ∧ continuesActivity = .established)) ∧
      ((article99.expected animalRaisingSite isolationSite slaughterProcessingSite harmlessTreatmentSite conditionsChangedNoncompliant continuesActivity overdueStillNoncompliant).secondTrigger = .established ↔
        ((((((animalRaisingSite = .established ∨ isolationSite = .established) ∨ slaughterProcessingSite = .established) ∨ harmlessTreatmentSite = .established) ∧ conditionsChangedNoncompliant = .established) ∧ continuesActivity = .established) ∧ overdueStillNoncompliant = .established)) := by
  simp [article99, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article101 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 101, "1"⟩, "违反本法规定，将禁止或者限制调运的特定动物、动物产品由动物疫病高风险区调入低风险区的，由县级以上地方人民政府农业农村主管部门没收运输费用、违法运输的动物和动物产品，并处运输费用一倍以上五倍以下罚款。"⟩
     methods := [.literal]
     conclusion := "将禁止或者限制调运的特定动物、动物产品由动物疫病高风险区调入低风险区时，没收运输费用、违法运输的动物和动物产品触发第一项，并处运输费用一倍以上五倍以下罚款触发第二项；禁止与限制、动物与动物产品并列独立入参。"
     scopeNote := "只核第101条没收与罚款两项触发；禁止调运与限制调运、特定动物与特定动物产品、高风险区调入低风险区逐项独立入参，罚款倍数合规另由 article101Fine 核对，风险区划定不在本结论内。"
     externalFacts := ["是否禁止调运", "是否限制调运", "调运对象是否为特定动物", "调运对象是否为特定动物产品", "是否由动物疫病高风险区调入低风险区"] },
   fun prohibitedTransfer restrictedTransfer specificAnimal specificAnimalProduct highToLowRiskTransfer => ⟨(((prohibitedTransfer.or restrictedTransfer).and (specificAnimal.or specificAnimalProduct)).and highToLowRiskTransfer), (((prohibitedTransfer.or restrictedTransfer).and (specificAnimal.or specificAnimalProduct)).and highToLowRiskTransfer)⟩⟩

theorem article101_established :
    (article101.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article101.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article101_gates :
    (article101.expected .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article101.expected .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article101.expected .negated .established .established .established .established).firstTrigger = .established ∧
      (article101.expected .negated .established .established .established .established).secondTrigger = .established ∧
      (article101.expected .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article101.expected .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article101.expected .established .negated .established .established .established).firstTrigger = .established ∧
      (article101.expected .established .negated .established .established .established).secondTrigger = .established ∧
      (article101.expected .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article101.expected .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article101.expected .established .established .negated .established .established).firstTrigger = .established ∧
      (article101.expected .established .established .negated .established .established).secondTrigger = .established ∧
      (article101.expected .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article101.expected .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article101.expected .established .established .established .negated .established).firstTrigger = .established ∧
      (article101.expected .established .established .established .negated .established).secondTrigger = .established ∧
      (article101.expected .established .established .established .established .undetermined).firstTrigger = .undetermined ∧
      (article101.expected .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article101.expected .established .established .established .established .negated).firstTrigger = .negated ∧
      (article101.expected .established .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article101_characterization (prohibitedTransfer : FactStatus) (restrictedTransfer : FactStatus) (specificAnimal : FactStatus) (specificAnimalProduct : FactStatus) (highToLowRiskTransfer : FactStatus) :
    ((article101.expected prohibitedTransfer restrictedTransfer specificAnimal specificAnimalProduct highToLowRiskTransfer).firstTrigger = .established ↔
        (((prohibitedTransfer = .established ∨ restrictedTransfer = .established) ∧ (specificAnimal = .established ∨ specificAnimalProduct = .established)) ∧ highToLowRiskTransfer = .established)) ∧
      ((article101.expected prohibitedTransfer restrictedTransfer specificAnimal specificAnimalProduct highToLowRiskTransfer).secondTrigger = .established ↔
        (((prohibitedTransfer = .established ∨ restrictedTransfer = .established) ∧ (specificAnimal = .established ∨ specificAnimalProduct = .established)) ∧ highToLowRiskTransfer = .established)) := by
  simp [article101, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article101Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 101, "1"⟩, "并处运输费用一倍以上五倍以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在运输费用一倍以上五倍以下时，本条罚款倍数合规确立；运输费用为零时只有零罚款合规、无正数合规罚款。"
     scopeNote := "只核第101条罚款倍数区间的金额合规；运输费用与拟定罚款以人民币分整数入参，任一为负保留未定、不落入否定分支，区间含本数，运输费用核定不在本结论内。"
     externalFacts := ["运输费用（人民币分）", "拟定罚款金额（人民币分）"] },
   fun transportFeeCents fineCents =>
     if transportFeeCents < 0 ∨ fineCents < 0 then .undetermined
     else if transportFeeCents ≤ fineCents ∧ fineCents ≤ 5 * transportFeeCents then .established else .negated⟩

theorem article101Fine_established :
    article101Fine.expected 100000 100000 = .established ∧
      article101Fine.expected 100000 500000 = .established ∧
      article101Fine.expected 0 0 = .established := by
  decide

theorem article101Fine_gates :
    article101Fine.expected 100000 99999 = .negated ∧
      article101Fine.expected 100000 500001 = .negated ∧
      article101Fine.expected 0 1 = .negated ∧
      article101Fine.expected (-1) 100000 = .undetermined ∧
      article101Fine.expected 100000 (-1) = .undetermined := by
  decide

theorem article101Fine_characterization (transportFeeCents fineCents : Int)
    (hfee : 0 ≤ transportFeeCents) (hfine : 0 ≤ fineCents) :
    article101Fine.expected transportFeeCents fineCents = .established ↔ transportFeeCents ≤ fineCents ∧ fineCents ≤ 5 * transportFeeCents := by
  have h : ¬ (transportFeeCents < 0 ∨ fineCents < 0) := by omega
  by_cases h1 : transportFeeCents ≤ fineCents ∧ fineCents ≤ 5 * transportFeeCents <;>
    simp [article101Fine, h, h1]

@[legal_model] def article102 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 102, "1"⟩, "违反本法规定，通过道路跨省、自治区、直辖市运输动物，未经省、自治区、直辖市人民政府设立的指定通道入省境或者过省境的，由县级以上地方人民政府农业农村主管部门对运输人处五千元以上一万元以下罚款；情节严重的，处一万元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "通过道路跨省、自治区、直辖市运输动物，未经指定通道入省境或者过省境时，对运输人处五千元以上一万元以下罚款触发第一项；情节严重时，处一万元以上五万元以下罚款触发第二项，情节严重未定不污染第一项。"
     scopeNote := "只核第102条两档罚款触发；道路跨省运输动物、未经指定通道入省境、未经指定通道过省境逐项独立入参，罚款金额区间合规另由 article102Fine 核对，指定通道设立不在本结论内。"
     externalFacts := ["是否通过道路跨省、自治区、直辖市运输动物", "是否未经省、自治区、直辖市人民政府设立的指定通道入省境", "是否未经省、自治区、直辖市人民政府设立的指定通道过省境", "是否情节严重"] },
   fun roadCrossProvinceAnimalTransport entryWithoutDesignatedChannel transitWithoutDesignatedChannel seriousCircumstances => ⟨(roadCrossProvinceAnimalTransport.and (entryWithoutDesignatedChannel.or transitWithoutDesignatedChannel)), ((roadCrossProvinceAnimalTransport.and (entryWithoutDesignatedChannel.or transitWithoutDesignatedChannel)).and seriousCircumstances)⟩⟩

theorem article102_established :
    (article102.expected .established .established .established .established).firstTrigger = .established ∧
      (article102.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article102_gates :
    (article102.expected .undetermined .established .established .established).firstTrigger = .undetermined ∧
      (article102.expected .undetermined .established .established .established).secondTrigger = .undetermined ∧
      (article102.expected .negated .established .established .established).firstTrigger = .negated ∧
      (article102.expected .negated .established .established .established).secondTrigger = .negated ∧
      (article102.expected .established .undetermined .established .established).firstTrigger = .established ∧
      (article102.expected .established .undetermined .established .established).secondTrigger = .established ∧
      (article102.expected .established .negated .established .established).firstTrigger = .established ∧
      (article102.expected .established .negated .established .established).secondTrigger = .established ∧
      (article102.expected .established .established .undetermined .established).firstTrigger = .established ∧
      (article102.expected .established .established .undetermined .established).secondTrigger = .established ∧
      (article102.expected .established .established .negated .established).firstTrigger = .established ∧
      (article102.expected .established .established .negated .established).secondTrigger = .established ∧
      (article102.expected .established .established .established .undetermined).firstTrigger = .established ∧
      (article102.expected .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article102.expected .established .established .established .negated).firstTrigger = .established ∧
      (article102.expected .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article102_characterization (roadCrossProvinceAnimalTransport : FactStatus) (entryWithoutDesignatedChannel : FactStatus) (transitWithoutDesignatedChannel : FactStatus) (seriousCircumstances : FactStatus) :
    ((article102.expected roadCrossProvinceAnimalTransport entryWithoutDesignatedChannel transitWithoutDesignatedChannel seriousCircumstances).firstTrigger = .established ↔
        (roadCrossProvinceAnimalTransport = .established ∧ (entryWithoutDesignatedChannel = .established ∨ transitWithoutDesignatedChannel = .established))) ∧
      ((article102.expected roadCrossProvinceAnimalTransport entryWithoutDesignatedChannel transitWithoutDesignatedChannel seriousCircumstances).secondTrigger = .established ↔
        ((roadCrossProvinceAnimalTransport = .established ∧ (entryWithoutDesignatedChannel = .established ∨ transitWithoutDesignatedChannel = .established)) ∧ seriousCircumstances = .established)) := by
  simp [article102, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article102Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 102, "1"⟩, "对运输人处五千元以上一万元以下罚款；情节严重的，处一万元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五千元以上一万元以下时，第一档幅度合规确立；拟定罚款在一万元以上五万元以下时，第二档幅度合规确立；恰为一万元时两档均合规。"
     scopeNote := "只核第102条两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，情节严重认定不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 500000 ≤ fineCents ∧ fineCents ≤ 1000000 then .established else .negated, if 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩⟩

theorem article102Fine_established :
    (article102Fine.expected 500000).firstTrigger = .established ∧
      (article102Fine.expected 1000000).firstTrigger = .established ∧
      (article102Fine.expected 1000000).secondTrigger = .established ∧
      (article102Fine.expected 5000000).secondTrigger = .established := by
  decide

theorem article102Fine_gates :
    (article102Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article102Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article102Fine.expected 0).firstTrigger = .negated ∧
      (article102Fine.expected 0).secondTrigger = .negated ∧
      (article102Fine.expected 499999).firstTrigger = .negated ∧
      (article102Fine.expected 499999).secondTrigger = .negated ∧
      (article102Fine.expected 999999).firstTrigger = .established ∧
      (article102Fine.expected 999999).secondTrigger = .negated ∧
      (article102Fine.expected 1000001).firstTrigger = .negated ∧
      (article102Fine.expected 1000001).secondTrigger = .established ∧
      (article102Fine.expected 5000001).firstTrigger = .negated ∧
      (article102Fine.expected 5000001).secondTrigger = .negated := by
  decide

theorem article102Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article102Fine.expected fineCents).firstTrigger = .established ↔ 500000 ≤ fineCents ∧ fineCents ≤ 1000000) ∧
      ((article102Fine.expected fineCents).secondTrigger = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 500000 ≤ fineCents ∧ fineCents ≤ 1000000 <;>
    by_cases h2 : 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article102Fine, h, h1, h2]

@[legal_model] def article103Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 103, "1"⟩, "违反本法规定，转让、伪造或者变造检疫证明、检疫标志或者畜禽标识的，由县级以上地方人民政府农业农村主管部门没收违法所得和检疫证明、检疫标志、畜禽标识，并处五千元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "转让、伪造或者变造检疫证明、检疫标志或者畜禽标识时，没收违法所得和检疫证明、检疫标志、畜禽标识触发第一项，并处五千元以上五万元以下罚款触发第二项；三种行为与三类对象并列独立入参。"
     scopeNote := "只核第103条第1款没收与罚款两项触发；转让、伪造、变造与检疫证明、检疫标志、畜禽标识逐项独立入参，罚款金额区间合规另由 article103Para1Fine 核对，违法所得数额不在本结论内。"
     externalFacts := ["是否转让", "是否伪造", "是否变造", "对象是否为检疫证明", "对象是否为检疫标志", "对象是否为畜禽标识"] },
   fun transfersCredential forgesCredential altersCredential quarantineCertificate quarantineMark livestockIdentification => ⟨(((transfersCredential.or forgesCredential).or altersCredential).and ((quarantineCertificate.or quarantineMark).or livestockIdentification)), (((transfersCredential.or forgesCredential).or altersCredential).and ((quarantineCertificate.or quarantineMark).or livestockIdentification))⟩⟩

theorem article103Para1_established :
    (article103Para1.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article103Para1_gates :
    (article103Para1.expected .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article103Para1.expected .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .established .negated .established .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .negated .established .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .negated .established).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .negated .established).secondTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .established .undetermined).secondTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article103Para1.expected .established .established .established .established .established .negated).secondTrigger = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article103Para1_characterization (transfersCredential : FactStatus) (forgesCredential : FactStatus) (altersCredential : FactStatus) (quarantineCertificate : FactStatus) (quarantineMark : FactStatus) (livestockIdentification : FactStatus) :
    ((article103Para1.expected transfersCredential forgesCredential altersCredential quarantineCertificate quarantineMark livestockIdentification).firstTrigger = .established ↔
        (((transfersCredential = .established ∨ forgesCredential = .established) ∨ altersCredential = .established) ∧ ((quarantineCertificate = .established ∨ quarantineMark = .established) ∨ livestockIdentification = .established))) ∧
      ((article103Para1.expected transfersCredential forgesCredential altersCredential quarantineCertificate quarantineMark livestockIdentification).secondTrigger = .established ↔
        (((transfersCredential = .established ∨ forgesCredential = .established) ∨ altersCredential = .established) ∧ ((quarantineCertificate = .established ∨ quarantineMark = .established) ∨ livestockIdentification = .established))) := by
  simp [article103Para1, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article103Para1Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 103, "1"⟩, "并处五千元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五千元以上五万元以下时，本款罚款幅度合规确立；区间外不合规，恰为五千元或者五万元均在内。"
     scopeNote := "只核第103条第1款罚款区间的金额合规；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 500000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩

theorem article103Para1Fine_established :
    article103Para1Fine.expected 500000 = .established ∧
      article103Para1Fine.expected 5000000 = .established := by
  decide

theorem article103Para1Fine_gates :
    article103Para1Fine.expected (-1) = .undetermined ∧
      article103Para1Fine.expected 0 = .negated ∧
      article103Para1Fine.expected 499999 = .negated ∧
      article103Para1Fine.expected 5000001 = .negated := by
  decide

theorem article103Para1Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article103Para1Fine.expected fineCents = .established ↔ 500000 ≤ fineCents ∧ fineCents ≤ 5000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 500000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article103Para1Fine, h, h1]

@[legal_model] def article103Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 103, "2"⟩, "持有、使用伪造或者变造的检疫证明、检疫标志或者畜禽标识的，由县级以上人民政府农业农村主管部门没收检疫证明、检疫标志、畜禽标识和对应的动物、动物产品，并处三千元以上三万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "持有、使用伪造或者变造的检疫证明、检疫标志或者畜禽标识时，没收检疫证明、检疫标志、畜禽标识和对应的动物、动物产品触发第一项，并处三千元以上三万元以下罚款触发第二项；持有与使用、伪造与变造、三类对象并列独立入参。"
     scopeNote := "只核第103条第2款没收与罚款两项触发；持有、使用、伪造、变造与三类对象逐项独立入参，罚款金额区间合规另由 article103Para2Fine 核对，对应动物、动物产品的认定不在本结论内。"
     externalFacts := ["是否持有", "是否使用", "证明、标志或者标识是否为伪造的", "证明、标志或者标识是否为变造的", "对象是否为检疫证明", "对象是否为检疫标志", "对象是否为畜禽标识"] },
   fun holdsCredential usesCredential forgedCredential alteredCredential quarantineCertificate quarantineMark livestockIdentification => ⟨(((holdsCredential.or usesCredential).and (forgedCredential.or alteredCredential)).and ((quarantineCertificate.or quarantineMark).or livestockIdentification)), (((holdsCredential.or usesCredential).and (forgedCredential.or alteredCredential)).and ((quarantineCertificate.or quarantineMark).or livestockIdentification))⟩⟩

theorem article103Para2_established :
    (article103Para2.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article103Para2_gates :
    (article103Para2.expected .undetermined .established .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .undetermined .established .established .established .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .negated .established .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .negated .established .established .established .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .negated .established .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .negated .established .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .negated .established).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .negated .established).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .established .undetermined).secondTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article103Para2.expected .established .established .established .established .established .established .negated).secondTrigger = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article103Para2_characterization (holdsCredential : FactStatus) (usesCredential : FactStatus) (forgedCredential : FactStatus) (alteredCredential : FactStatus) (quarantineCertificate : FactStatus) (quarantineMark : FactStatus) (livestockIdentification : FactStatus) :
    ((article103Para2.expected holdsCredential usesCredential forgedCredential alteredCredential quarantineCertificate quarantineMark livestockIdentification).firstTrigger = .established ↔
        (((holdsCredential = .established ∨ usesCredential = .established) ∧ (forgedCredential = .established ∨ alteredCredential = .established)) ∧ ((quarantineCertificate = .established ∨ quarantineMark = .established) ∨ livestockIdentification = .established))) ∧
      ((article103Para2.expected holdsCredential usesCredential forgedCredential alteredCredential quarantineCertificate quarantineMark livestockIdentification).secondTrigger = .established ↔
        (((holdsCredential = .established ∨ usesCredential = .established) ∧ (forgedCredential = .established ∨ alteredCredential = .established)) ∧ ((quarantineCertificate = .established ∨ quarantineMark = .established) ∨ livestockIdentification = .established))) := by
  simp [article103Para2, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article103Para2Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 103, "2"⟩, "并处三千元以上三万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在三千元以上三万元以下时，本款罚款幅度合规确立；区间外不合规，恰为三千元或者三万元均在内。"
     scopeNote := "只核第103条第2款罚款区间的金额合规；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 300000 ≤ fineCents ∧ fineCents ≤ 3000000 then .established else .negated⟩

theorem article103Para2Fine_established :
    article103Para2Fine.expected 300000 = .established ∧
      article103Para2Fine.expected 3000000 = .established := by
  decide

theorem article103Para2Fine_gates :
    article103Para2Fine.expected (-1) = .undetermined ∧
      article103Para2Fine.expected 0 = .negated ∧
      article103Para2Fine.expected 299999 = .negated ∧
      article103Para2Fine.expected 3000001 = .negated := by
  decide

theorem article103Para2Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article103Para2Fine.expected fineCents = .established ↔ 300000 ≤ fineCents ∧ fineCents ≤ 3000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 300000 ≤ fineCents ∧ fineCents ≤ 3000000 <;>
    simp [article103Para2Fine, h, h1]

@[legal_model] def article104 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 104, "1"⟩, "违反本法规定，有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令改正，处三千元以上三万元以下罚款："⟩
     methods := [.literal]
     conclusion := "有下列行为之一时，责令改正触发第一项，处三千元以上三万元以下罚款触发第二项；三种行为并列独立入参，任一确立时其余未定不污染。"
     scopeNote := "只核第104条责令改正与罚款两项触发；仓库固定镜像本条引文止于冒号，三种列举行为取镜像规范层条件字段逐项入参、不编码穷尽，罚款金额区间合规另由 article104Fine 核对。"
     externalFacts := ["是否擅自发布动物疫情", "是否不遵守县级以上人民政府及其农业农村主管部门依法作出的有关控制动物疫病规定", "是否藏匿、转移、盗掘已被依法隔离、封存、处理的动物和动物产品"] },
   fun unauthorizedEpidemicRelease disobeysControlRules concealsTransfersExcavates => ⟨((unauthorizedEpidemicRelease.or disobeysControlRules).or concealsTransfersExcavates), ((unauthorizedEpidemicRelease.or disobeysControlRules).or concealsTransfersExcavates)⟩⟩

theorem article104_established :
    (article104.expected .established .established .established).firstTrigger = .established ∧
      (article104.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article104_gates :
    (article104.expected .undetermined .established .established).firstTrigger = .established ∧
      (article104.expected .undetermined .established .established).secondTrigger = .established ∧
      (article104.expected .negated .established .established).firstTrigger = .established ∧
      (article104.expected .negated .established .established).secondTrigger = .established ∧
      (article104.expected .established .undetermined .established).firstTrigger = .established ∧
      (article104.expected .established .undetermined .established).secondTrigger = .established ∧
      (article104.expected .established .negated .established).firstTrigger = .established ∧
      (article104.expected .established .negated .established).secondTrigger = .established ∧
      (article104.expected .established .established .undetermined).firstTrigger = .established ∧
      (article104.expected .established .established .undetermined).secondTrigger = .established ∧
      (article104.expected .established .established .negated).firstTrigger = .established ∧
      (article104.expected .established .established .negated).secondTrigger = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article104_characterization (unauthorizedEpidemicRelease : FactStatus) (disobeysControlRules : FactStatus) (concealsTransfersExcavates : FactStatus) :
    ((article104.expected unauthorizedEpidemicRelease disobeysControlRules concealsTransfersExcavates).firstTrigger = .established ↔
        ((unauthorizedEpidemicRelease = .established ∨ disobeysControlRules = .established) ∨ concealsTransfersExcavates = .established)) ∧
      ((article104.expected unauthorizedEpidemicRelease disobeysControlRules concealsTransfersExcavates).secondTrigger = .established ↔
        ((unauthorizedEpidemicRelease = .established ∨ disobeysControlRules = .established) ∨ concealsTransfersExcavates = .established)) := by
  simp [article104, factStatus_or_established_iff]

@[legal_model] def article104Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 104, "1"⟩, "处三千元以上三万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在三千元以上三万元以下时，本条罚款幅度合规确立；区间外不合规，恰为三千元或者三万元均在内。"
     scopeNote := "只核第104条罚款区间的金额合规；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 300000 ≤ fineCents ∧ fineCents ≤ 3000000 then .established else .negated⟩

theorem article104Fine_established :
    article104Fine.expected 300000 = .established ∧
      article104Fine.expected 3000000 = .established := by
  decide

theorem article104Fine_gates :
    article104Fine.expected (-1) = .undetermined ∧
      article104Fine.expected 0 = .negated ∧
      article104Fine.expected 299999 = .negated ∧
      article104Fine.expected 3000001 = .negated := by
  decide

theorem article104Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article104Fine.expected fineCents = .established ↔ 300000 ≤ fineCents ∧ fineCents ≤ 3000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 300000 ≤ fineCents ∧ fineCents ≤ 3000000 <;>
    simp [article104Fine, h, h1]

@[legal_model] def article105Para1 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 105, "1"⟩, "违反本法规定，未取得动物诊疗许可证从事动物诊疗活动的，由县级以上地方人民政府农业农村主管部门责令停止诊疗活动，没收违法所得，并处违法所得一倍以上三倍以下罚款；违法所得不足三万元的，并处三千元以上三万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "未取得动物诊疗许可证从事动物诊疗活动时，责令停止诊疗活动、没收违法所得与并处罚款依次触发三项；未取得许可证与从事诊疗活动互不替代。"
     scopeNote := "只核第105条第1款三项处置触发，结论依次对应停止诊疗、没收违法所得、并处罚款；罚款倍数与定额分档合规另由 article105Para1Fine 核对，违法所得核定不在本结论内。"
     externalFacts := ["是否未取得动物诊疗许可证", "是否从事动物诊疗活动"] },
   fun noDiagnosisLicense engagesDiagnosisTreatment => ⟨(noDiagnosisLicense.and engagesDiagnosisTreatment), (noDiagnosisLicense.and engagesDiagnosisTreatment), (noDiagnosisLicense.and engagesDiagnosisTreatment)⟩⟩

theorem article105Para1_established :
    (article105Para1.expected .established .established).firstTrigger = .established ∧
      (article105Para1.expected .established .established).secondTrigger = .established ∧
      (article105Para1.expected .established .established).thirdTrigger = .established := by
  decide

theorem article105Para1_gates :
    (article105Para1.expected .undetermined .established).firstTrigger = .undetermined ∧
      (article105Para1.expected .undetermined .established).secondTrigger = .undetermined ∧
      (article105Para1.expected .undetermined .established).thirdTrigger = .undetermined ∧
      (article105Para1.expected .negated .established).firstTrigger = .negated ∧
      (article105Para1.expected .negated .established).secondTrigger = .negated ∧
      (article105Para1.expected .negated .established).thirdTrigger = .negated ∧
      (article105Para1.expected .established .undetermined).firstTrigger = .undetermined ∧
      (article105Para1.expected .established .undetermined).secondTrigger = .undetermined ∧
      (article105Para1.expected .established .undetermined).thirdTrigger = .undetermined ∧
      (article105Para1.expected .established .negated).firstTrigger = .negated ∧
      (article105Para1.expected .established .negated).secondTrigger = .negated ∧
      (article105Para1.expected .established .negated).thirdTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article105Para1_characterization (noDiagnosisLicense : FactStatus) (engagesDiagnosisTreatment : FactStatus) :
    ((article105Para1.expected noDiagnosisLicense engagesDiagnosisTreatment).firstTrigger = .established ↔
        (noDiagnosisLicense = .established ∧ engagesDiagnosisTreatment = .established)) ∧
      ((article105Para1.expected noDiagnosisLicense engagesDiagnosisTreatment).secondTrigger = .established ↔
        (noDiagnosisLicense = .established ∧ engagesDiagnosisTreatment = .established)) ∧
      ((article105Para1.expected noDiagnosisLicense engagesDiagnosisTreatment).thirdTrigger = .established ↔
        (noDiagnosisLicense = .established ∧ engagesDiagnosisTreatment = .established)) := by
  simp [article105Para1, factStatus_and_established_iff]

@[legal_model] def article105Para1Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 105, "1"⟩, "并处违法所得一倍以上三倍以下罚款；违法所得不足三万元的，并处三千元以上三万元以下罚款"⟩
     methods := [.literal]
     conclusion := "违法所得不足三万元时，拟定罚款在三千元以上三万元以下合规；违法所得达到三万元时，拟定罚款在违法所得一倍以上三倍以下合规。违法所得恰为三万元时落入倍数档，下限为三万元。"
     scopeNote := "只核第105条第1款罚款分档的金额合规；违法所得与拟定罚款以人民币分整数入参，任一为负保留未定、不落入否定分支，区间含本数，违法所得核定不在本结论内。"
     externalFacts := ["违法所得（人民币分）", "拟定罚款金额（人民币分）"] },
   fun illegalGainCents fineCents =>
     if illegalGainCents < 0 ∨ fineCents < 0 then .undetermined
     else if illegalGainCents < 3000000 then
       if 300000 ≤ fineCents ∧ fineCents ≤ 3000000 then .established else .negated
     else if illegalGainCents ≤ fineCents ∧ fineCents ≤ 3 * illegalGainCents then .established else .negated⟩

theorem article105Para1Fine_established :
    article105Para1Fine.expected 0 300000 = .established ∧
      article105Para1Fine.expected 2999999 3000000 = .established ∧
      article105Para1Fine.expected 3000000 3000000 = .established ∧
      article105Para1Fine.expected 3000000 9000000 = .established := by
  decide

theorem article105Para1Fine_gates :
    article105Para1Fine.expected 0 299999 = .negated ∧
      article105Para1Fine.expected 0 3000001 = .negated ∧
      article105Para1Fine.expected 3000000 2999999 = .negated ∧
      article105Para1Fine.expected 3000000 9000001 = .negated ∧
      article105Para1Fine.expected (-1) 300000 = .undetermined ∧
      article105Para1Fine.expected 0 (-1) = .undetermined := by
  decide

theorem article105Para1Fine_characterization (illegalGainCents fineCents : Int)
    (hgain : 0 ≤ illegalGainCents) (hfine : 0 ≤ fineCents) :
    article105Para1Fine.expected illegalGainCents fineCents = .established ↔
      (illegalGainCents < 3000000 ∧ 300000 ≤ fineCents ∧ fineCents ≤ 3000000) ∨
      (3000000 ≤ illegalGainCents ∧ illegalGainCents ≤ fineCents ∧ fineCents ≤ 3 * illegalGainCents) := by
  have h : ¬ (illegalGainCents < 0 ∨ fineCents < 0) := by omega
  by_cases h1 : illegalGainCents < 3000000 <;>
    by_cases h2 : 300000 ≤ fineCents ∧ fineCents ≤ 3000000 <;>
    by_cases h3 : illegalGainCents ≤ fineCents ∧ fineCents ≤ 3 * illegalGainCents <;>
    simp [article105Para1Fine, h, h1, h2, h3] <;> omega

@[legal_model] def article105Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 105, "2"⟩, "动物诊疗机构违反本法规定，未按照规定实施卫生安全防护、消毒、隔离和处置诊疗废弃物的，由县级以上地方人民政府农业农村主管部门责令改正，处一千元以上一万元以下罚款；造成动物疫病扩散的，处一万元以上五万元以下罚款；情节严重的，吊销动物诊疗许可证。"⟩
     methods := [.literal]
     conclusion := "动物诊疗机构未按照规定实施卫生安全防护、消毒、隔离和处置诊疗废弃物时，责令改正与处一千元以上一万元以下罚款触发第一项；造成动物疫病扩散时，处一万元以上五万元以下罚款触发第二项；情节严重时，吊销动物诊疗许可证触发第三项。三路逐项独立入参，任一未定不污染其余。"
     scopeNote := "只核第105条第2款三项处置触发；诊疗机构主体与四种未按规定实施事项逐项独立入参、任一缺失即触发本款，罚款金额区间合规另由 article105Para2Fine 核对，造成扩散与情节严重是否须同时具备待法学复核、本模型按条文并列分列。"
     externalFacts := ["主体是否为动物诊疗机构", "是否未按照规定实施卫生安全防护", "是否未按照规定实施消毒", "是否未按照规定实施隔离", "是否未按照规定处置诊疗废弃物", "是否造成动物疫病扩散", "是否情节严重"] },
   fun diagnosisInstitution noHealthSafetyProtection noDisinfection noIsolation noWasteDisposal causesDiseaseSpread seriousCircumstances => ⟨(diagnosisInstitution.and (((noHealthSafetyProtection.or noDisinfection).or noIsolation).or noWasteDisposal)), ((diagnosisInstitution.and (((noHealthSafetyProtection.or noDisinfection).or noIsolation).or noWasteDisposal)).and causesDiseaseSpread), ((diagnosisInstitution.and (((noHealthSafetyProtection.or noDisinfection).or noIsolation).or noWasteDisposal)).and seriousCircumstances)⟩⟩

theorem article105Para2_established :
    (article105Para2.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article105Para2_gates :
    (article105Para2.expected .undetermined .established .established .established .established .established .established).firstTrigger = .undetermined ∧
      (article105Para2.expected .undetermined .established .established .established .established .established .established).secondTrigger = .undetermined ∧
      (article105Para2.expected .undetermined .established .established .established .established .established .established).thirdTrigger = .undetermined ∧
      (article105Para2.expected .negated .established .established .established .established .established .established).firstTrigger = .negated ∧
      (article105Para2.expected .negated .established .established .established .established .established .established).secondTrigger = .negated ∧
      (article105Para2.expected .negated .established .established .established .established .established .established).thirdTrigger = .negated ∧
      (article105Para2.expected .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .undetermined .established .established .established .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .negated .established .established .established .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .undetermined .established .established .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .negated .established .established .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .undetermined .established .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .negated .established .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .undetermined .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .negated .established .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .negated .established .established).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .negated .established .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .undetermined .established).secondTrigger = .undetermined ∧
      (article105Para2.expected .established .established .established .established .established .undetermined .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .negated .established).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .negated .established).secondTrigger = .negated ∧
      (article105Para2.expected .established .established .established .established .established .negated .established).thirdTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .undetermined).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .undetermined).thirdTrigger = .undetermined ∧
      (article105Para2.expected .established .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .negated).secondTrigger = .established ∧
      (article105Para2.expected .established .established .established .established .established .established .negated).thirdTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article105Para2_characterization (diagnosisInstitution : FactStatus) (noHealthSafetyProtection : FactStatus) (noDisinfection : FactStatus) (noIsolation : FactStatus) (noWasteDisposal : FactStatus) (causesDiseaseSpread : FactStatus) (seriousCircumstances : FactStatus) :
    ((article105Para2.expected diagnosisInstitution noHealthSafetyProtection noDisinfection noIsolation noWasteDisposal causesDiseaseSpread seriousCircumstances).firstTrigger = .established ↔
        (diagnosisInstitution = .established ∧ (((noHealthSafetyProtection = .established ∨ noDisinfection = .established) ∨ noIsolation = .established) ∨ noWasteDisposal = .established))) ∧
      ((article105Para2.expected diagnosisInstitution noHealthSafetyProtection noDisinfection noIsolation noWasteDisposal causesDiseaseSpread seriousCircumstances).secondTrigger = .established ↔
        ((diagnosisInstitution = .established ∧ (((noHealthSafetyProtection = .established ∨ noDisinfection = .established) ∨ noIsolation = .established) ∨ noWasteDisposal = .established)) ∧ causesDiseaseSpread = .established)) ∧
      ((article105Para2.expected diagnosisInstitution noHealthSafetyProtection noDisinfection noIsolation noWasteDisposal causesDiseaseSpread seriousCircumstances).thirdTrigger = .established ↔
        ((diagnosisInstitution = .established ∧ (((noHealthSafetyProtection = .established ∨ noDisinfection = .established) ∨ noIsolation = .established) ∨ noWasteDisposal = .established)) ∧ seriousCircumstances = .established)) := by
  simp [article105Para2, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article105Para2Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 105, "2"⟩, "处一千元以上一万元以下罚款；造成动物疫病扩散的，处一万元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在一千元以上一万元以下时，第一档幅度合规确立；拟定罚款在一万元以上五万元以下时，第二档幅度合规确立；恰为一万元时两档均合规。"
     scopeNote := "只核第105条第2款两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，造成扩散认定不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 100000 ≤ fineCents ∧ fineCents ≤ 1000000 then .established else .negated, if 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩⟩

theorem article105Para2Fine_established :
    (article105Para2Fine.expected 100000).firstTrigger = .established ∧
      (article105Para2Fine.expected 1000000).firstTrigger = .established ∧
      (article105Para2Fine.expected 1000000).secondTrigger = .established ∧
      (article105Para2Fine.expected 5000000).secondTrigger = .established := by
  decide

theorem article105Para2Fine_gates :
    (article105Para2Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article105Para2Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article105Para2Fine.expected 0).firstTrigger = .negated ∧
      (article105Para2Fine.expected 0).secondTrigger = .negated ∧
      (article105Para2Fine.expected 99999).firstTrigger = .negated ∧
      (article105Para2Fine.expected 99999).secondTrigger = .negated ∧
      (article105Para2Fine.expected 999999).firstTrigger = .established ∧
      (article105Para2Fine.expected 999999).secondTrigger = .negated ∧
      (article105Para2Fine.expected 1000001).firstTrigger = .negated ∧
      (article105Para2Fine.expected 1000001).secondTrigger = .established ∧
      (article105Para2Fine.expected 5000001).firstTrigger = .negated ∧
      (article105Para2Fine.expected 5000001).secondTrigger = .negated := by
  decide

theorem article105Para2Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article105Para2Fine.expected fineCents).firstTrigger = .established ↔ 100000 ≤ fineCents ∧ fineCents ≤ 1000000) ∧
      ((article105Para2Fine.expected fineCents).secondTrigger = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 100000 ≤ fineCents ∧ fineCents ≤ 1000000 <;>
    by_cases h2 : 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article105Para2Fine, h, h1, h2]

@[legal_model] def article106Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 106, "1"⟩, "违反本法规定，未经执业兽医备案从事经营性动物诊疗活动的，由县级以上地方人民政府农业农村主管部门责令停止动物诊疗活动，没收违法所得，并处三千元以上三万元以下罚款；对其所在的动物诊疗机构处一万元以上五万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "未经执业兽医备案从事经营性动物诊疗活动时，责令停止动物诊疗活动与没收违法所得触发第一项，对违法行为人并处三千元以上三万元以下罚款触发第二项，对其所在的动物诊疗机构处一万元以上五万元以下罚款触发第三项。"
     scopeNote := "只核第106条第1款三项处置触发；未经备案、经营性诊疗活动与其所在动物诊疗机构逐项独立入参，罚款金额区间合规另由 article106Para1Fine 核对，违法所得核定不在本结论内。"
     externalFacts := ["是否未经执业兽医备案", "是否从事经营性动物诊疗活动", "是否有其所在的动物诊疗机构"] },
   fun noVeterinarianFiling commercialDiagnosisTreatment hasDiagnosisInstitution => ⟨(noVeterinarianFiling.and commercialDiagnosisTreatment), (noVeterinarianFiling.and commercialDiagnosisTreatment), ((noVeterinarianFiling.and commercialDiagnosisTreatment).and hasDiagnosisInstitution)⟩⟩

theorem article106Para1_established :
    (article106Para1.expected .established .established .established).firstTrigger = .established ∧
      (article106Para1.expected .established .established .established).secondTrigger = .established ∧
      (article106Para1.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article106Para1_gates :
    (article106Para1.expected .undetermined .established .established).firstTrigger = .undetermined ∧
      (article106Para1.expected .undetermined .established .established).secondTrigger = .undetermined ∧
      (article106Para1.expected .undetermined .established .established).thirdTrigger = .undetermined ∧
      (article106Para1.expected .negated .established .established).firstTrigger = .negated ∧
      (article106Para1.expected .negated .established .established).secondTrigger = .negated ∧
      (article106Para1.expected .negated .established .established).thirdTrigger = .negated ∧
      (article106Para1.expected .established .undetermined .established).firstTrigger = .undetermined ∧
      (article106Para1.expected .established .undetermined .established).secondTrigger = .undetermined ∧
      (article106Para1.expected .established .undetermined .established).thirdTrigger = .undetermined ∧
      (article106Para1.expected .established .negated .established).firstTrigger = .negated ∧
      (article106Para1.expected .established .negated .established).secondTrigger = .negated ∧
      (article106Para1.expected .established .negated .established).thirdTrigger = .negated ∧
      (article106Para1.expected .established .established .undetermined).firstTrigger = .established ∧
      (article106Para1.expected .established .established .undetermined).secondTrigger = .established ∧
      (article106Para1.expected .established .established .undetermined).thirdTrigger = .undetermined ∧
      (article106Para1.expected .established .established .negated).firstTrigger = .established ∧
      (article106Para1.expected .established .established .negated).secondTrigger = .established ∧
      (article106Para1.expected .established .established .negated).thirdTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article106Para1_characterization (noVeterinarianFiling : FactStatus) (commercialDiagnosisTreatment : FactStatus) (hasDiagnosisInstitution : FactStatus) :
    ((article106Para1.expected noVeterinarianFiling commercialDiagnosisTreatment hasDiagnosisInstitution).firstTrigger = .established ↔
        (noVeterinarianFiling = .established ∧ commercialDiagnosisTreatment = .established)) ∧
      ((article106Para1.expected noVeterinarianFiling commercialDiagnosisTreatment hasDiagnosisInstitution).secondTrigger = .established ↔
        (noVeterinarianFiling = .established ∧ commercialDiagnosisTreatment = .established)) ∧
      ((article106Para1.expected noVeterinarianFiling commercialDiagnosisTreatment hasDiagnosisInstitution).thirdTrigger = .established ↔
        ((noVeterinarianFiling = .established ∧ commercialDiagnosisTreatment = .established) ∧ hasDiagnosisInstitution = .established)) := by
  simp [article106Para1, factStatus_and_established_iff]

@[legal_model] def article106Para1Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 106, "1"⟩, "并处三千元以上三万元以下罚款；对其所在的动物诊疗机构处一万元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在三千元以上三万元以下时，对违法行为人幅度合规确立；拟定罚款在一万元以上五万元以下时，对所在动物诊疗机构幅度合规确立；两区间在一万元至三万元重叠。"
     scopeNote := "只核第106条第1款两档罚款区间的金额合规，依次为对违法行为人、对所在动物诊疗机构；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 300000 ≤ fineCents ∧ fineCents ≤ 3000000 then .established else .negated, if 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩⟩

theorem article106Para1Fine_established :
    (article106Para1Fine.expected 300000).firstTrigger = .established ∧
      (article106Para1Fine.expected 3000000).firstTrigger = .established ∧
      (article106Para1Fine.expected 1000000).secondTrigger = .established ∧
      (article106Para1Fine.expected 5000000).secondTrigger = .established := by
  decide

theorem article106Para1Fine_gates :
    (article106Para1Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article106Para1Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article106Para1Fine.expected 0).firstTrigger = .negated ∧
      (article106Para1Fine.expected 0).secondTrigger = .negated ∧
      (article106Para1Fine.expected 299999).firstTrigger = .negated ∧
      (article106Para1Fine.expected 299999).secondTrigger = .negated ∧
      (article106Para1Fine.expected 999999).firstTrigger = .established ∧
      (article106Para1Fine.expected 999999).secondTrigger = .negated ∧
      (article106Para1Fine.expected 3000001).firstTrigger = .negated ∧
      (article106Para1Fine.expected 3000001).secondTrigger = .established ∧
      (article106Para1Fine.expected 5000001).firstTrigger = .negated ∧
      (article106Para1Fine.expected 5000001).secondTrigger = .negated := by
  decide

theorem article106Para1Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article106Para1Fine.expected fineCents).firstTrigger = .established ↔ 300000 ≤ fineCents ∧ fineCents ≤ 3000000) ∧
      ((article106Para1Fine.expected fineCents).secondTrigger = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 300000 ≤ fineCents ∧ fineCents ≤ 3000000 <;>
    by_cases h2 : 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article106Para1Fine, h, h1, h2]

@[legal_model] def article106Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 106, "2"⟩, "执业兽医有下列行为之一的，由县级以上地方人民政府农业农村主管部门给予警告，责令暂停六个月以上一年以下动物诊疗活动；情节严重的，吊销执业兽医资格证书："⟩
     methods := [.literal]
     conclusion := "执业兽医有下列行为之一时，给予警告与责令暂停六个月以上一年以下动物诊疗活动触发第一项；情节严重时，吊销执业兽医资格证书触发第二项，情节严重未定不污染第一项。"
     scopeNote := "只核第106条第2款两项处置触发；仓库固定镜像本款引文止于冒号，三种列举行为取镜像规范层条件字段逐项入参、不编码穷尽，暂停期限合规另由 article106Para2Duration 核对，资格证书吊销程序不在本结论内。"
     externalFacts := ["主体是否为执业兽医", "是否违反有关动物诊疗的操作技术规范，造成或者可能造成动物疫病传播、流行", "是否使用不符合规定的兽药和兽医器械", "是否未按照当地人民政府或者农业农村主管部门要求参加动物疫病预防、控制和动物疫情扑灭活动", "是否情节严重"] },
   fun licensedVeterinarian violatesTechnicalNorms usesNoncompliantDrugsDevices failsToJoinControlActivities seriousCircumstances => ⟨(licensedVeterinarian.and ((violatesTechnicalNorms.or usesNoncompliantDrugsDevices).or failsToJoinControlActivities)), ((licensedVeterinarian.and ((violatesTechnicalNorms.or usesNoncompliantDrugsDevices).or failsToJoinControlActivities)).and seriousCircumstances)⟩⟩

theorem article106Para2_established :
    (article106Para2.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article106Para2.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article106Para2_gates :
    (article106Para2.expected .undetermined .established .established .established .established).firstTrigger = .undetermined ∧
      (article106Para2.expected .undetermined .established .established .established .established).secondTrigger = .undetermined ∧
      (article106Para2.expected .negated .established .established .established .established).firstTrigger = .negated ∧
      (article106Para2.expected .negated .established .established .established .established).secondTrigger = .negated ∧
      (article106Para2.expected .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article106Para2.expected .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article106Para2.expected .established .negated .established .established .established).firstTrigger = .established ∧
      (article106Para2.expected .established .negated .established .established .established).secondTrigger = .established ∧
      (article106Para2.expected .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article106Para2.expected .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article106Para2.expected .established .established .negated .established .established).firstTrigger = .established ∧
      (article106Para2.expected .established .established .negated .established .established).secondTrigger = .established ∧
      (article106Para2.expected .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article106Para2.expected .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article106Para2.expected .established .established .established .negated .established).firstTrigger = .established ∧
      (article106Para2.expected .established .established .established .negated .established).secondTrigger = .established ∧
      (article106Para2.expected .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article106Para2.expected .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article106Para2.expected .established .established .established .established .negated).firstTrigger = .established ∧
      (article106Para2.expected .established .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article106Para2_characterization (licensedVeterinarian : FactStatus) (violatesTechnicalNorms : FactStatus) (usesNoncompliantDrugsDevices : FactStatus) (failsToJoinControlActivities : FactStatus) (seriousCircumstances : FactStatus) :
    ((article106Para2.expected licensedVeterinarian violatesTechnicalNorms usesNoncompliantDrugsDevices failsToJoinControlActivities seriousCircumstances).firstTrigger = .established ↔
        (licensedVeterinarian = .established ∧ ((violatesTechnicalNorms = .established ∨ usesNoncompliantDrugsDevices = .established) ∨ failsToJoinControlActivities = .established))) ∧
      ((article106Para2.expected licensedVeterinarian violatesTechnicalNorms usesNoncompliantDrugsDevices failsToJoinControlActivities seriousCircumstances).secondTrigger = .established ↔
        ((licensedVeterinarian = .established ∧ ((violatesTechnicalNorms = .established ∨ usesNoncompliantDrugsDevices = .established) ∨ failsToJoinControlActivities = .established)) ∧ seriousCircumstances = .established)) := by
  simp [article106Para2, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article106Para2Duration :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 106, "2"⟩, "责令暂停六个月以上一年以下动物诊疗活动"⟩
     methods := [.literal]
     conclusion := "拟定暂停期限在六个月以上一年以下时，本款期限幅度合规确立；恰为六个月或者十二个月均在内。"
     scopeNote := "只核第106条第2款暂停期限的幅度合规；期限以整数月入参，负数保留未定、不落入否定分支，起算与届满口径待法学复核。"
     externalFacts := ["拟定暂停期限（整数月）"] },
   fun suspensionMonths =>
     if suspensionMonths < 0 then .undetermined
     else if 6 ≤ suspensionMonths ∧ suspensionMonths ≤ 12 then .established else .negated⟩

theorem article106Para2Duration_established :
    article106Para2Duration.expected 6 = .established ∧
      article106Para2Duration.expected 12 = .established := by
  decide

theorem article106Para2Duration_gates :
    article106Para2Duration.expected 5 = .negated ∧
      article106Para2Duration.expected 13 = .negated ∧
      article106Para2Duration.expected 0 = .negated ∧
      article106Para2Duration.expected (-1) = .undetermined := by
  decide

theorem article106Para2Duration_characterization (suspensionMonths : Int)
    (hmonths : 0 ≤ suspensionMonths) :
    article106Para2Duration.expected suspensionMonths = .established ↔
      6 ≤ suspensionMonths ∧ suspensionMonths ≤ 12 := by
  have h : ¬ suspensionMonths < 0 := by omega
  by_cases h1 : 6 ≤ suspensionMonths ∧ suspensionMonths ≤ 12 <;>
    simp [article106Para2Duration, h, h1]

@[legal_model] def article107 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 107, "1"⟩, "违反本法规定，生产经营兽医器械，产品质量不符合要求的，由县级以上地方人民政府农业农村主管部门责令限期整改；情节严重的，责令停业整顿，并处二万元以上十万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "生产经营兽医器械、产品质量不符合要求时，责令限期整改触发第一项；情节严重时，责令停业整顿与并处二万元以上十万元以下罚款触发第二项，情节严重未定不污染第一项。"
     scopeNote := "只核第107条两项处置触发；生产、经营与产品质量不符合要求逐项独立入参，罚款金额区间合规另由 article107Fine 核对，产品质量要求的具体内容不在本结论内。"
     externalFacts := ["是否生产兽医器械", "是否经营兽医器械", "是否产品质量不符合要求", "是否情节严重"] },
   fun producesVeterinaryDevices tradesVeterinaryDevices deviceQualityNoncompliant seriousCircumstances => ⟨((producesVeterinaryDevices.or tradesVeterinaryDevices).and deviceQualityNoncompliant), (((producesVeterinaryDevices.or tradesVeterinaryDevices).and deviceQualityNoncompliant).and seriousCircumstances)⟩⟩

theorem article107_established :
    (article107.expected .established .established .established .established).firstTrigger = .established ∧
      (article107.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article107_gates :
    (article107.expected .undetermined .established .established .established).firstTrigger = .established ∧
      (article107.expected .undetermined .established .established .established).secondTrigger = .established ∧
      (article107.expected .negated .established .established .established).firstTrigger = .established ∧
      (article107.expected .negated .established .established .established).secondTrigger = .established ∧
      (article107.expected .established .undetermined .established .established).firstTrigger = .established ∧
      (article107.expected .established .undetermined .established .established).secondTrigger = .established ∧
      (article107.expected .established .negated .established .established).firstTrigger = .established ∧
      (article107.expected .established .negated .established .established).secondTrigger = .established ∧
      (article107.expected .established .established .undetermined .established).firstTrigger = .undetermined ∧
      (article107.expected .established .established .undetermined .established).secondTrigger = .undetermined ∧
      (article107.expected .established .established .negated .established).firstTrigger = .negated ∧
      (article107.expected .established .established .negated .established).secondTrigger = .negated ∧
      (article107.expected .established .established .established .undetermined).firstTrigger = .established ∧
      (article107.expected .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article107.expected .established .established .established .negated).firstTrigger = .established ∧
      (article107.expected .established .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article107_characterization (producesVeterinaryDevices : FactStatus) (tradesVeterinaryDevices : FactStatus) (deviceQualityNoncompliant : FactStatus) (seriousCircumstances : FactStatus) :
    ((article107.expected producesVeterinaryDevices tradesVeterinaryDevices deviceQualityNoncompliant seriousCircumstances).firstTrigger = .established ↔
        ((producesVeterinaryDevices = .established ∨ tradesVeterinaryDevices = .established) ∧ deviceQualityNoncompliant = .established)) ∧
      ((article107.expected producesVeterinaryDevices tradesVeterinaryDevices deviceQualityNoncompliant seriousCircumstances).secondTrigger = .established ↔
        (((producesVeterinaryDevices = .established ∨ tradesVeterinaryDevices = .established) ∧ deviceQualityNoncompliant = .established) ∧ seriousCircumstances = .established)) := by
  simp [article107, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article107Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 107, "1"⟩, "并处二万元以上十万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在二万元以上十万元以下时，本条罚款幅度合规确立；区间外不合规，恰为二万元或者十万元均在内。"
     scopeNote := "只核第107条罚款区间的金额合规；拟定罚款以人民币分整数入参，负数保留未定、不落入否定分支，区间含本数，情节严重认定不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then .undetermined
     else if 2000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established else .negated⟩

theorem article107Fine_established :
    article107Fine.expected 2000000 = .established ∧
      article107Fine.expected 10000000 = .established := by
  decide

theorem article107Fine_gates :
    article107Fine.expected (-1) = .undetermined ∧
      article107Fine.expected 0 = .negated ∧
      article107Fine.expected 1999999 = .negated ∧
      article107Fine.expected 10000001 = .negated := by
  decide

theorem article107Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    article107Fine.expected fineCents = .established ↔ 2000000 ≤ fineCents ∧ fineCents ≤ 10000000 := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 2000000 ≤ fineCents ∧ fineCents ≤ 10000000 <;>
    simp [article107Fine, h, h1]

@[legal_model] def article108 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 108, "1"⟩, "违反本法规定，从事动物疫病研究、诊疗和动物饲养、屠宰、经营、隔离、运输，以及动物产品生产、经营、加工、贮藏、无害化处理等活动的单位和个人，有下列行为之一的，由县级以上地方人民政府农业农村主管部门责令改正，可以处一万元以下罚款；拒不改正的，处一万元以上五万元以下罚款，并可以责令停业整顿："⟩
     methods := [.literal]
     conclusion := "从事所列活动的单位和个人有下列行为之一时，责令改正与可以处一万元以下罚款的权限触发第一项；拒不改正时，处一万元以上五万元以下罚款触发第二项，可以责令停业整顿的权限触发第三项，拒不改正未定不污染第一项。"
     scopeNote := "只核第108条三项处置触发，结论依次对应责令改正与一万元以下罚款权限、拒不改正罚款、可以停业整顿权限；仓库固定镜像本条引文止于冒号，五种列举行为取镜像规范层条件字段逐项入参、不编码穷尽，十二种活动逐项独立入参，罚款金额区间合规另由 article108Fine 核对。"
     externalFacts := ["是否从事动物疫病研究活动", "是否从事动物诊疗活动", "是否从事动物饲养活动", "是否从事动物屠宰活动", "是否从事动物经营活动", "是否从事动物隔离活动", "是否从事动物运输活动", "是否从事动物产品生产活动", "是否从事动物产品经营活动", "是否从事动物产品加工活动", "是否从事动物产品贮藏活动", "是否从事动物产品无害化处理活动", "是否发现动物染疫、疑似染疫未报告，或者未采取隔离等控制措施", "是否不如实提供与动物防疫有关的资料", "是否拒绝或者阻碍农业农村主管部门进行监督检查", "是否拒绝或者阻碍动物疫病预防控制机构进行动物疫病监测、检测、评估", "是否拒绝或者阻碍官方兽医依法履行职责", "是否拒不改正"] },
   fun diseaseResearch diagnosisTreatment animalRaising animalSlaughter animalTrade animalIsolation animalTransport productProduction productTrade productProcessing productStorage productHarmlessTreatment failsReportOrIsolate dishonestMaterials obstructsSupervision obstructsMonitoring obstructsOfficialVeterinarian refusesCorrection => ⟨((((((((((((diseaseResearch.or diagnosisTreatment).or animalRaising).or animalSlaughter).or animalTrade).or animalIsolation).or animalTransport).or productProduction).or productTrade).or productProcessing).or productStorage).or productHarmlessTreatment).and ((((failsReportOrIsolate.or dishonestMaterials).or obstructsSupervision).or obstructsMonitoring).or obstructsOfficialVeterinarian)), (((((((((((((diseaseResearch.or diagnosisTreatment).or animalRaising).or animalSlaughter).or animalTrade).or animalIsolation).or animalTransport).or productProduction).or productTrade).or productProcessing).or productStorage).or productHarmlessTreatment).and ((((failsReportOrIsolate.or dishonestMaterials).or obstructsSupervision).or obstructsMonitoring).or obstructsOfficialVeterinarian)).and refusesCorrection), (((((((((((((diseaseResearch.or diagnosisTreatment).or animalRaising).or animalSlaughter).or animalTrade).or animalIsolation).or animalTransport).or productProduction).or productTrade).or productProcessing).or productStorage).or productHarmlessTreatment).and ((((failsReportOrIsolate.or dishonestMaterials).or obstructsSupervision).or obstructsMonitoring).or obstructsOfficialVeterinarian)).and refusesCorrection)⟩⟩

theorem article108_established :
    (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article108_gates :
    (article108.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established).secondTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated .established).thirdTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).thirdTrigger = .undetermined ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated).firstTrigger = .established ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated).secondTrigger = .negated ∧
      (article108.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .established .negated).thirdTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article108_characterization (diseaseResearch : FactStatus) (diagnosisTreatment : FactStatus) (animalRaising : FactStatus) (animalSlaughter : FactStatus) (animalTrade : FactStatus) (animalIsolation : FactStatus) (animalTransport : FactStatus) (productProduction : FactStatus) (productTrade : FactStatus) (productProcessing : FactStatus) (productStorage : FactStatus) (productHarmlessTreatment : FactStatus) (failsReportOrIsolate : FactStatus) (dishonestMaterials : FactStatus) (obstructsSupervision : FactStatus) (obstructsMonitoring : FactStatus) (obstructsOfficialVeterinarian : FactStatus) (refusesCorrection : FactStatus) :
    ((article108.expected diseaseResearch diagnosisTreatment animalRaising animalSlaughter animalTrade animalIsolation animalTransport productProduction productTrade productProcessing productStorage productHarmlessTreatment failsReportOrIsolate dishonestMaterials obstructsSupervision obstructsMonitoring obstructsOfficialVeterinarian refusesCorrection).firstTrigger = .established ↔
        ((((((((((((diseaseResearch = .established ∨ diagnosisTreatment = .established) ∨ animalRaising = .established) ∨ animalSlaughter = .established) ∨ animalTrade = .established) ∨ animalIsolation = .established) ∨ animalTransport = .established) ∨ productProduction = .established) ∨ productTrade = .established) ∨ productProcessing = .established) ∨ productStorage = .established) ∨ productHarmlessTreatment = .established) ∧ ((((failsReportOrIsolate = .established ∨ dishonestMaterials = .established) ∨ obstructsSupervision = .established) ∨ obstructsMonitoring = .established) ∨ obstructsOfficialVeterinarian = .established))) ∧
      ((article108.expected diseaseResearch diagnosisTreatment animalRaising animalSlaughter animalTrade animalIsolation animalTransport productProduction productTrade productProcessing productStorage productHarmlessTreatment failsReportOrIsolate dishonestMaterials obstructsSupervision obstructsMonitoring obstructsOfficialVeterinarian refusesCorrection).secondTrigger = .established ↔
        (((((((((((((diseaseResearch = .established ∨ diagnosisTreatment = .established) ∨ animalRaising = .established) ∨ animalSlaughter = .established) ∨ animalTrade = .established) ∨ animalIsolation = .established) ∨ animalTransport = .established) ∨ productProduction = .established) ∨ productTrade = .established) ∨ productProcessing = .established) ∨ productStorage = .established) ∨ productHarmlessTreatment = .established) ∧ ((((failsReportOrIsolate = .established ∨ dishonestMaterials = .established) ∨ obstructsSupervision = .established) ∨ obstructsMonitoring = .established) ∨ obstructsOfficialVeterinarian = .established)) ∧ refusesCorrection = .established)) ∧
      ((article108.expected diseaseResearch diagnosisTreatment animalRaising animalSlaughter animalTrade animalIsolation animalTransport productProduction productTrade productProcessing productStorage productHarmlessTreatment failsReportOrIsolate dishonestMaterials obstructsSupervision obstructsMonitoring obstructsOfficialVeterinarian refusesCorrection).thirdTrigger = .established ↔
        (((((((((((((diseaseResearch = .established ∨ diagnosisTreatment = .established) ∨ animalRaising = .established) ∨ animalSlaughter = .established) ∨ animalTrade = .established) ∨ animalIsolation = .established) ∨ animalTransport = .established) ∨ productProduction = .established) ∨ productTrade = .established) ∨ productProcessing = .established) ∨ productStorage = .established) ∨ productHarmlessTreatment = .established) ∧ ((((failsReportOrIsolate = .established ∨ dishonestMaterials = .established) ∨ obstructsSupervision = .established) ∨ obstructsMonitoring = .established) ∨ obstructsOfficialVeterinarian = .established)) ∧ refusesCorrection = .established)) := by
  simp [article108, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article108Fine :
    LegalModel (Int → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 108, "1"⟩, "可以处一万元以下罚款；拒不改正的，处一万元以上五万元以下罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款大于零且在一万元以下时，第一档幅度合规确立；拟定罚款在一万元以上五万元以下时，第二档幅度合规确立；恰为一万元时两档均合规。"
     scopeNote := "只核第108条两档罚款区间的金额合规，依次为第一、第二项结论；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，拒不改正认定不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents =>
     if fineCents < 0 then ⟨.undetermined, .undetermined⟩
     else ⟨if 0 < fineCents ∧ fineCents ≤ 1000000 then .established else .negated, if 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated⟩⟩

theorem article108Fine_established :
    (article108Fine.expected 1).firstTrigger = .established ∧
      (article108Fine.expected 1000000).firstTrigger = .established ∧
      (article108Fine.expected 1000000).secondTrigger = .established ∧
      (article108Fine.expected 5000000).secondTrigger = .established := by
  decide

theorem article108Fine_gates :
    (article108Fine.expected (-1)).firstTrigger = .undetermined ∧
      (article108Fine.expected (-1)).secondTrigger = .undetermined ∧
      (article108Fine.expected 0).firstTrigger = .negated ∧
      (article108Fine.expected 0).secondTrigger = .negated ∧
      (article108Fine.expected 999999).firstTrigger = .established ∧
      (article108Fine.expected 999999).secondTrigger = .negated ∧
      (article108Fine.expected 1000001).firstTrigger = .negated ∧
      (article108Fine.expected 1000001).secondTrigger = .established ∧
      (article108Fine.expected 5000001).firstTrigger = .negated ∧
      (article108Fine.expected 5000001).secondTrigger = .negated := by
  decide

theorem article108Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    ((article108Fine.expected fineCents).firstTrigger = .established ↔ 0 < fineCents ∧ fineCents ≤ 1000000) ∧
      ((article108Fine.expected fineCents).secondTrigger = .established ↔ 1000000 ≤ fineCents ∧ fineCents ≤ 5000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 0 < fineCents ∧ fineCents ≤ 1000000 <;>
    by_cases h2 : 1000000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article108Fine, h, h1, h2]

@[legal_model] def article109Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 109, "1"⟩, "违反本法规定，造成人畜共患传染病传播、流行的，依法从重给予处分、处罚。"⟩
     methods := [.literal]
     conclusion := "违反本法规定并造成人畜共患传染病传播或者流行时，依法从重给予处分、处罚触发；传播与流行并列独立入参，任一确立时另一未定不污染。"
     scopeNote := "只核第109条第1款从重处分、处罚的触发；违反本法规定、造成传播、造成流行逐项独立入参，从重的具体幅度不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否造成人畜共患传染病传播", "是否造成人畜共患传染病流行"] },
   fun violatesThisLaw causesZoonoticSpread causesZoonoticEpidemic => (violatesThisLaw.and (causesZoonoticSpread.or causesZoonoticEpidemic))⟩

theorem article109Para1_established :
    article109Para1.expected .established .established .established = .established := by
  decide

theorem article109Para1_gates :
    article109Para1.expected .undetermined .established .established = .undetermined ∧
      article109Para1.expected .negated .established .established = .negated ∧
      article109Para1.expected .established .undetermined .established = .established ∧
      article109Para1.expected .established .negated .established = .established ∧
      article109Para1.expected .established .established .undetermined = .established ∧
      article109Para1.expected .established .established .negated = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article109Para1_characterization (violatesThisLaw : FactStatus) (causesZoonoticSpread : FactStatus) (causesZoonoticEpidemic : FactStatus) :
    article109Para1.expected violatesThisLaw causesZoonoticSpread causesZoonoticEpidemic = .established ↔
      (violatesThisLaw = .established ∧ (causesZoonoticSpread = .established ∨ causesZoonoticEpidemic = .established)) := by
  simp [article109Para1, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article109Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 109, "2"⟩, "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定并构成违反治安管理行为时，依法给予治安管理处罚触发第一项；构成犯罪时，依法追究刑事责任触发第二项。两路逐项独立入参，任一未定不污染另一项。"
     scopeNote := "只核第109条第2款治安管理处罚与刑事责任两路触发，结论依次对应两项；违反本法规定、构成违反治安管理行为、构成犯罪逐项独立入参，处罚种类与罪名刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成违反治安管理行为", "是否构成犯罪"] },
   fun violatesThisLaw publicSecurityViolation constitutesCrime => ⟨(violatesThisLaw.and publicSecurityViolation), (violatesThisLaw.and constitutesCrime)⟩⟩

theorem article109Para2_established :
    (article109Para2.expected .established .established .established).firstTrigger = .established ∧
      (article109Para2.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article109Para2_gates :
    (article109Para2.expected .undetermined .established .established).firstTrigger = .undetermined ∧
      (article109Para2.expected .undetermined .established .established).secondTrigger = .undetermined ∧
      (article109Para2.expected .negated .established .established).firstTrigger = .negated ∧
      (article109Para2.expected .negated .established .established).secondTrigger = .negated ∧
      (article109Para2.expected .established .undetermined .established).firstTrigger = .undetermined ∧
      (article109Para2.expected .established .undetermined .established).secondTrigger = .established ∧
      (article109Para2.expected .established .negated .established).firstTrigger = .negated ∧
      (article109Para2.expected .established .negated .established).secondTrigger = .established ∧
      (article109Para2.expected .established .established .undetermined).firstTrigger = .established ∧
      (article109Para2.expected .established .established .undetermined).secondTrigger = .undetermined ∧
      (article109Para2.expected .established .established .negated).firstTrigger = .established ∧
      (article109Para2.expected .established .established .negated).secondTrigger = .negated := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article109Para2_characterization (violatesThisLaw : FactStatus) (publicSecurityViolation : FactStatus) (constitutesCrime : FactStatus) :
    ((article109Para2.expected violatesThisLaw publicSecurityViolation constitutesCrime).firstTrigger = .established ↔
        (violatesThisLaw = .established ∧ publicSecurityViolation = .established)) ∧
      ((article109Para2.expected violatesThisLaw publicSecurityViolation constitutesCrime).secondTrigger = .established ↔
        (violatesThisLaw = .established ∧ constitutesCrime = .established)) := by
  simp [article109Para2, factStatus_and_established_iff]

@[legal_model] def article109Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_027", "2021-05-01", 109, "3"⟩, "违反本法规定，给他人人身、财产造成损害的，依法承担民事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定并给他人人身或者财产造成损害时，依法承担民事责任触发；人身损害与财产损害并列独立入参，任一确立时另一未定不污染。"
     scopeNote := "只核第109条第3款民事责任的触发；违反本法规定、给他人人身造成损害、给他人财产造成损害逐项独立入参，赔偿数额不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否给他人人身造成损害", "是否给他人财产造成损害"] },
   fun violatesThisLaw personalHarmToOthers propertyHarmToOthers => (violatesThisLaw.and (personalHarmToOthers.or propertyHarmToOthers))⟩

theorem article109Para3_established :
    article109Para3.expected .established .established .established = .established := by
  decide

theorem article109Para3_gates :
    article109Para3.expected .undetermined .established .established = .undetermined ∧
      article109Para3.expected .negated .established .established = .negated ∧
      article109Para3.expected .established .undetermined .established = .established ∧
      article109Para3.expected .established .negated .established = .established ∧
      article109Para3.expected .established .established .undetermined = .established ∧
      article109Para3.expected .established .established .negated = .established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem article109Para3_characterization (violatesThisLaw : FactStatus) (personalHarmToOthers : FactStatus) (propertyHarmToOthers : FactStatus) :
    article109Para3.expected violatesThisLaw personalHarmToOthers propertyHarmToOthers = .established ↔
      (violatesThisLaw = .established ∧ (personalHarmToOthers = .established ∨ propertyHarmToOthers = .established)) := by
  simp [article109Para3, factStatus_and_established_iff, factStatus_or_established_iff]

end CnLaw.Semantics.Economic.AnimalEpidemic.RemainingPenalties
