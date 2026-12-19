import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国职业病防治法》第70、71、72、73、75、76、78、79、82、83、84条 · 法律责任触发、罚款幅度与处置分流

2001年10月27日通过，2018年12月29日修正施行文本
（版本键2018-12-29），全法共88条。原文逐字核对仓库
固定镜像的逐条规范层（CnLawNational.N.Social.S015）。

本专题只核十一条：第70、71、72条列举行为的警告、
限期改正与罚款、情节严重停止作业或者提请关闭；
第73条供货单位中文说明书与警示标识说明；第75条
列举情形的限期治理、罚款与情节严重处置；第76条
禁止设备材料转致处罚；第78、84条刑事责任；第79条
无资质从事职业卫生技术服务的停止、没收、罚款分档
与处分；第82条卫生行政部门报告责任；第83条政府与
监督管理部门责任人员处分。既有登记第5、6、17、26、
33、35、37、43、44、46、47、48、52、55、56、58、59、
60、61、74、77、80、81条不重证；他人在审专题涉及的
第49条不在本专题内；第85条用语定义、第86条参照执行
与劳务派遣、第87条放射性监督、第88条施行不在本专题
内，施行条款不另写本地日期比较。

第70、71、72、75条引文在仓库固定镜像中止于冒号，
列举行为或者情形不在镜像规范层中逐项展开，故以
「有列举行为之一」或者「有列举情形之一」为单一外部
事实入参、不编码列举穷尽、不编造镜像外文字，逐条在
范围说明中写明。第73、76、78、82、83条引文由镜像
主体、条件与处置字段拼合完整原文，逐条写明。罚款
金额以人民币分整数计，区间含本数；零不合规；负金额
保留未定、不落入否定分支、也不污染无关触发结论。

并列主体、并列行为、并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，
未定只在可能影响结果时传播、不塌陷为否定、也不
污染无关结论。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Social.OccupationalDisease.PenaltyTriggers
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

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 70, "1"⟩, "违反本法规定，有下列行为之一的，由卫生行政部门给予警告，责令限期改正；逾期不改正的，处十万元以下的罚款："⟩
     methods := [.literal]
     conclusion := "有列举行为之一时，触发由卫生行政部门给予警告与责令限期改正；逾期不改正时，另触发十万元以下罚款。"
     scopeNote := "只核第70条警告、责令限期改正、逾期罚款三项，依次为第一至第三项结论；仓库固定镜像本条引文止于冒号，列举行为不在镜像规范层中逐项展开，故以「有列举行为之一」为单一外部事实入参、不编码列举穷尽，罚款金额区间合规另由 article70Fine 核对。"
     externalFacts := ["是否有本条列举行为之一", "是否逾期不改正"] },
   fun listedBehavior overdueNotCorrected => ⟨listedBehavior, listedBehavior, (listedBehavior.and overdueNotCorrected)⟩⟩

theorem article70_established :
    (article70.expected .established .established).firstTrigger = .established ∧
      (article70.expected .established .established).secondTrigger = .established ∧
      (article70.expected .established .established).thirdTrigger = .established := by
  decide

theorem article70_gates :
    (article70.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article70.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article70.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article70.expected .negated .negated).firstTrigger = .negated ∧
      (article70.expected .negated .negated).secondTrigger = .negated ∧
      (article70.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article70_characterization (listedBehavior : FactStatus) (overdueNotCorrected : FactStatus) :
    ((article70.expected listedBehavior overdueNotCorrected).firstTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article70.expected listedBehavior overdueNotCorrected).secondTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article70.expected listedBehavior overdueNotCorrected).thirdTrigger = .established ↔
        (listedBehavior = .established ∧ overdueNotCorrected = .established)) := by
  simp [article70, factStatus_and_established_iff]

@[legal_model] def article70Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 70, "1"⟩, "逾期不改正的，处十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在十万元以下时，幅度合规确立；恰达区间端点均在内。"
     scopeNote := "只核第70条罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 1 ≤ fineCents ∧ fineCents ≤ 10000000 then .established else .negated⟩

theorem article70Fine_established :
    article70Fine.expected 1 = .established ∧
      article70Fine.expected 10000000 = .established := by
  decide

theorem article70Fine_gates :
    article70Fine.expected (-1) = .undetermined ∧
      article70Fine.expected 0 = .negated ∧
      article70Fine.expected 0 = .negated ∧
      article70Fine.expected 10000001 = .negated := by
  decide

theorem article70Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article70Fine.expected fineCents = .established ↔ 1 ≤ fineCents ∧ fineCents ≤ 10000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 1 ≤ fineCents ∧ fineCents ≤ 10000000 <;> simp [article70Fine, h, h1]

@[legal_model] def article71 :
    LegalModel (FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 71, "1"⟩, "用人单位违反本法规定，有下列行为之一的，由卫生行政部门责令限期改正，给予警告，可以并处五万元以上十万元以下的罚款："⟩
     methods := [.literal]
     conclusion := "用人单位有列举行为之一时，触发责令限期改正、给予警告与可以并处五万元以上十万元以下罚款。"
     scopeNote := "只核第71条责令限期改正、警告、可以并处罚款三项，依次为第一至第三项结论；镜像引文止于冒号，列举行为以「有列举行为之一」为单一外部事实入参、不编码列举穷尽，「可以并处」的裁量行使不在本结论内，罚款金额区间合规另由 article71Fine 核对。"
     externalFacts := ["用人单位是否有本条列举行为之一"] },
   fun listedBehavior => ⟨listedBehavior, listedBehavior, listedBehavior⟩⟩

theorem article71_established :
    (article71.expected .established).firstTrigger = .established ∧
      (article71.expected .established).secondTrigger = .established ∧
      (article71.expected .established).thirdTrigger = .established := by
  decide

theorem article71_gates :
    (article71.expected .undetermined).firstTrigger = .undetermined ∧
      (article71.expected .undetermined).secondTrigger = .undetermined ∧
      (article71.expected .undetermined).thirdTrigger = .undetermined ∧
      (article71.expected .negated).firstTrigger = .negated ∧
      (article71.expected .negated).secondTrigger = .negated ∧
      (article71.expected .negated).thirdTrigger = .negated := by
  decide

theorem article71_characterization (listedBehavior : FactStatus) :
    ((article71.expected listedBehavior).firstTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article71.expected listedBehavior).secondTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article71.expected listedBehavior).thirdTrigger = .established ↔
        listedBehavior = .established) := by
  simp [article71]

@[legal_model] def article71Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 71, "1"⟩, "可以并处五万元以上十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五万元以上十万元以下时，幅度合规确立；恰达区间端点均在内。"
     scopeNote := "只核第71条罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 5000000 ≤ fineCents ∧ fineCents ≤ 10000000 then .established else .negated⟩

theorem article71Fine_established :
    article71Fine.expected 5000000 = .established ∧
      article71Fine.expected 10000000 = .established := by
  decide

theorem article71Fine_gates :
    article71Fine.expected (-1) = .undetermined ∧
      article71Fine.expected 0 = .negated ∧
      article71Fine.expected 4999999 = .negated ∧
      article71Fine.expected 10000001 = .negated := by
  decide

theorem article71Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article71Fine.expected fineCents = .established ↔ 5000000 ≤ fineCents ∧ fineCents ≤ 10000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 5000000 ≤ fineCents ∧ fineCents ≤ 10000000 <;> simp [article71Fine, h, h1]

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 72, "1"⟩, "用人单位违反本法规定，有下列行为之一的，由卫生行政部门给予警告，责令限期改正，逾期不改正的，处五万元以上二十万元以下的罚款；情节严重的，责令停止产生职业病危害的作业，或者提请有关人民政府按照国务院规定的权限责令关闭："⟩
     methods := [.literal]
     conclusion := "用人单位有列举行为之一时，触发给予警告与责令限期改正；逾期不改正时另触发五万元以上二十万元以下罚款；情节严重时另触发责令停止产生职业病危害的作业或者提请有关人民政府按照国务院规定的权限责令关闭。"
     scopeNote := "只核第72条警告、责令限期改正、逾期罚款、情节严重停止作业或者提请关闭四项，依次为第一至第四项结论；镜像引文止于冒号，列举行为以单一外部事实入参、不编码列举穷尽，情节严重未定时只影响第四项，罚款金额区间合规另由 article72Fine 核对。"
     externalFacts := ["用人单位是否有本条列举行为之一", "是否逾期不改正", "是否情节严重"] },
   fun listedBehavior overdueNotCorrected seriousCircumstances => ⟨listedBehavior, listedBehavior, (listedBehavior.and overdueNotCorrected), (listedBehavior.and seriousCircumstances)⟩⟩

theorem article72_established :
    (article72.expected .established .established .established).firstTrigger = .established ∧
      (article72.expected .established .established .established).secondTrigger = .established ∧
      (article72.expected .established .established .established).thirdTrigger = .established ∧
      (article72.expected .established .established .established).fourthTrigger = .established := by
  decide

theorem article72_gates :
    (article72.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article72.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article72.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article72.expected .negated .negated .negated).thirdTrigger = .negated ∧
      (article72.expected .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article72_characterization (listedBehavior : FactStatus) (overdueNotCorrected : FactStatus) (seriousCircumstances : FactStatus) :
    ((article72.expected listedBehavior overdueNotCorrected seriousCircumstances).firstTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article72.expected listedBehavior overdueNotCorrected seriousCircumstances).secondTrigger = .established ↔
        listedBehavior = .established) ∧
      ((article72.expected listedBehavior overdueNotCorrected seriousCircumstances).thirdTrigger = .established ↔
        (listedBehavior = .established ∧ overdueNotCorrected = .established)) ∧
      ((article72.expected listedBehavior overdueNotCorrected seriousCircumstances).fourthTrigger = .established ↔
        (listedBehavior = .established ∧ seriousCircumstances = .established)) := by
  simp [article72, factStatus_and_established_iff]

@[legal_model] def article72Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 72, "1"⟩, "逾期不改正的，处五万元以上二十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五万元以上二十万元以下时，幅度合规确立；恰达区间端点均在内。"
     scopeNote := "只核第72条罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 5000000 ≤ fineCents ∧ fineCents ≤ 20000000 then .established else .negated⟩

theorem article72Fine_established :
    article72Fine.expected 5000000 = .established ∧
      article72Fine.expected 20000000 = .established := by
  decide

theorem article72Fine_gates :
    article72Fine.expected (-1) = .undetermined ∧
      article72Fine.expected 0 = .negated ∧
      article72Fine.expected 4999999 = .negated ∧
      article72Fine.expected 20000001 = .negated := by
  decide

theorem article72Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article72Fine.expected fineCents = .established ↔ 5000000 ≤ fineCents ∧ fineCents ≤ 20000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 5000000 ≤ fineCents ∧ fineCents ≤ 20000000 <;> simp [article72Fine, h, h1]

@[legal_model] def article73 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 73, "1"⟩, "向用人单位提供可能产生职业病危害的设备、材料的单位，未按照规定提供中文说明书或者设置警示标识和中文警示说明的，由卫生行政部门责令限期改正，给予警告，并处五万元以上二十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "向用人单位提供可能产生职业病危害的设备、材料的单位，未按照规定提供中文说明书或者未设置警示标识和中文警示说明时，触发责令限期改正、给予警告与并处五万元以上二十万元以下罚款。"
     scopeNote := "只核第73条责令限期改正、警告、并处罚款三项，依次为第一至第三项结论；引文由镜像主体、条件与处置字段拼合完整原文，未提供中文说明书与未设置警示标识和中文警示说明为并列情形、逐项独立入参，罚款金额区间合规另由 article73Fine 核对。"
     externalFacts := ["是否为向用人单位提供可能产生职业病危害的设备、材料的单位", "是否未按照规定提供中文说明书", "是否未按照规定设置警示标识和中文警示说明"] },
   fun isSupplier failsChineseInstructions failsWarningLabel => ⟨(isSupplier.and (failsChineseInstructions.or failsWarningLabel)), (isSupplier.and (failsChineseInstructions.or failsWarningLabel)), (isSupplier.and (failsChineseInstructions.or failsWarningLabel))⟩⟩

theorem article73_established :
    (article73.expected .established .established .established).firstTrigger = .established ∧
      (article73.expected .established .established .established).secondTrigger = .established ∧
      (article73.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article73_gates :
    (article73.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article73.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article73.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article73.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article73_characterization (isSupplier : FactStatus) (failsChineseInstructions : FactStatus) (failsWarningLabel : FactStatus) :
    ((article73.expected isSupplier failsChineseInstructions failsWarningLabel).firstTrigger = .established ↔
        (isSupplier = .established ∧ (failsChineseInstructions = .established ∨ failsWarningLabel = .established))) ∧
      ((article73.expected isSupplier failsChineseInstructions failsWarningLabel).secondTrigger = .established ↔
        (isSupplier = .established ∧ (failsChineseInstructions = .established ∨ failsWarningLabel = .established))) ∧
      ((article73.expected isSupplier failsChineseInstructions failsWarningLabel).thirdTrigger = .established ↔
        (isSupplier = .established ∧ (failsChineseInstructions = .established ∨ failsWarningLabel = .established))) := by
  simp [article73, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article73Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 73, "1"⟩, "并处五万元以上二十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五万元以上二十万元以下时，幅度合规确立；恰达区间端点均在内。"
     scopeNote := "只核第73条罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 5000000 ≤ fineCents ∧ fineCents ≤ 20000000 then .established else .negated⟩

theorem article73Fine_established :
    article73Fine.expected 5000000 = .established ∧
      article73Fine.expected 20000000 = .established := by
  decide

theorem article73Fine_gates :
    article73Fine.expected (-1) = .undetermined ∧
      article73Fine.expected 0 = .negated ∧
      article73Fine.expected 4999999 = .negated ∧
      article73Fine.expected 20000001 = .negated := by
  decide

theorem article73Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article73Fine.expected fineCents = .established ↔ 5000000 ≤ fineCents ∧ fineCents ≤ 20000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 5000000 ≤ fineCents ∧ fineCents ≤ 20000000 <;> simp [article73Fine, h, h1]

@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 75, "1"⟩, "由卫生行政部门责令限期治理，并处五万元以上三十万元以下的罚款；情节严重的，责令停止产生职业病危害的作业，或者提请有关人民政府按照国务院规定的权限责令关闭："⟩
     methods := [.literal]
     conclusion := "有列举情形之一时，触发责令限期治理与并处五万元以上三十万元以下罚款；情节严重时另触发责令停止产生职业病危害的作业或者提请有关人民政府按照国务院规定的权限责令关闭。"
     scopeNote := "只核第75条责令限期治理、并处罚款、情节严重停止作业或者提请关闭三项，依次为第一至第三项结论；镜像引文止于冒号且列举情形不在镜像规范层中逐项展开，故以「有列举情形之一」为单一外部事实入参、不编码列举穷尽，罚款金额区间合规另由 article75Fine 核对。"
     externalFacts := ["是否有本条列举情形之一", "是否情节严重"] },
   fun listedCircumstance seriousCircumstances => ⟨listedCircumstance, listedCircumstance, (listedCircumstance.and seriousCircumstances)⟩⟩

theorem article75_established :
    (article75.expected .established .established).firstTrigger = .established ∧
      (article75.expected .established .established).secondTrigger = .established ∧
      (article75.expected .established .established).thirdTrigger = .established := by
  decide

theorem article75_gates :
    (article75.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article75.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article75.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article75.expected .negated .negated).firstTrigger = .negated ∧
      (article75.expected .negated .negated).secondTrigger = .negated ∧
      (article75.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article75_characterization (listedCircumstance : FactStatus) (seriousCircumstances : FactStatus) :
    ((article75.expected listedCircumstance seriousCircumstances).firstTrigger = .established ↔
        listedCircumstance = .established) ∧
      ((article75.expected listedCircumstance seriousCircumstances).secondTrigger = .established ↔
        listedCircumstance = .established) ∧
      ((article75.expected listedCircumstance seriousCircumstances).thirdTrigger = .established ↔
        (listedCircumstance = .established ∧ seriousCircumstances = .established)) := by
  simp [article75, factStatus_and_established_iff]

@[legal_model] def article75Fine :
    LegalModel (Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 75, "1"⟩, "并处五万元以上三十万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "拟定罚款在五万元以上三十万元以下时，幅度合规确立；恰达区间端点均在内。"
     scopeNote := "只核第75条罚款区间的金额合规；拟定罚款以人民币分整数入参，零不合规，负数保留未定、不落入否定分支，区间含本数，是否实际处罚不在本结论内。"
     externalFacts := ["拟定罚款金额（人民币分）"] },
   fun fineCents => if fineCents < 0 then .undetermined else if 5000000 ≤ fineCents ∧ fineCents ≤ 30000000 then .established else .negated⟩

theorem article75Fine_established :
    article75Fine.expected 5000000 = .established ∧
      article75Fine.expected 30000000 = .established := by
  decide

theorem article75Fine_gates :
    article75Fine.expected (-1) = .undetermined ∧
      article75Fine.expected 0 = .negated ∧
      article75Fine.expected 4999999 = .negated ∧
      article75Fine.expected 30000001 = .negated := by
  decide

theorem article75Fine_characterization (fineCents : Int) (hfine : 0 ≤ fineCents) :
    (article75Fine.expected fineCents = .established ↔ 5000000 ≤ fineCents ∧ fineCents ≤ 30000000) := by
  have h : ¬ fineCents < 0 := by omega
  by_cases h1 : 5000000 ≤ fineCents ∧ fineCents ≤ 30000000 <;> simp [article75Fine, h, h1]

@[legal_model] def article76 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 76, "1"⟩, "生产、经营或者进口国家明令禁止使用的可能产生职业病危害的设备或者材料的，依照有关法律、行政法规的规定给予处罚。"⟩
     methods := [.literal]
     conclusion := "生产、经营或者进口国家明令禁止使用的可能产生职业病危害的设备或者材料任一确立时，触发依照有关法律、行政法规的规定给予处罚。"
     scopeNote := "只核第76条转致处罚触发；生产、经营、进口为并列行为、逐项独立入参，转致的具体处罚种类与幅度不在本结论内。"
     externalFacts := ["是否生产国家明令禁止使用的可能产生职业病危害的设备或者材料", "是否经营国家明令禁止使用的可能产生职业病危害的设备或者材料", "是否进口国家明令禁止使用的可能产生职业病危害的设备或者材料"] },
   fun producesBanned operatesBanned importsBanned => ((producesBanned.or operatesBanned).or importsBanned)⟩

theorem article76_established :
    (article76.expected .established .established .established) = .established := by
  decide

theorem article76_gates :
    (article76.expected .undetermined .undetermined .undetermined) = .undetermined ∧
      (article76.expected .negated .negated .negated) = .negated := by
  decide

theorem article76_characterization (producesBanned : FactStatus) (operatesBanned : FactStatus) (importsBanned : FactStatus) :
    (article76.expected producesBanned operatesBanned importsBanned = .established ↔ ((producesBanned = .established ∨ operatesBanned = .established) ∨ importsBanned = .established)) := by
  simp [article76, factStatus_or_established_iff]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 78, "1"⟩, "用人单位违反本法规定，造成重大职业病危害事故或者其他严重后果，构成犯罪的，对直接负责的主管人员和其他直接责任人员，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "用人单位违反本法规定，造成重大职业病危害事故或者其他严重后果并构成犯罪时，触发对直接负责的主管人员和其他直接责任人员依法追究刑事责任。"
     scopeNote := "只核第78条刑事责任触发；引文由镜像主体、条件与处置字段拼合完整原文，重大职业病危害事故与其他严重后果为并列情形、逐项独立入参，罪名与刑罚不在本结论内。"
     externalFacts := ["用人单位是否违反本法规定", "是否造成重大职业病危害事故", "是否造成其他严重后果", "是否构成犯罪"] },
   fun violatesThisLaw majorAccident otherSeriousConsequences constitutesCrime => ((violatesThisLaw.and (majorAccident.or otherSeriousConsequences)).and constitutesCrime)⟩

theorem article78_established :
    (article78.expected .established .established .established .established) = .established := by
  decide

theorem article78_gates :
    (article78.expected .undetermined .undetermined .undetermined .undetermined) = .undetermined ∧
      (article78.expected .negated .negated .negated .negated) = .negated := by
  decide

theorem article78_characterization (violatesThisLaw : FactStatus) (majorAccident : FactStatus) (otherSeriousConsequences : FactStatus) (constitutesCrime : FactStatus) :
    (article78.expected violatesThisLaw majorAccident otherSeriousConsequences constitutesCrime = .established ↔ ((violatesThisLaw = .established ∧ (majorAccident = .established ∨ otherSeriousConsequences = .established)) ∧ constitutesCrime = .established)) := by
  simp [article78, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 79, "1"⟩, "由卫生行政部门责令立即停止违法行为，没收违法所得；违法所得五千元以上的，并处违法所得二倍以上十倍以下的罚款；没有违法所得或者违法所得不足五千元的，并处五千元以上五万元以下的罚款；情节严重的，对直接负责的主管人员和其他直接责任人员，依法给予降级、撤职或者开除的处分。"⟩
     methods := [.literal]
     conclusion := "未取得职业卫生技术服务资质认可擅自从事职业卫生技术服务时，触发责令立即停止违法行为、没收违法所得与并处罚款；情节严重时另触发对直接负责的主管人员和其他直接责任人员依法给予降级、撤职或者开除的处分。"
     scopeNote := "只核第79条停止违法行为、没收违法所得、并处罚款、情节严重处分四项，依次为第一至第四项结论；镜像引文为主体条件后的处置句，未取得资质认可与擅自从事服务逐项独立入参，罚款分档金额合规另由 article79Fine 核对。"
     externalFacts := ["是否未取得职业卫生技术服务资质认可", "是否擅自从事职业卫生技术服务", "是否情节严重"] },
   fun withoutQualification engagesService seriousCircumstances => ⟨(withoutQualification.and engagesService), (withoutQualification.and engagesService), (withoutQualification.and engagesService), ((withoutQualification.and engagesService).and seriousCircumstances)⟩⟩

theorem article79_established :
    (article79.expected .established .established .established).firstTrigger = .established ∧
      (article79.expected .established .established .established).secondTrigger = .established ∧
      (article79.expected .established .established .established).thirdTrigger = .established ∧
      (article79.expected .established .established .established).fourthTrigger = .established := by
  decide

theorem article79_gates :
    (article79.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article79.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article79.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article79.expected .negated .negated .negated).thirdTrigger = .negated ∧
      (article79.expected .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article79_characterization (withoutQualification : FactStatus) (engagesService : FactStatus) (seriousCircumstances : FactStatus) :
    ((article79.expected withoutQualification engagesService seriousCircumstances).firstTrigger = .established ↔
        (withoutQualification = .established ∧ engagesService = .established)) ∧
      ((article79.expected withoutQualification engagesService seriousCircumstances).secondTrigger = .established ↔
        (withoutQualification = .established ∧ engagesService = .established)) ∧
      ((article79.expected withoutQualification engagesService seriousCircumstances).thirdTrigger = .established ↔
        (withoutQualification = .established ∧ engagesService = .established)) ∧
      ((article79.expected withoutQualification engagesService seriousCircumstances).fourthTrigger = .established ↔
        ((withoutQualification = .established ∧ engagesService = .established) ∧ seriousCircumstances = .established)) := by
  simp [article79, factStatus_and_established_iff]

@[legal_model] def article79Fine :
    LegalModel (Int → Int → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 79, "1"⟩, "违法所得五千元以上的，并处违法所得二倍以上十倍以下的罚款；没有违法所得或者违法所得不足五千元的，并处五千元以上五万元以下的罚款"⟩
     methods := [.literal]
     conclusion := "违法所得五千元以上时，拟定罚款在违法所得二倍以上十倍以下幅度合规确立；没有违法所得或者违法所得不足五千元时，拟定罚款在五千元以上五万元以下幅度合规确立；恰达五千元违法所得进入倍数档、恰达各端点均在内。"
     scopeNote := "只核第79条两档罚款的金额合规；违法所得与拟定罚款以人民币分整数入参，没有违法所得以零分计入不足五千元档，任一为负数保留未定、不落入否定分支，区间含本数，违法所得核定不在本结论内。"
     externalFacts := ["违法所得金额（人民币分，没有违法所得为零）", "拟定罚款金额（人民币分）"] },
   fun illegalGainsCents fineCents => if illegalGainsCents < 0 ∨ fineCents < 0 then .undetermined else if 500000 ≤ illegalGainsCents then (if 2 * illegalGainsCents ≤ fineCents ∧ fineCents ≤ 10 * illegalGainsCents then .established else .negated) else (if 500000 ≤ fineCents ∧ fineCents ≤ 5000000 then .established else .negated)⟩

theorem article79Fine_established :
    article79Fine.expected 500000 1000000 = .established ∧
      article79Fine.expected 500000 5000000 = .established ∧
      article79Fine.expected 0 500000 = .established ∧
      article79Fine.expected 499999 5000000 = .established := by
  decide

theorem article79Fine_gates :
    article79Fine.expected (-1) 500000 = .undetermined ∧
      article79Fine.expected 0 (-1) = .undetermined ∧
      article79Fine.expected 500000 999999 = .negated ∧
      article79Fine.expected 500000 5000001 = .negated ∧
      article79Fine.expected 499999 499999 = .negated ∧
      article79Fine.expected 0 5000001 = .negated := by
  decide

theorem article79Fine_characterization (illegalGainsCents fineCents : Int)
    (hgains : 0 ≤ illegalGainsCents) (hfine : 0 ≤ fineCents) :
    (article79Fine.expected illegalGainsCents fineCents = .established ↔
      (500000 ≤ illegalGainsCents ∧ 2 * illegalGainsCents ≤ fineCents ∧
        fineCents ≤ 10 * illegalGainsCents) ∨
      (illegalGainsCents < 500000 ∧ 500000 ≤ fineCents ∧ fineCents ≤ 5000000)) := by
  have h : ¬ (illegalGainsCents < 0 ∨ fineCents < 0) := by omega
  by_cases h1 : 500000 ≤ illegalGainsCents <;>
    by_cases h2 : 2 * illegalGainsCents ≤ fineCents ∧ fineCents ≤ 10 * illegalGainsCents <;>
    by_cases h3 : 500000 ≤ fineCents ∧ fineCents ≤ 5000000 <;>
    simp [article79Fine, h, h1, h2, h3] <;> omega

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 82, "1"⟩, "卫生行政部门不按照规定报告职业病和职业病危害事故的，由上一级行政部门责令改正，通报批评，给予警告；虚报、瞒报的，对单位负责人、直接负责的主管人员和其他直接责任人员依法给予降级、撤职或者开除的处分。"⟩
     methods := [.literal]
     conclusion := "卫生行政部门不按照规定报告职业病和职业病危害事故时，触发由上一级行政部门责令改正、通报批评与给予警告；虚报或者瞒报时另触发对单位负责人、直接负责的主管人员和其他直接责任人员依法给予降级、撤职或者开除的处分。"
     scopeNote := "只核第82条责令改正、通报批评、警告、虚报瞒报处分四项，依次为第一至第四项结论；引文由镜像主体、条件与处置字段拼合完整原文，虚报与瞒报为并列情形、逐项独立入参。"
     externalFacts := ["卫生行政部门是否不按照规定报告职业病和职业病危害事故", "是否虚报", "是否瞒报"] },
   fun failsToReport falseReport concealedReport => ⟨failsToReport, failsToReport, failsToReport, (falseReport.or concealedReport)⟩⟩

theorem article82_established :
    (article82.expected .established .established .established).firstTrigger = .established ∧
      (article82.expected .established .established .established).secondTrigger = .established ∧
      (article82.expected .established .established .established).thirdTrigger = .established ∧
      (article82.expected .established .established .established).fourthTrigger = .established := by
  decide

theorem article82_gates :
    (article82.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article82.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article82.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article82.expected .negated .negated .negated).thirdTrigger = .negated ∧
      (article82.expected .negated .negated .negated).fourthTrigger = .negated := by
  decide

theorem article82_characterization (failsToReport : FactStatus) (falseReport : FactStatus) (concealedReport : FactStatus) :
    ((article82.expected failsToReport falseReport concealedReport).firstTrigger = .established ↔
        failsToReport = .established) ∧
      ((article82.expected failsToReport falseReport concealedReport).secondTrigger = .established ↔
        failsToReport = .established) ∧
      ((article82.expected failsToReport falseReport concealedReport).thirdTrigger = .established ↔
        failsToReport = .established) ∧
      ((article82.expected failsToReport falseReport concealedReport).fourthTrigger = .established ↔
        (falseReport = .established ∨ concealedReport = .established)) := by
  simp [article82, factStatus_or_established_iff]

@[legal_model] def article83Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 83, "1"⟩, "县级以上地方人民政府在职业病防治工作中未依照本法履行职责，本行政区域出现重大职业病危害事故、造成严重社会影响的，依法对直接负责的主管人员和其他直接责任人员给予记大过直至开除的处分。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府在职业病防治工作中未依照本法履行职责，本行政区域出现重大职业病危害事故并造成严重社会影响时，触发依法对直接负责的主管人员和其他直接责任人员给予记大过直至开除的处分。"
     scopeNote := "只核第83条第1款处分触发；引文由镜像主体、条件与处置字段拼合完整原文，未履行职责、重大职业病危害事故、严重社会影响逐项独立入参，具体处分档次不在本结论内。"
     externalFacts := ["县级以上地方人民政府是否在职业病防治工作中未依照本法履行职责", "本行政区域是否出现重大职业病危害事故", "是否造成严重社会影响"] },
   fun failsDuty majorAccident seriousSocialImpact => ((failsDuty.and majorAccident).and seriousSocialImpact)⟩

theorem article83Para1_established :
    (article83Para1.expected .established .established .established) = .established := by
  decide

theorem article83Para1_gates :
    (article83Para1.expected .undetermined .undetermined .undetermined) = .undetermined ∧
      (article83Para1.expected .negated .negated .negated) = .negated := by
  decide

theorem article83Para1_characterization (failsDuty : FactStatus) (majorAccident : FactStatus) (seriousSocialImpact : FactStatus) :
    (article83Para1.expected failsDuty majorAccident seriousSocialImpact = .established ↔ ((failsDuty = .established ∧ majorAccident = .established) ∧ seriousSocialImpact = .established)) := by
  simp [article83Para1, factStatus_and_established_iff]

@[legal_model] def article83Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 83, "2"⟩, "县级以上人民政府职业卫生监督管理部门不履行本法规定的职责，滥用职权、玩忽职守、徇私舞弊的，依法对直接负责的主管人员和其他直接责任人员给予记大过或者降级的处分；造成职业病危害事故或者其他严重后果的，依法给予撤职或者开除的处分。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府职业卫生监督管理部门不履行本法规定的职责，滥用职权、玩忽职守或者徇私舞弊时，触发依法对直接负责的主管人员和其他直接责任人员给予记大过或者降级的处分；造成职业病危害事故或者其他严重后果时另触发依法给予撤职或者开除的处分。"
     scopeNote := "只核第83条第2款记大过或者降级、撤职或者开除两项，依次为第一、第二项结论；引文由镜像主体、条件与处置字段拼合完整原文，不履行职责与滥用职权、玩忽职守、徇私舞弊的合取读法待法学复核，职业病危害事故与其他严重后果为并列情形、逐项独立入参。"
     externalFacts := ["职业卫生监督管理部门是否不履行本法规定的职责", "是否滥用职权", "是否玩忽职守", "是否徇私舞弊", "是否造成职业病危害事故", "是否造成其他严重后果"] },
   fun failsDuty abusesPower dereliction favoritism causesAccident otherSeriousConsequences => ⟨(failsDuty.and ((abusesPower.or dereliction).or favoritism)), ((failsDuty.and ((abusesPower.or dereliction).or favoritism)).and (causesAccident.or otherSeriousConsequences))⟩⟩

theorem article83Para2_established :
    (article83Para2.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article83Para2.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article83Para2_gates :
    (article83Para2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article83Para2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article83Para2.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article83Para2.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article83Para2_characterization (failsDuty : FactStatus) (abusesPower : FactStatus) (dereliction : FactStatus) (favoritism : FactStatus) (causesAccident : FactStatus) (otherSeriousConsequences : FactStatus) :
    ((article83Para2.expected failsDuty abusesPower dereliction favoritism causesAccident otherSeriousConsequences).firstTrigger = .established ↔
        (failsDuty = .established ∧ ((abusesPower = .established ∨ dereliction = .established) ∨ favoritism = .established))) ∧
      ((article83Para2.expected failsDuty abusesPower dereliction favoritism causesAccident otherSeriousConsequences).secondTrigger = .established ↔
        ((failsDuty = .established ∧ ((abusesPower = .established ∨ dereliction = .established) ∨ favoritism = .established)) ∧ (causesAccident = .established ∨ otherSeriousConsequences = .established))) := by
  simp [article83Para2, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_015", "2018-12-29", 84, "1"⟩, "违反本法规定，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定并构成犯罪时，触发依法追究刑事责任；构成犯罪未定时保留未定。"
     scopeNote := "只核第84条刑事责任触发，罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成犯罪"] },
   fun violatesThisLaw constitutesCrime => (violatesThisLaw.and constitutesCrime)⟩

theorem article84_established :
    (article84.expected .established .established) = .established := by
  decide

theorem article84_gates :
    (article84.expected .undetermined .undetermined) = .undetermined ∧
      (article84.expected .negated .negated) = .negated := by
  decide

theorem article84_characterization (violatesThisLaw : FactStatus) (constitutesCrime : FactStatus) :
    (article84.expected violatesThisLaw constitutesCrime = .established ↔ (violatesThisLaw = .established ∧ constitutesCrime = .established)) := by
  simp [article84, factStatus_and_established_iff]
